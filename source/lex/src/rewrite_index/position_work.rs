use super::Range;

#[derive(Default)]
pub(crate) struct PositionWork {
    pub(crate) layout_child_starts: u64,
    pub(crate) layout_ranges: u64,
    pub(crate) path_occurrence_ranges: u64,
}

#[cfg(feature = "position-work")]
thread_local! {
    static COUNTS: std::cell::Cell<[u64; 3]> = const { std::cell::Cell::new([0; 3]) };
}

#[inline]
fn increment(counter: usize) {
    #[cfg(feature = "position-work")]
    COUNTS.with(|cell| {
        let mut counts = cell.get();
        counts[counter] += 1;
        cell.set(counts);
    });
    #[cfg(not(feature = "position-work"))]
    let _ = counter;
}

#[inline]
pub(super) fn layout_start(parent: u32, relative: u32) -> u32 {
    increment(0);
    parent + relative
}

#[inline]
pub(super) fn layout_range(start: u32, width: u32) -> Range {
    increment(1);
    (start, start + width)
}

#[inline]
pub(super) fn occurrence_range() {
    increment(2);
}

pub(crate) fn take() -> PositionWork {
    #[cfg(feature = "position-work")]
    {
        let [layout_child_starts, layout_ranges, path_occurrence_ranges] =
            COUNTS.with(|cell| cell.replace([0; 3]));
        PositionWork {
            layout_child_starts,
            layout_ranges,
            path_occurrence_ranges,
        }
    }
    #[cfg(not(feature = "position-work"))]
    PositionWork::default()
}
