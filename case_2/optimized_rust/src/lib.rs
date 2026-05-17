pub fn sort(v: &mut Vec<u32>) {
    let len = v.len();
    if len <= 1 {
        return;
    }
    quicksort_range(v, 0, len - 1);
}

fn quicksort_range(v: &mut Vec<u32>, low: usize, high: usize) {
    if low >= high {
        return;
    }
    let p = partition(v, low, high);
    if p > low {
        quicksort_range(v, low, p - 1);
    }
    if p < high {
        quicksort_range(v, p + 1, high);
    }
}

fn partition(v: &mut Vec<u32>, low: usize, high: usize) -> usize {
    let pivot = v[high];
    let mut i = low;
    let mut j = low;
    while j < high {
        if v[j] <= pivot {
            let tmp = v[i];
            v[i] = v[j];
            v[j] = tmp;
            i += 1;
        }
        j += 1;
    }
    let tmp = v[i];
    v[i] = v[high];
    v[high] = tmp;
    i
}
