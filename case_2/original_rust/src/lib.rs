pub fn sort(v: &mut Vec<u32>) {
    let mut i: usize = 1;
    while i < v.len() {
        let mut j: usize = i;
        while j > 0 {
            if v[j - 1] > v[j] {
                let tmp = v[j];
                v[j] = v[j - 1];
                v[j - 1] = tmp;
                j -= 1;
            } else {
                break;
            }
        }
        i += 1;
    }
}
