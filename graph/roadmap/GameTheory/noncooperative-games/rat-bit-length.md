# Binary size of a rational number

Writing `q` in lowest terms as `q.num / q.den` with
`q.den > 0` (so `0` is `0 / 1`), its size is one sign bit plus the binary lengths
`Nat.size |q.num|` and `Nat.size q.den`.
