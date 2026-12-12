# Unsigned-less-than comparator circuit

`ultProp a b` holds exactly when the `w`-bit
vector `a` is strictly below `b` in unsigned order: for some position `k`, `a` has `0` and
`b` has `1` at `k` while all positions above `k` agree.
