# Partition To Veto

The reduction from PARTITION: the target is candidate `0`; every PARTITION entry `k`
becomes a manipulator of weight `2 * k`; the nonmanipulators are one ballot vetoing `0` with
weight `ks.sum` and one ballot vetoing each of `1` and `2` with weight `1`.
