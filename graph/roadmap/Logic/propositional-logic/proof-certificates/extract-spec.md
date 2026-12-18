# Extract spec

A checked refutation of `A ++ B` extracts an interpolant: every model of `A` sets it to
true, every model of `B` sets it to false, and all its variables are common to `A` and `B`.
Its storage is bounded by the number of proof steps plus the literal occurrences of the leaves.
