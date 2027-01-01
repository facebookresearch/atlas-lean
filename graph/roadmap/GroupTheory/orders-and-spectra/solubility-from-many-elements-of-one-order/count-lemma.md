# Count lemma

Counting in a power of a finite monoid `A` with `45`, `40` and `36` elements satisfying
`a ^ 15 = 1`, `a ^ 10 = 1` and `a ^ 6 = 1`: at least `60 ^ 5 / 2` of the elements of `A ^ 5`
have order exactly `30`. Writing `S k` for the solutions of `a ^ k = 1`, `S m ∩ S n = S (gcd m n)`,
so `|S 5| + |S 3| ≤ 46`, `|S 5| + |S 2| ≤ 41` and `|S 3| + |S 2| ≤ 37`; hence
`S 15 ∪ S 10 ∪ S 6 ⊆ S 30` has at least `60` elements. A tuple in `(S 30) ^ 5` has order `30`
unless all its coordinates satisfy `a ^ 15 = 1`, or all `a ^ 10 = 1`, or all `a ^ 6 = 1`, and
their union has at most `45 ^ 5 + 40 ^ 5 + 36 ^ 5` elements, fewer than half of `60 ^ 5`. The
case used in `power_many_order_30`, a group `A = A₅` of order `60` all of whose elements satisfy
`a ^ 30 = 1`, is a special case; neither the order nor the exponent needs to be assumed.
