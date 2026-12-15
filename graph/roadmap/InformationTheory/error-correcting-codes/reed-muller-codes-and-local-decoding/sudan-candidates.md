# Sudan list-decoding candidates

The distinct polynomial roots `P : F[X]` of `B` in its outer variable, satisfying
`B.eval P = 0`, `P.natDegree ≤ d`, and `D < #{t : F | P.eval t = y t}`. The definition
filters `B.roots.toFinset` by the degree bound and strict agreement threshold; it is empty
when `B = 0`.
