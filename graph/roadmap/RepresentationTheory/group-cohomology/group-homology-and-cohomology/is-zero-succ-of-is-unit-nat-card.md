# Is Zero succ of is Unit nat Card

Let `k` be a commutative ring and `G` a finite group such that `#G` (`Nat.card G`) is a
unit in `k`. Then for every `A : Rep k G` and every `n : ℕ`, the group cohomology
`Hⁿ⁺¹(G, A)` is zero. This is the case of `groupCohomology.isZero_of_bijective_card_smul` in
which multiplication by `#G` is bijective because `#G` is a unit of `k`.

B. H. Gross, *Kolyvagin's work on modular elliptic curves*, §9, p. 249, uses this vanishing in
positive degrees for a group of order `p - 1` acting on a module over `ℤ/pℤ`; here it is stated
for representations over a commutative ring in which the group order is a unit.
