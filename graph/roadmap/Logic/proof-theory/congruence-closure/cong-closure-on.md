# Congruence closure on a term set

The least relation on the ground terms of `S` that
contains the equations of `E` whose two sides lie in `S`, is reflexive on `S`, symmetric and
transitive, and relates two applications `f(u₁, …, uₙ)` and `f(v₁, …, vₙ)` of the same symbol
whose arguments it relates pointwise, when both applications lie in `S`. Fredrikson, Section 4.1,
Definition 6 takes a binary relation over `S`, and the algorithm takes the subterms of its input
for `S`; here `E` may hold pairs outside `S × S`, and the generating relation is `E ∩ (S × S)`.
