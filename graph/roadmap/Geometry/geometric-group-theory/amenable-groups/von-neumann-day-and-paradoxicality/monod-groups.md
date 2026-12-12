# Monod Groups

For each subring `A` of `ℝ`, a subgroup `G A` of the homeomorphisms of the real projective line
and a subgroup `H A` of the homeomorphisms of `ℝ`, such that:

* `g ∈ G A` exactly when `g` preserves orientation (`PositivelyOrdered x y z` implies
  `PositivelyOrdered (g x) (g y) (g z)` for all `x`, `y`, `z`) and `ProjectivelyPiecewise A g`;
* `h ∈ H A` exactly when `h` is strictly increasing, `RealPiecewise A h` and
  `CompatibleAtInfinity A h`;
* `restriction A` is a group isomorphism from `infinityStabilizer (G A)` onto `H A` with
  `finitePoint (restriction A g t) = g (finitePoint t)` for every `g` and every real `t`, where
  `finitePoint t` is the point $[t : 1]$;
* `h ∈ H ⊤`, for the subring `ℝ` itself, exactly when `h` is strictly increasing and
  `RealPiecewise ⊤ h`.
