/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LinearLoop.LinearConstraints

set_option autoImplicit false

/-!
# Multipath transitions are the points of the transition polyhedra

A multipath linear-constraint loop over `n` variables is a finite list of paths,
each a rational guard `B x ≤ b` together with a rational update `A (x, x') ≤ c`
(`LinearConstraintPath`). Its rational transitions from `x` to `x'` are exactly
the points `(x, x')` lying in the transition polyhedron of some listed path, the
stacked system `A'' x'' ≤ c''`; a singleton list gives a single-path loop. Over
the integers both states are embedded coordinatewise, selecting the integer
points `I(Qᵢ) = Qᵢ ∩ ℤ^{2n}` of the same polyhedra. Both steps are equivalently
a listed path's guard on the current state together with its update on the pair.
-/

namespace Cslib.Semantics.LinearLoop

open scoped Matrix

/-- **Multipath transitions are the points of the transition polyhedra.** For a
multipath linear-constraint loop `paths` over `n` variables, there is a rational
transition from `x` to `x'` exactly when the concatenated state `(x, x')`
(`Sum.elim x x'`) lies in the transition polyhedron `P.transitionPolyhedron` of
some listed path `P`: the set of `x''` with `A'' x'' ≤ c''`, where `A''` stacks
`(B 0)` on `A` and `c''` stacks `b` on `c`; equivalently, when some listed path
has `x` in its condition polyhedron and its update holds on `(x, x')`. There is
an integer transition from `z` to `z'` exactly when the coordinatewise embedding
of `(z, z')` in `ℚ` lies in the transition polyhedron of some listed path, i.e.
the integer points `I(Qᵢ) = Qᵢ ∩ ℤ^{2n}`, equivalently the embedded guard and
update. The single-path case is the instance `paths := [P]`. The loop data,
condition and transition polyhedra, and the rational and integer multipath
steps are `LinearConstraintPath`, `LinearConstraintPath.conditionPolyhedron`,
`LinearConstraintPath.transitionPolyhedron`, `RationalStep` and `IntegerStep`;
the guard-and-update form of both steps is `rationalStep_iff` and
`integerStep_iff`, over `mem_transitionPolyhedron_iff`.

Source: A. M. Ben-Amram and S. Genaim, "Ranking functions for linear-constraint
loops", _Journal of the ACM_ 61(4), Article 26, 2014,
`https://doi.org/10.1145/2629488`, Section 2.2. -/
public theorem mlc_mem_transitionPolyhedron_iff
    {n : ℕ} (paths : List (LinearConstraintPath n)) :
    (∀ x x' : Fin n → ℚ,
      (RationalStep paths x x' ↔
        ∃ P ∈ paths, Sum.elim x x' ∈ P.transitionPolyhedron) ∧
      (RationalStep paths x x' ↔
        ∃ P ∈ paths, x ∈ P.conditionPolyhedron ∧ P.A *ᵥ Sum.elim x x' ≤ P.c)) ∧
    (∀ z z' : Fin n → ℤ,
      (IntegerStep paths z z' ↔
        ∃ P ∈ paths,
          Sum.elim (fun i ↦ (z i : ℚ)) (fun i ↦ (z' i : ℚ)) ∈
            P.transitionPolyhedron) ∧
      (IntegerStep paths z z' ↔
        ∃ P ∈ paths, (fun i ↦ (z i : ℚ)) ∈ P.conditionPolyhedron ∧
          P.A *ᵥ Sum.elim (fun i ↦ (z i : ℚ)) (fun i ↦ (z' i : ℚ)) ≤ P.c)) :=
  ⟨fun x x' => ⟨Iff.rfl, rationalStep_iff paths x x'⟩,
   fun z z' => ⟨Iff.rfl, integerStep_iff paths z z'⟩⟩

end Cslib.Semantics.LinearLoop
