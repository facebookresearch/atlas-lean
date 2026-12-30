/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Spatiotemporal
public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Striped closure in topological temporal models

A stripe change occurs between the starting point and an intermediate point on a
two-edge path. Its endpoint can be on the same stripe as the starting point.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Modal.Spatiotemporal

variable {Atom Time Space : Type*}

/-- Spatial closure expressed using complement and interior. -/
def Term.closure (τ : Term Atom) : Term Atom := τ.compl.interior.compl

/-- Spatial implication expressed using complement and intersection. -/
def Term.impl (α β : Term Atom) : Term Atom := (α.inter β.compl).compl

/-- The striped closure of `τ` asks for the closure of `τ` on the opposite stripe
inside a further closure. The two implications handle the two possible values of `s`.

Source: D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Combining
Spatial and Temporal Logics: Expressiveness vs. Complexity", Journal of Artificial Intelligence
Research 23 (2005), doi:10.1613/jair.1537, Appendix B.2, proof of Theorem 3.6, definition of
striped closure and its evaluation via the relation preceding the path construction,
pp. 204–205 (not read; unverified). -/
def Term.stripedClosure (s : Atom) (τ : Term Atom) : Term Atom :=
  let σ := Term.atom s
  (σ.impl (σ.compl.inter τ.closure).closure).inter
    (σ.compl.impl (σ.inter τ.closure).closure)

/-- A two-edge path in the spatial preorder whose first edge changes membership in `B`.
There is no restriction on membership of the endpoint `y` in `B`.

Source: D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Combining
Spatial and Temporal Logics: Expressiveness vs. Complexity", Journal of Artificial Intelligence
Research 23 (2005), doi:10.1613/jair.1537, Appendix B.2, proof of Theorem 3.6, definition of
striped closure and its evaluation via the relation preceding the path construction,
pp. 204–205 (not read; unverified). -/
def StripeRel [Preorder Space] (B : Set Space) (x y : Space) : Prop :=
  ∃ z, x ≤ z ∧ z ≤ y ∧ ¬ (x ∈ B ↔ z ∈ B)

namespace Model

variable [TopologicalSpace Space]

/-- The region of the closure term is the topological closure of the original region,
by `Model.region` and `closure_eq_compl_interior_compl`. -/
theorem region_closure (M : Model Atom Time Space) (τ : Term Atom) (t : Time) :
    M.region τ.closure t = closure (M.region τ t) := by
  rw [Term.closure, region, region, region, closure_eq_compl_interior_compl]

/-- The region of an implication is the complement of the antecedent region union
the consequent region, by `Model.region` and `Set.compl_inter`. -/
theorem region_impl (M : Model Atom Time Space) (α β : Term Atom) (t : Time) :
    M.region (α.impl β) t = (M.region α t)ᶜ ∪ M.region β t := by
  rw [Term.impl, region, region, region, Set.compl_inter, compl_compl]

/-- Let the spatial domain be a nonempty preorder with exactly the upper sets open.
Suppose time has the usual order on the natural numbers and the extension of `s` is
`B` through time `N ≥ 1`. At every `j ≤ N`, membership in the striped closure of
any term `τ` means exactly that `τ` holds at the end of a two-edge path from `x`
whose first edge changes stripe. The usual time flow and positive horizon are
retained to state the temporal setting, though the spatial calculation uses only
the valuation at `j`.

Source: D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Combining
Spatial and Temporal Logics: Expressiveness vs. Complexity", Journal of Artificial Intelligence
Research 23 (2005), doi:10.1613/jair.1537, Appendix B.2, proof of Theorem 3.6, definition of
striped closure and its evaluation via the relation preceding the path construction,
pp. 204–205 (not read; unverified). -/
theorem mem_region_stripedClosure_iff [Preorder Space] [Topology.IsUpperSet Space]
    (M : Model Atom ℕ Space) (_hflow : M.flow = Flow.ofLinearOrder ℕ)
    (s : Atom) (B : Set Space) (N : ℕ) (_hN : 1 ≤ N)
    (hconst : ∀ i ≤ N, M.valuation s i = B) (τ : Term Atom) (j : ℕ) (hj : j ≤ N)
    (x : Space) :
    x ∈ M.region (Term.stripedClosure s τ) j ↔
      ∃ y, StripeRel B x y ∧ y ∈ M.region τ j := by
  have cl (v : Term Atom) (p : Space) :
      p ∈ M.region v.closure j ↔ ∃ q ∈ M.region v j, p ≤ q := by
    rw [region_closure, Topology.IsUpperSet.closure_eq_lowerClosure]
    exact mem_lowerClosure
  simp only [Term.stripedClosure, region, region_impl, Set.mem_inter_iff, Set.mem_union,
    Set.mem_compl_iff, hconst j hj, cl, StripeRel]
  by_cases hx : x ∈ B <;>
    simp only [hx, not_true_eq_false, not_false_eq_true, true_or, false_or, true_and,
      and_true, true_iff, false_iff, not_not] <;>
    exact ⟨fun ⟨z, ⟨hz, y, hy, hzy⟩, hxz⟩ => ⟨y, ⟨z, hxz, hzy, hz⟩, hy⟩,
      fun ⟨y, ⟨z, hxz, hzy, hz⟩, hy⟩ => ⟨z, ⟨hz, y, hy, hzy⟩, hxz⟩⟩

end Model

end Cslib.Modal.Spatiotemporal
