/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.DeckTransformations
public import MathlibExt.AlgebraicTopology.SingularSet.Simplex
import MathlibExt.Analysis.Convex.StdSimplexHull
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The two singular lifts for a double cover

## References

* Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.H, Example 3H.3, printed pp. 329–330.
-/

public noncomputable section

open CategoryTheory Convexity Function Set
open scoped Simplicial

universe u

namespace DoubleCover

variable {E X : TopCat.{u}} (p : E ⟶ X)

/-- **A two-sheeted cover with its sheet exchange.** A covering projection has two points
in every fiber, and its distinguished deck homeomorphism has no fixed point. For a connected
cover it suffices to choose a nonidentity deck transformation.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed p. 329, for the double cover of an
integral sign system. The formulation also permits disconnected double covers. -/
structure Exchange where
  covering : IsCoveringMap p
  sheets : ∀ x : X, Nat.card (p ⁻¹' {x}) = 2
  swap : deck p
  free : ∀ e : E, swap • e ≠ e

namespace Exchange

variable {p}

/-- **A nonidentity deck transformation exchanges the two sheets.** For a double cover
with preconnected total space, any nonidentity deck transformation has no fixed point and
hence exchanges the two points in every fiber.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed p. 329, for the nontrivial deck
transformation, and §1.3, p. 70, with the unique lifting property of Proposition 1.34, p. 62,
for the fact that a deck transformation fixing a point is the identity. -/
def ofConnected [PreconnectedSpace E] (hp : IsCoveringMap p)
    (two : ∀ x : X, Nat.card (p ⁻¹' {x}) = 2) (g : deck p) (hg : g ≠ 1) : Exchange p :=
  ⟨hp, two, g, fun e he => hg (hp.deck_eq_of_smul_eq (g' := 1) (he.trans (one_smul _ e).symm))⟩

variable (c : Exchange p)

lemma point_pair {a b : E} (h : p a = p b) : b = a ∨ b = c.swap • a := by
  classical
  by_cases e : b = a
  · exact Or.inl e
  let x : p ⁻¹' {p a} := ⟨a, rfl⟩
  let y : p ⁻¹' {p a} := ⟨b, h.symm⟩
  let t : p ⁻¹' {p a} := ⟨c.swap • a, deck.proj_smul c.swap a⟩
  obtain ⟨_, _, hu⟩ := (Nat.card_eq_two_iff' x).mp (c.sheets (p a))
  exact Or.inr (congrArg Subtype.val ((hu y (fun h => e (congrArg Subtype.val h))).trans
    (hu t (fun h => c.free a (congrArg Subtype.val h))).symm))

lemma swap_swap (a : E) : c.swap • (c.swap • a) = a :=
  (c.point_pair ((deck.proj_smul c.swap _).trans (deck.proj_smul c.swap a)).symm).resolve_right
    (c.free _)

abbrev simplex (Y : TopCat.{u}) (n : ℕ) := (TopCat.toSSet.obj Y) _⦋n⦌

abbrev project (p : E ⟶ X) {n : ℕ} (σ : simplex E n) : simplex X n := (TopCat.toSSet.map p).app _ σ

abbrev exchangeMap : E ⟶ E := TopCat.ofHom ⟨c.swap.val, c.swap.val.continuous⟩

abbrev mate {n : ℕ} (σ : simplex E n) : simplex E n := (TopCat.toSSet.map c.exchangeMap).app _ σ

omit c in
private lemma surj_points (two : ∀ x : X, Nat.card (p ⁻¹' {x}) = 2) : Surjective p := by
  intro x
  have ne : Nonempty (p ⁻¹' {x}) := Nat.card_pos_iff.mp (two x ▸ Nat.zero_lt_two) |>.1
  exact ⟨ne.some.val, ne.some.property⟩

private abbrev D (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

private lemma simplex_spaces (n : ℕ) :
    SimplyConnectedSpace (D n) ∧ LocallyPathConnectedSpace (D n) := by
  have hv := MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights
    (𝕜 := ℝ) (ι := Fin (n + 1))
  let e := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph
  have := hv.locallyPathConnectedSpace
  have := hv.contractibleSpace (Set.range_nonempty _)
  have := e.contractibleSpace
  exact ⟨inferInstance, e.symm.locallyPathConnectedSpace⟩

lemma project_mate {n : ℕ} (σ : simplex E n) : project p (c.mate σ) = project p σ := by
  apply (X.toSSetObjEquiv _).injective
  ext z; exact deck.proj_smul c.swap (E.toSSetObjEquiv _ σ z)

lemma mate_mate {n : ℕ} (σ : simplex E n) : c.mate (c.mate σ) = σ := by
  apply (E.toSSetObjEquiv _).injective
  ext z; exact c.swap_swap (E.toSSetObjEquiv _ σ z)

lemma mate_ne {n : ℕ} (σ : simplex E n) : c.mate σ ≠ σ := fun h =>
  c.free (E.toSSetObjEquiv _ σ (.single 0)) (congrArg (fun s => E.toSSetObjEquiv _ s (.single 0)) h)

include c in
lemma exists_simplex_lift {n : ℕ} (s : simplex X n) : ∃ σ : simplex E n, project p σ = s := by
  obtain ⟨h₁, h₂⟩ := simplex_spaces n
  let f := X.toSSetObjEquiv _ s
  obtain ⟨e, he⟩ := surj_points c.sheets (f (.single 0))
  obtain ⟨g, ⟨_, hg⟩, _⟩ := c.covering.existsUnique_continuousMap_lifts f (.single 0) e he
  refine ⟨(E.toSSetObjEquiv _).symm g, (X.toSSetObjEquiv _).injective ?_⟩
  ext z; rw [TopCat.toSSetObjEquiv_map_apply, Equiv.apply_symm_apply]; exact congrFun hg z

/-- **Two singular simplices over one simplex.** In a double cover with a fixed-point-free
deck transformation, two singular simplices with the same projection are either equal or
exchanged by that transformation. A simplex and its exchanged lift are always distinct.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed p. 329, for the pair of singular lifts. -/
theorem simplex_pair {n : ℕ} {a b : simplex E n} (h : project p a = project p b) :
    b = a ∨ b = c.mate a := by
  obtain ⟨h₁, _⟩ := simplex_spaces n
  let z : D n := .single 0
  have unique {s t : simplex E n} (hp : project p s = project p t)
      (hv : E.toSSetObjEquiv _ s z = E.toSSetObjEquiv _ t z) : s = t := by
    apply (E.toSSetObjEquiv _).injective; apply DFunLike.coe_injective
    exact c.covering.eq_of_comp_eq (E.toSSetObjEquiv _ s).continuous
      (E.toSSetObjEquiv _ t).continuous (congrArg (fun v => ⇑(X.toSSetObjEquiv _ v)) hp) z hv
  rcases c.point_pair (congrArg (fun v => X.toSSetObjEquiv _ v z) h) with h' | h'
  · exact Or.inl (unique h.symm h')
  · exact Or.inr (unique (h.symm.trans (c.project_mate a).symm) h')

end Exchange
end DoubleCover
