/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.HomotopyDirectedUnion
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-! # A circle exhausted by closed arcs without compact capture -/
noncomputable section
open CategoryTheory Limits Set Function Topology HomotopyGroup ContinuousMap

namespace HomotopyUnion

private def bound (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma below (n : ℕ) : bound n < 1 := by unfold bound; exact sub_lt_self _ (by positivity)

private lemma nonneg (n : ℕ) : 0 ≤ bound n := by
  unfold bound; apply sub_nonneg.mpr; apply (div_le_iff₀ (by positivity)).mpr; linarith
    [Nat.cast_nonneg (α := ℝ) n]

private lemma increasing : Monotone bound := by
  intro i j h; unfold bound; gcongr

private def param (n : ℕ) : C(Icc 0 (bound n), UnitAddCircle) :=
  ⟨fun x ↦ (x.val : UnitAddCircle), (AddCircle.continuous_mk' _).comp continuous_subtype_val⟩

private lemma embedded (n : ℕ) : IsClosedEmbedding (param n) := by
  apply (param n).continuous.isClosedEmbedding; intro a b eq; apply Subtype.ext
  apply AddCircle.injOn_coe_Ico (1 : ℝ) 0 _ _ eq
  · exact ⟨a.2.1, by simpa using a.2.2.trans_lt (below n)⟩
  · exact ⟨b.2.1, by simpa using b.2.2.trans_lt (below n)⟩

private def arcs : ℕ →o Set UnitAddCircle where
  toFun n := range (param n)
  monotone' := by
    rintro i j h _ ⟨a, rfl⟩; exact ⟨⟨a.val, a.2.1, a.2.2.trans (increasing h)⟩, rfl⟩

private lemma mark (n : ℕ) : (0 : UnitAddCircle) ∈ arcs n := ⟨⟨0, le_rfl, nonneg n⟩, rfl⟩

private lemma rest (n : ℕ) (a : arcs n) : Subsingleton (π_ 1 (arcs n) a) := by
  let e := (embedded n).isEmbedding.toHomeomorph
  exact (e.symm.subsingleton_homotopyGroup_iff (Fin 1) a).mpr
    ((convex_Icc (0 : ℝ) (bound n)).subsingleton_homotopyGroup _)

private lemma all_arcs : ⋃ n, arcs n = univ := by
  apply eq_univ_of_forall; intro x
  let u := AddCircle.equivIco (1 : ℝ) 0 x
  have hlt : u.val < 1 := by simpa using u.2.2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  apply mem_iUnion.mpr; refine ⟨n, ⟨u.val, u.2.1, ?_⟩, AddCircle.coe_equivIco ..⟩
  have den : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by gcongr; linarith
  unfold bound; linarith

/-- **Closed contractible arcs can exhaust a circle without recovering its fundamental group.**
The ordinary circle has an increasing countable cover by closed compact contractible arcs
containing zero. Their topology does not test the circle topology. The direct limit of their
first homotopy groups is trivial, although the first homotopy group of the circle is infinite
cyclic. A set-theoretic increasing cover, even by closed subspaces, is not enough.

Source: Derived here to distinguish the weak-topology hypothesis in J. P. May, *A Concise Course in
Algebraic Topology*, University of Chicago Press (1999); page numbers of the author's undated
revised online edition, Chapter 9, §4, p. 67
([PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)). -/
public theorem closed_arcs : ∃ (S : ℕ →o Set (AddCircle (1 : ℝ))) (hx : ∀ i, (0 : AddCircle
    (1 : ℝ)) ∈ S i),
    (⋃ i, S i) = univ ∧ (∀ i, IsClosed (S i) ∧ IsCompact (S i) ∧ ContractibleSpace (S i) ∧
      ∃ e : Icc (0 : ℝ) (1 - 1 / ((i : ℝ) + 2)) ≃ₜ S i, ∀ u, (e u).val = (u.val : AddCircle
        (1 : ℝ))) ∧
    ¬IsCoherentWith (range S) ∧
    Subsingleton (GrpCat.FilteredColimits.colimit.{0, 0}
      (basedStages S 0 hx ⋙ PointedTopCat.homotopyGroupFunctor 0)) ∧
    Nonempty (π_ 1 (AddCircle (1 : ℝ)) 0 ≃* Multiplicative ℤ) := by
  let e := (pi1MulEquivFundamentalGroup (X := UnitAddCircle) (x := 0)).trans
    (AddCircle.windingNumberIso 0)
  let D := basedStages arcs 0 mark ⋙ PointedTopCat.homotopyGroupFunctor 0
  let C := GrpCat.FilteredColimits.colimitCocone.{0, 0} D
  let P :=
    isColimitOfPreserves (forget GrpCat) (GrpCat.FilteredColimits.colimitCoconeIsColimit.{0, 0} D)
  have trivial : Subsingleton C.pt := by
    suffices one : ∀ z : C.pt, z = 1 by exact ⟨fun z w ↦ (one z).trans (one w).symm⟩
    intro z
    obtain ⟨i, b, eq⟩ := Types.jointly_surjective_of_isColimit P z
    have eb := (rest i ⟨0, mark i⟩).elim b 1
    exact eq.symm.trans ((congrArg (C.ι.app i) eb).trans (map_one (C.ι.app i).hom))
  have no : ¬IsCoherentWith (range arcs) := by
    intro weak; let h := groups arcs 0 mark (capture arcs all_arcs weak) 0
    have nt : Nontrivial (π_ 1 UnitAddCircle 0) := e.toEquiv.nontrivial_congr.mpr inferInstance
    have ht := h.groupIsoToMulEquiv.toEquiv.subsingleton_congr.mp trivial
    exact (not_nontrivial_iff_subsingleton.mpr ht) nt
  refine ⟨arcs, mark, all_arcs, fun i ↦ ?_, no, trivial, ⟨e⟩⟩
  have : ContractibleSpace (Icc 0 (bound i)) :=
    (convex_Icc (0 : ℝ) _).contractibleSpace ⟨0, le_rfl, nonneg _⟩
  exact ⟨(embedded i).isClosed_range, isCompact_range (param i).continuous,
    (embedded i).isEmbedding.toHomeomorph.symm.contractibleSpace,
    (embedded i).isEmbedding.toHomeomorph, fun _ ↦ rfl⟩

end HomotopyUnion
end
