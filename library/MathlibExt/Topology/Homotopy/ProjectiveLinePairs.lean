/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Algebra.Projectivization
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic

/-! # Orthogonalizing a pair of distinct projective lines -/
noncomputable section
open Set Function Projectivization Topology
open scoped LinearAlgebra.Projectivization InnerProductSpace unitInterval
namespace ProjectiveCoincidence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "P" => ℙ ℝ E
local notation "D" => {p : P × P // Prod.fst p ≠ Prod.snd p}

private lemma mem_line (L : P) (v : E) (hv : v ≠ 0) : v ∈ L.submodule ↔ mk ℝ v hv = L := by
  induction L using Projectivization.ind with | h w hw =>
    rw [submodule_mk, Submodule.mem_span_singleton, mk_eq_mk_iff']
private lemma proj_joint : Continuous (fun z : P × E ↦ z.1.submodule.starProjection z.2) := by
  let q := (isOpenQuotientMap_mk' (K := ℝ) (V := E)).prodMap
    (IsOpenQuotientMap.id : IsOpenQuotientMap (id : E → E))
  apply q.isQuotientMap.continuous_iff.mpr
  change Continuous (fun u : {v : E // v ≠ 0} × E ↦ (ℝ ∙ u.1.val).starProjection u.2)
  simp_rw [Submodule.starProjection_singleton]
  have c : Continuous (fun u : {v : E // v ≠ 0} × E ↦ u.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact (((c.inner continuous_snd).div (c.norm.pow 2) (fun u ↦ pow_ne_zero _
    (norm_ne_zero_iff.mpr u.1.property))).smul c)
private def move (t : I) (L : P) (v : E) := v - (t : ℝ) • L.submodule.starProjection v
private lemma outside (t : I) (L : P) (v : E) (h : v ∉ L.submodule) : move t L v ∉ L.submodule := by
  intro e; apply h
  have m := L.submodule.smul_mem (t : ℝ) (L.submodule.starProjection_apply_mem v)
  exact sub_add_cancel v _ ▸ L.submodule.add_mem e m
private lemma not_in (p : D) : p.val.2.rep ∉ p.val.1.submodule := by
  intro h; apply p.2; exact ((mk_rep p.val.2).symm.trans
    ((mem_line _ _ p.val.2.rep_ne_zero).mp h)).symm
private def adjust (t : I) (p : D) : P := mk ℝ (move t p.val.1 p.val.2.rep) (by
  intro e; exact outside t _ _ (not_in p) (e ▸ p.val.1.submodule.zero_mem))
private lemma second_mk (t : I) (p : D) (v : E) (hv : v ≠ 0) (e : mk ℝ v hv = p.val.2) :
    ∃ hn : move t p.val.1 v ≠ 0, adjust t p = mk ℝ (move t p.val.1 v) hn := by
  have hn : v ∉ p.val.1.submodule := fun h ↦ p.2 (((mem_line _ _ hv).mp h).symm.trans e)
  refine ⟨fun eq ↦ outside t _ _ hn (eq ▸ p.val.1.submodule.zero_mem), ?_⟩
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ..).mp ((mk_rep p.val.2).trans e.symm)
  apply (mk_eq_mk_iff' ..).mpr; refine ⟨a, ?_⟩
  simp only [move, ← ha, map_smul, smul_sub, smul_comm (t : ℝ) a]
private lemma adjust_ne (t : I) (p : D) : p.val.1 ≠ adjust t p := by
  intro h; apply outside t _ _ (not_in p)
  exact (mem_line _ _ _).mpr h.symm
private def quotient := Prod.map (id : P → P) (mk' ℝ (V := E))
private lemma openQ : IsOpenQuotientMap (quotient (E := E)) :=
  IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk'
private def q : C(↥(quotient ⁻¹' ((Set.diagonal P)ᶜ)), D) :=
  (⟨quotient, openQ.continuous⟩ : C(_, P × P)).restrictPreimage ((Set.diagonal P)ᶜ)
private lemma oq : IsOpenQuotientMap (q (E := E)) :=
  (openQ (E := E)).restrictPreimage (((Set.diagonal P)ᶜ))
private lemma cont_move : Continuous (fun z : I × (P × E) ↦ move z.1 z.2.1 z.2.2) := by
  have ct : Continuous (fun z : I × (P × E) ↦ (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (continuous_snd.comp continuous_snd).sub (ct.smul (proj_joint.comp continuous_snd))
private lemma continuous_raw : Continuous (fun z : I × ↥(quotient ⁻¹' ((Set.diagonal P)ᶜ)) ↦
    adjust z.1 (q z.2)) := by
  let L (p : I × ↥(quotient ⁻¹' ((Set.diagonal P)ᶜ))) := p.2.val.1
  let v (p : I × ↥(quotient ⁻¹' ((Set.diagonal P)ᶜ))) := p.2.val.2.val
  have cL : Continuous L := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have cv : Continuous v := continuous_subtype_val.comp
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have cm : Continuous (fun z ↦ move z.1 (L z) (v z)) :=
    (cont_move (E := E)).comp (continuous_fst.prodMk (cL.prodMk cv))
  have eq (z : I × ↥(quotient ⁻¹' ((Set.diagonal P)ᶜ))) :
      ∃ hn : move z.1 (L z) (v z) ≠ 0,
        adjust z.1 (q z.2) = mk ℝ (move z.1 (L z) (v z)) hn :=
    second_mk z.1 (q z.2) (v z) z.2.val.2.property rfl
  have h : Continuous (fun z ↦ mk ℝ (move z.1 (L z) (v z)) (eq z).choose) :=
    continuous_mk cm (fun z ↦ (eq z).choose)
  exact h.congr (fun z ↦ (eq z).choose_spec.symm)

private lemma continuous_adjust : Continuous (fun z : I × D ↦ adjust z.1 z.2) := by
  have h : IsQuotientMap (Prod.map (id : I → I) (q (E := E))) :=
    ((IsOpenQuotientMap.id (X := I)).prodMap (oq (E := E))).isQuotientMap
  exact h.continuous_iff.mpr continuous_raw

/-- **Partial orthogonalization of a pair of distinct projective lines.**
In a real inner product space, keep the first line fixed and subtract a fraction $t$ of
its orthogonal projection from a representative of the second line. For $0\le t\le 1$
this gives a continuous motion through distinct ordered lines.

Source: Derived in connection with the even-dimensional assertions posed as an exercise
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Exercise 2, p. 155. -/
public def straighten : C(I × D, D) :=
  ⟨fun z ↦ ⟨(z.2.val.1, adjust z.1 z.2), adjust_ne z.1 z.2⟩,
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_adjust).subtype_mk _⟩
public theorem straighten_fst (p : D) (t : I) : (straighten (t, p)).val.1 = p.val.1 := by
  unfold straighten; rfl
public theorem straighten_mk (p : D) (t : I) (v : E) (hv : v ≠ 0) (e : mk ℝ v hv = p.val.2) :
    ∃ hn : v - (t : ℝ) • p.val.1.submodule.starProjection v ≠ 0,
      (straighten (t, p)).val.2 = mk ℝ (v - (t : ℝ) • p.val.1.submodule.starProjection v) hn := by
  unfold straighten; exact second_mk t p v hv e

/-- **Orthogonal pairs are a strong deformation retract of distinct ordered real lines.**
For a pair $(L,[v])$, let $P_L$ be orthogonal projection onto $L$. The motion
$(L,[v])\mapsto(L,[v-tP_Lv])$ is the identity at time zero and takes the second line
into $L^\perp$ at time one. It fixes the first line throughout and fixes every pair
that is already orthogonal.

Source: Derived in connection with the even-dimensional assertions posed as an exercise
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Exercise 2, p. 155. -/
public theorem orthogonal_retract (p : D) : straighten (0, p) = p ∧
    (straighten (1, p)).val.2.submodule ≤ p.val.1.submoduleᗮ ∧
    (p.val.2.submodule ≤ p.val.1.submoduleᗮ → ∀ t, straighten (t, p) = p) ∧
    ∀ t, (straighten (t, p)).val.1 = p.val.1 := by
  have eq (t : I) := straighten_mk p t p.val.2.rep p.val.2.rep_ne_zero (mk_rep _)
  refine ⟨?_, ?_, ?_, straighten_fst p⟩
  · apply Subtype.ext; refine Prod.ext (straighten_fst ..) ?_
    obtain ⟨hn, e⟩ := eq 0
    exact e.trans (by convert mk_rep p.val.2 using 1; simp)
  · obtain ⟨hn, e⟩ := eq 1; rw [e, submodule_mk, Submodule.span_singleton_le_iff_mem]
    simp
  · intro h t; apply Subtype.ext; refine Prod.ext (straighten_fst ..) ?_
    obtain ⟨hn, e⟩ := eq t
    have m : p.val.2.rep ∈ p.val.2.submodule := by
      rw [submodule_eq]; exact Submodule.mem_span_singleton_self _
    have z := (Submodule.starProjection_apply_eq_zero_iff p.val.1.submodule).mpr (h m)
    exact e.trans (by convert mk_rep p.val.2 using 1; simp [z])

end ProjectiveCoincidence
end
