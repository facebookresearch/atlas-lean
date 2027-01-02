/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.Along
import MathlibExt.Geometry.MotionIncidences.FactorForms
import MathlibExt.Geometry.MotionIncidences.SurfaceGraph
import Mathlib.Tactic.Linarith

/-!
# Affine crossings on a polynomial zero set

For each irreducible factor, first count crossings with a line outside
its zero set by charging the roots on that line. When both lines lie on
the factor, use the surface cutoff in degrees one and two, and the
common-neighbor estimate in higher degrees. The bounds add over factors.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "V" => (Fin 4 → ℝ)
local notation "Poly" => MvPolynomial (Fin 4) ℝ

variable {S : Finset Line} {F : Poly} {d : ℕ}

private def Outside (S : Finset Line) (F : Poly) (A B : Line) : Prop :=
  ¬Contains F A ∧ ∃ x ∈ A.val ⊓ B.val, x 3 = 1 ∧ MvPolynomial.eval x F = 0 ∧
    (starAt S x).card ≤ cutoff S.card

private theorem outside_degree (hF : F.IsHomogeneous d) (S : Finset Line) (A : Line) :
    (neighbors S (Outside S F) A).card ≤ d * cutoff S.card := by
  classical
  by_cases hn : (neighbors S (Outside S F) A).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨B, hb⟩ := hn
  obtain ⟨_, ha, u, hu, hu₃, _⟩ := mem_neighbors.mp hb
  obtain ⟨v, _, _, hv⟩ := chart hu.1 hu₃
  obtain ⟨R, hr, hz⟩ := affine_roots hF u v (by
    intro e
    apply ha
    refine contains_of_chart hF hu.1 hu₃ ?_
    intro x hx h₃
    obtain ⟨t, rfl⟩ := hv x hx h₃
    exact e t)
  let T := R.filter fun t => (starAt S (u + t • v)).card ≤ cutoff S.card
  have ht : T.card ≤ d := (Finset.card_filter_le _ _).trans hr
  have hs : neighbors S (Outside S F) A ⊆ T.biUnion (fun t => starAt S (u + t • v)) := by
    intro L hl
    obtain ⟨hl, _, x, hx, h₃, he, hk⟩ := mem_neighbors.mp hl
    obtain ⟨t, rfl⟩ := hv x hx.1 h₃
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr
      ⟨hz t he, hk⟩, mem_starAt.mpr ⟨hl, hx.2⟩⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  exact (Finset.sum_le_card_nsmul _ _ _ (fun t ht => (Finset.mem_filter.mp ht).2)).trans
    (Nat.mul_le_mul_right _ ht)

private theorem inside (hF : F.IsHomogeneous d) (hf : Irreducible F)
    (E : Finset (Line × Line)) (he : E ⊆ edges S)
    (hc : ∀ p ∈ E, Contains F p.1 ∧ Contains F p.2) :
    E.card ≤ (d + 2) * S.card * cutoff S.card := by
  let U := {L : Line | Contains F L}
  let T := traceOn S U
  have ht : T ⊆ S := fun _ h => (mem_traceOn.mp h).1
  have hu := Finset.card_le_card ht
  have hm (p) (hp : p ∈ E) : p.1 ∈ T ∧ p.2 ∈ T := by
    obtain ⟨ha, hb, _⟩ := mem_pairs.mp (he hp)
    exact ⟨mem_traceOn.mpr ⟨ha, (hc p hp).1⟩, mem_traceOn.mpr ⟨hb, (hc p hp).2⟩⟩
  by_cases hd : d ≤ 2
  · by_cases hn : E.Nonempty
    · obtain ⟨p, hp⟩ := hn
      have hk := (mem_pairs.mp (he hp)).2.2.2.2.2 U ⟨F, d, hd, hF, hf, rfl⟩
        (hc p hp).1 (hc p hp).2
      refine (Finset.card_le_card (show E ⊆ T ×ˢ T from
        fun p hp => Finset.mem_product.mpr (hm p hp))).trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul (hu.trans (Nat.le_mul_of_pos_left _ (by omega))) hk
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
      exact Nat.zero_le _
  · have hk : 0 < cutoff S.card := by unfold cutoff; omega
    have htk : T.card ≤ cutoff S.card ^ 2 := by have := cutoff_square S.card; omega
    have hs : E ⊆ pairs T (LightMeet S (cutoff S.card)) := fun p hp =>
      mem_pairs.mpr ⟨(hm p hp).1, (hm p hp).2, (mem_pairs.mp (he hp)).2.2.light⟩
    exact (Finset.card_le_card hs).trans ((surface_pairs ht hk htk hF hf
      (lt_of_not_ge hd) (fun _ h => (mem_traceOn.mp h).2)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)))

/-- Edges of `S` whose chosen affine intersection is a zero of `F`. -/
@[expose] public noncomputable def zeros (S : Finset Line) (F : Poly) :=
  traceOn (edges S) {p | MvPolynomial.eval (location p) F = 0}

private theorem irreducible_bound (S : Finset Line) (hF : F.IsHomogeneous d)
    (hf : Irreducible F) : (zeros S F).card ≤ 5 * d * S.card * cutoff S.card := by
  classical
  let I := traceOn (zeros S F) {p | Contains F p.1 ∧ Contains F p.2}
  let O := pairs S (Outside S F)
  have hi : I.card ≤ (d + 2) * S.card * cutoff S.card :=
    inside hF hf I (fun _ h => (mem_traceOn.mp (mem_traceOn.mp h).1).1)
      (fun _ h => (mem_traceOn.mp h).2)
  have ho : O.card ≤ S.card * (d * cutoff S.card) := by
    unfold O
    rw [card_pairs]
    exact Finset.sum_le_card_nsmul _ _ _ fun A _ => outside_degree hF S A
  have hu : zeros S F ⊆ I ∪ (O ∪ O.image Prod.swap) := by
    intro p hp
    obtain ⟨he, hz⟩ := mem_traceOn.mp hp
    obtain ⟨ha, hb, hg⟩ := mem_pairs.mp he
    obtain ⟨hx, hx₃⟩ := Cross.spec (p := p) hg.2.1
    have hk := hg.light.small hx (affine_ne_zero hx₃)
    by_cases h : Contains F p.1
    · by_cases h' : Contains F p.2
      · exact Finset.mem_union_left _ (mem_traceOn.mpr ⟨hp, h, h'⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨p.swap, mem_pairs.mpr ⟨hb, ha, h', _, ⟨hx.2, hx.1⟩, hx₃, hz, hk⟩, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (mem_pairs.mpr ⟨ha, hb, h, _, hx, hx₃, hz, hk⟩))
  have hd := degree_pos hf.ne_zero hf.not_isUnit
  rw [hF.totalDegree hf.ne_zero] at hd
  refine (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add hi ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ho (Finset.card_image_le.trans ho)))).trans ?_))
  nlinarith only [Nat.mul_le_mul_right (S.card * cutoff S.card) hd]

/-- For a nonzero real homogeneous polynomial of degree `d`, at most
`5d|S| · cutoff |S|` edges of `S` have a location on its zero set. -/
public theorem card_zeros (S : Finset Line) (hF : F.IsHomogeneous d) (hf : F ≠ 0) :
    (zeros S F).card ≤ 5 * d * S.card * cutoff S.card := by
  classical
  refine form_induction (fun d F => (zeros S F).card ≤ 5 * d * S.card * cutoff S.card)
    ?_ (fun _ _ => irreducible_bound S) ?_ hF hf
  · intro d F _ hu
    have h : zeros S F = ∅ := Finset.eq_empty_of_forall_notMem fun p hp =>
      (hu.map (MvPolynomial.eval (location p))).ne_zero (mem_traceOn.mp hp).2
    simp [h]
  · intro a b F G ha hb
    have hu : zeros S (F * G) ⊆ zeros S F ∪ zeros S G := by
      intro p hp
      obtain ⟨he, hz⟩ := mem_traceOn.mp hp
      change MvPolynomial.eval (location p) (F * G) = 0 at hz
      rw [map_mul, mul_eq_zero] at hz
      exact Finset.mem_union.mpr (hz.imp (fun h => mem_traceOn.mpr ⟨he, h⟩)
        (fun h => mem_traceOn.mpr ⟨he, h⟩))
    refine (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans ?_)
    rw [mul_add, add_mul, add_mul]
    exact Nat.add_le_add ha hb

end MathlibExt.Geometry.MotionIncidences
