/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HexagonFreeCount.Polarity
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Counting edges in the affine polarity graph

An oriented edge is determined by its initial point and the first coordinate of its terminal
point. The excluded loops correspond to pairs of field elements.
-/

@[expose] public section
namespace MathlibExt.GraphTheory.HexagonFreeCount.AffinePolarity

variable {K : Type*} [Field K] (θ : K →+* K)

private def other (p : Point K) (s : K) : Point K :=
  (s, s * θ p.1 - p.2.2, p.1 * θ s - p.2.1)

private theorem other_at_dart (d : (graph θ).Dart) : other θ d.fst d.snd.1 = d.snd := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact sub_eq_iff_eq_add.mpr d.adj.2.2.symm
  · exact sub_eq_iff_eq_add.mpr ((d.adj.2.1.symm).trans (add_comm _ _))

private def loopParam (u : Point K × K) : Prop := u.1 = other θ u.1 u.2

private def dartParams : (graph θ).Dart ≃ {u : Point K × K // ¬loopParam θ u} where
  toFun d := ⟨(d.fst, d.snd.1), fun h => d.fst_ne_snd (h.trans (other_at_dart θ d))⟩
  invFun u := ⟨(u.val.1, other θ u.val.1 u.val.2), u.property, by dsimp [other]; ring,
    by dsimp [other]; ring⟩
  left_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (other_at_dart θ d))
  right_inv _ := rfl

private def fixedParams : {u : Point K × K // loopParam θ u} ≃ K × K where
  toFun u := (u.val.1.1, u.val.1.2.1)
  invFun p := ⟨((p.1, p.2, p.1 * θ p.1 - p.2), p.1), by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp [other]
    ring⟩
  left_inv u := by
    rcases u with ⟨⟨⟨a, b, c⟩, s⟩, h⟩
    have he := congrArg Prod.fst h
    change a = s at he
    subst s
    have he' := congrArg (fun p : Point K => p.2.2) h
    change c = a * θ a - b at he'
    subst c
    rfl
  right_inv _ := rfl

open Classical in
/-- **Affine polarity edge count.** Over a finite field of order $q$, the affine polarity graph of
a field endomorphism has $(q^4-q^2)/2$ edges. -/
theorem edge_count [Fintype K] :
    2 * (graph θ).edgeFinset.card + (Fintype.card K) ^ 2 = (Fintype.card K) ^ 4 := by
  classical
  have h := Fintype.card_subtype_compl (loopParam θ)
  rw [← Fintype.card_congr (dartParams θ), Fintype.card_congr (fixedParams θ),
    (graph θ).dart_card_eq_twice_card_edges] at h
  simp only [Point, Fintype.card_prod] at h
  have hq : (Fintype.card K) ^ 2 ≤ (Fintype.card K) ^ 4 :=
    Nat.pow_le_pow_right Fintype.card_pos (by decide)
  rw [show Fintype.card K * Fintype.card K = Fintype.card K ^ 2 by ring,
    show Fintype.card K * Fintype.card K ^ 2 * Fintype.card K = Fintype.card K ^ 4 by ring] at h
  omega

end MathlibExt.GraphTheory.HexagonFreeCount.AffinePolarity
