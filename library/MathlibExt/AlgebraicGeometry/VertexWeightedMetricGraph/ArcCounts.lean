/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Multiplicity
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Splice

/-!
# Interior coordinates across a splice

The open interval of a concatenation is the disjoint sum of the two open subintervals
and their common endpoint. Thus concatenation exchanges one vertex mark for one interior
coordinate without changing the total multiplicity at any point of the metric space.
-/

@[expose] public noncomputable section
namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
open Set
variable {X : Type}

open scoped Classical in
/-- **Multiplicity of a vertex mark.** A vertex mark counts once at itself and zero elsewhere. -/
def markCount (v x : X) : Cardinal := if v = x then 1 else 0

namespace Arc
variable (A B : Arc X)

/-- **Open-edge multiplicity.** Count only strictly interior coordinates, never endpoints. -/
def weight (x : X) := multiplicity (fun t : Ioo 0 A.len => A.pt t) x

private abbrev Pieces := Unit ⊕ (Ioo 0 A.len ⊕ Ioo 0 B.len)

private def joinPos : Pieces A B → Ioo 0 (A.len + B.len)
  | .inl _ => ⟨A.len, A.pos, lt_add_of_pos_right _ B.pos⟩
  | .inr (.inl s) => ⟨s.val, s.2.1, s.2.2.trans (lt_add_of_pos_right _ B.pos)⟩
  | .inr (.inr t) => ⟨A.len + t.val, add_pos A.pos t.2.1, add_lt_add_of_le_of_lt le_rfl t.2.2⟩

private theorem bij_joinPos : Function.Bijective (joinPos A B) := by
  constructor
  · rintro (⟨⟩ | ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩) (⟨⟩ | ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩) h <;>
      have H := congrArg Subtype.val h <;> dsimp [joinPos] at H <;>
      first | rfl | (solve | congr 3) | (exfalso; linarith) | (congr 3; linarith)
  · rintro ⟨s, hs, hs'⟩
    rcases lt_trichotomy s A.len with h | h | h
    · exact ⟨.inr (.inl ⟨s, hs, h⟩), rfl⟩
    · exact ⟨.inl (), Subtype.ext h.symm⟩
    · exact ⟨.inr (.inr ⟨s - A.len, sub_pos.mpr h, by linarith⟩),
        Subtype.ext (by dsimp [joinPos]; ring)⟩

/-- **Fiber count at a splice.** A joined interval contributes the multiplicities of the
two open intervals plus one mark at the internal junction. -/
theorem weight_splice (hj : A.pt A.len = B.pt 0) (x : X) :
    (A.splice B).weight x = markCount (A.pt A.len) x + A.weight x + B.weight x := by
  classical
  let g : Pieces A B → X := Sum.elim (fun _ => A.pt A.len)
    (Sum.elim (fun s => A.pt s.val) (fun t => B.pt t.val))
  have he (p : Pieces A B) : g p = (A.splice B).pt (joinPos A B p).val := by
    rcases p with _ | s | t
    · exact (splice_left A B le_rfl).symm
    · exact (splice_left A B s.property.2.le).symm
    · dsimp [g, joinPos]
      rw [A.splice_right B hj (le_add_of_nonneg_right t.property.1.le), add_sub_cancel_left]
  have hmark : multiplicity (fun _ : Unit => A.pt A.len) x = markCount (A.pt A.len) x :=
    multiplicity.unit_const _ _
  have H := multiplicity.congr g (fun t : Ioo 0 (A.len+B.len) => (A.splice B).pt t.val)
    (Equiv.ofBijective _ (bij_joinPos A B)) he x
  change multiplicity (fun t : Ioo 0 (A.len + B.len) => (A.splice B).pt t.val) x = _
  rw [← H]
  simp [g, multiplicity.sumElim, hmark, weight, add_assoc]

/-- **Reversed interval.** Reverse the coordinate by subtracting it from the length. -/
def flip : Arc X where
  len := A.len
  pos := A.pos
  pt t := A.pt (A.len - t)

/-- **Reversal preserves interior multiplicity.** A coordinate and its reversal represent
the same point in the two parametrizations. -/
theorem weight_flip (x : X) : A.flip.weight x = A.weight x := by
  let e : Ioo 0 A.len ≃ Ioo 0 A.len := {
    toFun t := ⟨A.len - t, sub_pos.mpr t.2.2, sub_lt_self _ t.2.1⟩
    invFun t := ⟨A.len - t, sub_pos.mpr t.2.2, sub_lt_self _ t.2.1⟩
    left_inv t := Subtype.ext (sub_sub_cancel ..)
    right_inv t := Subtype.ext (sub_sub_cancel ..) }
  exact multiplicity.congr (fun t : Ioo 0 A.len => A.pt (A.len - t.val))
    (fun t : Ioo 0 A.len => A.pt t.val) e (fun _ => rfl) x

/-- **Reversal preserves steps.** Reversing an edge parametrization does not change any
allowed single-segment length between its points. -/
theorem step_flip {A : Arc X} {x y r} : A.flip.Step x y r ↔ A.Step x y r := by
  have H (t : ℝ) (ht : t ∈ Icc 0 A.len) : A.len - t ∈ Icc 0 A.len :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  constructor <;> rintro ⟨s,hs,t,ht,rfl,rfl,rfl⟩
  · exact ⟨_, H s hs, _, H t ht, rfl, rfl, by simp only [sub_sub_sub_cancel_left, abs_sub_comm]⟩
  · exact ⟨_, H s hs, _, H t ht, by simp [flip], by simp [flip],
      by simp only [sub_sub_sub_cancel_left, abs_sub_comm]⟩

/-- **Cut at an interior coordinate.** Every cut gives two positive-length arcs joining
at the cut point and concatenating back to the original parametrization. -/
theorem cut {t : ℝ} (ht : t ∈ Ioo 0 A.len) : ∃ B C : Arc X,
    B.pt B.len = A.pt t ∧ C.pt 0 = A.pt t ∧ B.splice C = A := by
  let B : Arc X := ⟨t, ht.1, A.pt⟩
  let C : Arc X := ⟨A.len - t, sub_pos.mpr ht.2, fun s => A.pt (t + s)⟩
  refine ⟨B, C, rfl, ?_, ?_⟩
  · simp [C]
  · cases A with
    | mk l hl f =>
      simp [B, C, splice]

end Arc
end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
