/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Lower

/-!
# Supporting planes for groups of equal macro points

An affine function may support several numbered points at once. At a crossing, strict
separation of at least one endpoint of the competing chord is enough. Strict convexity
follows when each supported point has an extreme abscissa within its group.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry Internal.Diameter Set

variable {N : ℕ} {P : Fin N → ℝ × ℝ} {z : Fin N → ℝ} {S : Set (Fin N)}

/-- An affine function coincides with the prescribed height on `S` and is strictly
below the height at every other point. -/
def Supported (P : Fin N → ℝ × ℝ) (z : Fin N → ℝ) (S : Set (Fin N)) :=
  ∃ a b c : ℝ, (∀ i ∈ S, z i = a * (P i).1 + b * (P i).2 + c) ∧
    ∀ i ∉ S, a * (P i).1 + b * (P i).2 + c < z i

/-- A segment between two supported points is low if no crossing chord has both of
its endpoints supported. Use `crossParam_spec` at the intersection. -/
theorem Supported.low (h : Supported P z S) {a b : Fin N} (ha : a ∈ S) (hb : b ∈ S)
    (hn : ∀ c d, c ∈ S → d ∈ S → ¬ Crosses P a b c d) : Low P z a b := by
  obtain ⟨r,s,t,on,off⟩ := h
  let f (x : ℝ × ℝ) := r*x.1 + s*x.2 + t
  have eq (x y : ℝ × ℝ) (u : ℝ) :
      f ((1-u) • x + u • y) = (1-u)*f x + u*f y := by
    simp only [f,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  intro c d hc
  obtain ⟨_,_,hu,hu',he⟩ := crossParam_spec hc.1 hc.2
  have h' (i) : f (P i) ≤ z i := by
    by_cases hi : i ∈ S
    · exact (on i hi).ge
    · exact (off i hi).le
  have h₀ := congrArg f he
  rw [eq,eq] at h₀
  unfold level chord
  rw [on a ha,on b hb]
  apply lt_of_eq_of_lt h₀
  by_cases h₁ : c ∈ S
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (h' c) (sub_pos.mpr hu').le)
      (mul_lt_mul_of_pos_left (off d (fun h => hn c d h₁ h hc)) hu)
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (off c h₁) (sub_pos.mpr hu'))
      (mul_le_mul_of_nonneg_left (h' d) hu.le)

/-- The abscissa of `i` is at most every abscissa in `S` or at least every such abscissa. -/
def EndX (P : Fin N → ℝ × ℝ) (S : Set (Fin N)) (i : Fin N) :=
  (∀ j ∈ S, (P i).1 ≤ (P j).1) ∨ (∀ j ∈ S, (P j).1 ≤ (P i).1)

private theorem not_inside {a b c d : Fin N} (h : EndX P S d) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) : P d ∉ interior (convexHull ℝ {P a,P b,P c}) := by
  intro hd
  rcases h with h | h
  · have hc' : Convex ℝ (Ici (P d).1 ×ˢ (univ : Set ℝ)) := (convex_Ici _).prod convex_univ
    have mem (i) (hi : i ∈ S) : P i ∈ Ici (P d).1 ×ˢ (univ : Set ℝ) := ⟨h i hi,mem_univ _⟩
    have h' := interior_mono (convexHull_min (insert_subset (mem a ha)
      (insert_subset (mem b hb) (singleton_subset_iff.mpr (mem c hc)))) hc') hd
    rw [interior_prod_eq,interior_Ici] at h'
    exact lt_irrefl _ h'.1
  · have hc' : Convex ℝ (Iic (P d).1 ×ˢ (univ : Set ℝ)) := (convex_Iic _).prod convex_univ
    have mem (i) (hi : i ∈ S) : P i ∈ Iic (P d).1 ×ˢ (univ : Set ℝ) := ⟨h i hi,mem_univ _⟩
    have h' := interior_mono (convexHull_min (insert_subset (mem a ha)
      (insert_subset (mem b hb) (singleton_subset_iff.mpr (mem c hc)))) hc') hd
    rw [interior_prod_eq,interior_Iic] at h'
    exact lt_irrefl _ h'.1

/-- Supporting planes with extreme abscissae at the touched points give strict
convexity by `bary_comb`, `bary_sum` and positivity of the interior coordinates. -/
theorem strict_of_support (h : ∀ i, ∃ S, i ∈ S ∧ Supported P z S ∧ EndX P S i) :
    StrictlyConvexHeight P z := by
  intro a b c d ho hd
  obtain ⟨S,hs,⟨u,v,w,on,off⟩,hx⟩ := h d
  let f (i) := u * (P i).1 + v * (P i).2 + w
  have le (i) : f i ≤ z i := by
    by_cases hi : i ∈ S
    · exact (on _ hi).ge
    · exact (off _ hi).le
  have eq : z d = planeHeight P f a b c (P d) := by
    have h₀ := bary_sum ho.ne' (P d)
    have h₁ := congrArg Prod.fst (bary_comb ho.ne' (P d))
    have h₂ := congrArg Prod.snd (bary_comb ho.ne' (P d))
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h₁ h₂
    rw [on _ hs]
    unfold planeHeight f
    linarith only [congrArg (u * ·) h₁,congrArg (v * ·) h₂,congrArg (w * ·) h₀]
  obtain ⟨ha,hb,hc⟩ := (mem_triangle_iff_bary ho.ne').2.mp hd
  rw [eq]
  unfold planeHeight
  have h₁ := mul_le_mul_of_nonneg_left (le a) ha.le
  have h₂ := mul_le_mul_of_nonneg_left (le b) hb.le
  have h₃ := mul_le_mul_of_nonneg_left (le c) hc.le
  by_cases ha' : a ∈ S
  · by_cases hb' : b ∈ S
    · have hc' : c ∉ S := fun h => not_inside hx ha' hb' h hd
      exact add_lt_add_of_le_of_lt (add_le_add h₁ h₂) (mul_lt_mul_of_pos_left (off c hc') hc)
    · exact add_lt_add_of_lt_of_le
        (add_lt_add_of_le_of_lt h₁ (mul_lt_mul_of_pos_left (off b hb') hb)) h₃
  · exact add_lt_add_of_lt_of_le
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (off a ha') ha) h₂) h₃

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
