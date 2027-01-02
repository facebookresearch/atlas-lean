/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Exposure

/-!
# The three zero heights in the exposed core

Off the target line the line contribution dominates the other terms. For clean coefficients,
the only retained marks on the line are the chosen hub and the target center. The two corners at
the other end have positive height by strict horizontal separation of the two hubs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

variable {n : ℕ} {I : Instance} {t : Coeff n} (e : Slot n) (s : Bool)

/-- The three vertices of the triangle through the hub and its facing corners. -/
def Facet (e : Slot n) (s : Bool) (p : Vertex n) :=
  p = .inl (hub (pole e s)) ∨ ∃ r, p = corner e r s

private theorem off_target {p : Vertex n} (h : residual t e (mark p) ≠ 0) :
    0 < raised t e s p := by
  let a : Mark n := .inl (hub (pole e s))
  let d := (macroPt t (mark p)).1 - (macroPt t a).1
  let f := (macroPt t (mark p)).1 - (macroPt t (.inr e)).1
  have hm : mark p ≠ .inr e := by
    intro h'
    apply h
    rw [h']; simp [residual]
  have he : raised t e s p = unit n ^ 6 * (d*f) + (d+f) * (shift p).1 +
      20 * (bound n : ℤ)^2 * fee t e (mark p) p := by
    simp only [raised,sheet,offsetZ,hm,↓reduceIte,tangent,site,Prod.fst_add,Prod.smul_fst,
      smul_eq_mul,d,f,a]
    ring
  have hu := unit_pos n
  have hb := hundred n
  have hd : |d| ≤ bound n := width _ _ _
  have hf : |f| ≤ bound n := width _ _ _
  have hdf : |d*f| ≤ (bound n : ℤ)^2 := by
    rw [abs_mul,sq]; exact mul_le_mul hd hf (abs_nonneg _) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hdf).1 (by positivity : 0 ≤ unit n ^ 6)
  have h₂ : |(d+f) * (shift p).1| ≤ (2 * bound n : ℤ) * (2 * unit n ^ 5) := by
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by omega)) (shift_bounds p).1
      (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (fee_far h).1 (by positivity : 0 ≤ (bound n : ℤ)^2)
  have h₄ : 4 * (bound n : ℤ) < (bound n : ℤ)^2 * unit n := by
    have h₀ := mul_le_mul_of_nonneg_left (show 1 ≤ unit n by omega)
      (sq_nonneg (bound n : ℤ))
    nlinarith
  have h₅ := mul_lt_mul_of_pos_right h₄ (by positivity : 0 < unit n ^ 5)
  rw [he]
  linarith only [h₁,(abs_le.mp h₂).1,h₃,h₅,show 0 ≤ (bound n : ℤ)^2 * unit n ^ 6 by positivity]

private theorem corner_height (t : Coeff n) (r b : Bool) :
    raised t e s (corner e r b) =
      ((macroPt t (.inr e)).1 - (macroPt t (.inl (hub (pole e s)))).1) *
        (runX (endAt n b) - runX (endAt n s)) := by
  have h₀ : residual t e (.inr e) = 0 := by simp [residual]
  simp only [raised,sheet,offsetZ,tangent,fee,corner,rowPt,site,shift,mark,h₀,Int.sign_zero,
    ↓reduceIte,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  ring

/-- The raised height vanishes at all three points of the entrance triangle. -/
theorem zero_on_facet (t : Coeff n) (p : Vertex n) (hp : Facet e s p) : raised t e s p = 0 := by
  rcases hp with rfl | ⟨r,rfl⟩
  · have hi : Incident e (.inl (hub (pole e s))) := by
      cases s
      · exact .inl rfl
      · exact .inr rfl
    simp only [raised,sheet,offsetZ,tangent,fee,hub_height t hi,site,shift,mark,reduceCtorEq,
      ↓reduceIte,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    ring
  · rw [corner_height,sub_self,mul_zero]

/-- In a clean configuration with precisely the selected hub exposed, every retained
vertex outside the three vertices of the entrance triangle has positive raised height. -/
theorem positive_off_facet (ht : Clean t) (p : Vertex n) (hp : Keep (some (pole e s)) p)
    (hn : ¬ Facet e s p) : 0 < raised t e s p := by
  by_cases he : mark p = .inr e
  · obtain ⟨r,i,rfl⟩ := row_of_mark he
    obtain ⟨b,rfl⟩ := (keep_row _ _ _ _).mp hp
    have hs : b ≠ s := fun h => hn (.inr ⟨r,by rw [h]; rfl⟩)
    change 0 < raised t e s (corner e r b)
    rw [corner_height]
    have hx : 0 < baseX (hub e.hi) - baseX (hub e.lo) := by
      have h := Nat.mul_lt_mul_of_pos_left e.lt (show 0 < stride n by unfold stride; positivity)
      simp only [baseX,hub,Nat.zero_ne_one,↓reduceIte,Nat.mul_succ]
      omega
    have hy := run_strict n (show (0 : Step n) < Fin.last _ from span_pos n)
    have h' := num_bounds t e
    have hh := scale_pos n
    have hw : num t e ≤ 3 * scale n := by omega
    simp only [macroPt,parabola,Prod.fst_add,Prod.smul_mk,smul_eq_mul,Int.natCast_sub hw]
    cases s <;> cases b
    · exact (hs rfl).elim
    · apply mul_pos _ (sub_pos.mpr hy)
      rw [pole,ite_eq_right Bool.false_ne_true]
      linarith only [mul_pos (show (0 : ℤ) < num t e by omega) hx]
    · apply mul_pos_of_neg_of_neg _ (sub_neg.mpr hy)
      rw [pole,ite_eq_left rfl]
      linarith only [mul_pos (show (0 : ℤ) < (↑(3 * scale n : ℕ) : ℤ) - num t e by omega) hx]
    · exact (hs rfl).elim
  apply off_target
  intro hz
  have hub_eq (u : Fin n) (hu : p = .inl (hub u)) : False := by
    have h : p = tip u 1 := by rw [tip,cap_one]; exact hu
    rw [h,keep_tip] at hp
    have hne : (1 : Pos n) ≠ lastPos n := by
      have := depth_pos n
      intro he
      have hx := congrArg Fin.val he
      simp only [Fin.val_one,lastPos,Fin.val_last] at hx
      omega
    have heq := Option.some.inj ((hp.resolve_left (Ne.symm Fin.zero_ne_one)).resolve_left hne).1
    exact hn (.inl (by rw [heq,hu]))
  exact (on_line ht he hz).elim (hub_eq _) (hub_eq _)

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
