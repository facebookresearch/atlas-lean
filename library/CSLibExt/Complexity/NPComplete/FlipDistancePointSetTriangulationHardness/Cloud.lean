/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Charts

/-!
# Integer coordinates of the full configuration

A center is replaced by two short chains, one above and one below its chord. In a
frame sheared by the chord slope, each chain is a translated parabola. With `u = M^12`
the unit for the macro coordinates is `u^6`, the horizontal spacing is `u^3` and the
end heights are `±u^5`. All formulas therefore use only integers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

/-- An index in one of the two rows, including the two extreme indices. -/
abbrev Step (n : ℕ) := Fin (span n + 1)

/-- A vertex is either a point of a cap or an indexed point in one of a lens's rows. -/
abbrev Vertex (n : ℕ) := Hull n ⊕ (Slot n × Bool × Step n)

variable {n : ℕ}

/-- The vertex numbering puts the caps first and uses pair, row and index order thereafter. -/
def number (n : ℕ) : Vertex n ≃ Fin (count n) :=
  (Equiv.sumCongr finProdFinEquiv ((Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv)).trans
      finProdFinEquiv)).trans finSumFinEquiv

/-- All points of the same lens share their macro point. -/
def mark : Vertex n → Mark n
  | .inl p => .inl p
  | .inr (e,_,_) => .inr e

/-- The slope of the line through the two hubs, unchanged by common scaling. -/
def slope (e : Slot n) := baseX (hub e.lo) + baseX (hub e.hi)

/-- Upper bound for the abscissae before the denominator is cleared. -/
def extent (n : ℕ) := stride n * (n + 1)

/-- A common bound for macro coordinates, slopes and row sizes. -/
def bound (n : ℕ) := 100 + count n + span n + coreBound n + 2 * extent n +
  3 * scale n * (extent n + 1)^2

/-- Denominator of the small vertical displacement before clearing fractions. -/
def unit (n : ℕ) : ℤ := (bound n : ℤ)^12

/-- Integer horizontal displacement from a center. -/
def runX (j : Step n) := (j.val : ℤ) * unit n ^ 3

/-- Unsigned height of the upper chain in the frame centered on its chord. -/
def rise (j : Step n) := unit n ^ 5 + (j.val : ℤ) * (j.val - (span n : ℤ))

/-- The displacement vector from a scaled macro point, with `true` for the upper chain. -/
def shift : Vertex n → ℤ × ℤ
  | .inl _ => (0,0)
  | .inr (e,r,j) => (runX j, slope e * runX j + if r then rise j else -rise j)

/-- Coordinates after clearing the common denominator and shifting the row vertices. -/
def site (t : Coeff n) (p : Vertex n) : ℤ × ℤ :=
  unit n ^ 6 • macroPt t (mark p) + shift p

/-- From either incident hub to the center the vertical difference equals the horizontal
difference times `slope e`, the sum of the two unscaled hub abscissae. -/
theorem on_chord (t : Coeff n) (e : Slot n) (i : Fin n) (hi : i = e.lo ∨ i = e.hi) :
    (macroPt t (.inl (hub i))).2 - (macroPt t (.inr e)).2 =
      slope e * ((macroPt t (.inl (hub i))).1 - (macroPt t (.inr e)).1) := by
  have h : num t e ≤ 3 * scale n := (num_bounds t e).2.trans (by omega)
  rcases hi with rfl | rfl <;>
    simp only [macroPt, slope, parabola, Prod.smul_mk, smul_eq_mul, Prod.fst_add,
      Prod.snd_add, Int.natCast_sub h] <;> ring

/-- All cap abscissae lie in the designated interval before the common scaling. -/
theorem base_bounds (p : Hull n) : 0 ≤ baseX p ∧ baseX p ≤ extent n := by
  have h : depth n + 2 < stride n := by unfold stride; nlinarith
  have hu := Nat.mul_le_mul_left (stride n) (show p.1.val + 1 ≤ n from p.1.isLt)
  have hl := Nat.mul_le_mul_left (stride n) (show 1 ≤ p.1.val + 1 by omega)
  unfold baseX extent
  rw [Nat.mul_succ (stride n) n]
  split <;> omega

/-- Both integer macro coordinates are nonnegative and bounded by `bound n`. -/
theorem macro_bounds (t : Coeff n) (p : Mark n) :
    (0 ≤ (macroPt t p).1 ∧ (macroPt t p).1 ≤ bound n) ∧
    (0 ≤ (macroPt t p).2 ∧ (macroPt t p).2 ≤ bound n) := by
  let W : ℤ := ((extent n : ℤ) + 1)^2
  have he (a : Hull n) : (0 ≤ baseX a ∧ baseX a ≤ W) ∧ (0 ≤ baseX a ^ 2 ∧ baseX a ^ 2 ≤ W) := by
    obtain ⟨hl,hu⟩ := base_bounds a
    have hh := pow_le_pow_left₀ hl hu 2
    unfold W
    constructor <;> constructor <;> nlinarith
  have hc (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ W) (hb : 0 ≤ b ∧ b ≤ W) (u : ℕ)
      (hu : u ≤ 3 * scale n) : 0 ≤ (↑(3 * scale n - u : ℕ) : ℤ)*a + u*b ∧
      (↑(3 * scale n - u : ℕ) : ℤ)*a + u*b ≤ bound n := by
    refine ⟨by have := ha.1; have := hb.1; positivity, ?_⟩
    calc
      _ ≤ (↑(3 * scale n - u : ℕ) : ℤ)*W + u*W :=
        add_le_add (mul_le_mul_of_nonneg_left ha.2 (by positivity))
          (mul_le_mul_of_nonneg_left hb.2 (by positivity))
      _ = (↑(3 * scale n * (extent n + 1)^2 : ℕ) : ℤ) := by
        rw [← add_mul, ← Int.natCast_add, Nat.sub_add_cancel hu]
        unfold W
        push_cast
        rfl
      _ ≤ _ := by unfold bound; omega
  cases p with
  | inl a =>
    simpa [macroPt, parabola] using And.intro
      (hc _ _ (he a).1 (he a).1 0 (Nat.zero_le _)) (hc _ _ (he a).2 (he a).2 0 (Nat.zero_le _))
  | inr e =>
    have h : num t e ≤ 3 * scale n := (num_bounds t e).2.trans (by omega)
    exact ⟨hc _ _ (he (hub e.lo)).1 (he (hub e.hi)).1 _ h,
      hc _ _ (he (hub e.lo)).2 (he (hub e.hi)).2 _ h⟩

/-- All chord slopes are nonnegative and at most the common bound. -/
theorem slope_bounds (e : Slot n) : 0 ≤ slope e ∧ slope e ≤ bound n := by
  have h := base_bounds (hub e.lo)
  have h' := base_bounds (hub e.hi)
  unfold slope bound
  omega

/-- The common bound is at least one hundred. -/
theorem hundred (n : ℕ) : 100 ≤ (bound n : ℤ) := by unfold bound; omega

/-- Every row index is at most the common bound. -/
theorem index_bound (i : Step n) : (i.val : ℤ) ≤ bound n := by unfold bound; omega

/-- The small scale dominates the square of the common bound. -/
theorem unit_large (n : ℕ) : 100 * (bound n : ℤ)^2 < unit n := by
  have h := hundred n
  have h₁ : 100 < (bound n : ℤ)^2 := by nlinarith
  have h₂ := pow_le_pow_right₀ (by omega : 1 ≤ (bound n : ℤ)) (by decide : 4 ≤ 12)
  apply lt_of_lt_of_le _ h₂
  convert mul_lt_mul_of_pos_right h₁ (by omega : 0 < (bound n : ℤ)^2) using 1
  ring

/-- The sheared heights lie between half and all of the end height. -/
theorem rise_bounds (i : Step n) : unit n ^ 5 ≤ 2 * rise i ∧ rise i ≤ unit n ^ 5 := by
  have hu := unit_large n
  have hu' : 1 ≤ unit n := by nlinarith
  have he := pow_le_pow_right₀ hu' (by decide : 1 ≤ 5)
  rw [pow_one] at he
  have hi : (i.val : ℤ) ≤ span n := by omega
  have hm : (span n : ℤ) ≤ bound n := by unfold bound; omega
  have hs := pow_le_pow_left₀ (by positivity) hm 2
  unfold rise
  constructor <;> nlinarith

/-- The horizontal and vertical perturbations have absolute value at most twice the
end height. -/
theorem shift_bounds (p : Vertex n) :
    |(shift p).1| ≤ 2 * unit n ^ 5 ∧ |(shift p).2| ≤ 2 * unit n ^ 5 := by
  have hu := unit_large n
  have hu' : 1 ≤ unit n := by nlinarith
  have h₀ := hundred n
  have h₁ : 0 ≤ unit n ^ 5 := by positivity
  cases p with
  | inl => simp [shift, h₁]
  | inr l =>
    obtain ⟨e,r,i⟩ := l
    have h := index_bound i
    have hs := slope_bounds e
    have hi := rise_bounds i
    have boundProduct (s : ℤ) (ha : 0 ≤ s) (hb : s ≤ bound n) :
        0 ≤ s * runX i ∧ s * runX i ≤ unit n ^ 5 := by
      unfold runX
      refine ⟨by positivity, ?_⟩
      rw [← mul_assoc]
      have h₂ := mul_le_mul hb h (by positivity) (by positivity)
      rw [← sq] at h₂
      have h₃ : s * i.val ≤ unit n ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ unit n ^ 3)).trans_eq
        (by ring)
    have hx := boundProduct 1 zero_le_one (by omega)
    have hy := boundProduct _ hs.1 hs.2
    simp only [one_mul] at hx
    simp only [shift, abs_le]
    split <;> omega

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
