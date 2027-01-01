/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Dimensions
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Choice
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The parabola and its marked chords

A cap lists the hub at position zero, its right neighbor at one and the left neighbors
in order of increasing distance. A center ranges along the chord joining its two hubs.
For each vertex pair and triple the forbidden equality is a polynomial of degree at
most two in the three parameters. First eliminate all accidental equalities on a grid.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

/-- Indices on the parabola, grouped by hub. -/
abbrev Hull (n : ℕ) := Fin n × Fin (depth n + 2)

/-- The macro points are the hull vertices together with one center per source pair. -/
abbrev Mark (n : ℕ) := Hull n ⊕ Slot n

/-- The number of parameter choices in each of the three dimensions. -/
def radius (n : ℕ) := 6 * (n * (depth n + 2) + pairsCount n + 1)^3

/-- One third of the common denominator used in chord interpolation. -/
def scale (n : ℕ) := radius n * (pairsCount n + 2)^2

/-- Horizontal spacing of adjacent hubs. -/
def stride (n : ℕ) := 10 * (depth n + 2)^2

variable {n : ℕ}

/-- The hull index of a hub. -/
def hub (a : Fin n) : Hull n := (a, ⟨0, by omega⟩)

/-- Horizontal coordinate before multiplying by the common denominator. -/
def baseX (p : Hull n) : ℤ :=
  ↑(stride n * (p.1.val + 1)) + (if p.2.val = 1 then 1 else 0) - (↑(p.2.val - 1) : ℤ)

/-- The scale, one third of the common denominator, is positive. -/
theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale radius
  positivity

/-- No two distinct hull points have the same horizontal coordinate. -/
theorem base_injective : Function.Injective (baseX (n := n)) := by
  intro a b he
  have large : depth n + 2 < stride n := by unfold stride; nlinarith
  have ord (x y : Hull n) (h : x.1 < y.1) : baseX x < baseX y := by
    have h₁ : x.1.val + 1 ≤ y.1.val := h
    have h₂ := Nat.mul_le_mul_left (stride n) h₁
    unfold baseX
    rw [Nat.mul_succ (stride n) y.1.val]
    split_ifs <;> omega
  have hi : a.1 = b.1 := by
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact ((ord a b h).ne he).elim
    · exact h
    · exact ((ord b a h).ne he.symm).elim
  refine Prod.ext hi (Fin.ext ?_)
  unfold baseX at he
  rw [hi] at he
  split_ifs at he <;> omega

/-- A choice of the three bounded coefficients of the chord interpolation rule. -/
abbrev Coeff (n : ℕ) := Fin 3 → Fin (radius n)

/-- The numerator at a given pair index. -/
def num (t : Coeff n) (e : Slot n) : ℕ :=
  scale n + ((t 0).val + (t 1).val * e.val + (t 2).val * e.val^2)

/-- Every selected center lies in the closed middle third of its chord. -/
theorem num_bounds (t : Coeff n) (e : Slot n) : scale n ≤ num t e ∧ num t e ≤ 2 * scale n := by
  have h₁ := Nat.mul_le_mul (t 1).isLt.le e.isLt.le
  have h₂ := Nat.mul_le_mul (t 2).isLt.le (Nat.pow_le_pow_left e.isLt.le 2)
  have h₃ : radius n + radius n * pairsCount n + radius n * pairsCount n ^ 2 ≤ scale n := by
    unfold scale
    nlinarith [Nat.zero_le (radius n * pairsCount n)]
  unfold num
  omega

/-- The two-dimensional determinant based at the first point. -/
def area {R : Type} [CommRing R] (p q r : R × R) : R :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

/-- Parabola point at a given integer abscissa. -/
def parabola (x : ℤ) := (x,x^2)

/-- Integer coordinates of a hull vertex or the scaled interpolation of two hubs. -/
def macroPt (t : Coeff n) : Mark n → ℤ × ℤ
  | .inl a => (↑(3 * scale n : ℕ) : ℤ) • parabola (baseX a)
  | .inr e => (↑(3 * scale n - num t e : ℕ) : ℤ) • parabola (baseX (hub e.lo)) +
    (↑(num t e) : ℤ) • parabola (baseX (hub e.hi))

/-- The same affine construction with formal real parameters in place of integers. -/
noncomputable def loc (v : Fin 3 → ℝ) : Mark n → ℝ × ℝ
  | .inl a => let x : ℝ := baseX a; (3 * (scale n : ℝ)) • (x,x^2)
  | .inr e =>
    let x : ℝ := baseX (hub e.lo)
    let y : ℝ := baseX (hub e.hi)
    let t := (scale n : ℝ) + quad v e.val
    (3 * (scale n : ℝ) - t) • (x,x^2) + t • (y,y^2)

/-- On integral parameters in the search box, the two formulations coincide. -/
theorem loc_eq (t : Coeff n) (p : Mark n) : loc (fun i => ((t i).val : ℝ)) p =
    (((macroPt t p).1 : ℝ), ((macroPt t p).2 : ℝ)) := by
  cases p with
  | inl a =>
    simp only [loc, macroPt, parabola, Prod.smul_mk, smul_eq_mul]
    push_cast
    rfl
  | inr e =>
    have ht : num t e ≤ 3 * scale n := (num_bounds t e).2.trans (by omega)
    simp only [loc, macroPt, parabola, Prod.smul_mk, smul_eq_mul,
      Prod.fst_add, Prod.snd_add, Int.natCast_sub ht]
    unfold quad num
    push_cast
    rfl

/-- Coincidences of abscissae and collinearities at this parameter vector persist
under every real choice of parameters. -/
structure Stable (v : Fin 3 → ℝ) (n : ℕ) : Prop where
  same : ∀ a b : Mark n, (loc v a).1 = (loc v b).1 → ∀ w, (loc w a).1 = (loc w b).1
  line : ∀ a b c : Mark n, area (loc v a) (loc v b) (loc v c) = 0 →
    ∀ w, area (loc w a) (loc w b) (loc w c) = 0

open MvPolynomial

private noncomputable def numP (e : Slot n) : MvPolynomial (Fin 3) ℝ :=
  C (scale n : ℝ) + (X 0 + X 1 * C (e.val : ℝ) + X 2 * C ((e.val : ℝ)^2))

private noncomputable def xyP (f : ℝ → ℝ) : Mark n → MvPolynomial (Fin 3) ℝ
  | .inl a => C (3 * (scale n : ℝ) * f (baseX a))
  | .inr e => (C (3 * (scale n : ℝ)) - numP e) * C (f (baseX (hub e.lo))) +
    numP e * C (f (baseX (hub e.hi)))

private theorem xy_degree (f : ℝ → ℝ) (a : Mark n) : (xyP f a).totalDegree ≤ 1 := by
  cases a with
  | inl => rw [xyP, totalDegree_C]; decide
  | inr e =>
    have hn : (numP e).totalDegree ≤ 1 := by
      unfold numP
      refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; decide) ?_)
      refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans ?_))
      · refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans ?_))
        · rw [totalDegree_X]
        · rw [totalDegree_X, totalDegree_C]
      · rw [totalDegree_X, totalDegree_C]
    rw [xyP]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
      ((totalDegree_mul _ _).trans ?_))
    · rw [totalDegree_C, add_zero]
      exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; decide) hn)
    · simpa only [totalDegree_C, add_zero] using hn

private theorem xy_eval (v : Fin 3 → ℝ) (a : Mark n) :
    (eval v (xyP id a), eval v (xyP (· ^ 2) a)) = loc v a := by
  cases a <;> simp [xyP, numP, loc, quad, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]

/-- There are bounded coefficients avoiding every nonpersistent coincidence and collinearity. -/
theorem stable_exists (n : ℕ) : ∃ t : Coeff n, Stable (fun i => ((t i).val : ℝ)) n := by
  let A := Mark n
  let X (a : Mark n) := xyP id a
  let Y (a : Mark n) := xyP (· ^ 2) a
  let Z (a : Mark n) := (X a, Y a)
  let p : (A × A) ⊕ (A × A × A) → MvPolynomial (Fin 3) ℝ :=
    Sum.elim (fun ab => X ab.1 - X ab.2) fun abc => area (Z abc.1) (Z abc.2.1) (Z abc.2.2)
  have sub (a b : Mark n) (f : ℝ → ℝ) : (xyP f a - xyP f b).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (xy_degree _ _) (xy_degree _ _))
  have deg (i) : (p i).totalDegree ≤ 2 := by
    rcases i with ⟨a,b⟩ | ⟨a,b,c⟩
    · exact (sub a b id).trans (by decide)
    · dsimp only [p, Sum.elim_inr, area, Z, X, Y]
      exact (totalDegree_sub _ _).trans (max_le
        ((totalDegree_mul _ _).trans (Nat.add_le_add (sub _ _ _) (sub _ _ _)))
        ((totalDegree_mul _ _).trans (Nat.add_le_add (sub _ _ _) (sub _ _ _))))
  have size : Fintype.card ((A × A) ⊕ (A × A × A)) * 2 < radius n := by
    simp only [A, Mark, Hull, Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, radius]
    generalize n * (depth n + 2) + pairsCount n = k
    nlinarith [Nat.zero_le (k^3)]
  have hx (v : Fin 3 → ℝ) (a : Mark n) : eval v (X a) = (loc v a).1 :=
    congrArg Prod.fst (xy_eval v a)
  have hy (v : Fin 3 → ℝ) (a : Mark n) : eval v (Y a) = (loc v a).2 :=
    congrArg Prod.snd (xy_eval v a)
  obtain ⟨t, ht⟩ := avoid p deg size
  refine ⟨t, ?_, ?_⟩
  · intro a b
    simpa only [p, Sum.elim_inl, map_sub, hx, sub_eq_zero] using ht (.inl (a,b))
  · intro a b c
    simpa only [p, Sum.elim_inr, area, Z, map_sub, map_mul, hx, hy] using ht (.inr (a,b,c))

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
