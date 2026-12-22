/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Monochromatic rectangles of every area

Identify the Euclidean plane with `ℂ` and colour each point by the two floor residues modulo `5`
of `(3 / 2) * z ^ 2`. The alternating sum of these scaled squares over a parallelogram has norm
`3` when the product of two consecutive side lengths is `1`. If the vertices have the same
colour, each coordinate of that sum is within `2` of a multiple of `5`. This is impossible at
norm `3`, so in particular no colour class contains the vertices of a unit-area rectangle.

## References

- Vjekoslav Kovač, *Coloring and density theorems for configurations of a given volume*,
  Proc. Lond. Math. Soc. (3) **132** (2026), no. 3, e70143, Theorem 3 and its proof in §2.
  https://doi.org/10.1112/plms.70143
- T. F. Bloom, *Erdős Problems*, Problem 189. https://www.erdosproblems.com/189
- Related Lean formalization by Boris Alexeev and Vjekoslav Kovač using Aristotle:
  https://github.com/plby/lean-proofs/blob/main/src/v4.24.0/ErdosProblems/Erdos189.lean

Source: T. F. Bloom, Erdős Problems, Problem #189, https://www.erdosproblems.com/189 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006756 (`EP-189`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace MathlibExt.Geometry.MonochromaticRectanglesAllAreasErdosProblem189Wanted

@[expose] public section

/-- `a b c d` are, in order, the vertices of a rectangle of area `A`: `b - a ⊥ c - b`,
`d = a + (c - b)` and `|ab| |bc| = A`. For `A = 0`, a vanishing edge is allowed, so vertices
can coincide. -/
def IsRectangleOfArea (a b c d : EuclideanSpace ℝ (Fin 2)) (A : ℝ) : Prop :=
  inner ℝ (b - a) (c - b) = 0 ∧ d = a + (c - b) ∧ dist a b * dist b c = A

/-- **A rectangle from perpendicular edges.** If the vectors `u` and `v` are perpendicular and
have length product `A`, then `a`, `a + u`, `a + u + v`, and `a + v` are, in order, the vertices
of a rectangle of area `A`. This includes `A = 0`: if an edge vanishes, vertices repeat, and
if both `u` and `v` vanish, all four vertices coincide with `a`. -/
lemma isRectangleOfArea_add (a u v : EuclideanSpace ℝ (Fin 2)) {A : ℝ}
    (hperp : inner ℝ u v = 0) (harea : ‖u‖ * ‖v‖ = A) :
    IsRectangleOfArea a (a + u) (a + u + v) (a + v) A := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hperp
  · simp
  · simpa [dist_eq_norm'] using harea

/-- Erdős Problem 189: for every finite colouring of `ℝ²` some colour class contains the four
vertices of a rectangle of every area `A > 0`. -/
def colourClassContainsRectanglesOfEveryArea : Prop :=
  ∀ (n : ℕ) (χ : EuclideanSpace ℝ (Fin 2) → Fin n), ∃ i : Fin n, ∀ A : ℝ, 0 < A →
    ∃ a b c d : EuclideanSpace ℝ (Fin 2), χ a = i ∧ χ b = i ∧ χ c = i ∧ χ d = i ∧
      IsRectangleOfArea a b c d A

end

/- The alternating sum of the floors is a multiple of `5` and differs from the real sum by
strictly less than `2`. When the real sum is in `[-3, 3]`, that multiple must be zero. -/
private lemma abs_alternating_sum_lt_two {a b c d : ℝ}
    (hb : (⌊a⌋ : ZMod 5) = ⌊b⌋) (hc : (⌊a⌋ : ZMod 5) = ⌊c⌋)
    (hd : (⌊a⌋ : ZMod 5) = ⌊d⌋) (h : |a - b + c - d| ≤ 3) :
    |a - b + c - d| < 2 := by
  have hmultiple : (5 : ℤ) ∣ ⌊a⌋ - ⌊b⌋ + ⌊c⌋ - ⌊d⌋ := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast
    rw [← hb, ← hc, ← hd, sub_self, zero_add, sub_self]
  obtain ⟨k, hk⟩ := hmultiple
  have hkReal : (⌊a⌋ : ℝ) - ⌊b⌋ + ⌊c⌋ - ⌊d⌋ = 5 * (k : ℝ) := by
    exact_mod_cast hk
  have hUpper : a - b + c - d < 5 * (k : ℝ) + 2 := by
    linarith [Int.lt_floor_add_one a, Int.floor_le b, Int.lt_floor_add_one c, Int.floor_le d]
  have hLower : 5 * (k : ℝ) - 2 < a - b + c - d := by
    linarith [Int.floor_le a, Int.lt_floor_add_one b, Int.floor_le c, Int.lt_floor_add_one d]
  obtain ⟨hLeft, hRight⟩ := abs_le.mp h
  have hkLeft : -1 < k := by
    exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith)
  have hkRight : k < 1 := by
    exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have hkZero : k = 0 := by omega
  subst k
  simp only [Int.cast_zero, mul_zero, zero_sub, zero_add] at hLower hUpper
  exact abs_lt.mpr ⟨hLower, hUpper⟩

/--
Resolved false: Kovač constructed a colouring of `ℝ²` with `25` colours in which no colour class
contains the four vertices of a rectangle of area `1`; erdosproblems.com/189 lists the problem as
disproved. Source: T. F. Bloom, Erdős Problems, Problem #189, https://www.erdosproblems.com/189
(status DISPROVED (LEAN)); resolution: V. Kovač, Coloring and density theorems for configurations of
a given volume, Proc. London Math. Soc. 132 (2026), arXiv:2309.09973, abstract and
erdosproblems.com/189: a colouring of ℝ² with 25 colours and no monochromatic rectangle of area 1,
https://doi.org/10.1112/plms.70143.
-/
public theorem colourClassContainsRectanglesOfEveryArea_refuted :
    ¬ colourClassContainsRectanglesOfEveryArea := by
  intro h
  let e := Complex.orthonormalBasisOneI.repr.symm
  let encode : ZMod 5 × ZMod 5 ≃ Fin 25 :=
    ((ZMod.finEquiv 5).symm.toEquiv.prodCongr (ZMod.finEquiv 5).symm.toEquiv).trans finProdFinEquiv
  let f (x : EuclideanSpace ℝ (Fin 2)) : ℂ := (3 / 2 : ℂ) * (e x) ^ 2
  let χ (x : EuclideanSpace ℝ (Fin 2)) : Fin 25 := encode (⌊(f x).re⌋, ⌊(f x).im⌋)
  obtain ⟨i, hi⟩ := h 25 χ
  obtain ⟨a, b, c, d, ha, hb, hc, hd, -, hpar, harea⟩ := hi 1 zero_lt_one
  let w := f a - f b + f c - f d
  have hw : w = 3 * ((e b - e a) * (e c - e b)) := by
    dsimp only [w, f]
    rw [hpar, map_add, map_sub]
    ring
  have hnorm : ‖w‖ = 3 := by
    rw [hw, norm_mul, norm_mul, Complex.norm_ofNat, ← dist_eq_norm, ← dist_eq_norm,
      e.isometry.dist_eq, e.isometry.dist_eq, dist_comm b a, dist_comm c b, harea, mul_one]
  have hab := encode.injective (ha.trans hb.symm)
  have hac := encode.injective (ha.trans hc.symm)
  have had := encode.injective (ha.trans hd.symm)
  have hre : |w.re| < 2 := by
    simp only [w, Complex.sub_re, Complex.add_re]
    exact abs_alternating_sum_lt_two (congrArg Prod.fst hab) (congrArg Prod.fst hac)
      (congrArg Prod.fst had) ((Complex.abs_re_le_norm w).trans_eq hnorm)
  have him : |w.im| < 2 := by
    simp only [w, Complex.sub_im, Complex.add_im]
    exact abs_alternating_sum_lt_two (congrArg Prod.snd hab) (congrArg Prod.snd hac)
      (congrArg Prod.snd had) ((Complex.abs_im_le_norm w).trans_eq hnorm)
  have hsq : w.re ^ 2 + w.im ^ 2 = 9 := by
    calc
      _ = Complex.normSq w := by rw [Complex.normSq_apply]; ring
      _ = 9 := by norm_num [Complex.normSq_eq_norm_sq, hnorm]
  have hreSq : w.re ^ 2 < (2 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa using hre)
  have himSq : w.im ^ 2 < (2 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa using him)
  linarith

@[expose] public section

/-- **Kovač's square-map colouring of the plane.** With the plane viewed as `ℂ`, this colours
each point `z` with one of the `25` colours `Fin 5 × Fin 5`. Write `(3 / 10) z ^ 2 = x + i y`
with `x` and `y` real. The colour of `z` is the pair `(j, k)` with
`j / 5 ≤ x - ⌊x⌋ < (j + 1) / 5` and `k / 5 ≤ y - ⌊y⌋ < (k + 1) / 5`, that is,
`j = ⌊5 (x - ⌊x⌋)⌋` and `k = ⌊5 (y - ⌊y⌋)⌋`, both in `{0, 1, 2, 3, 4}`.
`kovacSquareMapColouring_eq_iff` states this description by inequalities.

Source: V. Kovač, *Coloring and density theorems for configurations of a given volume*,
Proc. Lond. Math. Soc. (3) 132 (2026), no. 3, e70143, §2, the colour classes in the proof of
Theorem 3 (p. 14 in arXiv:2309.09973v3) (not read; unverified). -/
noncomputable def kovacSquareMapColouring (z : ℂ) : Fin 5 × Fin 5 :=
  let fifth (t : ℝ) : Fin 5 := ⟨⌊5 * Int.fract t⌋₊, by
    rw [Nat.floor_lt (mul_nonneg (by norm_num) (Int.fract_nonneg t))]
    push_cast
    linarith [Int.fract_lt_one t]⟩
  let w := (3 / 10 : ℂ) * z ^ 2
  (fifth w.re, fifth w.im)

end

private lemma floor_five_mul_fract_eq_iff (t : ℝ) (j : Fin 5) :
    ⌊5 * Int.fract t⌋₊ = (j : ℕ) ↔
      (j : ℝ) / 5 ≤ Int.fract t ∧ Int.fract t < ((j : ℝ) + 1) / 5 := by
  rw [Nat.floor_eq_iff (mul_nonneg (by norm_num) (Int.fract_nonneg t)),
    div_le_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The colour of `z` under `kovacSquareMapColouring` is `(j, k)` exactly when
`j / 5 ≤ x - ⌊x⌋ < (j + 1) / 5` and `k / 5 ≤ y - ⌊y⌋ < (k + 1) / 5`, where `x` and `y` are the
real and imaginary parts of `(3 / 10) z ^ 2`. Lean writes `x - ⌊x⌋` as `Int.fract x`. -/
public theorem kovacSquareMapColouring_eq_iff (z : ℂ) (j k : Fin 5) :
    kovacSquareMapColouring z = (j, k) ↔
      ((j : ℝ) / 5 ≤ Int.fract ((3 / 10 : ℂ) * z ^ 2).re ∧
          Int.fract ((3 / 10 : ℂ) * z ^ 2).re < ((j : ℝ) + 1) / 5) ∧
        ((k : ℝ) / 5 ≤ Int.fract ((3 / 10 : ℂ) * z ^ 2).im ∧
          Int.fract ((3 / 10 : ℂ) * z ^ 2).im < ((k : ℝ) + 1) / 5) := by
  simp only [kovacSquareMapColouring, Prod.mk.injEq, Fin.ext_iff, floor_five_mul_fract_eq_iff]

end MathlibExt.Geometry.MonochromaticRectanglesAllAreasErdosProblem189Wanted
