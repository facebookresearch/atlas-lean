/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import MathlibExt.Analysis.Normed.Algebra.TrotterProductFormula
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Local and grid errors of Lie and Strang splitting

In a real Banach algebra, the step `exp (h • A) * exp (h • B)` differs from
`exp (h • (A + B))` by `(h² / 2) • (A * B - B * A)` up to a cubic remainder.
The symmetric Strang step has a cubic error without a correction. Telescoping
powers gives first and second order error bounds, respectively, on a bounded
positive-step time grid. Both steps are exact for commuting generators.

For real matrices we use the operator norm induced by the vector sup norm.
The bounds are for bounded operators and do not assume or assert stability
under spatial refinement or results for unbounded generators.

For the symmetric half–full–half construction, see G. Strang,
*On the construction and comparison of difference schemes*, SIAM J. Numer. Anal.
5 (1968), 506–517, p. 510, scheme (5), <https://doi.org/10.1137/0705041>.
For background on splitting and the Baker–Campbell–Hausdorff expansion, see
D. Lanser and J. G. Verwer, *Analysis of operator splitting for
advection–diffusion–reaction problems from air pollution modelling*, J. Comput.
Appl. Math. 111 (1999), 201–216, §2, equations (3) and (10). Here the estimates
are obtained directly from the exponential series.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Normed.Algebra.OperatorSplittingError

open NormedSpace
open TrotterProductFormula (norm_exp_le_exp_norm norm_pow_sub_pow_le)
open scoped BigOperators

section BanachAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

local instance : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸

/-- One Lie splitting step, in the order `exp (h • A) * exp (h • B)`. -/
def lieStep (A B : 𝔸) (h : ℝ) : 𝔸 := exp (h • A) * exp (h • B)

/-- One Strang splitting step with half steps for `A` around a full step for `B`. -/
def strangStep (A B : 𝔸) (h : ℝ) : 𝔸 :=
  exp ((h / 2) • A) * exp (h • B) * exp ((h / 2) • A)

/-- The coefficient of `h²` in the Lie step minus the exact step is the half-commutator
`(1 / 2 : ℝ) • (A * B - B * A)`. -/
def lieCoefficient (A B : 𝔸) : 𝔸 := (1 / 2 : ℝ) • (A * B - B * A)

/-- The quadratic Lie error coefficient vanishes exactly for commuting generators. -/
theorem lieCoefficient_eq_zero_iff (A B : 𝔸) :
    lieCoefficient A B = 0 ↔ A * B = B * A := by
  rw [lieCoefficient, smul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    sub_eq_zero]

section Exactness

variable [CompleteSpace 𝔸]

private lemma exp_grid_pow (X : 𝔸) (h : ℝ) (n : ℕ) :
    exp (h • X) ^ n = exp (((n : ℝ) * h) • X) := by
  induction n with
  | zero => simp [exp_zero]
  | succ n ih =>
    have he : (((n.succ : ℕ) : ℝ) * h) • X = ((n : ℝ) * h) • X + h • X := by
      rw [Nat.cast_succ, add_mul, one_mul, add_smul]
    rw [pow_succ, ih, he, exp_add_of_commute (((Commute.refl X).smul_left _).smul_right _)]

/-- If the generators commute, both splitting steps are exact for every real step. -/
theorem steps_of_commute {A B : 𝔸} (hAB : Commute A B) (h : ℝ) :
    lieStep A B h = exp (h • (A + B)) ∧ strangStep A B h = exp (h • (A + B)) := by
  constructor
  · rw [lieStep, smul_add, exp_add_of_commute ((hAB.smul_left h).smul_right h)]
  · let X : 𝔸 := (h / 2) • A
    let Y : 𝔸 := h • B
    have hXY : Commute X Y := (hAB.smul_left (h / 2)).smul_right h
    have hc : Commute (X + Y) X := by
      change (X + Y) * X = X * (X + Y)
      rw [add_mul, mul_add, hXY.symm.eq]
    have hs : X + Y + X = h • (A + B) := by
      simp only [X, Y, smul_add]
      module
    change exp X * exp Y * exp X = _
    rw [← exp_add_of_commute hXY, ← exp_add_of_commute hc, hs]

/-- For commuting generators the iterated steps are exact at every grid time. -/
theorem grid_of_commute {A B : 𝔸} (hAB : Commute A B) (h : ℝ) (n : ℕ) :
    lieStep A B h ^ n = exp (((n : ℝ) * h) • (A + B)) ∧
      strangStep A B h ^ n = exp (((n : ℝ) * h) • (A + B)) := by
  obtain ⟨hl, hs⟩ := steps_of_commute hAB h
  exact ⟨hl ▸ exp_grid_pow (A + B) h n, hs ▸ exp_grid_pow (A + B) h n⟩

end Exactness

private def quad (X : 𝔸) : 𝔸 := (1 / 2 : ℝ) • X ^ 2

private def poly (h : ℝ) (a b : 𝔸) : 𝔸 := 1 + h • a + h ^ 2 • b

private lemma exp_cubic [CompleteSpace 𝔸] [NormOneClass 𝔸] (X : 𝔸) :
    ‖exp X - (1 + X + quad X)‖ ≤ ‖X‖ ^ 3 * Real.exp ‖X‖ := by
  let f : ℕ → 𝔸 := fun n => ((n.factorial : ℝ)⁻¹) • X ^ n
  have hf : Summable f := expSeries_summable' (𝕂 := ℝ) X
  have hn : Summable (fun n : ℕ => ‖f n‖) := norm_expSeries_summable' (𝕂 := ℝ) X
  have ht : Summable (fun n : ℕ => ‖f (n + 3)‖) :=
    hn.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hinit : ∑ n ∈ Finset.range 3, f n = 1 + X + quad X := by
    have hfac : Nat.factorial 2 = 2 := rfl
    simp [f, quad, Finset.sum_range_succ, hfac, one_div]
  have htail : exp X - (1 + X + quad X) = ∑' n : ℕ, f (n + 3) := by
    have he : exp X = ∑' n : ℕ, f n := by rw [exp_eq_tsum ℝ]
    rw [he, ← Summable.sum_add_tsum_nat_add 3 hf, hinit]
    abel
  have hreal : Real.exp ‖X‖ = ∑' n : ℕ, ‖X‖ ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, exp_eq_tsum_div]
  rw [htail, hreal, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm ht).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) ht
    ((Real.summable_pow_div_factorial ‖X‖).mul_left _)
  have hfac : (n.factorial : ℝ) ≤ ((n + 3).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right n 3)
  have hi : ((n + 3).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr hfac
  calc
    ‖f (n + 3)‖ ≤ ((n + 3).factorial : ℝ)⁻¹ * ‖X‖ ^ (n + 3) := by
      dsimp only [f]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)
    _ ≤ (n.factorial : ℝ)⁻¹ * ‖X‖ ^ (n + 3) :=
      mul_le_mul_of_nonneg_right hi (by positivity)
    _ = ‖X‖ ^ 3 * (‖X‖ ^ n / (n.factorial : ℝ)) := by rw [pow_add, div_eq_mul_inv]; ring

omit [NormedAlgebra ℝ 𝔸] in
private lemma norm_mul_le_of_bounds {x y : 𝔸} {P Q : ℝ}
    (hx : ‖x‖ ≤ P) (hy : ‖y‖ ≤ Q) : ‖x * y‖ ≤ P * Q :=
  (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg y) ((norm_nonneg x).trans hx))

omit [NormedAlgebra ℝ 𝔸] in
private lemma norm_add_three_le (x y z : 𝔸) :
    ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le x y) le_rfl)

private lemma norm_smul_pow_le (h : ℝ) (n : ℕ) {x : 𝔸} {K : ℝ} (hx : ‖x‖ ≤ K) :
    ‖h ^ n • x‖ ≤ |h| ^ n * K := by
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

private lemma poly_mul_sub (h : ℝ) (a b c d : 𝔸) :
    poly h a b * poly h c d - poly h (a + c) (b + d + a * c) =
      h ^ 3 • (b * c) + h ^ 3 • (a * d) + h ^ 4 • (b * d) := by
  simp only [poly, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  module

/-- A common bound on the value, coefficients and normalized remainder of a Taylor jet. -/
private structure QuadBound (h : ℝ) (F a b : 𝔸) (K : ℝ) : Prop where
  val_le : ‖F‖ ≤ K
  lin_le : ‖a‖ ≤ K
  quad_le : ‖b‖ ≤ K
  rem_le : ‖F - poly h a b‖ ≤ K * |h| ^ 3

private lemma QuadBound.mono {h K L : ℝ} {F a b : 𝔸}
    (hf : QuadBound h F a b K) (hKL : K ≤ L) : QuadBound h F a b L :=
  ⟨hf.val_le.trans hKL, hf.lin_le.trans hKL, hf.quad_le.trans hKL,
    hf.rem_le.trans (mul_le_mul_of_nonneg_right hKL (by positivity))⟩

private def grow (K : ℝ) : ℝ := 7 * K ^ 2

private lemma le_sq_of_ge_one {K : ℝ} (hK : 1 ≤ K) : K ≤ K ^ 2 := by
  calc
    K = 1 * K := (one_mul _).symm
    _ ≤ K * K := mul_le_mul_of_nonneg_right hK (zero_le_one.trans hK)
    _ = K ^ 2 := (pow_two _).symm

private lemma le_grow {K : ℝ} (hK : 1 ≤ K) : K ≤ grow K := by
  unfold grow
  linarith [le_sq_of_ge_one hK, sq_nonneg K]

variable [NormOneClass 𝔸]

private lemma QuadBound.mul {h K : ℝ} {F G a b c d : 𝔸} (hh : |h| ≤ 1)
    (hK : 1 ≤ K) (hf : QuadBound h F a b K) (hg : QuadBound h G c d K) :
    QuadBound h (F * G) (a + c) (b + d + a * c) (grow K) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hK2 := le_sq_of_ge_one hK
  have hh2 : |h| ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg h) hh 2
  have hh4 : |h| ^ 4 ≤ |h| ^ 3 :=
    calc
      |h| ^ 4 = |h| ^ 3 * |h| := pow_succ _ 3
      _ ≤ |h| ^ 3 := mul_le_of_le_one_right (by positivity) hh
  have ha : ‖h • a‖ ≤ K := by
    have h := (norm_smul_pow_le h 1 hf.lin_le).trans
      (mul_le_of_le_one_left hK0 (by simpa only [pow_one] using hh))
    simpa only [pow_one] using h
  have hb : ‖h ^ 2 • b‖ ≤ K :=
    (norm_smul_pow_le h 2 hf.quad_le).trans (mul_le_of_le_one_left hK0 hh2)
  have hp : ‖poly h a b‖ ≤ 3 * K := by
    have hp := norm_add_three_le (1 : 𝔸) (h • a) (h ^ 2 • b)
    rw [norm_one] at hp
    exact hp.trans (by linarith only [hK, ha, hb])
  have hhigh : ‖poly h a b * poly h c d - poly h (a + c) (b + d + a * c)‖ ≤
      3 * K ^ 2 * |h| ^ 3 := by
    rw [poly_mul_sub]
    have hbc := norm_smul_pow_le h 3 (norm_mul_le_of_bounds hf.quad_le hg.lin_le)
    have had := norm_smul_pow_le h 3 (norm_mul_le_of_bounds hf.lin_le hg.quad_le)
    have hbd := (norm_smul_pow_le h 4 (norm_mul_le_of_bounds hf.quad_le hg.quad_le)).trans
      (mul_le_mul_of_nonneg_right hh4 (mul_nonneg hK0 hK0))
    refine (norm_add_three_le _ _ _).trans ((add_le_add (add_le_add hbc had) hbd).trans ?_)
    exact le_of_eq (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (norm_mul_le_of_bounds hf.val_le hg.val_le).trans
      (by unfold grow; nlinarith only [sq_nonneg K])
  · exact (norm_add_le a c).trans ((add_le_add hf.lin_le hg.lin_le).trans
      (by unfold grow; linarith only [hK2, sq_nonneg K]))
  · exact (norm_add_three_le _ _ _).trans
      ((add_le_add (add_le_add hf.quad_le hg.quad_le)
        (norm_mul_le_of_bounds hf.lin_le hg.lin_le)).trans
        (by unfold grow; nlinarith only [hK2, sq_nonneg K]))
  · have hid : F * G - poly h (a + c) (b + d + a * c) =
        (F - poly h a b) * G + poly h a b * (G - poly h c d) +
          (poly h a b * poly h c d - poly h (a + c) (b + d + a * c)) := by
      noncomm_ring
    rw [hid]
    refine (norm_add_three_le _ _ _).trans ((add_le_add (add_le_add
      (norm_mul_le_of_bounds hf.rem_le hg.val_le)
      (norm_mul_le_of_bounds hp hg.rem_le)) hhigh).trans ?_)
    unfold grow
    exact le_of_eq (by ring)

private def baseBound (M : ℝ) : ℝ :=
  1 + M + M ^ 2 + Real.exp M + M ^ 3 * Real.exp M

private lemma one_le_baseBound (M : ℝ) (hM : 0 ≤ M) : 1 ≤ baseBound M := by
  have h : 0 ≤ M ^ 3 * Real.exp M := by positivity
  unfold baseBound
  linarith only [hM, sq_nonneg M, Real.exp_nonneg M, h]

private lemma norm_exp_smul_le (h : ℝ) (X : 𝔸) :
    ‖exp (h • X)‖ ≤ Real.exp (|h| * ‖X‖) := by
  simpa only [norm_smul, Real.norm_eq_abs] using norm_exp_le_exp_norm (h • X)

variable [CompleteSpace 𝔸]

private lemma exp_quadBound (h : ℝ) (X : 𝔸) {M : ℝ} (hh : |h| ≤ 1) (hX : ‖X‖ ≤ M) :
    QuadBound h (exp (h • X)) X (quad X) (baseBound M) := by
  have hM : 0 ≤ M := (norm_nonneg X).trans hX
  have hE : 0 ≤ Real.exp M := Real.exp_nonneg _
  have hR : 0 ≤ M ^ 3 * Real.exp M := by positivity
  have hn : ‖h • X‖ = |h| * ‖X‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hs : ‖h • X‖ ≤ M := by
    rw [hn]
    exact (mul_le_of_le_one_left (norm_nonneg X) hh).trans hX
  have he : Real.exp ‖h • X‖ ≤ Real.exp M := Real.exp_le_exp.mpr hs
  have hq : ‖quad X‖ ≤ M ^ 2 := by
    rw [quad, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
      ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hX 2))
  have hscale : quad (h • X) = h ^ 2 • quad X := by
    simp only [quad, pow_two, smul_mul_assoc, mul_smul_comm, smul_smul]
    module
  refine ⟨(norm_exp_le_exp_norm _).trans (he.trans ?_), hX.trans ?_, hq.trans ?_, ?_⟩
  · unfold baseBound
    linarith only [hM, sq_nonneg M, hR]
  · unfold baseBound
    linarith only [sq_nonneg M, hE, hR]
  · unfold baseBound
    linarith only [hM, hE, hR]
  · have ht := exp_cubic (h • X)
    rw [hscale] at ht
    calc
      ‖exp (h • X) - poly h X (quad X)‖ ≤ ‖h • X‖ ^ 3 * Real.exp ‖h • X‖ := ht
      _ ≤ (|h| ^ 3 * M ^ 3) * Real.exp M := by
        apply mul_le_mul _ he (Real.exp_nonneg _) (by positivity)
        rw [hn, mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hX 3) (by positivity)
      _ = (M ^ 3 * Real.exp M) * |h| ^ 3 := by ring
      _ ≤ baseBound M * |h| ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold baseBound
        linarith only [hM, sq_nonneg M, hE]

/-- In a real Banach algebra with `‖1‖ = 1`, for each `M ≥ 0` there is a constant `C > 0`
depending only on `M` that gives the following uniform bounds. For `‖A‖ + ‖B‖ ≤ M`
and `|h| ≤ 1`, the error relative to `exp (h • (A + B))` has norm at most `C * |h| ^ 3`
for the Lie step after subtracting `h ^ 2 • lieCoefficient A B`, and for the
Strang step without a correction. -/
theorem local_errors (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B : 𝔸) (h : ℝ), ‖A‖ + ‖B‖ ≤ M → |h| ≤ 1 →
      ‖lieStep A B h - exp (h • (A + B)) - h ^ 2 • lieCoefficient A B‖ ≤ C * |h| ^ 3 ∧
        ‖strangStep A B h - exp (h • (A + B))‖ ≤ C * |h| ^ 3 := by
  let K := baseBound M
  let L := grow K
  let N := grow L
  have hK : 1 ≤ K := one_le_baseBound M hM
  have hKL : K ≤ L := le_grow hK
  have hL : 1 ≤ L := hK.trans hKL
  have hLN : L ≤ N := le_grow hL
  refine ⟨N + K, by linarith only [hK, hL, hLN], ?_⟩
  intro A B h hAB hh
  have ha : ‖A‖ ≤ M := (le_add_of_nonneg_right (norm_nonneg B)).trans hAB
  have hb : ‖B‖ ≤ M := (le_add_of_nonneg_left (norm_nonneg A)).trans hAB
  let D : 𝔸 := (1 / 2 : ℝ) • A
  have hd : ‖D‖ ≤ M := by
    change ‖(1 / 2 : ℝ) • A‖ ≤ M
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_of_le_one_left (norm_nonneg A) (by norm_num)).trans ha
  have hhalf : (h / 2) • A = h • D := by
    simp only [D, smul_smul]
    module
  have hA : QuadBound h (exp (h • A)) A (quad A) K := exp_quadBound h A hh ha
  have hB : QuadBound h (exp (h • B)) B (quad B) K := exp_quadBound h B hh hb
  have hD : QuadBound h (exp (h • D)) D (quad D) K := exp_quadBound h D hh hd
  have hE : QuadBound h (exp (h • (A + B))) (A + B) (quad (A + B)) K :=
    exp_quadBound h (A + B) hh ((norm_add_le A B).trans hAB)
  have hLie := (hA.mul hh hK hB).mono hLN
  have hStrang := (hD.mul hh hK hB).mul hh hL (hD.mono hKL)
  have hlin : D + B + D = A + B := by
    simp only [D]
    module
  have hquad : quad D + quad B + D * B + quad D + (D + B) * D = quad (A + B) := by
    simp only [D, quad, pow_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul]
    module
  have hS : QuadBound h (strangStep A B h) (A + B) (quad (A + B)) N := by
    rw [hlin, hquad] at hStrang
    simpa only [strangStep, hhalf] using hStrang
  have hLieQuad : quad A + quad B + A * B = quad (A + B) + lieCoefficient A B := by
    simp only [quad, lieCoefficient, pow_two, add_mul, mul_add, smul_add, smul_sub]
    module
  have hLieEq : lieStep A B h - exp (h • (A + B)) - h ^ 2 • lieCoefficient A B =
      (lieStep A B h - poly h (A + B) (quad A + quad B + A * B)) -
        (exp (h • (A + B)) - poly h (A + B) (quad (A + B))) := by
    simp only [poly, hLieQuad, smul_add]
    abel
  have hStrangEq : strangStep A B h - exp (h • (A + B)) =
      (strangStep A B h - poly h (A + B) (quad (A + B))) -
        (exp (h • (A + B)) - poly h (A + B) (quad (A + B))) := by abel
  constructor
  · rw [hLieEq]
    exact (norm_sub_le _ _).trans
      ((add_le_add hLie.rem_le hE.rem_le).trans (by rw [add_mul]))
  · rw [hStrangEq]
    exact (norm_sub_le _ _).trans
      ((add_le_add hS.rem_le hE.rem_le).trans (by rw [add_mul]))

omit [CompleteSpace 𝔸] in
private lemma norm_lieStep_le (A B : 𝔸) (h : ℝ) :
    ‖lieStep A B h‖ ≤ Real.exp (|h| * (‖A‖ + ‖B‖)) := by
  calc
    ‖lieStep A B h‖ ≤ Real.exp (|h| * ‖A‖) * Real.exp (|h| * ‖B‖) :=
      norm_mul_le_of_bounds (norm_exp_smul_le h A) (norm_exp_smul_le h B)
    _ = _ := by rw [← Real.exp_add, ← mul_add]

omit [CompleteSpace 𝔸] in
private lemma norm_strangStep_le (A B : 𝔸) (h : ℝ) :
    ‖strangStep A B h‖ ≤ Real.exp (|h| * (‖A‖ + ‖B‖)) := by
  have hs := norm_exp_smul_le (h / 2) A
  calc
    ‖strangStep A B h‖ ≤
        Real.exp (|h / 2| * ‖A‖) * Real.exp (|h| * ‖B‖) * Real.exp (|h / 2| * ‖A‖) :=
      norm_mul_le_of_bounds (norm_mul_le_of_bounds hs (norm_exp_smul_le h B)) hs
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

private lemma grid_bound (X Z : 𝔸) (n k : ℕ) {h M T K : ℝ}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (hK : 0 ≤ K) (ht : (n : ℝ) * h ≤ T)
    (hX : ‖X‖ ≤ Real.exp (h * M)) (hZ : ‖exp (h • Z)‖ ≤ Real.exp (h * M))
    (hstep : ‖X - exp (h • Z)‖ ≤ K * h ^ (k + 1)) :
    ‖X ^ n - exp (((n : ℝ) * h) • Z)‖ ≤ (T * K * Real.exp (T * M)) * h ^ k := by
  let Y := exp (h • Z)
  let m := max (max ‖X‖ ‖Y‖) 1
  have hm0 : 0 ≤ m := zero_le_one.trans (le_max_right _ _)
  have hm : m ≤ Real.exp (h * M) :=
    max_le (max_le hX hZ) (Real.one_le_exp (mul_nonneg hh hM))
  have hn : m ^ n ≤ Real.exp (T * M) := by
    calc
      m ^ n ≤ Real.exp (h * M) ^ n := pow_le_pow_left₀ hm0 hm n
      _ = Real.exp ((n : ℝ) * (h * M)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht hM)
  rw [← exp_grid_pow Z h n]
  calc
    ‖X ^ n - Y ^ n‖ ≤ (n : ℝ) * ‖X - Y‖ * m ^ n := norm_pow_sub_pow_le X Y n
    _ ≤ (n : ℝ) * (K * h ^ (k + 1)) * Real.exp (T * M) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hstep (by positivity)) hn
        (pow_nonneg hm0 _) (by positivity)
    _ = ((n : ℝ) * h) * (K * Real.exp (T * M) * h ^ k) := by rw [pow_succ]; ring
    _ ≤ T * (K * Real.exp (T * M) * h ^ k) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

/-- For `M ≥ 0` and `T > 0`, one constant `C > 0` depending only on `M` and `T`
bounds the Lie grid error by `C * h` and the Strang grid error by `C * h ^ 2`,
both relative to `exp (((n : ℝ) * h) • (A + B))`. This holds whenever
`‖A‖ + ‖B‖ ≤ M`, `0 < h ≤ 1`, and `n * h ≤ T`, including `n = 0`. -/
theorem grid_errors (M T : ℝ) (hM : 0 ≤ M) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B : 𝔸) (h : ℝ) (n : ℕ),
      ‖A‖ + ‖B‖ ≤ M → 0 < h → h ≤ 1 → (n : ℝ) * h ≤ T →
      ‖lieStep A B h ^ n - exp (((n : ℝ) * h) • (A + B))‖ ≤ C * h ∧
        ‖strangStep A B h ^ n - exp (((n : ℝ) * h) • (A + B))‖ ≤ C * h ^ 2 := by
  obtain ⟨C, hC, hlocal⟩ := local_errors (𝔸 := 𝔸) M hM
  let K := C + M ^ 2
  have hCK : C ≤ K := le_add_of_nonneg_right (sq_nonneg _)
  have hK : 0 < K := hC.trans_le hCK
  refine ⟨T * K * Real.exp (T * M), by positivity, ?_⟩
  intro A B h n hAB hh hh1 ht
  have ha : ‖A‖ ≤ M := (le_add_of_nonneg_right (norm_nonneg B)).trans hAB
  have hb : ‖B‖ ≤ M := (le_add_of_nonneg_left (norm_nonneg A)).trans hAB
  have hcoef : ‖lieCoefficient A B‖ ≤ M ^ 2 := by
    rw [lieCoefficient, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      (1 / 2 : ℝ) * ‖A * B - B * A‖ ≤ (1 / 2 : ℝ) * (M * M + M * M) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (norm_mul_le_of_bounds ha hb) (norm_mul_le_of_bounds hb ha)))
          (by norm_num)
      _ = _ := by ring
  obtain ⟨hl, hs⟩ := hlocal A B h hAB (by rwa [abs_of_pos hh])
  rw [abs_of_pos hh] at hl hs
  have hcub : h ^ 3 ≤ h ^ 2 := by
    calc
      h ^ 3 = h ^ 2 * h := pow_succ _ 2
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hh1
  let E := exp (h • (A + B))
  have hstep : ‖lieStep A B h - E‖ ≤ K * h ^ 2 := by
    have hc : ‖h ^ 2 • lieCoefficient A B‖ ≤ h ^ 2 * M ^ 2 := by
      simpa only [abs_of_pos hh] using norm_smul_pow_le h 2 hcoef
    have htri := norm_add_le (lieStep A B h - E - h ^ 2 • lieCoefficient A B)
      (h ^ 2 • lieCoefficient A B)
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add (hl.trans (mul_le_mul_of_nonneg_left hcub hC.le)) hc).trans
      (by unfold K; exact le_of_eq (by ring)))
  have hexp : ‖E‖ ≤ Real.exp (h * M) := by
    refine (norm_exp_smul_le h (A + B)).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left ((norm_add_le A B).trans hAB) hh.le
  have hstable {X : 𝔸} (hx : ‖X‖ ≤ Real.exp (|h| * (‖A‖ + ‖B‖))) :
      ‖X‖ ≤ Real.exp (h * M) := by
    refine hx.trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left hAB hh.le
  constructor
  · simpa only [pow_one] using grid_bound (lieStep A B h) (A + B) n 1 hh.le hM hK.le ht
      (hstable (norm_lieStep_le A B h)) hexp hstep
  · exact grid_bound (strangStep A B h) (A + B) n 2 hh.le hM hK.le ht
      (hstable (norm_strangStep_le A B h)) hexp
      (hs.trans (mul_le_mul_of_nonneg_right hCK (by positivity)))

end BanachAlgebra

section Matrices

open scoped Matrix Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On a state not killed by the commutator, the quadratic Lie error term is
nonzero for every nonzero step. This is a statement about the leading term,
not the full error at an isolated step. -/
theorem matrix_lie_term_mulVec_ne_zero (A B : Matrix ι ι ℝ) (u : ι → ℝ) {h : ℝ}
    (hh : h ≠ 0) (hu : (A * B - B * A) *ᵥ u ≠ 0) :
    (h ^ 2 • lieCoefficient A B) *ᵥ u ≠ 0 := by
  rw [lieCoefficient, smul_smul, Matrix.smul_mulVec]
  exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ hh) (by norm_num)) hu

variable [Nonempty ι]

/-- For real square matrices of a nonempty finite size, use the operator norm induced
by the vector sup norm. For `M ≥ 0` there is one `C > 0` such that, uniformly over
`‖A‖ + ‖B‖ ≤ M` and `|h| ≤ 1`, the local Lie error after subtracting
`h ^ 2 • lieCoefficient A B` and the uncorrected local Strang error each have norm at most
`C * |h| ^ 3`, relative to the exact step `exp (h • (A + B))`. -/
theorem matrix_local_errors (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B : Matrix ι ι ℝ) (h : ℝ), ‖A‖ + ‖B‖ ≤ M → |h| ≤ 1 →
      ‖lieStep A B h - exp (h • (A + B)) - h ^ 2 • lieCoefficient A B‖ ≤ C * |h| ^ 3 ∧
        ‖strangStep A B h - exp (h • (A + B))‖ ≤ C * |h| ^ 3 :=
  local_errors (𝔸 := Matrix ι ι ℝ) M hM

/-- For real square matrices of a nonempty finite size in the induced sup operator norm,
one `C > 0` for `M ≥ 0` and `T > 0` bounds the Lie grid error by `C * h` and the Strang grid
error by `C * h ^ 2`, relative to `exp (((n : ℝ) * h) • (A + B))`, under the conditions
`‖A‖ + ‖B‖ ≤ M`, `0 < h ≤ 1`, and `n * h ≤ T`. -/
theorem matrix_grid_errors (M T : ℝ) (hM : 0 ≤ M) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B : Matrix ι ι ℝ) (h : ℝ) (n : ℕ),
      ‖A‖ + ‖B‖ ≤ M → 0 < h → h ≤ 1 → (n : ℝ) * h ≤ T →
      ‖lieStep A B h ^ n - exp (((n : ℝ) * h) • (A + B))‖ ≤ C * h ∧
        ‖strangStep A B h ^ n - exp (((n : ℝ) * h) • (A + B))‖ ≤ C * h ^ 2 :=
  grid_errors (𝔸 := Matrix ι ι ℝ) M T hM hT

end Matrices

end MathlibExt.Analysis.Normed.Algebra.OperatorSplittingError

end
