/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.CompartmentalHamiltonian
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Hamiltonian four-species Lotka–Volterra chain

Coordinates are numbered from zero, starting with the apex predator. We use the coordinate
Jacobi identity for the Poisson matrix and the complex characteristic determinant for the
spectrum, including at equilibria on extinction hyperplanes. The discriminant condition in
`hamiltonian_elliptic` is essential when the parameters have mixed signs.

## References

* [H. Christodoulidi, T. E. Kouloukas, L. B. Drossos and T. Bountis,
  *Integrable and Chaotic 4-Dimensional Lotka–Volterra Models and Population Sustainability*
  (§2, (4)–(8); §3, proof of Proposition 1,
  (9)–(10))][christodoulidi2026lotka] (not read; unverified)
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.FourSpeciesChain

open Domains.Biology.Epidemiology.CompartmentalHamiltonian
open MetaMathlibExt (partialDeriv)

/-- A state, interaction weights, or vector of intrinsic growth rates in trophic order. -/
abbrev State := Fin 4 → ℝ

/-- The normalized interaction coefficient: a species benefits from each lower trophic level. -/
def interaction (i j : Fin 4) : ℝ := if i < j then 1 else if j < i then -1 else 0

/-- Per capita growth in the normalized coordinates. -/
def growth (r x : State) (i : Fin 4) : ℝ := (∑ j, interaction i j * x j) + r i

/-- The normalized vector field, with intrinsic rates `r`. -/
def field (r x : State) : State := x * growth r x

/-- Multiplication by the interaction weights takes the weighted vector field to `field` at
the rescaled state, even for zero weights. This identity is derived here by associativity. -/
theorem rescale (a r x : State) : a * (x * growth r (a * x)) = field r (a * x) := by
  rw [field, mul_assoc]

/-- A species absent at `s` stays absent along a solution of the weighted system on `[s,t]`.
This invariance is derived here from Grönwall's inequality. -/
theorem extinction {a r : State} {x : ℝ → State} {s t : ℝ} {i : Fin 4} (hst : s ≤ t)
    (hx : ∀ u ∈ Set.Icc s t, HasDerivAt x (x u * growth r (a * x u)) u)
    (hi : x s i = 0) : x t i = 0 := by
  have hc : ContinuousOn x (Set.Icc s t) := fun u hu => (hx u hu).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun u => growth r (a * x u) i) (Set.Icc s t) := by
    unfold growth
    exact (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
      ((continuous_apply j).comp_continuousOn (continuousOn_const.mul hc))).add continuousOn_const
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
    (f := fun u => x u i) (f' := fun u => x u i * growth r (a * x u) i)
    ((continuous_apply i).comp_continuousOn hc)
    (fun u hu => (hasDerivAt_pi.mp (hx u (Set.Ico_subset_Icc_self hu)) i).hasDerivWithinAt)
    hi _ t ⟨hst, le_rfl⟩
  intro u hu
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hK u (Set.Ico_subset_Icc_self hu)) (norm_nonneg _)

/-- The coefficients of the logarithmic terms, obtained by inverting the interaction matrix. -/
def k (r : State) : State :=
  ![-r 1 + r 2 - r 3, r 0 - r 2 + r 3, -r 0 + r 1 - r 3, r 0 - r 1 + r 2]

/-- The sum of pair products. -/
def alpha (y : State) : ℝ :=
  y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 1 * y 2 + y 1 * y 3 + y 2 * y 3

/-- The product of all four entries. -/
def beta (y : State) : ℝ := y 0 * y 1 * y 2 * y 3

/-- The matrix of fundamental log-canonical brackets. -/
def tensor (x : State) (i j : Fin 4) : ℝ := interaction i j * x i * x j

/-- Hamiltonian on the positive orthant, with Lean's total logarithm elsewhere. -/
def energy (r x : State) : ℝ := ∑ i, (x i + k r i * Real.log (x i))

private theorem skew (i j : Fin 4) : interaction i j = -interaction j i := by
  rcases lt_trichotomy i j with h | h | h
  · simp [interaction, h, h.not_gt]
  · simp [interaction, h]
  · simp [interaction, h, h.not_gt]

private theorem axis (x : State) (i j : Fin 4) :
    HasDerivAt (fun t : ℝ => (x + t • (Pi.single j 1 : State)) i) (if i = j then 1 else 0) 0 := by
  simpa [Pi.single_apply] using
    (((hasDerivAt_id (𝕜 := ℝ) 0).mul_const ((Pi.single j 1 : State) i)).const_add (x i))

private theorem tensor_poisson : IsPoisson 4 tensor := by
  refine ⟨fun x i j => ?_, fun x i j l => ?_⟩
  · unfold tensor
    rw [skew i j]
    ring
  have entry (m n p : Fin 4) : partialDeriv (fun y => tensor y m n) p x =
      interaction m n * ((if m = p then x n else 0) + (if n = p then x m else 0)) := by
    unfold partialDeriv tensor
    rw [(((axis x m p).const_mul (interaction m n)).fun_mul (axis x n p)).deriv]
    simp [ite_mul, mul_ite, mul_add]
  simp only [entry, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Fintype.sum_ite_eq]
  unfold tensor
  rw [skew j i, skew l j, skew i l]
  ring

private theorem flow (r x : State) (hx : ∀ i, 0 < x i) (i : Fin 4) :
    poissonBracket 4 tensor (fun y => y i) (energy r) x = field r x i := by
  have dh (j : Fin 4) : partialDeriv (energy r) j x = 1 + k r j / x j := by
    have h (m : Fin 4) : HasDerivAt (fun t : ℝ =>
        (x + t • (Pi.single j 1 : State)) m +
          k r m * Real.log ((x + t • (Pi.single j 1 : State)) m))
        (if m = j then 1 + k r m / x m else 0) 0 := by
      have hd := axis x m j
      convert hd.fun_add ((hd.log (by simpa using (hx m).ne')).const_mul (k r m)) using 1
      by_cases he : m = j <;> simp [he, div_eq_mul_inv]
    unfold partialDeriv energy
    rw [(HasDerivAt.fun_sum (u := Finset.univ) (fun m _ => h m)).deriv, Fintype.sum_ite_eq']
  have dc (j : Fin 4) : partialDeriv (fun y => y i) j x = if i = j then 1 else 0 :=
    (axis x i j).deriv
  have term (j : Fin 4) : tensor x i j * (1 + k r j / x j) =
      x i * (interaction i j * x j + interaction i j * k r j) := by
    have := (hx j).ne'
    unfold tensor
    field_simp
  have hinv : ∑ j, interaction i j * k r j = r i := by
    fin_cases i <;> simp +decide [Fin.sum_univ_four, interaction, k] <;> ring
  simp only [poissonBracket, dc, dh, ite_mul, zero_mul, one_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Fintype.sum_ite_eq, term, ← Finset.mul_sum, Finset.sum_add_distrib,
    hinv, field, Pi.mul_apply, growth]

/-- Characteristic determinant of the actual Jacobian of `field`, evaluated over `ℂ`. -/
def characteristic (r x : State) (z : ℂ) : ℂ :=
  (Matrix.of fun i j : Fin 4 => (if i = j then z else 0) -
    (partialDeriv (fun y => field r y i) j x : ℂ)).det

/-- An equilibrium is elliptic if every complex eigenvalue is nonzero and purely imaginary. -/
def Elliptic (r x : State) : Prop :=
  field r x = 0 ∧ ∀ z : ℂ, characteristic r x z = 0 → z ≠ 0 ∧ z.re = 0

private theorem jacobian (r x : State) (i j : Fin 4) :
    partialDeriv (fun y => field r y i) j x =
      (if i = j then growth r x i else 0) + x i * interaction i j := by
  have hg : HasDerivAt (fun t : ℝ => growth r (x + t • (Pi.single j 1 : State)) i)
      (interaction i j) 0 := by
    have h (m : Fin 4) := (axis x m j).const_mul (interaction i m)
    simpa [growth, mul_ite] using
      ((HasDerivAt.fun_sum (u := Finset.univ) (fun m _ => h m)).add_const (r i))
  simpa [partialDeriv, field, ite_mul] using ((axis x i j).fun_mul hg).deriv

private theorem stationary (r : State) : growth r (-k r) = 0 := by
  funext i
  fin_cases i <;> simp +decide [growth, Fin.sum_univ_four, interaction, k] <;> ring

private theorem unique_elliptic {r x : State} (h : Elliptic r x) : x = -k r := by
  have hg (i : Fin 4) : growth r x i = 0 := by
    have hi : x i * growth r x i = 0 := congrFun h.1 i
    rcases mul_eq_zero.mp hi with hzero | hz
    · have he : characteristic r x (growth r x i) = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero i
        intro j
        simp [jacobian, hzero, apply_ite Complex.ofReal]
      obtain ⟨hne, hre⟩ := h.2 _ he
      exact (hne (Complex.ofReal_eq_zero.mpr hre)).elim
    · exact hz
  have hg' := And.intro (hg 0) (And.intro (hg 1) (And.intro (hg 2) (hg 3)))
  simp +decide [growth, Fin.sum_univ_four, interaction] at hg'
  funext i
  fin_cases i <;> simp [k] <;> linarith

/-- At `-k r` the characteristic determinant is `z⁴ + αz² + β`, where `α` is the sum of
pair products of the entries of `k r` and `β` is their product.

Source: [H. Christodoulidi, T. E. Kouloukas, L. B. Drossos and T. Bountis,
*Integrable and Chaotic 4-Dimensional Lotka–Volterra Models and Population Sustainability*
(§3, proof of Proposition 1, (9))][christodoulidi2026lotka] (not read; unverified) -/
theorem characteristic_eq (r : State) (z : ℂ) :
    characteristic r (-k r) z = z ^ 4 + alpha (k r) * z ^ 2 + beta (k r) := by
  unfold characteristic
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp +decide [Matrix.det_fin_three, Matrix.submatrix_apply, jacobian, stationary, interaction,
    Fin.succAbove, alpha, beta]
  ring

private theorem quartic (a b : ℝ) :
    (∀ z : ℂ, z ^ 4 + a * z ^ 2 + b = 0 → z ≠ 0 ∧ z.re = 0) ↔
      0 < a ∧ 0 < b ∧ 4 * b ≤ a ^ 2 := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((a : ℂ) ^ 2 - 4 * b) (n := 2) (by decide)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((-a + d) / 2) (n := 2) (by decide)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((-a - d) / 2) (n := 2) (by decide)
    have hs : z ^ 2 + w ^ 2 = -(a : ℂ) := by rw [hz, hw]; ring
    have hp : z ^ 2 * w ^ 2 = (b : ℂ) := by
      rw [hz, hw]
      linear_combination -hd / 4
    obtain ⟨hz0, hzr⟩ := h z (by rw [← hp, neg_eq_iff_eq_neg.mp hs.symm]; ring)
    obtain ⟨hw0, hwr⟩ := h w (by rw [← hp, neg_eq_iff_eq_neg.mp hs.symm]; ring)
    have hzi : z.im ≠ 0 := fun he => hz0 (Complex.ext hzr he)
    have hwi : w.im ≠ 0 := fun he => hw0 (Complex.ext hwr he)
    have ha := congrArg Complex.re hs
    have hb := congrArg Complex.re hp
    simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.mul_im, hzr, hwr,
      Complex.neg_re, Complex.ofReal_re] at ha hb
    have aa : a = z.im ^ 2 + w.im ^ 2 := by linarith
    have bb : b = z.im ^ 2 * w.im ^ 2 := by linarith
    rw [aa, bb]
    exact ⟨by positivity, by positivity, by nlinarith [sq_nonneg (z.im ^ 2 - w.im ^ 2)]⟩
  · rintro ⟨ha, hb, hd⟩ z hz
    have hn : z ≠ 0 := by rintro rfl; simp [hb.ne'] at hz
    refine ⟨hn, ?_⟩
    let d := Real.sqrt (a ^ 2 - 4 * b)
    have hs : d ^ 2 = a ^ 2 - 4 * b := Real.sq_sqrt (by linarith)
    have hc : (d : ℂ) ^ 2 = (a : ℂ) ^ 2 - 4 * b := by exact_mod_cast hs
    have hf : (2 * z ^ 2 + a + d) * (2 * z ^ 2 + a - d) = 0 := by
      linear_combination 4 * hz - hc
    have him : z.im ≠ 0 := by
      intro h
      have hr := congrArg Complex.re hz
      rw [show z ^ 4 = z ^ 2 * z ^ 2 by ring] at hr
      simp [pow_two, h] at hr
      nlinarith [mul_nonneg ha.le (sq_nonneg z.re), sq_nonneg (z.re ^ 2)]
    rcases mul_eq_zero.mp hf with h | h <;>
      have hi := congrArg Complex.im h <;>
      simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero, sub_zero, Complex.sub_im] at hi <;>
      exact (mul_eq_zero.mp (show z.re * z.im = 0 by linarith)).resolve_right him

private theorem criterion (r : State) : Elliptic r (-k r) ↔
    0 < alpha (k r) ∧ 0 < beta (k r) ∧ 4 * beta (k r) ≤ alpha (k r) ^ 2 := by
  simp only [Elliptic, field, stationary, mul_zero, true_and, characteristic_eq, quartic]

private theorem negative_parameters {y : State} (h : ∀ i, y i < 0) :
    0 < alpha y ∧ 0 < beta y ∧ 4 * beta y ≤ alpha y ^ 2 := by
  have h01 := mul_pos_of_neg_of_neg (h 0) (h 1)
  have h23 := mul_pos_of_neg_of_neg (h 2) (h 3)
  have hlo : y 0 * y 1 + y 2 * y 3 < alpha y := by
    unfold alpha
    linarith [mul_pos_of_neg_of_neg (h 0) (h 2), mul_pos_of_neg_of_neg (h 0) (h 3),
      mul_pos_of_neg_of_neg (h 1) (h 2), mul_pos_of_neg_of_neg (h 1) (h 3)]
  unfold beta
  rw [mul_assoc (y 0 * y 1)]
  refine ⟨lt_trans (add_pos h01 h23) hlo, mul_pos h01 h23, ?_⟩
  exact le_trans (by nlinarith [sq_nonneg (y 0 * y 1 - y 2 * y 3)])
    (pow_le_pow_left₀ (add_pos h01 h23).le hlo.le 2)

private theorem simple {r : State} (hb : 0 < beta (k r))
    (hd : 4 * beta (k r) < alpha (k r) ^ 2) (z : ℂ)
    (hz : characteristic r (-k r) z = 0) : deriv (characteristic r (-k r)) z ≠ 0 := by
  rw [characteristic_eq] at hz
  have hn : z ≠ 0 := by rintro rfl; simp [hb.ne'] at hz
  have hf : 2 * z ^ 2 + (alpha (k r) : ℂ) ≠ 0 := by
    intro he
    have heq : (alpha (k r) : ℂ) ^ 2 = 4 * beta (k r) := by
      linear_combination (2 * z ^ 2 + (alpha (k r) : ℂ)) * he - 4 * hz
    exact hd.ne' (by exact_mod_cast heq)
  rw [show characteristic r (-k r) = _ from funext (characteristic_eq r)]
  have h := (((hasDerivAt_id' z).pow 4).fun_add
    (((hasDerivAt_id' z).pow 2).const_mul (alpha (k r) : ℂ))).add_const (beta (k r) : ℂ)
  simp only [Pi.pow_apply] at h
  rw [h.deriv]
  convert mul_ne_zero (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hn) hf using 1
  norm_num
  ring

/-- **Hamiltonian structure and elliptic equilibrium of the four-species chain.** The
log-canonical tensor is Poisson, and bracketing each coordinate with `energy r` gives the
normalized vector field on the open positive orthant. For arbitrary real rates, `-k r` is an
equilibrium. An equilibrium anywhere in real state space is elliptic exactly when it is this
point and the pair sum and product are positive with nonnegative discriminant. In the elliptic
case a positive discriminant gives simple roots (nonvanishing derivative). The point is in the
open positive orthant iff every entry of `k r` is negative, and is then elliptic.

The source credit covers the model, bracket and Hamiltonian in §2 and the equilibrium and
characteristic polynomial in §3. The equivalence for arbitrary signs is derived here and
corrects Proposition 1: positivity of `α` and `β` alone does not suffice when the entries of
`k r` have mixed signs. The additional condition `4β ≤ α²` and the simple-root conclusion
for `4β < α²` both follow here from the quartic.

Source: [H. Christodoulidi, T. E. Kouloukas, L. B. Drossos and T. Bountis,
*Integrable and Chaotic 4-Dimensional Lotka–Volterra Models and Population Sustainability*
(§2, (4)–(8); §3, proof of Proposition 1,
(9)–(10))][christodoulidi2026lotka] (not read; unverified) -/
theorem hamiltonian_elliptic (r : State) :
    IsPoisson 4 tensor ∧
    (∀ x : State, (∀ i, 0 < x i) → ∀ i,
      poissonBracket 4 tensor (fun y => y i) (energy r) x = field r x i) ∧
    field r (-k r) = 0 ∧
    (∀ x, Elliptic r x ↔ x = -k r ∧ 0 < alpha (k r) ∧ 0 < beta (k r) ∧
      4 * beta (k r) ≤ alpha (k r) ^ 2) ∧
    (Elliptic r (-k r) → 4 * beta (k r) < alpha (k r) ^ 2 →
      ∀ z, characteristic r (-k r) z = 0 → deriv (characteristic r (-k r)) z ≠ 0) ∧
    ((∀ i, 0 < (-k r) i) ↔ ∀ i, k r i < 0) ∧
    ((∀ i, 0 < (-k r) i) → Elliptic r (-k r)) := by
  have hpos : (∀ i, 0 < (-k r) i) ↔ ∀ i, k r i < 0 := by simp
  refine ⟨tensor_poisson, flow r, by simp [field, stationary], ?_,
    fun h => simple ((criterion r).mp h).2.1, hpos,
    fun h => (criterion r).mpr (negative_parameters (hpos.mp h))⟩
  intro x
  constructor
  · intro h
    obtain rfl := unique_elliptic h
    exact ⟨rfl, (criterion r).mp h⟩
  · rintro ⟨rfl, h⟩
    exact (criterion r).mpr h

end Domains.Biology.Dynamics.FourSpeciesChain
