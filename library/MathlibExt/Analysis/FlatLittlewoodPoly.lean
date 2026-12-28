/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Analysis/FlatLittlewoodPoly.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), module `LeanEval.Analysis.FlatLittlewoodPoly`, problem
`annals_flat_littlewood_poly` (manifest `manifests/problems/annals_flat_littlewood_poly.toml`,
rev 1, submitters Katerina Hristova, Kevin Buzzard, Bhavik Mehta, status active), whose statement
is taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
`AnnalsChallenge/AnnalsOfMathematics/2020-192-3-FlatLittlewoodPoly.lean`. Source: P. Balister,
B. Bollobás, R. Morris, J. Sahasrabudhe, and M. Tiba, `Flat Littlewood polynomials exist`, Annals
of Math, 192 (3) 2020.

Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except
in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License. lean-eval ships no `NOTICE` file.

Attribution and modification notice (Apache License 2.0, Section 4): the adapted portions are
`IsLittlewoodPolynomial` and the statement and docstring of `theorem_1_1`. ATLAS converted the
`@[eval_problem]` theorem into a Batteries `theorem_wanted`, replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules and placed the declarations in
the `MathlibExt.Analysis.FlatLittlewoodPolyWanted` namespace, recording the theorem as a wanted
statement. ATLAS subsequently moved the declarations to this module and supplied the proof.
Mathematical statements are unchanged.
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Norm
import MathlibExt.Analysis.FlatLittlewood.Cosine
import MathlibExt.Analysis.FlatLittlewood.OddSine
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Flat Littlewood polynomials exist

We prove the main result of P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe and M. Tiba,
*Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020), 977–1004: for every $n \ge 2$ some
polynomial of degree $n$ with all coefficients $\pm 1$ has modulus between $\delta\sqrt n$ and
$\Delta\sqrt n$ on the unit circle, for absolute constants $\Delta > \delta > 0$.

The proof uses these modules:

* `MathlibExt.Analysis.FlatLittlewood.Defs`: the frequency sets and the bad families of
  intervals;
* `MathlibExt.Analysis.FlatLittlewood.RudinShapiro`: Rudin–Shapiro polynomials and Shapiro's
  bound;
* `MathlibExt.Analysis.Calculus.DividedDifference`: the divided-difference mean value theorem;
* `MathlibExt.Analysis.FlatLittlewood.Cosine.Analytic`,
  `MathlibExt.Analysis.FlatLittlewood.Cosine.Runs` and `MathlibExt.Analysis.FlatLittlewood.Cosine`:
  the cosine part, `exists_cosine_part`;
* `MathlibExt.Combinatorics.Discrepancy.Counting`,
  `MathlibExt.Combinatorics.Discrepancy.PartialColoring`,
  `MathlibExt.Combinatorics.Discrepancy.FullColoring` and
  `MathlibExt.Combinatorics.Discrepancy.LinearDiscrepancy`: linear discrepancy with weights;
* `MathlibExt.Analysis.FlatLittlewood.SineKernel`,
  `MathlibExt.Analysis.FlatLittlewood.OddSine.KernelSum`,
  `MathlibExt.Analysis.FlatLittlewood.OddSine.Taylor`,
  `MathlibExt.Analysis.FlatLittlewood.OddSine.Coloring` and
  `MathlibExt.Analysis.FlatLittlewood.OddSine`: the odd sine part, `exists_odd_sine_part`.

This file assembles the polynomial from the two parts, following Section 2 and the final proof of
the paper.

* For a large half-degree $m$ the Laurent polynomial
  $\sum_{k=-2m}^{2m} \varepsilon_k e^{ik\theta} = (1 + 2c(\theta)) + 2i(s_e(\theta) + s_o(\theta))$
  is built from the cosine part and the odd sine part. Its modulus is at most a constant times
  $\sqrt m$, and at least a constant times $\sqrt m$: after reflecting $\theta$ into
  $[0, \pi/2]$, either $|c(\theta)|$ is large or $\theta$ lies in the bad family, where
  $|s_o(\theta)| \ge 7\sqrt m > 6\sqrt m \ge |s_e(\theta)|$.
* Multiplying by $z^{2m}$ gives a Littlewood polynomial of degree $4m$; appending at most three
  terms $z^k$ reaches every large degree.
* For each small degree $d \ge 2$ the polynomial $1 - z - \dots - z^d$ has no zero on the unit
  circle, so its modulus there has a positive minimum.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewoodPolyWanted

namespace FlatLittlewoodPoly

open scoped Polynomial

/-- **Littlewood polynomials.** A polynomial $P$ over a ring $F$, of degree $n$ (with the zero
polynomial taken to have degree $0$), is a Littlewood polynomial if each of its coefficients of
$X^0, X^1, \ldots, X^n$ is $1$ or $-1$. -/
def IsLittlewoodPolynomial {F : Type*} [Ring F] (P : F[X]) : Prop :=
  ∀ i ≤ P.natDegree, P.coeff i = 1 ∨ P.coeff i = -1

end FlatLittlewoodPoly

end MathlibExt.Analysis.FlatLittlewoodPolyWanted

namespace MathlibExt.Analysis.FlatLittlewood

open Real Finset
open scoped Polynomial

/-! ### Polynomials with prescribed sign coefficients -/

/-- The polynomial $\sum_{j \le d} f(j) X^j$. -/
private noncomputable def signPoly (d : ℕ) (f : ℕ → ℤ) : ℂ[X] :=
  ∑ j ∈ range (d + 1), Polynomial.C (f j : ℂ) * Polynomial.X ^ j

private lemma signPoly_coeff (d : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    (signPoly d f).coeff i = if i < d + 1 then (f i : ℂ) else 0 := by
  simp only [signPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

private lemma signPoly_natDegree (d : ℕ) (f : ℕ → ℤ) (hf : f d ≠ 0) :
    (signPoly d f).natDegree = d := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [signPoly_coeff]
    simp only [show ¬N < d + 1 by omega, ↓reduceIte]
  · rw [signPoly_coeff]
    simp only [show d < d + 1 by omega, ↓reduceIte]
    exact_mod_cast hf

private lemma signPoly_coeff_sign (d : ℕ) (f : ℕ → ℤ) (hf : ∀ j ≤ d, f j = 1 ∨ f j = -1) :
    ∀ i ≤ (signPoly d f).natDegree,
      (signPoly d f).coeff i = 1 ∨ (signPoly d f).coeff i = -1 := by
  intro i hi
  rw [signPoly_natDegree d f (by rcases hf d le_rfl with h | h <;> simp [h])] at hi
  rw [signPoly_coeff]
  simp only [show i < d + 1 by omega, ↓reduceIte]
  rcases hf i hi with h | h <;> simp [h]

private lemma signPoly_eval (d : ℕ) (f : ℕ → ℤ) (z : ℂ) :
    (signPoly d f).eval z = ∑ j ∈ range (d + 1), (f j : ℂ) * z ^ j := by
  simp [signPoly, Polynomial.eval_finsetSum]

/-! ### Small degrees: the polynomial $1 - z - \dots - z^d$ -/

/-- The signs of $1 - z - \dots - z^d$. -/
private def headSign (j : ℕ) : ℤ := if j = 0 then 1 else -1

private lemma headSign_sign (j : ℕ) : headSign j = 1 ∨ headSign j = -1 := by
  unfold headSign
  split_ifs <;> simp

private lemma headSign_sum (d : ℕ) (z : ℂ) :
    ∑ j ∈ range (d + 1), (headSign j : ℂ) * z ^ j = 2 - ∑ j ∈ range (d + 1), z ^ j := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [headSign, Nat.add_one_ne_zero, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul,
    Finset.sum_neg_distrib, pow_zero, one_mul]
  ring

private lemma headSign_ne_zero {d : ℕ} (hd : d ≠ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ j ∈ range (d + 1), (headSign j : ℂ) * z ^ j ≠ 0 := by
  rw [headSign_sum]
  intro h
  have hS : ∑ j ∈ range (d + 1), z ^ j = 2 := by linear_combination -h
  have hgeom := geom_sum_mul_neg z (d + 1)
  rw [hS] at hgeom
  have hpow : z ^ (d + 1) = 2 * z - 1 := by linear_combination hgeom
  have hn : ‖2 * z - 1‖ = 1 := by rw [← hpow, norm_pow, hz, one_pow]
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    linarith
  have h2 : (2 * z - 1).re * (2 * z - 1).re + (2 * z - 1).im * (2 * z - 1).im = 1 := by
    have := Complex.sq_norm (2 * z - 1)
    rw [hn, Complex.normSq_apply] at this
    linarith
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.re_ofNat, Complex.im_ofNat] at h2
  have hre : z.re = 1 := by nlinarith
  have him2 : z.im ^ 2 = 0 := by nlinarith
  have him : z.im = 0 := pow_eq_zero_iff two_ne_zero |>.mp him2
  have hz1 : z = 1 := Complex.ext (by simp [hre]) (by simp [him])
  rw [hz1] at hS
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hS
  have : d + 1 = 2 := by exact_mod_cast hS
  omega

private lemma headSign_lower {d : ℕ} (hd : d ≠ 1) :
    ∃ c > 0, ∀ z : ℂ, ‖z‖ = 1 → c ≤ ‖∑ j ∈ range (d + 1), (headSign j : ℂ) * z ^ j‖ := by
  have hK : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hcont : ContinuousOn (fun z : ℂ => ‖∑ j ∈ range (d + 1), (headSign j : ℂ) * z ^ j‖)
      (Metric.sphere 0 1) := Continuous.continuousOn (by fun_prop)
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hcont
  refine ⟨_, norm_pos_iff.mpr (headSign_ne_zero hd (by simpa using hz₀)), fun z hz => ?_⟩
  exact isMinOn_iff.mp hmin z (by simpa using hz)

private lemma headSign_norm_le (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖∑ j ∈ range (n + 1), (headSign j : ℂ) * z ^ j‖ ≤ n + 1 := by
  calc _ ≤ ∑ j ∈ range (n + 1), ‖(headSign j : ℂ) * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range (n + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_pow]
        have hh : ‖(headSign j : ℂ)‖ = 1 := by rcases headSign_sign j with h | h <;> simp [h]
        rw [hh, one_mul]
        exact pow_le_one₀ (norm_nonneg _) hz
    _ = n + 1 := by simp

private lemma small_lower (D : ℕ) : ∃ δ > 0, ∀ d, d ≠ 1 → d < D → ∀ z : ℂ, ‖z‖ = 1 →
    δ * √d ≤ ‖∑ j ∈ range (d + 1), (headSign j : ℂ) * z ^ j‖ := by
  induction D with
  | zero => exact ⟨1, one_pos, fun d _ h => absurd h (Nat.not_lt_zero d)⟩
  | succ D ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases hD : 2 ≤ D
    · obtain ⟨c, hc, hcz⟩ := headSign_lower (by omega : D ≠ 1)
      have hsD : 0 < √(D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < D))
      refine ⟨min δ (c / √D), lt_min hδ (div_pos hc hsD), fun d hd hdD z hz => ?_⟩
      by_cases hlt : d < D
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
          (h d hd hlt z hz)
      · have heq : d = D := by omega
        rw [heq]
        calc min δ (c / √D) * √D ≤ c / √D * √D :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
          _ = c := div_mul_cancel₀ c hsD.ne'
          _ ≤ _ := hcz z hz
    · refine ⟨δ, hδ, fun d hd hdD z hz => ?_⟩
      by_cases hlt : d < D
      · exact h d hd hlt z hz
      · have hd0 : d = 0 := by omega
        subst hd0
        simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
        exact norm_nonneg _

/-! ### Large degrees: the centered Laurent polynomial -/

/-- Splitting a sum over $[0, 2n]$ around its center $n$. -/
private lemma sum_range_center {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ j ∈ range (2 * n + 1), g j = g n + ∑ k ∈ Icc 1 n, (g (n + k) + g (n - k)) := by
  rw [show 2 * n + 1 = (n + 1) + n by ring, Finset.sum_range_add, Finset.sum_range_succ,
    ← Finset.sum_range_reflect g n, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Finset.sum_add_distrib, Nat.add_sub_cancel]
  have e1 : ∀ k, n + (1 + k) = n + 1 + k := fun k => by ring
  have e2 : ∀ k, n - (1 + k) = n - 1 - k := fun k => by omega
  simp only [e1, e2]
  abel

/-- The sign of the coefficient of $X^j$, for a polynomial centered at $X^n$ with signs $a_k$ on
$X^{n+k}$ and $b_k$ on $X^{n-k}$. -/
private def centeredSign (n : ℕ) (a b : ℕ → ℤ) (j : ℕ) : ℤ :=
  if j = n then 1 else if n < j then a (j - n) else b (n - j)

/-- The Laurent polynomial $1 + \sum_{k=1}^{n} (a_k e^{ik\theta} + b_k e^{-ik\theta})$. -/
private noncomputable def laurent (n : ℕ) (a b : ℕ → ℤ) (θ : ℝ) : ℂ :=
  1 + ∑ k ∈ Icc 1 n, (((a k : ℝ) : ℂ) * Complex.exp (↑((k : ℝ) * θ) * Complex.I) +
    ((b k : ℝ) : ℂ) * Complex.exp (↑(-((k : ℝ) * θ)) * Complex.I))

private lemma norm_centered (n : ℕ) (a b : ℕ → ℤ) (θ : ℝ) :
    ‖∑ j ∈ range (2 * n + 1), (centeredSign n a b j : ℂ) * Complex.exp (θ * Complex.I) ^ j‖ =
      ‖laurent n a b θ‖ := by
  rw [sum_range_center (fun j => (centeredSign n a b j : ℂ) * Complex.exp (θ * Complex.I) ^ j)]
  have hfac : ∀ j : ℕ,
      Complex.exp (θ * Complex.I) ^ j = Complex.exp (↑((j : ℝ) * θ) * Complex.I) := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs : ∑ k ∈ Icc 1 n, ((centeredSign n a b (n + k) : ℂ) *
        Complex.exp (θ * Complex.I) ^ (n + k) +
      (centeredSign n a b (n - k) : ℂ) * Complex.exp (θ * Complex.I) ^ (n - k)) =
      Complex.exp (↑((n : ℝ) * θ) * Complex.I) *
        ∑ k ∈ Icc 1 n, (((a k : ℝ) : ℂ) * Complex.exp (↑((k : ℝ) * θ) * Complex.I) +
          ((b k : ℝ) : ℂ) * Complex.exp (↑(-((k : ℝ) * θ)) * Complex.I)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have h1 : centeredSign n a b (n + k) = a k := by
      unfold centeredSign
      split_ifs <;> first | omega | (congr 1; omega)
    have h2 : centeredSign n a b (n - k) = b k := by
      unfold centeredSign
      split_ifs <;> first | omega | (congr 1; omega)
    have e1 : Complex.exp (↑(((n + k : ℕ) : ℝ) * θ) * Complex.I) =
        Complex.exp (↑((n : ℝ) * θ) * Complex.I) *
          Complex.exp (↑((k : ℝ) * θ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e2 : Complex.exp (↑(((n - k : ℕ) : ℝ) * θ) * Complex.I) =
        Complex.exp (↑((n : ℝ) * θ) * Complex.I) *
          Complex.exp (↑(-((k : ℝ) * θ)) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast [Nat.cast_sub hk.2]
      ring
    rw [h1, h2, hfac, hfac, e1, e2]
    push_cast
    ring
  rw [hs, hfac, show centeredSign n a b n = 1 by simp [centeredSign], laurent]
  rw [show ((1 : ℤ) : ℂ) * Complex.exp (↑((n : ℝ) * θ) * Complex.I) +
      Complex.exp (↑((n : ℝ) * θ) * Complex.I) *
        ∑ k ∈ Icc 1 n, (((a k : ℝ) : ℂ) * Complex.exp (↑((k : ℝ) * θ) * Complex.I) +
          ((b k : ℝ) : ℂ) * Complex.exp (↑(-((k : ℝ) * θ)) * Complex.I)) =
      Complex.exp (↑((n : ℝ) * θ) * Complex.I) *
        (1 + ∑ k ∈ Icc 1 n, (((a k : ℝ) : ℂ) * Complex.exp (↑((k : ℝ) * θ) * Complex.I) +
          ((b k : ℝ) : ℂ) * Complex.exp (↑(-((k : ℝ) * θ)) * Complex.I))) by
    push_cast; ring]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma laurent_re (n : ℕ) (a b : ℕ → ℤ) (θ : ℝ) :
    (laurent n a b θ).re = 1 + ∑ k ∈ Icc 1 n, ((a k : ℝ) + b k) * cos (k * θ) := by
  simp only [laurent, Complex.add_re, Complex.one_re, Complex.re_sum, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma laurent_im (n : ℕ) (a b : ℕ → ℤ) (θ : ℝ) :
    (laurent n a b θ).im = ∑ k ∈ Icc 1 n, ((a k : ℝ) - b k) * sin (k * θ) := by
  simp only [laurent, Complex.add_im, Complex.one_im, Complex.im_sum, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg, zero_add]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The sign of $e^{ik\theta}$: $e_k$ on even frequencies, $e^{o}_k$ on odd ones. -/
private def plusSign (e eo : ℕ → ℤ) (k : ℕ) : ℤ := if Even k then e k else eo k

/-- The sign of $e^{-ik\theta}$: $e_k$ on the cosine frequencies $C$, $-e_k$ on the other even
frequencies and $-e^{o}_k$ on odd ones. -/
private def minusSign (C : Finset ℕ) (e eo : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k ∈ C then e k else if Even k then -e k else -eo k

private lemma oddRange_subset (m : ℕ) : oddRange m ⊆ Icc 1 (2 * m) := by
  intro k hk
  simp only [oddRange, Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨r, hr⟩ := hk.2
  rw [Finset.mem_Icc]
  omega

private lemma mem_oddRange_of_not_even {m k : ℕ} (hk : k ≤ 2 * m) (hev : ¬Even k) :
    k ∈ oddRange m := by
  have hodd := Nat.not_even_iff_odd.mp hev
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hodd⟩
  obtain ⟨r, hr⟩ := hodd
  omega

private lemma re_eq (m : ℕ) (C : Finset ℕ) (e eo : ℕ → ℤ) (hC : C ⊆ evenRange m) (θ : ℝ) :
    ∑ k ∈ Icc 1 (2 * m), ((plusSign e eo k : ℝ) + minusSign C e eo k) * cos (k * θ) =
      2 * ∑ k ∈ C, (e k : ℝ) * cos (k * θ) := by
  have hCI : C ⊆ Icc 1 (2 * m) := hC.trans (Finset.filter_subset _ _)
  have h1 : ∑ k ∈ C, 2 * ((e k : ℝ) * cos (k * θ)) =
      ∑ k ∈ Icc 1 (2 * m), if k ∈ C then 2 * ((e k : ℝ) * cos (k * θ)) else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hCI]
  rw [Finset.mul_sum, h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hkC : k ∈ C
  · have hev : Even k := (Finset.mem_filter.mp (hC hkC)).2
    simp only [plusSign, minusSign, hkC, hev, ↓reduceIte]
    ring
  · by_cases hev : Even k
    · simp only [plusSign, minusSign, hkC, hev, ↓reduceIte, Int.cast_neg]
      ring
    · simp only [plusSign, minusSign, hkC, hev, ↓reduceIte, Int.cast_neg]
      ring

private lemma im_eq (m : ℕ) (C : Finset ℕ) (e eo : ℕ → ℤ) (hC : ∀ k ∈ C, Even k) (θ : ℝ) :
    ∑ k ∈ Icc 1 (2 * m), ((plusSign e eo k : ℝ) - minusSign C e eo k) * sin (k * θ) =
      2 * (∑ k ∈ evenRange m \ C, (e k : ℝ) * sin (k * θ) +
        ∑ k ∈ oddRange m, (eo k : ℝ) * sin (k * θ)) := by
  have hE : evenRange m \ C ⊆ Icc 1 (2 * m) :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have h1 : ∑ k ∈ evenRange m \ C, 2 * ((e k : ℝ) * sin (k * θ)) =
      ∑ k ∈ Icc 1 (2 * m),
        if k ∈ evenRange m \ C then 2 * ((e k : ℝ) * sin (k * θ)) else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hE]
  have h2 : ∑ k ∈ oddRange m, 2 * ((eo k : ℝ) * sin (k * θ)) =
      ∑ k ∈ Icc 1 (2 * m), if k ∈ oddRange m then 2 * ((eo k : ℝ) * sin (k * θ)) else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (oddRange_subset m)]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  by_cases hkC : k ∈ C
  · have hev : Even k := hC k hkC
    have hnE : k ∉ evenRange m \ C := fun h => (Finset.mem_sdiff.mp h).2 hkC
    have hnO : k ∉ oddRange m := fun h =>
      (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h).2) hev
    simp only [plusSign, minusSign, hkC, hev, hnE, hnO, ↓reduceIte]
    ring
  · by_cases hev : Even k
    · have hE' : k ∈ evenRange m \ C :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk, hev⟩, hkC⟩
      have hnO : k ∉ oddRange m := fun h =>
        (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h).2) hev
      simp only [plusSign, minusSign, hkC, hev, hE', hnO, ↓reduceIte, Int.cast_neg]
      ring
    · have hO' : k ∈ oddRange m := mem_oddRange_of_not_even hk.2 hev
      have hnE : k ∉ evenRange m \ C := fun h =>
        hev (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
      simp only [plusSign, minusSign, hkC, hev, hnE, hO', ↓reduceIte, Int.cast_neg]
      ring

/-! ### Reflection into $[0, \pi/2]$ -/

private lemma exists_reflect (p : ℝ → Prop) {θ : ℝ} (hθ : p θ)
    (hneg : ∀ x, p x → p (-x)) (hpi : ∀ x, p x → p (π - x)) :
    ∃ y, 0 ≤ y ∧ y ≤ π / 2 ∧ p y := by
  have hπ : ∀ x, p x → p (x + π) := fun x hx => by
    have := hpi (-x) (hneg x hx)
    rwa [sub_neg_eq_add, add_comm] at this
  have hπ' : ∀ x, p x → p (x - π) := fun x hx => by
    have := hneg _ (hpi x hx)
    rwa [neg_sub] at this
  have hper : ∀ x (j : ℤ), p x → p (x + j * (2 * π)) := by
    intro x j hx
    induction j using Int.induction_on with
    | zero => simpa using hx
    | succ k ih =>
      have := hπ _ (hπ _ ih)
      convert this using 1
      push_cast
      ring
    | pred k ih =>
      have := hπ' _ (hπ' _ ih)
      convert this using 1
      push_cast
      ring
  have h2π : 0 < 2 * π := by positivity
  have hj1 : ((⌊θ / (2 * π)⌋ : ℤ) : ℝ) ≤ θ / (2 * π) := Int.floor_le _
  have hj2 : θ / (2 * π) < ((⌊θ / (2 * π)⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h2π] at hj1
  rw [div_lt_iff₀ h2π] at hj2
  obtain ⟨x, hpx, hx0, hx1⟩ : ∃ x, p x ∧ 0 ≤ x ∧ x < 2 * π :=
    ⟨θ + ((-⌊θ / (2 * π)⌋ : ℤ) : ℝ) * (2 * π), hper θ _ hθ, by push_cast; linarith,
      by push_cast; linarith⟩
  obtain ⟨y, hy0, hyπ, hpy⟩ : ∃ y, 0 ≤ y ∧ y ≤ π ∧ p y := by
    by_cases hxπ : x ≤ π
    · exact ⟨x, hx0, hxπ, hpx⟩
    · refine ⟨-x + ((1 : ℤ) : ℝ) * (2 * π), ?_, ?_, hper _ 1 (hneg x hpx)⟩ <;> push_cast <;>
        linarith
  by_cases hy : y ≤ π / 2
  · exact ⟨y, hy0, hy, hpy⟩
  · exact ⟨π - y, by linarith, by linarith, hpi y hpy⟩

private lemma cos_sum_neg (C : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) :
    ∑ k ∈ C, w k * cos (k * -x) = ∑ k ∈ C, w k * cos (k * x) := by
  simp only [mul_neg, Real.cos_neg]

private lemma sin_sum_neg (S : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) :
    ∑ k ∈ S, w k * sin (k * -x) = -∑ k ∈ S, w k * sin (k * x) := by
  simp only [mul_neg, Real.sin_neg, Finset.sum_neg_distrib]

private lemma cos_sum_pi_sub (C : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) (hC : ∀ k ∈ C, Even k) :
    ∑ k ∈ C, w k * cos (k * (π - x)) = ∑ k ∈ C, w k * cos (k * x) := by
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨r, hr⟩ := hC k hk
  have : (k : ℝ) * (π - x) = -(k * x) + ((r : ℤ) : ℝ) * (2 * π) := by
    rw [hr]
    push_cast
    ring
  rw [this, Real.cos_add_int_mul_two_pi, Real.cos_neg]

private lemma sin_sum_pi_sub (S : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) (hS : ∀ k ∈ S, Odd k) :
    ∑ k ∈ S, w k * sin (k * (π - x)) = ∑ k ∈ S, w k * sin (k * x) := by
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨r, hr⟩ := hS k hk
  have : (k : ℝ) * (π - x) = (π - k * x) + ((r : ℤ) : ℝ) * (2 * π) := by
    rw [hr]
    push_cast
    ring
  rw [this, Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]

/-! ### Flat polynomials of degree $4m$ -/

private lemma large_core :
    ∃ m₀ : ℕ, ∃ Δ δ : ℝ, 0 < δ ∧ ∀ m ≥ m₀, ∃ f : ℕ → ℤ,
      (∀ j ≤ 4 * m, f j = 1 ∨ f j = -1) ∧
      ∀ z : ℂ, ‖z‖ = 1 → δ * √m ≤ ‖∑ j ∈ range (4 * m + 1), (f j : ℂ) * z ^ j‖ ∧
        ‖∑ j ∈ range (4 * m + 1), (f j : ℂ) * z ^ j‖ ≤ Δ * √m := by
  obtain ⟨γ, hγ, n₁, Δs, hs⟩ := exists_odd_sine_part
  obtain ⟨G, hG⟩ := exists_pow_lt_of_lt_one hγ (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨n₂, δc, hδc, hc⟩ := exists_cosine_part (max G 40) (le_max_right _ _)
  have hGγ : (2 : ℝ)⁻¹ ^ max G 40 ≤ γ :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)).trans hG.le
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge ((1 / δc) ^ 2)
  refine ⟨n₁ + n₂ + n₃ + 1, 15 + 2 * |Δs|, min δc 1, lt_min hδc one_pos, fun m hm => ?_⟩
  obtain ⟨C, e, F, hCsub, hFN, he, hcub, hseub, hclow⟩ := hc m (by omega)
  obtain ⟨eo, heo, hsoub, hsolow⟩ := hs m (by omega) F
    (hFN.trans (mul_le_mul_of_nonneg_right hGγ (Nat.cast_nonneg _)))
  have hCev : ∀ k ∈ C, Even k := fun k hk => (Finset.mem_filter.mp (hCsub hk)).2
  have hOodd : ∀ k ∈ oddRange m, Odd k := fun k hk => (Finset.mem_filter.mp hk).2
  refine ⟨centeredSign (2 * m) (plusSign e eo) (minusSign C e eo), ?_, fun z hz => ?_⟩
  · intro j hj
    have hEv : ∀ k, 1 ≤ k → k ≤ 2 * m → Even k → k ∈ evenRange m := fun k h1 h2 hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hk⟩
    have hpm : ∀ x : ℤ, x = 1 ∨ x = -1 → -x = 1 ∨ -x = -1 := by
      intro x hx
      omega
    have hplus : ∀ k, 1 ≤ k → k ≤ 2 * m → plusSign e eo k = 1 ∨ plusSign e eo k = -1 := by
      intro k h1 h2
      unfold plusSign
      split_ifs with hk
      · exact he k (hEv k h1 h2 hk)
      · exact heo k (mem_oddRange_of_not_even h2 hk)
    have hminus : ∀ k, 1 ≤ k → k ≤ 2 * m →
        minusSign C e eo k = 1 ∨ minusSign C e eo k = -1 := by
      intro k h1 h2
      unfold minusSign
      split_ifs with hkC hk
      · exact he k (hCsub hkC)
      · exact hpm _ (he k (hEv k h1 h2 hk))
      · exact hpm _ (heo k (mem_oddRange_of_not_even h2 hk))
    unfold centeredSign
    split_ifs with h1 h2
    · left; rfl
    · exact hplus _ (by omega) (by omega)
    · exact hminus _ (by omega) (by omega)
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, z = Complex.exp (θ * Complex.I) := by
    refine ⟨Complex.arg z, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this
    simpa using this.symm
  rw [show 4 * m + 1 = 2 * (2 * m) + 1 by ring, norm_centered]
  have hre := laurent_re (2 * m) (plusSign e eo) (minusSign C e eo) θ
  rw [re_eq m C e eo hCsub θ] at hre
  have him := laurent_im (2 * m) (plusSign e eo) (minusSign C e eo) θ
  rw [im_eq m C e eo hCev θ] at him
  have hc1 := hcub θ
  have hse1 := hseub θ
  have hso1 := hsoub θ
  set L := laurent (2 * m) (plusSign e eo) (minusSign C e eo) θ with hL
  set c := ∑ k ∈ C, (e k : ℝ) * cos (k * θ) with hcdef
  set se := ∑ k ∈ evenRange m \ C, (e k : ℝ) * sin (k * θ) with hsedef
  set so := ∑ k ∈ oddRange m, (eo k : ℝ) * sin (k * θ) with hsodef
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hsq1 : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.mpr hm1
  have hsq0 : 0 ≤ √(m : ℝ) := Real.sqrt_nonneg _
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy0, hy1, hcy, hsy⟩ := exists_reflect
      (fun x => |∑ k ∈ C, (e k : ℝ) * cos (k * x)| = |c| ∧
        |∑ k ∈ oddRange m, (eo k : ℝ) * sin (k * x)| = |so|)
      ⟨rfl, rfl⟩
      (fun x hx => by
        rw [cos_sum_neg, sin_sum_neg, abs_neg]
        exact hx)
      (fun x hx => by
        rw [cos_sum_pi_sub _ _ _ hCev, sin_sum_pi_sub _ _ _ hOodd]
        exact hx)
    by_cases hmem : F.Mem y
    · have h7 := hsolow y hy0 hy1 hmem
      rw [hsy] at h7
      have h1 := Complex.abs_im_le_norm L
      rw [him, abs_mul, abs_two] at h1
      have t : |so| ≤ |se + so| + |se| := by
        have := abs_add_le (se + so) (-se)
        rwa [abs_neg, show se + so + -se = so by ring] at this
      have hmin : min δc 1 * √(m : ℝ) ≤ 1 * √(m : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hsq0
      linarith
    · have hδ := hclow y hy0 hy1 hmem
      rw [hcy] at hδ
      have h1 := Complex.abs_re_le_norm L
      rw [hre] at h1
      have t : 2 * |c| ≤ |1 + 2 * c| + 1 := by
        have := abs_add_le (1 + 2 * c) (-1)
        rw [abs_neg, abs_one, show 1 + 2 * c + -1 = 2 * c by ring, abs_mul, abs_two] at this
        linarith
      have hsm : 1 / δc ≤ √(m : ℝ) :=
        Real.le_sqrt_of_sq_le (hn₃.trans (by exact_mod_cast (by omega : n₃ ≤ m)))
      rw [div_le_iff₀ hδc] at hsm
      have hmin : min δc 1 * √(m : ℝ) ≤ δc * √(m : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hsq0
      linarith
  · have h1 := Complex.norm_le_abs_re_add_abs_im L
    rw [hre, him] at h1
    have a1 : |1 + 2 * c| ≤ 1 + 2 * |c| := by
      calc |1 + 2 * c| ≤ |1| + |2 * c| := abs_add_le _ _
        _ = 1 + 2 * |c| := by rw [abs_one, abs_mul, abs_two]
    have a2 : |2 * (se + so)| ≤ 2 * |se| + 2 * |so| := by
      rw [abs_mul, abs_two]
      have := abs_add_le se so
      linarith
    have a3 : Δs * √(m : ℝ) ≤ |Δs| * √(m : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hsq0
    linarith

/-! ### Flat polynomials of every large degree -/

private lemma large_all :
    ∃ d₀ : ℕ, ∃ Δ δ : ℝ, 0 < δ ∧ ∀ d ≥ d₀, ∃ f : ℕ → ℤ, (∀ j ≤ d, f j = 1 ∨ f j = -1) ∧
      ∀ z : ℂ, ‖z‖ = 1 → δ * √d ≤ ‖∑ j ∈ range (d + 1), (f j : ℂ) * z ^ j‖ ∧
        ‖∑ j ∈ range (d + 1), (f j : ℂ) * z ^ j‖ ≤ Δ * √d := by
  obtain ⟨m₀, Δ, δ, hδ, h⟩ := large_core
  obtain ⟨M, hM⟩ := exists_nat_ge ((12 / δ) ^ 2)
  refine ⟨4 * (m₀ + M + 1), |Δ| + 3, δ / 4, by positivity, fun d hd => ?_⟩
  obtain ⟨f, hf, hfz⟩ := h (d / 4) (by omega)
  refine ⟨fun j => if j ≤ 4 * (d / 4) then f j else 1, fun j hj => ?_, fun z hz => ?_⟩
  · dsimp only
    split_ifs with h'
    · exact hf j h'
    · left; rfl
  obtain ⟨hlo, hhi⟩ := hfz z hz
  have hsplit : ∑ j ∈ range (d + 1), ((if j ≤ 4 * (d / 4) then f j else 1 : ℤ) : ℂ) * z ^ j =
      ∑ j ∈ range (4 * (d / 4) + 1), (f j : ℂ) * z ^ j +
        ∑ i ∈ range (d % 4), z ^ (4 * (d / 4) + 1 + i) := by
    rw [show d + 1 = (4 * (d / 4) + 1) + d % 4 by omega, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ 4 * (d / 4) := by
        rw [Finset.mem_range] at hj
        omega
      simp only [hj', ↓reduceIte]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi : ¬(4 * (d / 4) + 1 + i ≤ 4 * (d / 4)) := by omega
      simp only [hi, ↓reduceIte, Int.cast_one, one_mul]
  beta_reduce
  rw [hsplit]
  set S := ∑ j ∈ range (4 * (d / 4) + 1), (f j : ℂ) * z ^ j
  set R := ∑ i ∈ range (d % 4), z ^ (4 * (d / 4) + 1 + i) with hRdef
  have hR : ‖R‖ ≤ 3 := by
    calc ‖R‖ ≤ ∑ i ∈ range (d % 4), ‖z ^ (4 * (d / 4) + 1 + i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ range (d % 4), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_pow, hz, one_pow]
      _ = ((d % 4 : ℕ) : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ 3 := by exact_mod_cast (by omega : d % 4 ≤ 3)
  have hm1 : (1 : ℝ) ≤ ((d / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d / 4)
  have hsm0 : 0 ≤ √((d / 4 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hsd1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d))
  have hmd : √((d / 4 : ℕ) : ℝ) ≤ √(d : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self d 4)
  have hdm : √(d : ℝ) ≤ 3 * √((d / 4 : ℕ) : ℝ) := by
    have h9 : (d : ℝ) ≤ 9 * ((d / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ 9 * (d / 4))
    calc √(d : ℝ) ≤ √(9 * ((d / 4 : ℕ) : ℝ)) := Real.sqrt_le_sqrt h9
      _ = 3 * √((d / 4 : ℕ) : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have h12 : 12 ≤ δ * √((d / 4 : ℕ) : ℝ) := by
    have hsm : 12 / δ ≤ √((d / 4 : ℕ) : ℝ) :=
      Real.le_sqrt_of_sq_le (hM.trans (by exact_mod_cast (by omega : M ≤ d / 4)))
    rw [div_le_iff₀ hδ] at hsm
    linarith
  have hlow : ‖S‖ ≤ ‖S + R‖ + ‖R‖ := by
    have := norm_add_le (S + R) (-R)
    rwa [add_neg_cancel_right, norm_neg] at this
  have hup := norm_add_le S R
  constructor
  · have : δ / 4 * √(d : ℝ) ≤ δ / 4 * (3 * √((d / 4 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hdm (by positivity)
    linarith
  · have a1 : Δ * √((d / 4 : ℕ) : ℝ) ≤ |Δ| * √((d / 4 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hsm0
    have a2 : |Δ| * √((d / 4 : ℕ) : ℝ) ≤ |Δ| * √(d : ℝ) :=
      mul_le_mul_of_nonneg_left hmd (abs_nonneg _)
    linarith

end MathlibExt.Analysis.FlatLittlewood

namespace MathlibExt.Analysis.FlatLittlewoodPolyWanted

namespace FlatLittlewoodPoly

open scoped Polynomial

open Real Finset MathlibExt.Analysis.FlatLittlewood in
/--
**Flat Littlewood polynomials exist.** There exist real constants $\Delta > \delta > 0$ such
that for every natural number $n \ge 2$ there is a Littlewood polynomial $P$ with complex
coefficients and of degree $n$ such that $\delta \sqrt{n} \le |P(z)| \le \Delta \sqrt{n}$ for all
$z \in \mathbb{C}$ with $|z| = 1$.

Source: P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, and M. Tiba, `Flat Littlewood polynomials exist`, Annals of Math, 192 (3) 2020. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2020-192-3-FlatLittlewoodPoly.lean Via leanprover/lean-eval@38361be, problem `annals_flat_littlewood_poly`.
-/
public theorem theorem_1_1 :
    ∃ Δ δ : ℝ, Δ > δ ∧ δ > 0 ∧ ∀ n ≥ 2,
      ∃ P : ℂ[X], IsLittlewoodPolynomial P ∧ P.natDegree = n ∧
      ∀ z : ℂ, ‖z‖ = 1 → δ * √n ≤ ‖P.eval z‖ ∧
      ‖P.eval z‖ ≤ Δ * √n := by
  obtain ⟨d₀, Δ₂, δ₂, hδ₂, hlarge⟩ := large_all
  obtain ⟨δ₃, hδ₃, hsmall⟩ := small_lower d₀
  have hδpos : 0 < min δ₂ δ₃ := lt_min hδ₂ hδ₃
  have hm1 := le_max_left Δ₂ (d₀ : ℝ)
  have hm2 := le_max_right Δ₂ (d₀ : ℝ)
  have hm3 := le_max_left (max Δ₂ (d₀ : ℝ)) (min δ₂ δ₃)
  have hm4 := le_max_right (max Δ₂ (d₀ : ℝ)) (min δ₂ δ₃)
  refine ⟨max (max Δ₂ d₀) (min δ₂ δ₃) + 1, min δ₂ δ₃, by linarith, hδpos, fun n hn => ?_⟩
  have hsq : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have hsq0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  by_cases hnd : d₀ ≤ n
  · obtain ⟨f, hf, hfz⟩ := hlarge n hnd
    refine ⟨signPoly n f, signPoly_coeff_sign n f hf,
      signPoly_natDegree n f (by rcases hf n le_rfl with h | h <;> simp [h]), fun z hz => ?_⟩
    rw [signPoly_eval]
    obtain ⟨h1, h2⟩ := hfz z hz
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hsq0).trans h1
    · exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) hsq0)
  · have hsign : ∀ j ≤ n, headSign j = 1 ∨ headSign j = -1 := fun j _ => headSign_sign j
    refine ⟨signPoly n headSign, signPoly_coeff_sign n headSign hsign,
      signPoly_natDegree n headSign (by rcases hsign n le_rfl with h | h <;> simp [h]),
      fun z hz => ?_⟩
    rw [signPoly_eval]
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hsq0).trans
        (hsmall n (by omega) (by omega) z hz)
    · have hd : ((n : ℝ) + 1) ≤ d₀ := by exact_mod_cast (by omega : n + 1 ≤ d₀)
      calc ‖∑ j ∈ range (n + 1), (headSign j : ℂ) * z ^ j‖ ≤ n + 1 := headSign_norm_le n hz.le
        _ ≤ d₀ := hd
        _ ≤ d₀ * √(n : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) hsq
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hsq0

end FlatLittlewoodPoly

end MathlibExt.Analysis.FlatLittlewoodPolyWanted
