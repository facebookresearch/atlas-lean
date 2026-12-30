/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HyperharmonicEulerSums
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry17Bernoullipolysymmetry
import MathlibExt.Analysis.SpecialFunctions.Gamma.DigammaSeriesClosedForms
import MathlibExt.Analysis.SpecialFunctions.Gamma.PolygammaOne
import MathlibExt.NumberTheory.CatalanOddMultipleHarmonicDivTsum
import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum
import MathlibExt.NumberTheory.OddZetaDirichletBetaEuler
import MathlibExt.NumberTheory.OddZetaDirichletBetaEulerDirichletBetaTwoMulAddOne

/-!
# Odd harmonic sums at the three-quarter shift

Differentiating in the shift raises the denominator power. Duality exchanges this operation
with raising the harmonic depth, so it suffices to track a beta factor times polynomials in
centered digamma functions and their derivatives. Splitting the odd denominators modulo four
places their values in the beta period algebra. A recurrence then introduces the reciprocal
binomial coefficient, with a rational boundary term.

## References

* [P. T. Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*
  ((1.8), p. 3 and Corollary 10, p. 19)][young2026parametric].
-/

namespace MetaMathlibExt

open Real Filter
open scoped Topology

namespace OddHarmonicPeriods

open MathlibExt.Analysis.Ramanujan.Part1Ch7.DirichletBeta
open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry17Bernoullipolysymmetry

local notation "B" => eulerSumBetaPeriodAlgebra

private lemma rat_mem (q : ℚ) : (q : ℂ) ∈ B := (B).algebraMap_mem q

private lemma zeta_mem (s : ℕ) (hs : 2 ≤ s) : riemannZeta s ∈ B := by
  rcases Nat.even_or_odd s with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [show s = 2 * j by omega, Nat.cast_mul, Nat.cast_ofNat,
      riemannZeta_two_mul_nat (by omega : j ≠ 0)]
    have h := rat_mem ((-1) ^ (j + 1) * 2 ^ (2 * j - 1) * bernoulli (2 * j) /
      (2 * j).factorial)
    push_cast at h
    convert (B).mul_mem h ((B).pow_mem generators_mem_eulerSumBetaPeriodAlgebra.2.1 (2 * j)) using 1
    ring
  · rw [show s = 2 * (j - 1) + 3 by omega]
    push_cast
    exact generators_mem_eulerSumBetaPeriodAlgebra.2.2.1 _

private lemma beta_mem (s : ℕ) (hs : 2 ≤ s) :
    (∑' n : ℕ, (-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ s) ∈ B := by
  rcases Nat.even_or_odd s with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [show s = 2 * (j - 1) + 2 by omega]
    simpa only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast] using
      generators_mem_eulerSumBetaPeriodAlgebra.2.2.2 (j - 1)
  · have hsum : Summable (fun n : ℕ => (-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ s) := by
      apply (hasSum_one_div_odd_pow s hs).summable.norm.of_norm_bounded
      intro n
      simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, le_refl]
    have ht := ramanujan_part1_ch7_entry17_bernoullipolysymmetry.2.1 s
      (by simpa using (show 0 < s by omega))
    unfold chapter7DirichletBetaPartialSum at ht
    have hpow (x : ℂ) : Complex.cpow x s = x ^ s := Complex.cpow_natCast _ _
    simp only [chapter7DirichletBetaTerm, hpow, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at ht
    rw [tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ht, hj, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, dirichletBeta_two_mul_add_one]
    rw [mul_div_assoc]
    apply (B).mul_mem ((B).pow_mem generators_mem_eulerSumBetaPeriodAlgebra.2.1 (2 * j + 1))
    open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry in
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast,
        Rat.cast_pow, Rat.cast_ofNat] using rat_mem
        ((|chapter5EulerEven j| : ℤ) / (2 ^ (2 * j + 2) * ((2 * j).factorial : ℚ)))

private lemma quarter_sums (s : ℕ) (hs : 2 ≤ s) :
    (∑' n : ℕ, 1 / ((n : ℂ) + 3 / 4) ^ s) ∈ B ∧
    (∑' n : ℕ, 1 / ((n : ℂ) + 5 / 4) ^ s) ∈ B := by
  let f (n : ℕ) := 1 / (2 * n + 1 : ℂ) ^ s
  have hf : Summable f := (hasSum_one_div_odd_pow s hs).summable
  have he : Summable (fun n => f (2 * n)) := hf.comp_injective (i := fun n => 2 * n)
    (by intro m n h; dsimp at h; omega)
  have ho : Summable (fun n => f (2 * n + 1)) := hf.comp_injective (i := fun n => 2 * n + 1)
    (by intro m n h; dsimp at h; omega)
  have hplus : (∑' n, f (2 * n)) + (∑' n, f (2 * n + 1)) ∈ B := by
    rw [tsum_even_add_odd (f := f) he ho,
      show ∑' n, f n = _ from (hasSum_one_div_odd_pow s hs).tsum_eq]
    apply (B).mul_mem _ (zeta_mem s hs)
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
      rat_mem (1 - 1 / 2 ^ s)
  have hminus : (∑' n, f (2 * n)) - (∑' n, f (2 * n + 1)) ∈ B := by
    have h : HasSum (fun n : ℕ => (-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ s)
        ((∑' n, f (2 * n)) + -(∑' n, f (2 * n + 1))) := by
      apply HasSum.even_add_odd
      · exact he.hasSum.congr_fun fun n => by rw [(even_two_mul n).neg_one_pow]
      · exact ho.hasSum.neg.congr_fun fun n => by
          rw [pow_succ, (even_two_mul n).neg_one_pow, one_mul, neg_div]
    rw [sub_eq_add_neg, ← h.tsum_eq]
    exact beta_mem s hs
  have hc : (4 : ℂ) ^ s / 2 ∈ B := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using rat_mem (4 ^ s / 2)
  constructor
  · have h := (ho.hasSum.mul_left ((4 : ℂ) ^ s)).congr_fun
      (g := fun n : ℕ => 1 / ((n : ℂ) + 3 / 4) ^ s) (by
        intro n; dsimp [f]; push_cast
        rw [show (2 * (2 * (n : ℂ) + 1) + 1) = 4 * (n + 3 / 4) by ring, mul_pow]
        field_simp)
    rw [h.tsum_eq]
    convert (B).mul_mem hc ((B).sub_mem hplus hminus) using 1
    ring
  · have htail := (hasSum_nat_add_iff' 1).mpr he.hasSum
    rw [Finset.sum_range_one, show f (2 * 0) = 1 by simp [f]] at htail
    have h := (htail.mul_left ((4 : ℂ) ^ s)).congr_fun
      (g := fun n : ℕ => 1 / ((n : ℂ) + 5 / 4) ^ s) (by
        intro n; dsimp [f]; push_cast
        rw [show (2 * (2 * ((n : ℂ) + 1)) + 1) = 4 * (n + 5 / 4) by ring, mul_pow]
        field_simp)
    rw [h.tsum_eq]
    have h4 : (4 : ℂ) ∈ B := by simp
    convert (B).sub_mem ((B).mul_mem hc ((B).add_mem hplus hminus)) ((B).pow_mem h4 s) using 1
    ring

-- Centering removes Euler's constant, which cancels in the logarithmic derivative of beta.
private noncomputable def psi (n : ℕ) (a : ℝ) : ℂ :=
  iteratedDeriv n Complex.digamma a + if n = 0 then (eulerMascheroniConstant : ℂ) else 0

private lemma psi_zero_mem :
    psi 0 (3 / 4) ∈ B ∧ psi 0 (1 / 2) ∈ B ∧ psi 0 (5 / 4) ∈ B := by
  have hq (n : ℕ) : (1 / 4 : ℂ) ≠ -n := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd := Complex.digamma_two_mul (s := 1 / 4) (by
    intro n h
    have := congrArg Complex.re h
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht := Complex.digamma_apply_add_one _ hq
  rw [show (1 / 4 : ℂ) + 1 = 5 / 4 by norm_num, inv_div, div_one] at ht
  rw [show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num,
    show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by norm_num, Complex.digamma_one_half] at hd
  have hl : Complex.log 2 ∈ B := by
    simpa only [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat] using
      generators_mem_eulerSumBetaPeriodAlgebra.1
  have hπ : (π : ℂ) / 2 ∈ B := by
    rw [div_eq_mul_inv]
    exact (B).mul_mem generators_mem_eulerSumBetaPeriodAlgebra.2.1 (by simpa using rat_mem (2⁻¹))
  have h3 := (B).neg_mem ((B).add_mem ((B).add_mem hl hl) hl)
  have h4 : (4 : ℂ) ∈ B := by simp
  simp only [psi, iteratedDeriv_zero, ite_true, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_one, Complex.digamma_one_half]
  refine ⟨?_, ?_, ?_⟩
  · convert (B).add_mem h3 hπ using 1
    linear_combination -hd + Complex.digamma_quarter_difference / 2
  · convert (B).neg_mem ((B).add_mem hl hl) using 1
    ring
  · convert (B).add_mem ((B).sub_mem h3 hπ) h4 using 1
    linear_combination ht - hd - Complex.digamma_quarter_difference / 2

private lemma psi_mem (n : ℕ) :
    psi n (3 / 4) ∈ B ∧ psi n (1 / 2) ∈ B ∧ psi n (5 / 4) ∈ B := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact psi_zero_mem
  have h (a : ℝ) (ha : 0 < a) (hs : (∑' j : ℕ, 1 / ((j : ℂ) + a) ^ (n + 1)) ∈ B) :
      psi n a ∈ B := by
    simp only [psi, hn, ite_false, add_zero]
    rw [Complex.iteratedDeriv_digamma (by omega) (by exact ha)]
    exact (B).mul_mem ((B).mul_mem ((B).pow_mem ((B).neg_mem (B).one_mem) _)
      ((B).natCast_mem _)) hs
  obtain ⟨h₃, h₅⟩ := quarter_sums (n + 1) (by omega)
  refine ⟨h _ (by norm_num) ?_, h _ (by norm_num) ?_, h _ (by norm_num) ?_⟩
  · push_cast; exact h₃
  · push_cast
    rw [(hasSum_one_div_nat_add_half_pow (n + 1) (by omega)).tsum_eq]
    refine (B).mul_mem ((B).sub_mem ((B).pow_mem ?_ _) (B).one_mem) (zeta_mem _ (by omega))
    simp
  · push_cast; exact h₅

private lemma psi_deriv (n : ℕ) (a : ℝ) (ha : 0 < a) :
    HasDerivAt (psi n) (psi (n + 1) a) a := by
  have han : AnalyticAt ℂ (iteratedDeriv n Complex.digamma) (a : ℂ) := by
    induction n with
    | zero =>
      rw [iteratedDeriv_zero]
      apply Complex.analyticAt_digamma
      intro m he
      have := congrArg Complex.re he
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  unfold psi
  simpa only [Nat.succ_ne_zero, ite_false, add_zero, iteratedDeriv_succ] using
    han.differentiableAt.hasDerivAt.comp_ofReal.add_const
      (if n = 0 then (eulerMascheroniConstant : ℂ) else 0)

-- A polynomial description avoids expanding the high mixed derivatives of beta.
private inductive Poly : (ℝ → ℝ → ℂ) → Prop
  | const {c : ℂ} (hc : c ∈ B) : Poly (fun _ _ => c)
  | left (n : ℕ) : Poly (fun a _ => psi n a)
  | right (n : ℕ) : Poly (fun _ b => psi n b)
  | total (n : ℕ) : Poly (fun a b => psi n (a + b))
  | add {f g} : Poly f → Poly g → Poly (fun a b => f a b + g a b)
  | sub {f g} : Poly f → Poly g → Poly (fun a b => f a b - g a b)
  | mul {f g} : Poly f → Poly g → Poly (fun a b => f a b * g a b)

private lemma Poly.eval {f} (hf : Poly f) : f (3 / 4) (1 / 2) ∈ B := by
  induction hf with
  | const hc => exact hc
  | left n => exact (psi_mem n).1
  | right n => exact (psi_mem n).2.1
  | total n => simpa only [show (3 / 4 : ℝ) + 1 / 2 = 5 / 4 by norm_num] using (psi_mem n).2.2
  | add _ _ h k => exact (B).add_mem h k
  | sub _ _ h k => exact (B).sub_mem h k
  | mul _ _ h k => exact (B).mul_mem h k

private lemma Poly.swap {f} (hf : Poly f) : Poly (fun a b => f b a) := by
  induction hf with
  | const hc => exact .const hc
  | left n => exact .right n
  | right n => exact .left n
  | total n => simpa only [add_comm] using Poly.total n
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k

private lemma Poly.diff {f} (hf : Poly f) : ∃ g, Poly g ∧ ∀ a b : ℝ, 0 < a → 0 < b →
    HasDerivAt (fun x => f x b) (g a b) a := by
  induction hf with
  | const _ => exact ⟨_, .const (B).zero_mem, fun a _ _ _ => hasDerivAt_const a _⟩
  | left n => exact ⟨_, .left (n + 1), fun a _ ha _ => psi_deriv n a ha⟩
  | right n => exact ⟨_, .const (B).zero_mem, fun a _ _ _ => hasDerivAt_const a _⟩
  | total n =>
    refine ⟨_, .total (n + 1), fun a b ha hb => ?_⟩
    simpa only [Function.comp_def, one_smul] using
      (psi_deriv n (a + b) (add_pos ha hb)).scomp a ((hasDerivAt_id' a).add_const b)
  | add _ _ ih ik =>
    obtain ⟨_, hg, hd⟩ := ih
    obtain ⟨_, hk, he⟩ := ik
    exact ⟨_, hg.add hk, fun a b ha hb => (hd a b ha hb).add (he a b ha hb)⟩
  | sub _ _ ih ik =>
    obtain ⟨_, hg, hd⟩ := ih
    obtain ⟨_, hk, he⟩ := ik
    exact ⟨_, hg.sub hk, fun a b ha hb => (hd a b ha hb).sub (he a b ha hb)⟩
  | mul hf hf' ih ik =>
    obtain ⟨_, hg, hd⟩ := ih
    obtain ⟨_, hk, he⟩ := ik
    exact ⟨_, (hg.mul hf').add (hf.mul hk), fun a b ha hb => (hd a b ha hb).mul (he a b ha hb)⟩

private noncomputable def series (k p : ℕ) (a b : ℝ) : ℂ :=
  hyperharmonicEulerSum k (1 - b) (p + 1) a

private noncomputable def term (k p : ℕ) (b : ℝ) (n : ℕ) (a : ℝ) : ℂ :=
  generalizedHyperharmonic n k (1 - b) / ((n : ℂ) + a) ^ (p + 1)

private lemma series_dual (k p : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun n => term k p b n a) (series k p a b) ∧
      series k p a b = series p k b a := by
  obtain ⟨h, _, hd⟩ := hyperharmonicEulerSum_duality k p (1 - b) (1 - a)
    (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re];
        linarith [Nat.cast_nonneg (α := ℝ) p])
    (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re];
        linarith [Nat.cast_nonneg (α := ℝ) k])
  simp only [sub_sub_cancel, ← Int.natCast_succ, zpow_natCast] at h hd
  refine ⟨?_, hd⟩
  have hs : Summable (fun n => term k p b n a) := (summable_nat_add_iff k).mp h
  apply hs.hasSum_iff.mpr
  rw [series, hyperharmonicEulerSum_eq_tsum, ← Int.natCast_succ]
  simp only [zpow_natCast, term]

-- For shifts x > a/2 the derivative series is dominated by the one at a/2.
private lemma series_deriv (k p : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x => series k p x b) (-((p : ℂ) + 1) * series k (p + 1) a b) a := by
  let d (n : ℕ) (x : ℝ) := -((p : ℂ) + 1) * term k (p + 1) b n x
  have ha' : 0 < a / 2 := half_pos ha
  have hmem : a ∈ Set.Ioi (a / 2) := half_lt_self ha
  have hu : Summable (fun n => ‖d n (a / 2)‖) :=
    (((series_dual k (p + 1) ha' hb).1.mul_left (-((p : ℂ) + 1))).summable).norm
  have hd : HasDerivAt (fun x => ∑' n, term k p b n x) (∑' n, d n a) a := by
    refine hasDerivAt_tsum_of_isPreconnected (g := term k p b) (g' := d) hu
      isOpen_Ioi isPreconnected_Ioi ?_ ?_ hmem (series_dual k p ha hb).1.summable hmem
    · intro n x hx
      have hnx : (n : ℂ) + x ≠ 0 := by
        have h : (n : ℝ) + x ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) (ha'.trans hx)).ne'
        exact_mod_cast h
      have hl := ((hasDerivAt_id' x).const_add (n : ℝ)).ofReal_comp
      simp only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] at hl
      change HasDerivAt (fun y : ℝ => generalizedHyperharmonic n k (1 - b) /
        ((n : ℂ) + y) ^ (p + 1)) _ x
      convert (hasDerivAt_const x (generalizedHyperharmonic n k (1 - b))).fun_div
        (hl.pow (p + 1)) (pow_ne_zero _ hnx) using 1
      simp only [d, term, Nat.add_sub_cancel, Nat.cast_succ, Pi.pow_apply]
      rw [pow_succ _ (p + 1), pow_succ _ p]
      field_simp
      ring
    · intro n x hx
      have hx' : a / 2 < x := hx
      have hnorm (y : ℝ) (hy : 0 < y) : ‖(n : ℂ) + y‖ = n + y := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      simp only [d, term, norm_mul, norm_div, norm_pow, hnorm x (ha'.trans hx'), hnorm _ ha']
      gcongr
  have he : (fun x => series k p x b) =ᶠ[𝓝 a] (fun x => ∑' n, term k p b n x) := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    exact (series_dual k p hx hb).1.tsum_eq.symm
  rw [← ((series_dual k (p + 1) ha hb).1.mul_left (-((p : ℂ) + 1))).tsum_eq]
  exact hd.congr_of_eventuallyEq he

private def Scaled (k p : ℕ) : Prop :=
  ∃ f, Poly f ∧ ∀ a b : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 →
    series k p a b = realBeta a b * f a b

private lemma scaled_zero : Scaled 0 0 := by
  refine ⟨_, .const (B).one_mem, fun a b ha hb => ?_⟩
  have hs := Complex.hasSum_ofReal.mpr (multichoose_beta_hasSum (1 - b) a
    (sub_pos.mpr hb.2) (sub_lt_self _ hb.1) ha.1)
  rw [sub_sub_cancel] at hs
  rw [mul_one]
  apply (series_dual 0 0 ha.1 hb.1).1.unique
  refine hs.congr_fun fun n => ?_
  rw [term, Complex.ofReal_div, multichoose_eq_hyperharmonic]
  push_cast
  simp

private lemma Scaled.swap {k p : ℕ} (h : Scaled k p) : Scaled p k := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨_, hf.swap, fun a b ha hb => ?_⟩
  rw [(series_dual p k ha.1 hb.1).2, he b a hb ha]
  simp only [realBeta, add_comm b a, mul_comm (Gamma b) (Gamma a)]

private lemma Scaled.step {k p : ℕ} (h : Scaled k p) : Scaled k (p + 1) := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hd⟩ := hf.diff
  have hc : (-((p : ℂ) + 1))⁻¹ ∈ B := by
    simpa only [Rat.cast_inv, Rat.cast_neg, Rat.cast_add, Rat.cast_one, Rat.cast_natCast] using
      rat_mem (-((p : ℚ) + 1))⁻¹
  refine ⟨_, (Poly.const hc).mul ((((Poly.left 0).sub (.total 0)).mul hf).add hg),
    fun a b ha hb => ?_⟩
  have hβ := (realBeta_derivative a b ha.1 hb.1).ofReal_comp
  have hprod := hβ.mul (hd a b ha.1 hb.1)
  have hev : (fun x => series k p x b) =ᶠ[𝓝 a]
      (fun x => (realBeta x b : ℂ) * f x b) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
    exact he x b hx hb
  have hv := (series_deriv k p ha.1 hb.1).unique (hprod.congr_of_eventuallyEq hev)
  rw [Complex.ofReal_mul, Complex.ofReal_sub, ← realPsi_complex a ha.1,
    ← realPsi_complex (a + b) (add_pos ha.1 hb.1)] at hv
  have hne : -((p : ℂ) + 1) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast p.succ_ne_zero)
  simp only [psi, iteratedDeriv_zero, ite_true, add_sub_add_right_eq_sub]
  apply mul_left_cancel₀ hne
  rw [hv]
  field_simp

private lemma scaled_all (k p : ℕ) : Scaled k p := by
  have go (i j : ℕ) (h : Scaled i 0) : Scaled i j := by
    induction j with
    | zero => exact h
    | succ _ ih => exact ih.step
  exact go k p (go 0 k scaled_zero).swap

/-- The substitution $u=t^4$ identifies $B(1/4,1/2)$ with twice the lemniscate
constant. The change of variables follows the approach to the cubic substitution in
`MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinRealPeriodEqBetaGamma`. -/
private lemma beta_quarter : realBeta (1 / 4) (1 / 2) =
    4 * ∫ t in (0 : ℝ)..1, (√(1 - t ^ 4))⁻¹ := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun t : ℝ => t ^ 4) (f' := fun t : ℝ => 4 * t ^ 3)
    (g := fun u : ℝ => u ^ (1 / 4 - 1 : ℝ) * (1 - u) ^ (1 / 2 - 1 : ℝ))
    (a := 0) (b := 1) (continuousOn_id.pow 4)
    (fun x _ => by simpa using hasDerivAt_pow 4 x) (fun x hx => by
      have hx' : 0 < x := by simpa using hx.1
      positivity)
  simp only [Function.comp_apply, zero_pow (by decide : (4 : ℕ) ≠ 0), one_pow] at h
  rw [← realBeta_integral _ _ (by norm_num) (by norm_num),
    MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht4 : 0 ≤ 1 - t ^ 4 := sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2)
  have ht' : (t ^ 4) ^ (1 / 4 - 1 : ℝ) * t ^ 3 = 1 := by
    rw [← rpow_natCast t 4, ← rpow_mul ht.1.le, ← rpow_natCast t 3, ← rpow_add ht.1]
    norm_num
  rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, rpow_neg ht4, sqrt_eq_rpow]
  linear_combination 4 * ((1 - t ^ 4) ^ (1 / 2 : ℝ))⁻¹ * ht'

private lemma beta_three_quarter : realBeta (3 / 4) (1 / 2) =
    π / (2 * ∫ t in (0 : ℝ)..1, (√(1 - t ^ 4))⁻¹) * 2 := by
  rw [show (2 * ∫ t in (0 : ℝ)..1, (√(1 - t ^ 4))⁻¹) = realBeta (1 / 4) (1 / 2) / 2 by
    rw [beta_quarter]; ring]
  unfold realBeta
  rw [show (1 / 4 + 1 / 2 : ℝ) = 3 / 4 by norm_num,
    show (3 / 4 + 1 / 2 : ℝ) = 1 / 4 + 1 by norm_num,
    Gamma_add_one (by norm_num : (1 / 4 : ℝ) ≠ 0), Gamma_one_half_eq]
  have h₁ := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have h₃ := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  field_simp
  ring_nf
  simp [sq_sqrt pi_pos.le]

private noncomputable def weight (k p m n : ℕ) : ℂ :=
  generalizedHyperharmonic n k (1 / 2) / (((n + m).choose m : ℂ) * (n + 3 / 4 : ℂ) ^ p)

private def Represented (k p m : ℕ) : Prop :=
  ∃ q : ℚ, ∃ x ∈ B, HasSum (weight k p m) (q + (realBeta (3 / 4) (1 / 2) : ℂ) * x)

private lemma unweighted (k p : ℕ) : Represented k (p + 1) 0 := by
  obtain ⟨f, hf, h⟩ := scaled_all k p
  have ha : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hb : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨0, _, hf.eval, ?_⟩
  rw [Rat.cast_zero, zero_add, ← h _ _ ha hb]
  refine (series_dual k p ha.1 hb.1).1.congr_fun fun n => ?_
  norm_num [weight, term, show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num]

open hyperharmonicEulerSum_duality in
private lemma rational_boundary (k m : ℕ) : Represented k 0 (m + 1) := by
  have hs := (boundary_hasSum (1 / 2) m k (by
    norm_num; linarith [Nat.cast_nonneg (α := ℝ) m])).mul_left ((m : ℂ) + 1)
  refine ⟨((m : ℚ) + 1) * (1 / (m + 1 - 1 / 2 : ℚ) ^ (k + 1)), 0, (B).zero_mem, ?_⟩
  rw [mul_zero, add_zero]
  push_cast
  refine hs.congr_fun fun n => ?_
  rw [weight, harmonic_eq_coeff, boundary, pow_zero, mul_one,
    Nat.cast_choose ℂ (by omega : m + 1 ≤ n + (m + 1)), Nat.add_sub_cancel,
    ← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hne : (n : ℂ) + m + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + m)
  have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp [Nat.factorial_ne_zero]

-- Splitting n+m+1 into (n+3/4) + (m+1/4) removes one of the two denominators.
private lemma weight_step (k p m n : ℕ) :
    weight k (p + 1) (m + 1) n =
      (((m : ℂ) + 1) * weight k (p + 1) m n - weight k p (m + 1) n) / (m + 1 / 4 : ℂ) := by
  have h₁ : (m : ℂ) + 1 / 4 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h₂ : (n : ℂ) + 3 / 4 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₃ : ((n + m).choose m : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : m ≤ n + m)).ne'
  have h₄ : ((n + (m + 1)).choose (m + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : m + 1 ≤ n + (m + 1))).ne'
  have h : ((n : ℂ) + 3 / 4 + (m + 1 / 4)) * (n + m).choose m =
      ((n + (m + 1)).choose (m + 1) : ℂ) * (m + 1) := by
    rw [← Nat.add_assoc, show (n : ℂ) + 3 / 4 + (m + 1 / 4) = n + m + 1 by ring]
    exact_mod_cast Nat.add_one_mul_choose_eq (n + m) m
  unfold weight
  generalize (n : ℂ) + 3 / 4 = x at h₂ h ⊢
  generalize (m : ℂ) + 1 / 4 = y at h₁ h ⊢
  rw [pow_succ]
  field_simp
  linear_combination generalizedHyperharmonic n k (1 / 2) * h

private lemma weighted_step {k p m : ℕ} (hu : Represented k (p + 1) m)
    (hv : Represented k p (m + 1)) : Represented k (p + 1) (m + 1) := by
  obtain ⟨q, x, hx, hu⟩ := hu
  obtain ⟨r, y, hy, hv⟩ := hv
  let d : ℚ := m + 1 / 4
  have hs := ((hu.mul_left ((m : ℂ) + 1)).sub hv).div_const (d : ℂ)
  refine ⟨((m + 1 : ℚ) * q - r) / d, _, (B).mul_mem
    ((B).sub_mem ((B).mul_mem ((B).add_mem ((B).natCast_mem m) (B).one_mem) hx) hy)
    (rat_mem d⁻¹), ?_⟩
  convert hs.congr_fun (g := weight k (p + 1) (m + 1)) (fun n => by
    rw [weight_step]; dsimp [d]; push_cast; rfl) using 1
  push_cast
  ring

private lemma weighted (k p : ℕ) : ∀ m, Represented k (p + 1) (m + 1) := by
  have step (i : ℕ) (h : ∀ m, Represented k i (m + 1)) : ∀ m, Represented k (i + 1) (m + 1) := by
    intro m
    induction m with
    | zero => exact weighted_step (unweighted k i) (h 0)
    | succ m ih => exact weighted_step ih (h (m + 1))
  induction p with
  | zero => exact step 0 (rational_boundary k)
  | succ p ih => exact step (p + 1) ih

end OddHarmonicPeriods

open OddHarmonicPeriods in
/-- **Central binomial odd harmonic sums over $\binom{n+m}{m}$ at the shift $3/4$.** Let $O_n(k)$
denote the depth-$k$ odd harmonic number, let $\beta(s) = \sum_{n \ge 0} (-1)^n / (2n+1)^s$ be the
Dirichlet beta function, let
$B = \mathbb{Q}[\log 2, \pi, \zeta(3), \zeta(5), \ldots, \beta(2), \beta(4), \ldots] \subseteq
\mathbb{C}$, and let $\varpi = 2 \int_0^1 dt / \sqrt{1 - t^4}$ be the lemniscate constant. For
integers $k \ge 0$, $p \ge 1$ and $m \ge 1$, the series
$$\sum_{n \ge 0} \frac{\binom{2n}{n} O_n(k)}{4^n \binom{n+m}{m} (n + 3/4)^p}$$
converges, and its sum equals $q + (\pi / \varpi) x$ for some rational number $q$ and some
$x \in B$.

The terms with $n < k$ vanish, since $O_n(k) = 0$ for $n < k$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 10, fourth statement (`integers-2026-A81-cor-10`). -/
public theorem centralBinom_oddMultipleHarmonic_div_choose_three_quarter_sum_mem
    (k p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
        (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + 3 / 4) ^ p)) ∧
      ∃ q : ℚ, ∃ x ∈ eulerSumBetaPeriodAlgebra,
        ((∑' n : ℕ, ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
          (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + 3 / 4) ^ p) : ℝ) : ℂ) =
          q + ((π / (2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹) : ℝ) : ℂ) * x := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨q, x, hx, hs⟩ := weighted k p m
  let f (n : ℕ) := ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
    (4 ^ n * ((n + (m + 1)).choose (m + 1) : ℝ) * ((n : ℝ) + 3 / 4) ^ (p + 1))
  have ht := hs.congr_fun (g := fun n => (f n : ℂ)) (by
    intro n
    rw [weight, generalizedHyperharmonic_half_eq]
    unfold f
    push_cast
    rw [div_mul_eq_mul_div, div_div, ← mul_assoc])
  refine ⟨Complex.summable_ofReal.mp ht.summable, q, 2 * x,
    eulerSumBetaPeriodAlgebra.mul_mem (by simp) hx, ?_⟩
  rw [Complex.ofReal_tsum, ht.tsum_eq, beta_three_quarter, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_assoc]

end MetaMathlibExt
