/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import MathlibExt.InformationTheory.ConditionalMutualInformation
public import MathlibExt.Probability.IIDRepeatProbability
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import MathlibExt.InformationTheory.HammingBallVolume

/-!
# Finite information measures: agreement with Mathlib and extremal values

This module leaves the existing definitions untouched.
It proves the agreement of the repository API in bits over finite laws
with Mathlib objects and the extremal values of entropy.

## Main results

* `shannonEntropy_eq_binEntropy_div_log_two`: the bit entropy of a binary
  finite law on `Bool` equals Mathlib binary entropy in nats evaluated at
  the mass of `true`, divided by log 2. It holds for every binary finite
  law on `Bool` with no further hypotheses.
* `shannonEntropy_eq_qaryEntropy_div_log_two`: the bit entropy of a q-ary
  symmetric finite law equals Mathlib q-ary entropy in nats divided by log 2.
  It holds when one distinguished outcome has mass `1 - p` and every other
  outcome has equal mass `p / (q - 1)`, where `q` is the alphabet size,
  under exactly those two hypotheses on the masses.
* `shannonEntropy_le_logb_card`: the bit entropy of a finite law is at most
  log base 2 of the alphabet size. It holds for every finite law.
* `shannonEntropy_eq_logb_card_iff`: the bit entropy of a finite law equals
  log base 2 of the alphabet size iff the law is uniform. It holds for every
  finite law on a nonempty alphabet.
* `shannonEntropy_eq_zero_iff`: the bit entropy of a finite law equals zero
  iff the law is deterministic, supported on a single point. It holds for
  every finite law.
* `klDiv_toMeasure_eq_top_iff`: the measure KL divergence of two finite laws
  is infinite iff some outcome has second mass zero and first mass nonzero,
  on a finite type with measurable singletons.
* `klDiv_toMeasure_eq_ofReal_sum`: under the hypothesis that the first mass
  is zero whenever the second mass is zero, the measure KL divergence of two
  finite laws equals the ofReal lift of the finite sum of p log (p / q),
  on a finite type with measurable singletons.
* `klDiv_toMeasure_eq_zero_iff`: the measure KL divergence of two probability
  mass functions equals zero iff the two laws are equal. It holds for every
  pair on any type with measurable singletons, with no finiteness of the alphabet.
* `finiteMutualInformation_eq_toReal_klDiv_div_log_two`: finite mutual
  information in bits equals the toReal KL divergence in nats between
  the joint law and the product of the marginal measures, divided by log 2.
  It holds for every finite joint law on two finite types with measurable
  singletons.
* `finiteMutualInformation_eq_sub_finiteConditionalEntropy`: finite mutual
  information equals the entropy of the second marginal minus the conditional
  entropy, where the conditional entropy conditions on the first coordinate.
  It holds for every finite joint law.
* `finiteMutualInformation_nonneg`: the real projection of mutual information
  is nonnegative. It holds for every law of a pair, with no finiteness
  hypothesis on the two types. This is a statement about the real projection,
  not by itself a finiteness assertion about the extended value. When the
  extended mutual information is finite, the real projection is the mutual
  information in bits. When the extended mutual information is infinite, the
  real projection is zero.

## Results proved elsewhere

Gibbs inequality is `shannonEntropy_le_crossEntropy`, with equality case
`crossEntropy_eq_shannonEntropy_iff`. The decomposition of cross entropy is
`crossEntropy_eq_shannonEntropy_add_klDiv`. Chain rules are
`shannonEntropy_eq_add_finiteConditionalEntropy` and
`finiteMutualInformation_chain_rule`. Nonnegativity of conditional mutual
information is `finiteConditionalMutualInformation_nonneg`. Data processing
is `finiteMutualInformation_le_left_of_markov`,
`finiteMutualInformation_le_right_of_markov`,
`InformationTheory.klDiv_comp_right_le`, `InformationTheory.klDiv_map_le`
and `measureMutualInformation_comp_le`. The two finite-law inequalities and
the two kernel forms carry a Markov hypothesis or a Markov kernel, while
`InformationTheory.klDiv_map_le` is for a measurable map. Pinsker
inequality is `pinsker_pmf`. Nats crosswalks are
`shannonEntropyNats_eq_mul_log_two`, `shannonEntropy_mul_log_two` and
`mutualInfo_eq_finiteMutualInformation`. The binary symmetric channel value
with uniform input is `bsc_finiteMutualInformation_uniform`. Data processing and Pinsker are
cited here, not re-proved. KL divergence is measured in nats on the
measures, entropy and mutual information in bits, and the Pinsker right
side in the extended nonnegative reals.

## References

* Y. Polyanskiy and Y. Wu, Information Theory: From Coding to Learning,
  Cambridge University Press, 2025, Theorem 1.4 (entropy bounds and equality
  cases), Theorem 2.3 (information inequality), Theorem 2.17 and Theorem 3.7
  (data processing), Theorems 3.2 and 3.4 (mutual information).
* T. M. Cover and J. A. Thomas, Elements of Information Theory, 2nd edition,
  Wiley, 2006, section 2.1 for the binary entropy function. The q-ary
  agreement is with the Mathlib definition `Real.qaryEntropy`.
-/

@[expose] public section

namespace InformationTheory

open MeasureTheory
open scoped ENNReal

private theorem qaryEntropy_eq_mul_log_add_binEntropy (q : ℕ) (p : ℝ) :
    Real.qaryEntropy q p = p * Real.log ((q : ℝ) - 1) + Real.binEntropy p := by
  rw [MathlibExt.InformationTheory.HammingBallVolume.qaryEntropy_eq,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  ring

/-- The real masses of a probability mass function on a finite type sum to `1`. -/
private theorem sum_toReal_pmf {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a),
    ← tsum_fintype (L := .unconditional α), p.tsum_coe, ENNReal.toReal_one]

theorem shannonEntropy_iidTuple {α : Type*} [Fintype α] (p : PMF α) (n : ℕ) :
    shannonEntropy (p.iidTuple n) = n * shannonEntropy p := by
  induction n with
  | zero => simp [shannonEntropy]
  | succ n ih =>
    have split (x : α) (y : Fin n → α) : p.iidTuple (n + 1) (Fin.cons x y) =
        p x * p.iidTuple n y := by
      simp [Fin.prod_univ_succ]
    have step : shannonEntropy (p.iidTuple (n + 1)) =
        shannonEntropy p + shannonEntropy (p.iidTuple n) := by
      simp only [shannonEntropy, ← add_div]
      congr 1
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, split, ENNReal.toReal_mul, Real.negMulLog_mul,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_toReal_pmf, one_mul]
    rw [step, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- **Entropy of a law on two outcomes.** For a probability mass function $r$ on `Bool`, the
Shannon entropy of $r$ in bits is $h(r(\mathrm{true})) / \ln 2$, where
$h(t) = -t \ln t - (1 - t) \ln (1 - t)$ is Mathlib's binary entropy function in nats. -/
theorem shannonEntropy_eq_binEntropy_div_log_two (r : PMF Bool) :
    shannonEntropy r = Real.binEntropy (r true).toReal / Real.log 2 := by
  have hmass := sum_toReal_pmf r
  rw [Fintype.sum_bool] at hmass
  have hfalse : (r false).toReal = 1 - (r true).toReal := by linarith
  unfold shannonEntropy
  rw [Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hfalse]

/-- **Entropy of a q-ary symmetric law.** Let $\alpha$ be a finite alphabet with $q$ letters, let
$a_0 \in \alpha$ and let $r$ be a probability mass function with $r(a_0) = 1 - p$ and
$r(a) = p / (q - 1)$ for every $a \neq a_0$. Then the Shannon entropy of $r$ in bits is
$H_q(p) / \ln 2$, where $H_q(p) = p \ln (q - 1) - p \ln p - (1 - p) \ln (1 - p)$ is Mathlib's
q-ary entropy function in nats. -/
theorem shannonEntropy_eq_qaryEntropy_div_log_two {α : Type*} [Fintype α] (r : PMF α) (a₀ : α)
    {p : ℝ} (h₀ : (r a₀).toReal = 1 - p)
    (h₁ : ∀ a, a ≠ a₀ → (r a).toReal = p / ((Fintype.card α : ℝ) - 1)) :
    shannonEntropy r = Real.qaryEntropy (Fintype.card α) p / Real.log 2 := by
  classical
  have hmass := sum_toReal_pmf r
  by_cases hcard : Fintype.card α = 1
  · have hcard0 : (Finset.univ.erase a₀).card = 0 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, hcard]
    have herase : Finset.univ.erase a₀ = (∅ : Finset α) := Finset.card_eq_zero.mp hcard0
    have hsum : ∑ a, (r a).toReal = (r a₀).toReal := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀), herase, Finset.sum_empty,
        add_zero]
    have hp0 : p = 0 := by rw [hsum, h₀] at hmass; linarith
    subst hp0
    rw [hcard, Real.qaryEntropy_zero, zero_div]
    unfold shannonEntropy
    have hsum2 : ∑ a, Real.negMulLog (r a).toReal = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀), herase, Finset.sum_empty,
        add_zero, h₀]
      simp
    rw [hsum2, zero_div]
  · by_cases hp : p = 0
    · subst hp
      rw [Real.qaryEntropy_zero, zero_div]
      unfold shannonEntropy
      have hsum0 : ∑ a, Real.negMulLog (r a).toReal = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        by_cases ha : a = a₀
        · subst ha; rw [h₀]; simp
        · rw [h₁ a ha]; simp
      rw [hsum0, zero_div]
    · have : Nonempty α := ⟨a₀⟩
      have hcard2 : 2 ≤ Fintype.card α := by
        have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr inferInstance
        omega
      have hsub_pos : (0:ℝ) < (Fintype.card α : ℝ) - 1 := by
        have h2 : (2:ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard2
        linarith
      have hsub : (Fintype.card α : ℝ) - 1 ≠ 0 := ne_of_gt hsub_pos
      have hsplit : ∑ a, Real.negMulLog (r a).toReal = Real.negMulLog (1 - p) +
          ((Fintype.card α : ℝ) - 1) * Real.negMulLog (p / ((Fintype.card α : ℝ) - 1)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀), h₀]
        congr 1
        have hconst : ∀ x ∈ Finset.univ.erase a₀, Real.negMulLog (r x).toReal =
            Real.negMulLog (p / ((Fintype.card α : ℝ) - 1)) :=
          fun x hx => by rw [h₁ x (Finset.ne_of_mem_erase hx)]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, nsmul_eq_mul]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
      have hmain : ((Fintype.card α : ℝ) - 1) *
          Real.negMulLog (p / ((Fintype.card α : ℝ) - 1)) =
          p * Real.log ((Fintype.card α : ℝ) - 1) + Real.negMulLog p := by
        unfold Real.negMulLog
        rw [Real.log_div hp hsub]
        field_simp
        ring
      unfold shannonEntropy
      rw [hsplit, qaryEntropy_eq_mul_log_add_binEntropy,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hmain]
      ring

private theorem crossEntropy_uniformFintype {α : Type*} [Fintype α] [Nonempty α] (p : PMF α) :
    crossEntropy p (PMF.uniformFintype α) = ENNReal.ofReal (Real.logb 2 (Fintype.card α)) := by
  have hne : (Fintype.card α : ℝ≥0∞)⁻¹ ≠ 0 := by
    simp [ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]
  have hterm : surprisal ((Fintype.card α : ℝ≥0∞)⁻¹) =
      ENNReal.ofReal (Real.logb 2 (Fintype.card α)) := by
    rw [surprisal_of_ne_zero hne, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Real.logb_inv]
    congr 1
    exact neg_neg _
  unfold crossEntropy
  simp only [PMF.uniformFintype_apply, hterm]
  rw [← Finset.sum_mul, ← tsum_fintype (L := .unconditional α), p.tsum_coe, one_mul]

/-- **Entropy is at most the logarithm of the alphabet size.** For a probability mass function
$p$ on a finite alphabet $\alpha$, $H(p) \le \log_2 |\alpha|$ in bits. -/
theorem shannonEntropy_le_logb_card {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropy p ≤ Real.logb 2 (Fintype.card α) := by
  obtain ⟨a, -⟩ := p.support_nonempty
  have : Nonempty α := ⟨a⟩
  let : MeasurableSpace α := ⊤
  have hlogb : (0:ℝ) ≤ Real.logb 2 (Fintype.card α) :=
    Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr Fintype.card_pos)
  have h : ENNReal.ofReal (shannonEntropy p) ≤ crossEntropy p (PMF.uniformFintype α) :=
    shannonEntropy_le_crossEntropy (p := p) (q := PMF.uniformFintype α)
  rw [crossEntropy_uniformFintype] at h
  exact (ENNReal.ofReal_le_ofReal_iff hlogb).mp h

/-- **Only the uniform law attains the maximal entropy.** For a probability mass function $p$ on
a nonempty finite alphabet $\alpha$, $H(p) = \log_2 |\alpha|$ in bits if and only if $p$ is the
uniform law on $\alpha$. -/
theorem shannonEntropy_eq_logb_card_iff {α : Type*} [Fintype α] [Nonempty α] (p : PMF α) :
    shannonEntropy p = Real.logb 2 (Fintype.card α) ↔ p = PMF.uniformFintype α := by
  let : MeasurableSpace α := ⊤
  have hentropy : (0:ℝ) ≤ shannonEntropy p := shannonEntropy_nonneg (p := p)
  have hlogb : (0:ℝ) ≤ Real.logb 2 (Fintype.card α) :=
    hentropy.trans (shannonEntropy_le_logb_card p)
  constructor
  · intro h
    have hof : crossEntropy p (PMF.uniformFintype α) = ENNReal.ofReal (shannonEntropy p) := by
      rw [crossEntropy_uniformFintype, h]
    rw [crossEntropy_eq_shannonEntropy_iff] at hof
    exact hof.symm
  · rintro rfl
    have hself : crossEntropy (PMF.uniformFintype α) (PMF.uniformFintype α) =
        ENNReal.ofReal (shannonEntropy (PMF.uniformFintype α)) := by
      rw [crossEntropy_eq_shannonEntropy_iff]
    rw [crossEntropy_uniformFintype] at hself
    exact (ENNReal.ofReal_eq_ofReal_iff hentropy hlogb).mp hself.symm

/-- **Only point masses have zero entropy.** For a probability mass function $p$ on a finite
alphabet, $H(p) = 0$ if and only if $p$ is the point mass at some outcome. -/
theorem shannonEntropy_eq_zero_iff {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropy p = 0 ↔ ∃ a, p = PMF.pure a := by
  constructor
  · intro h
    unfold shannonEntropy at h
    have hlog2 : Real.log 2 ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    have hsum : ∑ a, Real.negMulLog (p a).toReal = 0 :=
      (div_eq_zero_iff.mp h).resolve_right hlog2
    have hnonneg : ∀ a ∈ Finset.univ, (0:ℝ) ≤ Real.negMulLog (p a).toReal := by
      intro a _
      apply Real.negMulLog_nonneg ENNReal.toReal_nonneg
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal (p.apply_ne_top a) ENNReal.one_ne_top).mpr
        (p.coe_le_one a)
    have heach := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
    obtain ⟨a, ha⟩ := p.support_nonempty
    have hzero := heach a (Finset.mem_univ a)
    have hpa0 : (p a).toReal ≠ 0 := by
      rw [ENNReal.toReal_ne_zero]
      exact ⟨(p.mem_support_iff a).mp ha, p.apply_ne_top a⟩
    have hlog : Real.log (p a).toReal = 0 := by
      unfold Real.negMulLog at hzero
      rcases mul_eq_zero.mp hzero with h' | h'
      · exact absurd (neg_eq_zero.mp h') hpa0
      · exact h'
    have hmass1 : (p a).toReal = 1 := by
      rcases Real.log_eq_zero.mp hlog with h3 | h3 | h3
      · exact absurd h3 hpa0
      · exact h3
      · have hnn : (0:ℝ) ≤ (p a).toReal := ENNReal.toReal_nonneg
        linarith
    have hpa1 : p a = 1 := by
      have hh := congrArg ENNReal.ofReal hmass1
      rwa [ENNReal.ofReal_toReal (p.apply_ne_top a), ENNReal.ofReal_one] at hh
    have hsupp : p.support = {a} := (PMF.apply_eq_one_iff p a).mp hpa1
    refine ⟨a, PMF.ext fun b => ?_⟩
    by_cases hb : b = a
    · subst hb
      rw [hpa1, PMF.pure_apply_self]
    · have hbmem : b ∉ p.support := by rw [hsupp]; simp [hb]
      have hpb0 : p b = 0 := by
        by_contra hz
        exact hbmem ((p.mem_support_iff b).mpr hz)
      rw [hpb0, PMF.pure_apply_of_ne _ _ hb]
  · rintro ⟨a, rfl⟩
    exact shannonEntropy_pure (a := a)

/-- **Divergence of finite laws is infinite exactly off support inclusion.** For probability mass
functions $p$ and $q$ on a finite type with measurable singletons,
$\mathrm{KL}(p \parallel q) = \infty$ if and only if some outcome has $q(a) = 0$ and
$p(a) \neq 0$. -/
theorem klDiv_toMeasure_eq_top_iff {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} :
    klDiv p.toMeasure q.toMeasure = ∞ ↔ ∃ a, q a = 0 ∧ p a ≠ 0 := by
  constructor
  · intro htop
    by_contra hcon
    push Not at hcon
    exact klDiv_ne_top (toMeasure_absolutelyContinuous hcon) Integrable.of_finite htop
  · rintro ⟨a, hqa, hpa⟩
    apply klDiv_of_not_ac
    intro hac
    have hq : q.toMeasure {a} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
      exact hqa
    have hp : p.toMeasure {a} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
      exact hpa
    exact hp (hac hq)

/-- **Divergence of finite laws as a finite sum.** For probability mass functions $p$ and $q$ on
a finite type with measurable singletons such that $p(a) = 0$ whenever $q(a) = 0$,
$\mathrm{KL}(p \parallel q) = \sum_a p(a) \ln (p(a) / q(a))$ in $[0, \infty]$, natural logarithm,
where a term with $p(a) = 0$ is $0$. -/
theorem klDiv_toMeasure_eq_ofReal_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hpq : ∀ a, q a = 0 → p a = 0) :
    klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) := by
  have hfin : klDiv p.toMeasure q.toMeasure ≠ ∞ :=
    klDiv_ne_top (toMeasure_absolutelyContinuous hpq) Integrable.of_finite
  rw [← toReal_klDiv_toMeasure hpq, ENNReal.ofReal_toReal hfin]

/-- **Information inequality, equality case, for laws.** For probability mass functions $p$ and
$q$ on a type with measurable singletons, $\mathrm{KL}(p \parallel q) = 0$ if and only if
$p = q$. -/
theorem klDiv_toMeasure_eq_zero_iff {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {p q : PMF α} :
    klDiv p.toMeasure q.toMeasure = 0 ↔ p = q := by
  rw [klDiv_eq_zero_iff, PMF.toMeasure_inj]

/-- **Mutual information is the divergence from the product of the marginals.** For a law $p$ of
a pair $(X, Y)$ on finite types with measurable singletons, the mutual information in bits is
$\mathrm{KL}(p \parallel p_X \otimes p_Y) / \ln 2$, where the divergence is in nats. -/
theorem finiteMutualInformation_eq_toReal_klDiv_div_log_two {α β : Type*} [Fintype α]
    [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF (α × β)) :
    finiteMutualInformation p =
      (klDiv p.toMeasure ((p.map Prod.fst).toMeasure.prod (p.map Prod.snd).toMeasure)).toReal /
        Real.log 2 := by
  rw [finiteMutualInformation_eq, toReal_klDiv_prod]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  field_simp

/-- **Mutual information is entropy minus conditional entropy.** For a law $p$ of a pair
$(X, Y)$ on finite types, $I(X; Y) = H(Y) - H(Y \mid X)$ in bits, where $H(Y \mid X)$ is the
conditional entropy of the second coordinate given the first. -/
theorem finiteMutualInformation_eq_sub_finiteConditionalEntropy {α β : Type*} [Fintype α]
    [Fintype β] (p : PMF (α × β)) :
    finiteMutualInformation p = shannonEntropy (p.map Prod.snd) - finiteConditionalEntropy p := by
  rw [finiteMutualInformation_eq]
  have h := shannonEntropy_eq_add_finiteConditionalEntropy p
  linarith

/-- **The real projection of mutual information is nonnegative.** For a law `p` of a pair,
the value `finiteMutualInformation p` is at least `0`. This value is the `toReal` projection
of the extended mutual information: it is the mutual information in bits when the extended
value is finite, and it is `0` when the extended value is infinite. -/
theorem finiteMutualInformation_nonneg {α β : Type*} (p : PMF (α × β)) :
    0 ≤ finiteMutualInformation p := by
  unfold finiteMutualInformation
  exact ENNReal.toReal_nonneg

end InformationTheory
