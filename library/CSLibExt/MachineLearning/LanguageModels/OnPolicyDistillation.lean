/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import MathlibExt.InformationTheory.FiniteEntropy
import CSLibExt.Privacy.PrivacyLoss
import MathlibExt.Probability.FiniteProbability

/-!
# On-policy and off-policy distillation of a law on answers of $H$ tokens into independent tokens

A teacher law $T$ on answers $y = (y_0, \dots, y_{H-1})$ of $H \ge 1$ tokens from a finite set $V$
is distilled into a student that draws its $H$ tokens independently, the token at position $t$ from
a law $s_t$ on $V$. The student law is the product $S = s_0 \otimes \dots \otimes s_{H-1}$: a
student of this kind cannot represent correlations between tokens. Distillation on the teacher's
answers (off-policy) minimizes the forward divergence $D(T \| S)$; here on-policy distillation
minimizes the reverse divergence $D(S \| T)$, an expectation over the student's answers.
Divergences are the
Kullback–Leibler divergences of the laws as measures, with values in $[0, \infty]$, infinite when
the first law charges an answer that the second does not; $D(P \| Q)$ denotes the divergence of $P$
from $Q$.

* `forward_divergence_eq`: for every teacher law $T$ and token laws $s_t$,
  $D(T \| \otimes_t s_t) = D(T \| \otimes_t T_t) + \sum_t D(T_t \| s_t)$ in $[0, \infty]$, where
  $T_t$ is the marginal of $T$ at position $t$.
* `forward_minimizer`: for every teacher law $T$, $D(T \| \otimes_t T_t)$ is finite, and it is the
  least forward divergence of a student with independent tokens, reached if and only if
  $s_t = T_t$ for every $t$: the off-policy student is the product of the marginals of the teacher.
* `twoModeTeacher`: the teacher on answers of $H$ tokens from $\{\mathrm{true}, \mathrm{false}\}$
  that writes all true or all false, with probability $1/2$ each (the point mass at the empty answer
  when $H = 0$).
* `reverse_divergence_twoModeTeacher`: for $H \ge 2$ and every student with independent tokens, the
  reverse divergence from this teacher is $\log 2$ for the two students that write all true or all
  false with probability $1$, and $\infty$ for every other student; these two students are the
  on-policy students.
* `forward_student_twoModeTeacher`: for $H \ge 1$, every marginal of this teacher gives mass $1/2$
  to each token, the off-policy student writes one of the two answers of the teacher with
  probability $2/2^H$, and its forward divergence is $(H - 1) \log 2$.

**Reading.** For a student with independent tokens, distillation on the answers of a teacher on
answers of $H$ tokens from a finite set produces the product of the marginals of the teacher,
whatever the teacher. For the teacher that
writes one of two answers of $H \ge 2$ tokens, this student writes an answer of the teacher with
probability $2/2^H$, which is $2^{-19}$ for $H = 20$; minimizing the reverse divergence yields a
student that writes one of the two answers of the teacher with probability $1$, at reverse
divergence $\log 2$.

## References

* R. Agarwal et al., *On-Policy Distillation of Language Models: Learning from Self-Generated
  Mistakes*, International Conference on Learning Representations (ICLR), 2024.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Theorem 2.5.3,
  eq. (2.67).
* Y. Gu, L. Dong, F. Wei and M. Huang, *MiniLLM: Knowledge Distillation of Large Language Models*,
  International Conference on Learning Representations (ICLR), 2024.
* T. Minka, *Divergence Measures and Message Passing*, technical report, Microsoft Research, 2005.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
  16 August 2024, §4.1, Theorem 4.3, p. 69.
-/

@[expose] public section

open MeasureTheory InformationTheory Finset CSLibExt.Privacy
open scoped ENNReal

namespace Cslib.MachineLearning.Distillation

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] {H : ℕ}

-- The law of independent tokens drawn from `s 0, …, s (H - 1)`, as a probability mass function.
private noncomputable def prodPMF [Fintype V] (s : Fin H → PMF V) : PMF (Fin H → V) :=
  PMF.ofFintype (fun y => ∏ t, s t (y t)) (by
    rw [← Fintype.prod_sum (fun t v => s t v)]
    exact Finset.prod_eq_one fun t _ => by rw [← (s t).tsum_coe, tsum_fintype])

-- The product of the token laws is the law of independent tokens.
private theorem pi_eq_prodPMF [Fintype V] (s : Fin H → PMF V) :
    Measure.pi (fun t => (s t).toMeasure) = (prodPMF s).toMeasure := by
  refine Measure.ext_of_singleton fun y => ?_
  rw [← Set.univ_pi_singleton, Measure.pi_pi, Set.univ_pi_singleton,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton y)]
  simp only [prodPMF, PMF.ofFintype_apply]
  exact Finset.prod_congr rfl fun t _ =>
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)

-- The marginal of a law of sequences at position `t`, integrated against a function of a token.
omit [MeasurableSpace V] [MeasurableSingletonClass V] in
private theorem sum_marginal [Fintype V] (T : PMF (Fin H → V)) (t : Fin H) (f : V → ℝ) :
    ∑ y, (T y).toReal * f (y t) = ∑ v, ((T.map fun y => y t) v).toReal * f v := by
  simp only [PMF.map_apply, tsum_fintype]
  symm
  rw [Finset.sum_congr rfl fun v _ => by
    rw [ENNReal.toReal_sum fun y _ => by split_ifs <;> simp [T.apply_ne_top], Finset.sum_mul]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (y t)]
  · rw [ite_eq_left rfl]
  · intro v _ hv
    rw [ite_eq_right hv, ENNReal.toReal_zero, zero_mul]
  · simp

-- A mass of the marginal is at least the mass of every sequence with that token.
omit [MeasurableSpace V] [MeasurableSingletonClass V] in
private theorem le_marginal (T : PMF (Fin H → V)) (t : Fin H) (y : Fin H → V) :
    T y ≤ (T.map fun y => y t) (y t) := by
  rw [PMF.map_apply]
  refine le_trans ?_ (le_tsum _ y)
  rw [ite_eq_left rfl]

-- `a log (a / b) = a (log a - log b)` as soon as `b ≠ 0` whenever `a ≠ 0`.
private theorem mul_log_div {a b : ℝ} (h : a ≠ 0 → b ≠ 0) :
    a * Real.log (a / b) = a * (Real.log a - Real.log b) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Real.log_div ha (h ha)]

-- The divergence from a law of sequences to independent tokens, when every token of a sequence of
-- positive probability has positive probability: entropy part minus cross terms of the marginals.
private theorem toReal_klDiv_prodPMF [Fintype V] (T : PMF (Fin H → V)) (q : Fin H → PMF V)
    (hq : ∀ y, T y ≠ 0 → ∀ t, q t (y t) ≠ 0) :
    (klDiv T.toMeasure (prodPMF q).toMeasure).toReal =
      ∑ y, (T y).toReal * Real.log (T y).toReal -
        ∑ t, ∑ v, ((T.map fun y => y t) v).toReal * Real.log (q t v).toReal := by
  have hac : ∀ y, prodPMF q y = 0 → T y = 0 := by
    intro y hy
    by_contra hT
    simp only [prodPMF, PMF.ofFintype_apply, Finset.prod_eq_zero_iff] at hy
    obtain ⟨t, -, ht⟩ := hy
    exact hq y hT t ht
  rw [toReal_klDiv_toMeasure hac]
  have hy : ∀ y, (T y).toReal * Real.log ((T y).toReal / (prodPMF q y).toReal) =
      (T y).toReal * Real.log (T y).toReal -
        ∑ t, (T y).toReal * Real.log (q t (y t)).toReal := by
    intro y
    by_cases hT : T y = 0
    · simp [hT]
    · have hpos : ∀ t, (q t (y t)).toReal ≠ 0 := fun t =>
        ENNReal.toReal_ne_zero.2 ⟨hq y hT t, (q t).apply_ne_top _⟩
      have hTr : (T y).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hT, T.apply_ne_top _⟩
      simp only [prodPMF, PMF.ofFintype_apply, ENNReal.toReal_prod]
      rw [Real.log_div hTr (Finset.prod_ne_zero_iff.2 fun t _ => hpos t),
        Real.log_prod fun t _ => hpos t, mul_sub, Finset.mul_sum]
  simp only [hy, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun t _ => sum_marginal T t fun v => Real.log (q t v).toReal

/-- **For a teacher law on answers of $H$ tokens from a finite set and a student with independent
tokens, the forward divergence is that of the product of the marginals of the teacher plus the
divergences of the marginals.** For a teacher law $T$ on answers
$y : \{0, \dots, H - 1\} \to V$ of $H$ tokens from a finite set $V$, and laws $s_0, \dots, s_{H-1}$
on $V$, let $T_t$ be the marginal of $T$ at position $t$, the law of $y_t$. Then
$D(T \| \otimes_t s_t) = D(T \| \otimes_t T_t) + \sum_t D(T_t \| s_t)$ in $[0, \infty]$; when some
$s_t$ gives mass $0$ to a token that $T_t$ charges, both sides are $\infty$.

Source: derived here. In substance, the minimizer of the forward divergence among laws with
independent coordinates is the product of the marginals in T. Minka, *Divergence Measures and
Message Passing*, technical report, Microsoft Research, 2005. When $T$ is itself a product, the
identity is the additivity of the divergence over product laws, in T. M. Cover and J. A. Thomas,
*Elements of Information Theory*, 2nd ed., Theorem 2.5.3, eq. (2.67). -/
theorem forward_divergence_eq [Finite V] (T : PMF (Fin H → V)) (s : Fin H → PMF V) :
    klDiv T.toMeasure (Measure.pi fun t => (s t).toMeasure) =
      klDiv T.toMeasure (Measure.pi fun t => (T.map fun y => y t).toMeasure) +
        ∑ t, klDiv (T.map fun y => y t).toMeasure (s t).toMeasure := by
  have := Fintype.ofFinite V
  set m : Fin H → PMF V := fun t => T.map fun y => y t with hm
  rw [pi_eq_prodPMF s, pi_eq_prodPMF m]
  have hmT : ∀ y, T y ≠ 0 → ∀ t, m t (y t) ≠ 0 := fun y hT t h =>
    hT (le_antisymm ((le_marginal T t y).trans (le_of_eq h)) bot_le)
  by_cases hsupp : ∀ t v, s t v = 0 → m t v = 0
  · have hsT : ∀ y, T y ≠ 0 → ∀ t, s t (y t) ≠ 0 := fun y hT t h => hmT y hT t (hsupp t _ h)
    have fin : ∀ (q : Fin H → PMF V), (∀ y, T y ≠ 0 → ∀ t, q t (y t) ≠ 0) →
        klDiv T.toMeasure (prodPMF q).toMeasure ≠ ∞ := fun q hq =>
      klDiv_ne_top (toMeasure_absolutelyContinuous fun y hy => by
        by_contra hT
        simp only [prodPMF, PMF.ofFintype_apply, Finset.prod_eq_zero_iff] at hy
        obtain ⟨t, -, ht⟩ := hy
        exact hq y hT t ht) Integrable.of_finite
    have fin3 : ∀ t, klDiv (m t).toMeasure (s t).toMeasure ≠ ∞ := fun t =>
      klDiv_ne_top (toMeasure_absolutelyContinuous (hsupp t)) Integrable.of_finite
    rw [← ENNReal.ofReal_toReal (fin s hsT), ← ENNReal.ofReal_toReal (fin m hmT),
      Finset.sum_congr rfl fun t _ => (ENNReal.ofReal_toReal (fin3 t)).symm,
      ← ENNReal.ofReal_sum_of_nonneg fun t _ => ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun t _ => ENNReal.toReal_nonneg)]
    congr 1
    rw [toReal_klDiv_prodPMF T s hsT, toReal_klDiv_prodPMF T m hmT]
    have h3 : ∀ t, (klDiv (m t).toMeasure (s t).toMeasure).toReal =
        ∑ v, (m t v).toReal * Real.log (m t v).toReal -
          ∑ v, (m t v).toReal * Real.log (s t v).toReal := by
      intro t
      rw [toReal_klDiv_toMeasure (hsupp t), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_log_div (b := (s t v).toReal), mul_sub]
      intro hv h0
      apply hv
      rw [ENNReal.toReal_eq_zero_iff] at h0 ⊢
      rcases h0 with h0 | h0
      · exact Or.inl (hsupp t v h0)
      · exact absurd h0 ((s t).apply_ne_top v)
    simp only [h3, Finset.sum_sub_distrib]
    ring
  · push Not at hsupp
    obtain ⟨t, v, hs, hmv⟩ := hsupp
    have htop : klDiv (m t).toMeasure (s t).toMeasure = ∞ :=
      DifferentialPrivacy.klDiv_toMeasure_eq_top_of_not_ac_witness _ _ v hmv hs
    obtain ⟨y, hyt, hy⟩ : ∃ y, y t = v ∧ T y ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hmv
      rw [hm]
      simp only
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.2 fun y => ?_
      by_cases h : v = y t
      · rw [ite_eq_left h, hno y h.symm]
      · rw [ite_eq_right h]
    have hzero : prodPMF s y = 0 := by
      simp only [prodPMF, PMF.ofFintype_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [hyt, hs])
    rw [DifferentialPrivacy.klDiv_toMeasure_eq_top_of_not_ac_witness _ _ y hy hzero, eq_comm,
      ENNReal.add_eq_top]
    exact Or.inr (ENNReal.sum_eq_top.2 ⟨t, Finset.mem_univ t, htop⟩)

/-- **For a teacher law on answers of $H$ tokens from a finite set, among students with independent
tokens the product of the marginals of the teacher is the unique minimizer of the forward
divergence, and its divergence is finite.** For a teacher law $T$ on
answers of $H$ tokens from a finite set $V$, with marginals $T_t$, and laws $s_0, \dots, s_{H-1}$ on
$V$: $D(T \| \otimes_t T_t)$ is finite, it is at most $D(T \| \otimes_t s_t)$, and the two are equal
if and only if $s_t = T_t$ for every $t$.

Source: in substance T. Minka, *Divergence Measures and Message Passing*, technical report,
Microsoft Research, 2005; for two tokens, the minimization over product laws is in Y. Polyanskiy and
Y. Wu, *Information Theory: From Coding to Learning*, author edition of 16 August 2024, §4.1,
Theorem 4.3, p. 69. Derived here, from the decomposition of the forward divergence. -/
theorem forward_minimizer [Finite V] (T : PMF (Fin H → V)) (s : Fin H → PMF V) :
    klDiv T.toMeasure (Measure.pi fun t => (T.map fun y => y t).toMeasure) ≠ ∞ ∧
    klDiv T.toMeasure (Measure.pi fun t => (T.map fun y => y t).toMeasure) ≤
      klDiv T.toMeasure (Measure.pi fun t => (s t).toMeasure) ∧
    (klDiv T.toMeasure (Measure.pi fun t => (s t).toMeasure) =
      klDiv T.toMeasure (Measure.pi fun t => (T.map fun y => y t).toMeasure) ↔
        ∀ t, s t = T.map fun y => y t) := by
  have := Fintype.ofFinite V
  have hsplit := forward_divergence_eq T s
  have hfin : klDiv T.toMeasure (Measure.pi fun t => (T.map fun y => y t).toMeasure) ≠ ∞ := by
    rw [pi_eq_prodPMF]
    refine klDiv_ne_top (toMeasure_absolutelyContinuous fun y hy => ?_) Integrable.of_finite
    by_contra hT
    simp only [prodPMF, PMF.ofFintype_apply, Finset.prod_eq_zero_iff] at hy
    obtain ⟨t, -, ht⟩ := hy
    exact hT (le_antisymm ((le_marginal T t y).trans (le_of_eq ht)) bot_le)
  refine ⟨hfin, hsplit ▸ le_self_add, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hsplit] at h
    have h0 := (ENNReal.add_right_inj hfin).1 (h.trans (add_zero _).symm)
    intro t
    have ht := (Finset.sum_eq_zero_iff.1 h0) t (Finset.mem_univ t)
    exact (PMF.toMeasure_injective (klDiv_eq_zero_iff.1 ht)).symm
  · rw [show s = fun t => T.map fun y => y t from funext h]

/-- **The teacher with two answers.** For $H$ tokens from $\{\mathrm{true}, \mathrm{false}\}$, the
law of the answer $(b, \dots, b)$ for a token $b$ drawn from the uniform law on
$\{\mathrm{true}, \mathrm{false}\}$: it gives mass $1/2$ to each of the two constant answers when
$H \ge 1$, and it is the point mass at the empty answer when $H = 0$.

Source: introduced here, as notation. -/
noncomputable def twoModeTeacher (H : ℕ) : PMF (Fin H → Bool) :=
  (PMF.uniformFintype Bool).map fun b _ => b

-- The teacher gives mass `1/2` to each constant sequence and `0` to the other sequences.
private theorem twoModeTeacher_apply (y : Fin H → Bool) :
    twoModeTeacher H y = ∑ b : Bool, if y = (fun _ => b) then 2⁻¹ else 0 := by
  rw [twoModeTeacher, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : y = fun _ => b <;> simp [h, PMF.uniformFintype_apply]

-- A sequence with two different tokens has mass `0`.
private theorem twoModeTeacher_eq_zero {y : Fin H → Bool} {t t' : Fin H} (h : y t ≠ y t') :
    twoModeTeacher H y = 0 := by
  rw [twoModeTeacher_apply]
  refine Finset.sum_eq_zero fun b _ => ite_eq_right fun hy => h ?_
  rw [hy]

-- For `H ≥ 1`, each constant sequence has mass `1/2`.
private theorem twoModeTeacher_const (hH : 1 ≤ H) (b : Bool) :
    twoModeTeacher H (fun _ => b) = 2⁻¹ := by
  rw [twoModeTeacher_apply, Finset.sum_eq_single b]
  · rw [ite_eq_left rfl]
  · intro c _ hc
    refine ite_eq_right fun h => hc ?_
    exact (congrFun h ⟨0, hH⟩).symm
  · simp

-- For `H ≥ 1`, every sequence has mass `0` or `1/2`.
private theorem twoModeTeacher_mem (hH : 1 ≤ H) (y : Fin H → Bool) :
    twoModeTeacher H y = 0 ∨ twoModeTeacher H y = 2⁻¹ := by
  by_cases h : ∃ b, y = fun _ => b
  · obtain ⟨b, rfl⟩ := h
    exact Or.inr (twoModeTeacher_const hH b)
  · push Not at h
    left
    rw [twoModeTeacher_apply]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right fun hy => h b hy

-- A law on two tokens is the point mass at `true` if and only if it gives `false` the mass `0`.
private theorem eq_pure_true_iff (p : PMF Bool) : p = PMF.pure true ↔ p false = 0 := by
  constructor
  · rintro rfl; simp
  · intro h
    have hsum : p true + p false = 1 := by
      rw [← p.tsum_coe, tsum_fintype, Fintype.sum_bool]
    ext b; cases b
    · simp [h]
    · simpa [h] using hsum

-- A law on two tokens is the point mass at `false` if and only if it gives `true` the mass `0`.
private theorem eq_pure_false_iff (p : PMF Bool) : p = PMF.pure false ↔ p true = 0 := by
  constructor
  · rintro rfl; simp
  · intro h
    have hsum : p true + p false = 1 := by
      rw [← p.tsum_coe, tsum_fintype, Fintype.sum_bool]
    ext b; cases b
    · simpa [h] using hsum
    · simp [h]

/-- **For the teacher with two answers of $H \ge 2$ tokens, the reverse divergence of a student with
independent tokens is $\log 2$ for the two deterministic students and $\infty$ for every other
student.** For $H \ge 2$ and laws $s_0, \dots, s_{H-1}$ on $\{\mathrm{true}, \mathrm{false}\}$: if
every $s_t$ is the point mass at true, or every $s_t$ is the point mass at false, then
$D(\otimes_t s_t \| T) = \log 2$ for the teacher $T$ with two answers; otherwise it is $\infty$.

Source: derived here. That the reverse divergence seeks a mode is described in substance in T.
Minka, *Divergence Measures and Message Passing*, technical report, Microsoft Research, 2005, and
motivates distillation with the reverse divergence in Y. Gu, L. Dong, F. Wei and M. Huang, *MiniLLM:
Knowledge Distillation of Large Language Models*, International Conference on Learning
Representations (ICLR), 2024, and on the answers of the student in R. Agarwal et al., *On-Policy
Distillation of Language Models: Learning from Self-Generated Mistakes*, International Conference on
Learning Representations (ICLR), 2024. -/
theorem reverse_divergence_twoModeTeacher (hH : 2 ≤ H) (s : Fin H → PMF Bool) :
    ((∀ t, s t = PMF.pure true) ∨ (∀ t, s t = PMF.pure false) →
      klDiv (Measure.pi fun t => (s t).toMeasure) (twoModeTeacher H).toMeasure =
        ENNReal.ofReal (Real.log 2)) ∧
    (¬((∀ t, s t = PMF.pure true) ∨ (∀ t, s t = PMF.pure false)) →
      klDiv (Measure.pi fun t => (s t).toMeasure) (twoModeTeacher H).toMeasure = ∞) := by
  have hH1 : 1 ≤ H := by omega
  rw [pi_eq_prodPMF]
  constructor
  · intro hdet
    obtain ⟨b, hb⟩ : ∃ b, ∀ t, s t = PMF.pure b := by
      rcases hdet with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    have hP : prodPMF s = PMF.pure (fun _ => b) := by
      ext y
      simp only [prodPMF, PMF.ofFintype_apply, hb, PMF.pure_apply]
      by_cases hy : y = fun _ => b
      · subst hy; simp
      · rw [ite_eq_right hy]
        obtain ⟨t, ht⟩ : ∃ t, y t ≠ b := by
          by_contra hno; push Not at hno; exact hy (funext hno)
        exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
    rw [hP]
    have hac : ∀ y, twoModeTeacher H y = 0 → PMF.pure (fun _ => b) y = 0 := by
      intro y hy
      rw [PMF.pure_apply, ite_eq_right]
      rintro rfl
      rw [twoModeTeacher_const hH1] at hy
      exact absurd hy (by simp)
    rw [← ENNReal.ofReal_toReal
      (klDiv_ne_top (toMeasure_absolutelyContinuous hac) Integrable.of_finite),
      toReal_klDiv_toMeasure hac, Finset.sum_eq_single (fun _ => b)]
    · rw [PMF.pure_apply, ite_eq_left rfl, twoModeTeacher_const hH1]
      simp
    · intro y _ hy
      rw [PMF.pure_apply, ite_eq_right hy]
      simp
    · simp
  · intro hnot
    push Not at hnot
    obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := hnot
    rw [ne_eq, eq_pure_true_iff] at ht
    rw [ne_eq, eq_pure_false_iff] at ht'
    have hc : ∀ u, ∃ b, s u b ≠ 0 := fun u => by
      obtain ⟨b, hb⟩ := (s u).support_nonempty
      exact ⟨b, (PMF.mem_support_iff _ _).1 hb⟩
    choose c hc using hc
    obtain ⟨y, hy, u, u', hne⟩ :
        ∃ y : Fin H → Bool, (∀ w, s w (y w) ≠ 0) ∧ ∃ u u', y u ≠ y u' := by
      by_cases htt : t = t'
      · subst htt
        obtain ⟨u, hu⟩ : ∃ u : Fin H, u ≠ t := by
          by_cases h0 : t.val = 0
          · exact ⟨⟨1, by omega⟩, fun h => by rw [Fin.ext_iff] at h; simp at h; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h => by rw [Fin.ext_iff] at h; simp at h; omega⟩
        refine ⟨Function.update c t (!(c u)), fun w => ?_, t, u, ?_⟩
        · by_cases hw : w = t
          · subst hw
            rw [Function.update_self]
            cases c u
            · exact ht'
            · exact ht
          · rw [Function.update_of_ne hw]; exact hc w
        · rw [Function.update_self, Function.update_of_ne hu]
          cases c u <;> simp
      · refine ⟨Function.update (Function.update c t false) t' true, fun w => ?_, t, t', ?_⟩
        · by_cases hw' : w = t'
          · subst hw'; rw [Function.update_self]; exact ht'
          · rw [Function.update_of_ne hw']
            by_cases hw : w = t
            · subst hw; rw [Function.update_self]; exact ht
            · rw [Function.update_of_ne hw]; exact hc w
        · rw [Function.update_self, Function.update_of_ne htt, Function.update_self]
          simp
    have hT : twoModeTeacher H y = 0 := twoModeTeacher_eq_zero hne
    have hP : prodPMF s y ≠ 0 := by
      simp only [prodPMF, PMF.ofFintype_apply]
      exact Finset.prod_ne_zero_iff.2 fun w _ => hy w
    exact DifferentialPrivacy.klDiv_toMeasure_eq_top_of_not_ac_witness _ _ y hP hT

/-- **For the teacher with two answers of $H \ge 1$ tokens, the off-policy student draws independent
uniform tokens, writes an answer of the teacher with probability $2/2^H$ and has forward divergence
$(H - 1) \log 2$.** For $H \ge 1$ and the teacher $T$ with two answers, every marginal $T_t$ gives
mass $1/2$ to each token; the product $\otimes_t T_t$ gives the set of the two answers of the
teacher the probability $2/2^H$; and $D(T \| \otimes_t T_t) = (H - 1) \log 2$.

Source: derived here. -/
theorem forward_student_twoModeTeacher (hH : 1 ≤ H) :
    (∀ t b, (twoModeTeacher H).map (fun y => y t) b = 2⁻¹) ∧
    (Measure.pi fun t => ((twoModeTeacher H).map fun y => y t).toMeasure).real
        {fun _ => true, fun _ => false} = 2 / 2 ^ H ∧
    klDiv (twoModeTeacher H).toMeasure
        (Measure.pi fun t => ((twoModeTeacher H).map fun y => y t).toMeasure) =
      ENNReal.ofReal ((H - 1) * Real.log 2) := by
  have hm : ∀ t, (twoModeTeacher H).map (fun y => y t) = PMF.uniformFintype Bool := by
    intro t
    rw [twoModeTeacher, PMF.map_comp]
    exact PMF.map_id _
  have hmv : ∀ t b, (twoModeTeacher H).map (fun y => y t) b = 2⁻¹ := fun t b => by
    rw [hm t, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  have hP : ∀ y, prodPMF (fun t => (twoModeTeacher H).map fun y => y t) y = 2⁻¹ ^ H := by
    intro y
    simp only [prodPMF, PMF.ofFintype_apply, hmv, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hne : (fun _ : Fin H => true) ≠ fun _ => false := fun h =>
    absurd (congrFun h ⟨0, hH⟩) (by decide)
  refine ⟨hmv, ?_, ?_⟩
  · rw [pi_eq_prodPMF, measureReal_def,
      show ({fun _ => true, fun _ => false} : Set (Fin H → Bool)) =
        ↑({fun _ => true, fun _ => false} : Finset (Fin H → Bool)) by simp,
      PMF.toMeasure_apply_finset, Finset.sum_pair hne, hP, hP, ENNReal.toReal_add (by simp)
      (by simp), ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
    field_simp
    ring
  · rw [pi_eq_prodPMF]
    have hq : ∀ y, twoModeTeacher H y ≠ 0 → ∀ t,
        ((twoModeTeacher H).map fun y => y t) (y t) ≠ 0 := fun y _ t => by
      rw [hmv]; simp
    rw [← ENNReal.ofReal_toReal (klDiv_ne_top (toMeasure_absolutelyContinuous fun y hy => by
      rw [hP] at hy; simp at hy) Integrable.of_finite), toReal_klDiv_prodPMF _ _ hq]
    congr 1
    have hent : ∑ y, (twoModeTeacher H y).toReal * Real.log (twoModeTeacher H y).toReal =
        -Real.log 2 := by
      have : ∀ y, (twoModeTeacher H y).toReal * Real.log (twoModeTeacher H y).toReal =
          (twoModeTeacher H y).toReal * Real.log 2⁻¹ := by
        intro y
        rcases twoModeTeacher_mem hH y with h | h <;> simp [h]
      simp only [this, ← Finset.sum_mul, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one,
        one_mul, Real.log_inv]
    simp only [hmv, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Real.log_inv, hent]
    push_cast
    ring

end Cslib.MachineLearning.Distillation
