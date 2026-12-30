/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.InformationMeasures
public import Mathlib.Topology.UnitInterval

import MathlibExt.InformationTheory.FiniteEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Mixtures of two laws are exactly the best trade-offs between the divergences to them

For laws $P$ and $Q$ on a finite set and $0 \le t \le 1$, let $R_t = t P + (1 - t) Q$. MAUVE
compares a law $Q$ of generated texts with a law $P$ of reference texts through the divergence
frontier, the curve of the pairs $(\mathrm{KL}(Q \parallel R_t), \mathrm{KL}(P \parallel R_t))$,
with $\mathrm{KL}$ in $[0, \infty]$; here the laws are exact, not estimated from samples. Every
law is dominated by a point of the curve, and no law dominates a point of the open curve.

* `mixture`: the law $R_t$.
* `exists_mixture_le`: for every law $R$, some $t \in [0, 1]$ has
  $\mathrm{KL}(P \parallel R_t) \le \mathrm{KL}(P \parallel R)$ and
  $\mathrm{KL}(Q \parallel R_t) \le \mathrm{KL}(Q \parallel R)$.
* `eq_mixture_of_le`: for $0 < t < 1$, a law at most as far as $R_t$ from $P$ and from $Q$ is $R_t$.
* `divergence_bounds`: $\mathrm{KL}(P \parallel R_t) \le \log(1/t)$ for $t > 0$ and
  $\mathrm{KL}(Q \parallel R_t) \le \log(1/(1 - t))$ for $t < 1$; for $0 < t < 1$ the first is an
  equality exactly when $P$ and $Q$ charge no common point.
* `frontier_monotone`: $\mathrm{KL}(P \parallel R_t)$ decreases and $\mathrm{KL}(Q \parallel R_t)$
  increases with $t$.
* `eq_iff_exists_zero`: $\mathrm{KL}(P \parallel R_t) = 0$ for some $t < 1$ exactly when $P = Q$.

## References

* K. Pillutla et al., *MAUVE: Measuring the gap between neural text and human text using
  divergence frontiers*, Advances in Neural Information Processing Systems 34, 2021.
* K. Pillutla et al., *MAUVE scores for generative models: theory and practice*, Journal of
  Machine Learning Research 24, 2023.
* J. Djolonga et al., *Precision-recall curves using information divergence frontiers*,
  International Conference on Artificial Intelligence and Statistics, 2020.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.MixtureDivergenceFrontier

open MeasureTheory Finset Real _root_.InformationTheory
open scoped ENNReal unitInterval

variable {α : Type*} [Fintype α]

/-- **Mixture of two laws with the weight $t$ on the first.** For laws $P$ and $Q$ on a finite
set and $t \in [0, 1]$, the law $R_t = t P + (1 - t) Q$, with $R_t(a) = t P(a) + (1 - t) Q(a)$.

Source: introduced here, as notation for the mixtures of K. Pillutla et al., *MAUVE: Measuring
the gap between neural text and human text using divergence frontiers*, NeurIPS 2021. -/
noncomputable def mixture (t : I) (P Q : PMF α) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal t * P a + ENNReal.ofReal (1 - t) * Q a) (by
    have hP : ∑ a, P a = 1 := by simpa only [tsum_fintype] using P.tsum_coe
    have hQ : ∑ a, Q a = 1 := by simpa only [tsum_fintype] using Q.tsum_coe
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hP, hQ, mul_one, mul_one,
      ← ENNReal.ofReal_add t.2.1 (by linarith [t.2.2])]
    simp)

-- The real weights of the mixture.
private theorem mixture_real (t : I) (P Q : PMF α) (a : α) :
    (mixture t P Q a).toReal = t * (P a).toReal + (1 - t) * (Q a).toReal := by
  simp only [mixture, PMF.ofFintype_apply]
  rw [ENNReal.toReal_add (by simp [ENNReal.mul_eq_top, P.apply_ne_top])
    (by simp [ENNReal.mul_eq_top, Q.apply_ne_top]), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal t.2.1, ENNReal.toReal_ofReal (by linarith [t.2.2])]

-- Swapping the two laws reflects the weight.
private theorem mixture_symm (t : I) (P Q : PMF α) : mixture t P Q = mixture (σ t) Q P := by
  ext a
  simp only [mixture, PMF.ofFintype_apply, unitInterval.coe_symm_eq]
  rw [add_comm]; congr 2; ring_nf

-- The real weights of a law sum to one.
private theorem real_sum (P : PMF α) : ∑ a, (P a).toReal = 1 := by
  have hP : ∑ a, P a = 1 := by simpa only [tsum_fintype] using P.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ => P.apply_ne_top a, hP, ENNReal.toReal_one]

-- A real weight vanishes exactly when the weight does.
omit [Fintype α] in
private theorem real_eq_zero (P : PMF α) (a : α) : (P a).toReal = 0 ↔ P a = 0 := by
  rw [ENNReal.toReal_eq_zero_iff]; simp [P.apply_ne_top a]

-- The divergence of real weights, $\sum_a p_a \log(p_a / r_a)$.
private noncomputable def klr (p r : α → ℝ) : ℝ := ∑ a, p a * log (p a / r a)

-- One weighted term splits through an intermediate point.
private theorem term_split {c x m r : ℝ} (hc : 0 ≤ c) (hx : 0 < c → 0 < x)
    (hm : 0 < c → 0 < m) (hr : 0 < c → 0 < r) :
    c * log (x / r) = c * log (x / m) + c * log (m / r) := by
  rcases hc.lt_or_eq with hc | hc
  · rw [← mul_add, ← log_mul (div_pos (hx hc) (hm hc)).ne' (div_pos (hm hc) (hr hc)).ne']
    congr 2; field_simp [(hm hc).ne']
  · subst hc; simp

-- The compensation identity: the weighted divergences from $r$ are those from the mixture plus
-- the divergence of the mixture from $r$.
private theorem compensation {p q r : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hpr : ∀ a, 0 < p a → 0 < r a) (hqr : ∀ a, 0 < q a → 0 < r a) :
    t * klr p r + (1 - t) * klr q r =
      t * klr p (fun a => t * p a + (1 - t) * q a) +
        (1 - t) * klr q (fun a => t * p a + (1 - t) * q a) +
        klr (fun a => t * p a + (1 - t) * q a) r := by
  simp only [klr, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h1 : 0 ≤ 1 - t := by linarith
  have e1 := term_split (c := t * p a) (x := p a) (m := t * p a + (1 - t) * q a) (r := r a)
    (mul_nonneg ht0 (hp a)) (fun h => pos_of_mul_pos_right h ht0)
    (fun h => by have := hq a; nlinarith) (fun h => hpr a (pos_of_mul_pos_right h ht0))
  have e2 := term_split (c := (1 - t) * q a) (x := q a) (m := t * p a + (1 - t) * q a)
    (r := r a) (mul_nonneg h1 (hq a)) (fun h => pos_of_mul_pos_right h h1)
    (fun h => by have := hp a; nlinarith) (fun h => hqr a (pos_of_mul_pos_right h h1))
  calc t * (p a * log (p a / r a)) + (1 - t) * (q a * log (q a / r a))
      = t * p a * log (p a / r a) + (1 - t) * q a * log (q a / r a) := by ring
    _ = _ := by rw [e1, e2]; ring

-- For $t > 0$, the mixture charges every point that the first law charges.
private theorem supp_left {t : I} (ht : 0 < (t : ℝ)) (P Q : PMF α) :
    ∀ a, mixture t P Q a = 0 → P a = 0 := by
  intro a h
  rw [← real_eq_zero, mixture_real] at h
  rw [← real_eq_zero]
  have hp := ENNReal.toReal_nonneg (a := P a)
  have hq : 0 ≤ (1 - (t : ℝ)) * (Q a).toReal :=
    mul_nonneg (by linarith [t.2.2]) ENNReal.toReal_nonneg
  have h0 : (t : ℝ) * (P a).toReal = 0 := by linarith [mul_nonneg ht.le hp]
  exact (mul_eq_zero.1 h0).resolve_left ht.ne'

-- For $t < 1$, the mixture charges every point that the second law charges.
private theorem supp_right {t : I} (ht : (t : ℝ) < 1) (P Q : PMF α) :
    ∀ a, mixture t P Q a = 0 → Q a = 0 := by
  rw [mixture_symm]; exact supp_left (by rw [unitInterval.coe_symm_eq]; linarith) Q P

-- The mixture charges only points that one of the two laws charges.
private theorem supp_mix {P Q R : PMF α} (hP : ∀ a, R a = 0 → P a = 0)
    (hQ : ∀ a, R a = 0 → Q a = 0) (t : I) : ∀ a, R a = 0 → mixture t P Q a = 0 := by
  intro a h
  rw [← real_eq_zero, mixture_real, (real_eq_zero P a).2 (hP a h), (real_eq_zero Q a).2 (hQ a h)]
  ring

-- The point of weight zero is the second law.
private theorem mixture_zero (P Q : PMF α) : mixture 0 P Q = Q := by
  ext a; simp [mixture]

-- The point of weight one is the first law.
private theorem mixture_one (P Q : PMF α) : mixture 1 P Q = P := by
  ext a; simp [mixture]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

-- Real weights of a law.
local notation "w" P => fun a => ENNReal.toReal (P a)

-- Under support inclusion, the divergence of laws is that of their real weights.
private theorem klDiv_eq_klr {P R : PMF α} (h : ∀ a, R a = 0 → P a = 0) :
    klDiv P.toMeasure R.toMeasure = ENNReal.ofReal (klr (w P) (w R)) :=
  klDiv_toMeasure_eq_ofReal_sum h

-- Under support inclusion, the divergence of real weights is nonnegative.
private theorem klr_nonneg {P R : PMF α} (h : ∀ a, R a = 0 → P a = 0) :
    0 ≤ klr (w P) (w R) := by
  rw [klr, ← toReal_klDiv_toMeasure h]; exact ENNReal.toReal_nonneg

omit [Fintype α] in
-- A finite divergence forces the support of the first law into that of the second.
private theorem supp_of_ne_top [Finite α] {P R : PMF α}
    (h : klDiv P.toMeasure R.toMeasure ≠ ⊤) : ∀ a, R a = 0 → P a = 0 := fun a hR => by
  have := Fintype.ofFinite α
  by_contra hP; exact h (klDiv_toMeasure_eq_top_iff.2 ⟨a, hR, hP⟩)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
-- The compensation identity for laws whose supports lie in that of $R$.
private theorem compensation_pmf {P Q R : PMF α} (hP : ∀ a, R a = 0 → P a = 0)
    (hQ : ∀ a, R a = 0 → Q a = 0) (t : I) :
    t * klr (w P) (w R) + (1 - t) * klr (w Q) (w R) =
      t * klr (w P) (w (mixture t P Q)) + (1 - t) * klr (w Q) (w (mixture t P Q)) +
        klr (w (mixture t P Q)) (w R) := by
  have hw : (w (mixture t P Q)) = fun a => (t : ℝ) * (P a).toReal + (1 - t) * (Q a).toReal :=
    funext fun a => mixture_real t P Q a
  rw [hw]
  exact compensation (fun a => ENNReal.toReal_nonneg) (fun a => ENNReal.toReal_nonneg) t.2.1 t.2.2
    (fun a ha => ENNReal.toReal_pos (fun h => by simp [hP a h] at ha) (R.apply_ne_top a))
    (fun a ha => ENNReal.toReal_pos (fun h => by simp [hQ a h] at ha) (R.apply_ne_top a))

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
-- One term of the divergence from the first law, with its equality case.
private theorem term_le {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < t) (ht1 : t ≤ 1) :
    p * log (p / (t * p + (1 - t) * q)) ≤ p * log (1 / t) ∧
      (p * log (p / (t * p + (1 - t) * q)) = p * log (1 / t) ↔ p = 0 ∨ (1 - t) * q = 0) := by
  rcases hp.lt_or_eq with hp | rfl
  · have hm : 0 < t * p + (1 - t) * q := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t) hq]
    have hle : p / (t * p + (1 - t) * q) ≤ 1 / t := by
      rw [div_le_div_iff₀ hm ht]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t) hq]
    refine ⟨mul_le_mul_of_nonneg_left (log_le_log (div_pos hp hm) hle) hp.le, ?_⟩
    rw [mul_right_inj' hp.ne', or_iff_right hp.ne']
    constructor
    · intro h
      have h' := log_injOn_pos (Set.mem_Ioi.2 (div_pos hp hm)) (Set.mem_Ioi.2 (one_div_pos.2 ht)) h
      rw [div_eq_div_iff hm.ne' ht.ne'] at h'; linarith
    · intro h; rw [h, add_zero, show p / (t * p) = 1 / t by field_simp]
  · simp

-- The bound $\log(1/t)$ and its equality case for the first law.
private theorem bound_left {t : I} (ht : 0 < (t : ℝ)) (P Q : PMF α) :
    klDiv P.toMeasure (mixture t P Q).toMeasure ≤ ENNReal.ofReal (log (1 / t)) ∧
      ((t : ℝ) < 1 → (klDiv P.toMeasure (mixture t P Q).toMeasure = ENNReal.ofReal (log (1 / t)) ↔
        ∀ a, P a = 0 ∨ Q a = 0)) := by
  have hsupp := supp_left ht P Q
  have key := fun a => term_le (p := (P a).toReal) ENNReal.toReal_nonneg
    (ENNReal.toReal_nonneg (a := Q a)) ht t.2.2
  simp only [← mixture_real] at key
  have hsum : ∑ a, (P a).toReal * log (1 / t) = log (1 / t) := by
    rw [← sum_mul, real_sum, one_mul]
  rw [klDiv_eq_klr hsupp]
  refine ⟨ENNReal.ofReal_le_ofReal (hsum ▸ sum_le_sum fun a _ => (key a).1), fun ht1 => ?_⟩
  rw [ENNReal.ofReal_eq_ofReal_iff (klr_nonneg hsupp) (hsum ▸ sum_nonneg fun a _ =>
    mul_nonneg ENNReal.toReal_nonneg (log_nonneg (by rw [le_div_iff₀ ht]; linarith [t.2.2]))),
    ← hsum, klr, Finset.sum_eq_sum_iff_of_le fun a _ => (key a).1]
  refine forall_congr' fun a => ?_
  rw [imp_iff_right (mem_univ a), (key a).2, mul_eq_zero, real_eq_zero, real_eq_zero,
    or_iff_right (by linarith : 1 - (t : ℝ) ≠ 0)]

/-- **For laws $P$ and $Q$ on a finite set, $\mathrm{KL}(P \parallel R_t) \le \log(1/t)$ for
$0 < t \le 1$ and $\mathrm{KL}(Q \parallel R_t) \le \log(1/(1 - t))$ for $0 \le t < 1$, whatever
the supports; for $0 < t < 1$ the first bound is an equality exactly when $P$ and $Q$ charge no
common point.** Here $R_t = t P + (1 - t) Q$ and $\mathrm{KL}$ takes values in $[0, \infty]$; for
$0 < t < 1$, $\mathrm{KL}(P \parallel R_t) = \log(1/t)$ if and only if, at every point $a$,
$P(a) = 0$ or $Q(a) = 0$.

Source: K. Pillutla et al., JMLR 24 (2023), in substance; derived here: this statement. -/
theorem divergence_bounds (P Q : PMF α) (t : I) :
    (0 < (t : ℝ) →
      klDiv P.toMeasure (mixture t P Q).toMeasure ≤ ENNReal.ofReal (log (1 / t))) ∧
    ((t : ℝ) < 1 →
      klDiv Q.toMeasure (mixture t P Q).toMeasure ≤ ENNReal.ofReal (log (1 / (1 - t)))) ∧
    (0 < (t : ℝ) → (t : ℝ) < 1 →
      (klDiv P.toMeasure (mixture t P Q).toMeasure = ENNReal.ofReal (log (1 / t)) ↔
        ∀ a, P a = 0 ∨ Q a = 0)) := by
  refine ⟨fun ht => (bound_left ht P Q).1, fun ht => ?_, fun ht0 ht1 => (bound_left ht0 P Q).2 ht1⟩
  rw [mixture_symm]
  have h := (bound_left (t := σ t) (by rw [unitInterval.coe_symm_eq]; linarith) Q P).1
  rwa [unitInterval.coe_symm_eq] at h

-- The divergence from the first law decreases along the segment.
private theorem antitone_left (P Q : PMF α) {t s : I} (hts : t ≤ s) :
    klDiv P.toMeasure (mixture s P Q).toMeasure ≤ klDiv P.toMeasure (mixture t P Q).toMeasure := by
  by_cases htop : klDiv P.toMeasure (mixture t P Q).toMeasure = ⊤
  · rw [htop]; exact le_top
  have hts' : (t : ℝ) ≤ s := hts
  have hsupp_t := supp_of_ne_top htop
  have hsupp_s : ∀ a, mixture s P Q a = 0 → P a = 0 := by
    rcases (s.2.1).lt_or_eq with hs | hs
    · exact supp_left hs P Q
    · rwa [← show t = s from Subtype.ext (le_antisymm hts' (hs ▸ t.2.1))]
  rw [klDiv_eq_klr hsupp_s, klDiv_eq_klr hsupp_t]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases (t.2.2).lt_or_eq with ht1 | ht1
  · set c : ℝ := (1 - s) / (1 - t) with hc
    have h1t : 0 < 1 - (t : ℝ) := by linarith
    have hc0 : 0 ≤ c := div_nonneg (by linarith [s.2.2]) h1t.le
    have hc1 : c ≤ 1 := by rw [hc, div_le_one h1t]; linarith
    have hterm : ∀ a, (P a).toReal * log ((P a).toReal / (mixture s P Q a).toReal) ≤
        c * ((P a).toReal * log ((P a).toReal / (mixture t P Q a).toReal)) := by
      intro a
      rcases (ENNReal.toReal_nonneg (a := P a)).lt_or_eq with hp | hp
      · have hP : P a ≠ 0 := fun h => by simp [h] at hp
        have hmt : 0 < (mixture t P Q a).toReal :=
          ENNReal.toReal_pos (fun h => hP (hsupp_t a h)) (PMF.apply_ne_top _ a)
        have hms : 0 < (mixture s P Q a).toReal :=
          ENNReal.toReal_pos (fun h => hP (hsupp_s a h)) (PMF.apply_ne_top _ a)
        have hmix : (mixture s P Q a).toReal =
            c * (mixture t P Q a).toReal + (1 - c) * (P a).toReal := by
          rw [mixture_real, mixture_real, hc]; field_simp; ring
        have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hmt) (Set.mem_Ioi.2 hp)
          hc0 (by linarith : 0 ≤ 1 - c) (by ring)
        simp only [smul_eq_mul] at hconc
        rw [← hmix] at hconc
        rw [log_div hp.ne' hms.ne', log_div hp.ne' hmt.ne']
        nlinarith
      · rw [← hp]; simp
    calc klr (w P) (w (mixture s P Q)) ≤ ∑ a, c * ((P a).toReal *
          log ((P a).toReal / (mixture t P Q a).toReal)) := sum_le_sum fun a _ => hterm a
      _ = c * klr (w P) (w (mixture t P Q)) := by rw [klr, mul_sum]
      _ ≤ klr (w P) (w (mixture t P Q)) :=
          mul_le_of_le_one_left (klr_nonneg hsupp_t) hc1
  · rw [show s = t from Subtype.ext ((le_antisymm s.2.2 (ht1 ▸ hts')).trans ht1.symm)]

/-- **For laws $P$ and $Q$ on a finite set and $0 \le t \le s \le 1$, the divergence from $P$ to
the mixture decreases and the divergence from $Q$ increases.** With $R_t = t P + (1 - t) Q$ and
$\mathrm{KL}$ in $[0, \infty]$, $\mathrm{KL}(P \parallel R_s) \le \mathrm{KL}(P \parallel R_t)$
and $\mathrm{KL}(Q \parallel R_t) \le \mathrm{KL}(Q \parallel R_s)$.

Source: K. Pillutla et al., JMLR 24 (2023), in substance; derived here: this statement. -/
theorem frontier_monotone (P Q : PMF α) {t s : I} (hts : t ≤ s) :
    klDiv P.toMeasure (mixture s P Q).toMeasure ≤ klDiv P.toMeasure (mixture t P Q).toMeasure ∧
      klDiv Q.toMeasure (mixture t P Q).toMeasure ≤
        klDiv Q.toMeasure (mixture s P Q).toMeasure := by
  refine ⟨antitone_left P Q hts, ?_⟩
  rw [mixture_symm t, mixture_symm s]
  exact antitone_left Q P (unitInterval.symm_le_symm.2 hts)

/-- **For laws $P$ and $Q$ on a finite set, $\mathrm{KL}(P \parallel R_t) = 0$ for some
$0 \le t < 1$ exactly when $P = Q$.** Here $R_t = t P + (1 - t) Q$ and $\mathrm{KL}$ takes
values in $[0, \infty]$.

Source: derived here. -/
theorem eq_iff_exists_zero (P Q : PMF α) :
    (∃ t : I, (t : ℝ) < 1 ∧ klDiv P.toMeasure (mixture t P Q).toMeasure = 0) ↔ P = Q := by
  constructor
  · rintro ⟨t, ht, h0⟩
    have hPR := klDiv_toMeasure_eq_zero_iff.1 h0
    ext a
    have h := congrArg (fun R : PMF α => (R a).toReal) hPR
    simp only [mixture_real] at h
    have h1 : (P a).toReal = (Q a).toReal := by
      have h2 : (1 - (t : ℝ)) * ((P a).toReal - (Q a).toReal) = 0 := by linarith
      linarith [(mul_eq_zero.1 h2).resolve_left (by linarith)]
    exact (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top a) (Q.apply_ne_top a)).1 h1
  · rintro rfl
    exact ⟨0, by simp, by rw [mixture_zero]; exact klDiv_self _⟩

/-- **For laws $P$ and $Q$ on a finite set and $0 < t < 1$, the only law $R$ with
$\mathrm{KL}(P \parallel R) \le \mathrm{KL}(P \parallel R_t)$ and
$\mathrm{KL}(Q \parallel R) \le \mathrm{KL}(Q \parallel R_t)$ is $R_t$, so no law is at most as far
as $R_t$ from both laws and closer to one of them.** Here $R_t = t P + (1 - t) Q$ and
$\mathrm{KL}$ takes values in $[0, \infty]$.

Source: J. Djolonga et al., AISTATS 2020, and K. Pillutla et al., JMLR 24 (2023), the frontier
as the set of best trade-offs, in substance; derived here: this statement. -/
theorem eq_mixture_of_le {t : I} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) (P Q R : PMF α)
    (hP : klDiv P.toMeasure R.toMeasure ≤ klDiv P.toMeasure (mixture t P Q).toMeasure)
    (hQ : klDiv Q.toMeasure R.toMeasure ≤ klDiv Q.toMeasure (mixture t P Q).toMeasure) :
    R = mixture t P Q := by
  have hsP := supp_left ht0 P Q
  have hsQ := supp_right ht1 P Q
  have hPR : ∀ a, R a = 0 → P a = 0 := supp_of_ne_top fun h =>
    ENNReal.ofReal_ne_top (top_le_iff.1 (h ▸ klDiv_eq_klr hsP ▸ hP))
  have hQR : ∀ a, R a = 0 → Q a = 0 := supp_of_ne_top fun h =>
    ENNReal.ofReal_ne_top (top_le_iff.1 (h ▸ klDiv_eq_klr hsQ ▸ hQ))
  have hMR := supp_mix hPR hQR t
  rw [klDiv_eq_klr hPR, klDiv_eq_klr hsP,
    ENNReal.ofReal_le_ofReal_iff (klr_nonneg hsP)] at hP
  rw [klDiv_eq_klr hQR, klDiv_eq_klr hsQ,
    ENNReal.ofReal_le_ofReal_iff (klr_nonneg hsQ)] at hQ
  have hcomp := compensation_pmf hPR hQR t
  have hzero : klDiv (mixture t P Q).toMeasure R.toMeasure = 0 := by
    rw [klDiv_eq_klr hMR, ENNReal.ofReal_eq_zero]
    nlinarith [mul_le_mul_of_nonneg_left hP t.2.1,
      mul_le_mul_of_nonneg_left hQ (by linarith : 0 ≤ 1 - (t : ℝ))]
  exact (klDiv_toMeasure_eq_zero_iff.1 hzero).symm

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
-- The divergence from the mixtures is continuous where the mixtures charge the first law.
private theorem continuousOn_klr_mix (p q : α → ℝ) (S : Set ℝ)
    (h : ∀ t ∈ S, ∀ a, p a ≠ 0 → t * p a + (1 - t) * q a ≠ 0) :
    ContinuousOn (fun t => klr p fun a => t * p a + (1 - t) * q a) S := by
  unfold klr
  refine continuousOn_finsetSum _ fun a _ => ?_
  by_cases hp : p a = 0
  · simp only [hp, zero_mul]; exact continuousOn_const
  · refine continuousOn_const.mul (ContinuousOn.log ?_ fun t ht => div_ne_zero hp (h t ht a hp))
    exact continuousOn_const.div (by fun_prop) fun t ht => h t ht a hp

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
-- When the first law charges a point that the second does not, the divergence from the
-- mixture of weight $t$ is at least $p_y \log(1/t) - 1$.
private theorem klr_mix_ge (P Q : PMF α) {y : α} (hy : Q y = 0) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    (P y).toReal * log (1 / t) - 1 ≤
      klr (w P) fun a => t * (P a).toReal + (1 - t) * (Q a).toReal := by
  set m : α → ℝ := fun a => t * (P a).toReal + (1 - t) * (Q a).toReal with hm
  have hm0 : ∀ a, 0 ≤ m a := fun a => add_nonneg (mul_nonneg ht0.le ENNReal.toReal_nonneg)
    (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
  have hmsum : ∑ a, m a = 1 := by
    simp only [hm, sum_add_distrib, ← mul_sum, real_sum]; ring
  have hterm : ∀ a, (P a).toReal - m a ≤ (P a).toReal * log ((P a).toReal / m a) := by
    intro a
    rcases (ENNReal.toReal_nonneg (a := P a)).lt_or_eq with hp | hp
    · have hma : 0 < m a := lt_of_lt_of_le (mul_pos ht0 hp)
        (le_add_of_nonneg_right (mul_nonneg (by linarith) ENNReal.toReal_nonneg))
      have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos hp hma)) hp.le
      rwa [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne'] at h
    · rw [← hp]; simp [hm0 a]
  have hy' : (P y).toReal * log ((P y).toReal / m y) = (P y).toReal * log (1 / t) := by
    rcases (ENNReal.toReal_nonneg (a := P y)).lt_or_eq with hp | hp
    · simp only [hm, (real_eq_zero Q y).2 hy, mul_zero, add_zero]
      rw [show (P y).toReal / (t * (P y).toReal) = 1 / t by field_simp]
    · rw [← hp]; simp
  -- the sum of the nonnegative gaps is at least the gap at $y$
  have hpy1 : (P y).toReal ≤ 1 :=
    (real_sum P) ▸ single_le_sum (fun a _ => ENNReal.toReal_nonneg) (mem_univ y)
  have hgap := single_le_sum (f := fun a => (P a).toReal * log ((P a).toReal / m a) -
    ((P a).toReal - m a)) (fun a _ => by linarith [hterm a]) (mem_univ y)
  have hsplit : klr (w P) m = ∑ a, ((P a).toReal * log ((P a).toReal / m a) -
      ((P a).toReal - m a)) := by
    rw [sum_sub_distrib, sum_sub_distrib, real_sum, hmsum, klr]; ring
  rw [hsplit]
  linarith [hm0 y]

/-- **For laws $P$, $Q$ and $R$ on a finite set, some $t \in [0, 1]$ has
$\mathrm{KL}(P \parallel R_t) \le \mathrm{KL}(P \parallel R)$ and
$\mathrm{KL}(Q \parallel R_t) \le \mathrm{KL}(Q \parallel R)$.** Here $R_t = t P + (1 - t) Q$ and
$\mathrm{KL}$ takes values in $[0, \infty]$, with no condition on the supports.

Source: J. Djolonga et al., AISTATS 2020, and K. Pillutla et al., JMLR 24 (2023), the frontier
as the set of best trade-offs, in substance; derived here: this statement. -/
theorem exists_mixture_le (P Q R : PMF α) : ∃ t : I,
    klDiv P.toMeasure (mixture t P Q).toMeasure ≤ klDiv P.toMeasure R.toMeasure ∧
      klDiv Q.toMeasure (mixture t P Q).toMeasure ≤ klDiv Q.toMeasure R.toMeasure := by
  by_cases hPR : klDiv P.toMeasure R.toMeasure = ⊤
  · exact ⟨0, by rw [hPR]; exact le_top, by rw [mixture_zero, klDiv_self]; exact zero_le⟩
  by_cases hQR : klDiv Q.toMeasure R.toMeasure = ⊤
  · exact ⟨1, by rw [mixture_one, klDiv_self]; exact zero_le, by rw [hQR]; exact le_top⟩
  have hsP := supp_of_ne_top hPR
  have hsQ := supp_of_ne_top hQR
  set p : α → ℝ := w P with hp
  set q : α → ℝ := w Q with hq
  set u : ℝ → ℝ := fun t => klr p fun a => t * p a + (1 - t) * q a with hu
  set A := klr p (w R) with hA
  set B := klr q (w R) with hB
  have hA0 : 0 ≤ A := klr_nonneg hsP
  have hw : ∀ t : I, (w (mixture t P Q)) = fun a => (t : ℝ) * p a + (1 - t) * q a :=
    fun t => funext fun a => mixture_real t P Q a
  have hp0 : ∀ a, 0 ≤ p a := fun a => ENNReal.toReal_nonneg
  have hq0 : ∀ a, 0 ≤ q a := fun a => ENNReal.toReal_nonneg
  have hu1 : u 1 = 0 := by
    simp only [hu, klr, one_mul, sub_self, zero_mul, add_zero]
    exact sum_eq_zero fun a _ => by by_cases h : p a = 0 <;> simp [h]
  -- from $t_0$ with $u(t_0) > A$ and $u$ continuous on $[t_0, 1]$, a point $t$ with $u(t) = A$
  have hivt : ∀ t0 : ℝ, 0 ≤ t0 → t0 ≤ 1 → A < u t0 → ContinuousOn u (Set.Icc t0 1) → ∃ t : I,
      klDiv P.toMeasure (mixture t P Q).toMeasure ≤ klDiv P.toMeasure R.toMeasure ∧
        klDiv Q.toMeasure (mixture t P Q).toMeasure ≤ klDiv Q.toMeasure R.toMeasure := by
    intro t0 ht00 ht01 hlt hcont
    obtain ⟨t, ht, hut⟩ := intermediate_value_Icc' ht01 hcont ⟨by rw [hu1]; exact hA0, hlt.le⟩
    have ht0 : 0 < t := lt_of_le_of_lt ht00 (lt_of_le_of_ne ht.1 fun h => by
      rw [← h] at hut; linarith)
    rcases ht.2.lt_or_eq with ht1 | ht1
    · -- by the compensation identity at the weight $t$
      set τ : I := ⟨t, ht0.le, ht.2⟩
      have hcomp := compensation_pmf hsP hsQ τ
      have hn : 0 ≤ klr (w (mixture τ P Q)) (w R) := klr_nonneg (supp_mix hsP hsQ τ)
      have hut' : klr (w P) (w (mixture τ P Q)) = A := by rw [hw τ]; exact hut
      have h1t : 0 < 1 - (τ : ℝ) := by simp [τ]; linarith
      have hv : klr (w Q) (w (mixture τ P Q)) ≤ B := by rw [hut'] at hcomp; nlinarith
      refine ⟨τ, ?_, ?_⟩
      · rw [klDiv_eq_klr (supp_left ht0 P Q), klDiv_eq_klr hsP]; exact le_of_eq (congrArg _ hut')
      · rw [klDiv_eq_klr (supp_right ht1 P Q), klDiv_eq_klr hsQ]
        exact ENNReal.ofReal_le_ofReal hv
    · -- at $t = 1$, $A = 0$, so $R = P$
      subst ht1
      have hRP : P = R := by
        have : klDiv P.toMeasure R.toMeasure = 0 := by
          rw [klDiv_eq_klr hsP, ← hA, ← hut, hu1, ENNReal.ofReal_zero]
        exact klDiv_toMeasure_eq_zero_iff.1 this
      exact ⟨1, by rw [mixture_one, klDiv_self]; exact zero_le, by rw [mixture_one, hRP]⟩
  by_cases hsPQ : ∀ a, Q a = 0 → P a = 0
  · by_cases h0 : u 0 ≤ A
    · refine ⟨0, ?_, by rw [mixture_zero, klDiv_self]; exact zero_le⟩
      rw [mixture_zero, klDiv_eq_klr hsPQ, klDiv_eq_klr hsP]
      exact ENNReal.ofReal_le_ofReal (by simpa [hu] using h0)
    refine hivt 0 le_rfl zero_le_one (not_le.1 h0) (continuousOn_klr_mix p q _ fun t ht a ha => ?_)
    have hpa : 0 < p a := (hp0 a).lt_of_ne' ha
    have hqa : 0 < q a := (hq0 a).lt_of_ne' fun h =>
      ha ((real_eq_zero P a).2 (hsPQ a ((real_eq_zero Q a).1 h)))
    rcases ht.1.lt_or_eq with h0 | h0
    · nlinarith [mul_pos h0 hpa, mul_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) (hq0 a)]
    · rw [← h0, zero_mul, zero_add, sub_zero, one_mul]; exact hqa.ne'
  · push Not at hsPQ
    obtain ⟨y, hQy, hPy⟩ := hsPQ
    have hpy : 0 < p y := ENNReal.toReal_pos hPy (P.apply_ne_top y)
    set t := Real.exp (-((A + 2) / p y)) with ht
    have ht0 : 0 < t := Real.exp_pos _
    have ht1 : t ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (by linarith) hpy.le))
    have hge := klr_mix_ge P Q hQy ht0 ht1
    have hlog : log (1 / t) = (A + 2) / p y := by
      rw [ht, one_div, ← Real.exp_neg, Real.log_exp, neg_neg]
    rw [hlog, mul_div_cancel₀ _ hpy.ne'] at hge
    refine hivt t ht0.le ht1 (by simp only [hu]; linarith)
      (continuousOn_klr_mix p q _ fun s hs a ha => ?_)
    nlinarith [mul_pos (ht0.trans_le hs.1) ((hp0 a).lt_of_ne' ha),
      mul_nonneg (by linarith [hs.2] : 0 ≤ 1 - s) (hq0 a)]

end MathlibExt.InformationTheory.MixtureDivergenceFrontier
