/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sampling.SpeculativeSampling
import MathlibExt.Probability.FiniteTransport

/-!
# Lenient speculative sampling: optimal agreement at its attained total-variation error

On a finite token set, speculative sampling draws a token $x$ from a small model's law $q$ and
accepts it with probability $\min(1, p(x)/q(x))$, where $p$ is the large model's law; otherwise it
draws from the residual, the law proportional to $(p-q)^+$ when $p\ne q$, and the law $p$ otherwise.
The kept token has law $p$. A lenient variant accepts more often, with probability
$\min(1, p(x)/(\lambda q(x)))$ for some $\lambda \in (0, 1]$, and keeps the same residual. A draft
is then accepted with probability $a_\lambda = \sum_x \min(q(x), p(x)/\lambda)$, at least the
probability $a_1 = \sum_x \min(p(x), q(x))$ of the exact step, and the kept token has a law
$o_\lambda$ with $\mathrm{TV}(o_\lambda, p) = a_\lambda - a_1$, where $\mathrm{TV}$ is half the sum
of the absolute differences: every unit of acceptance gained costs exactly one unit of total
variation.

For fixed laws $p,q$ on a finite token set and any law $o$ of the kept token and any coupling of $q$
and $o$, the draft and the kept token are equal with probability at most $a_1 + \mathrm{TV}(o, p)$,
and the lenient step attains this bound at $o=o_\lambda$: it maximizes agreement among couplings
with draft law $q$ and $\mathrm{TV}(o,p)\le\mathrm{TV}(o_\lambda,p)$.

When $p=q$, every sampled draft is accepted and $a_1=1$. The zero positive part cannot be
normalized; the residual is assigned the law $p$ by convention. For $0<\lambda\le1$ the rejected
branch has probability zero; for $\lambda>1$ the fallback can be used.

* `lenientAccept`, `lenientStep`: the lenient acceptance probability and the step.
* `lenientStep_accept`, `lenientStep_accept_anti`: the acceptance probability $a_\lambda$, which
  does not decrease when $\lambda$ decreases.
* `lenientStep_law`: the law of the kept token.
* `tvDist_lenientStep`: $\mathrm{TV}(o_\lambda, p) = a_\lambda - a_1$.
* `coupling_le`: every coupling of $q$ and $o$ keeps the draft with probability at most
  $a_1 + \mathrm{TV}(o, p)$.
* `lenientPair`, `lenientPair_spec`: the draft and the kept token of the lenient step form a
  coupling of $q$ and $o_\lambda$ that reaches the bound.

**Reading.** For the uniform law $p$ on two tokens, the draft law $q$ with all its mass on the first
token and $\lambda = 1/2$, every draft is accepted, $a_\lambda = 1$ against $a_1 = 1/2$, and the
kept token has the law $q$, at total variation $1/2$ from $p$ (tests).

## References

* Y. Leviathan, M. Kalman and Y. Matias, *Fast Inference from Transformers via Speculative
  Decoding*, ICML, 2023.
-/

@[expose] public section

namespace Cslib.MachineLearning.Sampling.LenientSpeculative

open scoped ENNReal
open Cslib.MachineLearning.Sampling.SpeculativeSampling
open MathlibExt.Probability.TotalVariationCoupling (IsCoupling)
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_comm)

variable {V : Type*}

/-- **Lenient acceptance probability.** For laws $p$ and $q$ on a set of tokens,
$\lambda \in [0, \infty]$ and a token $x$, the number $\min(1, p(x)/(\lambda q(x)))$; for
$\lambda = 1$ it is the acceptance probability of speculative sampling. We use $0/0=0$, $c/0=\infty$
for $c>0$, $\infty\cdot0=0$, and $c/\infty=0$ for finite $c$.

Source: introduced here, as notation. -/
noncomputable abbrev lenientAccept (l : ℝ≥0∞) (p q : PMF V) (x : V) : ℝ≥0∞ :=
  min 1 (p x / (l * q x))

/-- **One step of lenient speculative sampling.** For laws $p$ and $q$ on a set of tokens and
$\lambda \in [0, \infty]$: draw $x$ from $q$, accept it with probability
$\min(1, p(x)/(\lambda q(x)))$ and keep it; otherwise use a fresh draw from the normalized positive
part of $p-q$ when $p\ne q$, or from $p$ when $p=q$. The result is the kept token and whether the
draft was accepted.

Source: derived here from the step of Y. Leviathan, M. Kalman and Y. Matias, *Fast Inference from
Transformers via Speculative Decoding*, ICML, 2023, in substance. -/
noncomputable def lenientStep (l : ℝ≥0∞) (p q : PMF V) : PMF (V × Bool) :=
  q.bind fun x => (coin (lenientAccept l p q x) (min_le_left _ _)).bind fun b =>
    if b then PMF.pure (x, true) else (SpeculativeSampling.residual p q).map fun y => (y, false)

-- `q(x) · min (1, p(x) / (l q(x))) = min (q(x), p(x) / l)`
private theorem mul_lenientAccept {l : ℝ≥0∞} (hl0 : l ≠ 0) (hlt : l ≠ ∞) (p q : PMF V) (x : V) :
    q x * lenientAccept l p q x = min (q x) (p x / l) := by
  unfold lenientAccept
  rcases eq_or_ne (q x) 0 with h0 | h0
  · simp [h0]
  have htop : q x ≠ ∞ := PMF.apply_ne_top q x
  rw [mul_min, mul_one]
  congr 1
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hl0) (Or.inl hlt), ENNReal.div_eq_inv_mul]
  rw [mul_comm (l⁻¹) _, mul_assoc, ← mul_assoc (q x), ENNReal.mul_inv_cancel h0 htop, one_mul,
    mul_comm]

-- `q(x) · (1 - min (1, p(x) / (l q(x)))) = (q(x) - p(x) / l)⁺`
private theorem mul_one_sub_lenientAccept {l : ℝ≥0∞} (hl0 : l ≠ 0) (hlt : l ≠ ∞) (p q : PMF V)
    (x : V) : q x * (1 - lenientAccept l p q x) = q x - p x / l := by
  rw [ENNReal.mul_sub (fun _ _ => PMF.apply_ne_top q x), mul_one, mul_lenientAccept hl0 hlt]
  rcases le_total (q x) (p x / l) with h | h
  · rw [min_eq_left h, tsub_self, tsub_eq_zero_of_le h]
  · rw [min_eq_right h]

/-- **For laws $p$ and $q$ on a set of tokens and $\lambda \in (0, \infty)$, the lenient step
accepts its draft with probability $a_\lambda = \sum_x \min(q(x), p(x)/\lambda)$.** For
$\lambda \ne 0$ and $\lambda \ne \infty$, the probability that the draft of one lenient step is
accepted is $\sum_x \min(q(x), p(x)/\lambda)$; for $\lambda = 1$ it is $\sum_x \min(p(x), q(x))$.

Source: derived here. -/
theorem lenientStep_accept {l : ℝ≥0∞} (hl0 : l ≠ 0) (hlt : l ≠ ∞) (p q : PMF V) :
    (lenientStep l p q).map Prod.snd true = ∑' x, min (q x) (p x / l) := by
  simp only [lenientStep, PMF.map_bind, apply_ite (PMF.map Prod.snd), PMF.pure_map,
    PMF.map_comp, Function.comp_def, PMF.bind_apply, tsum_bool]
  refine tsum_congr fun x => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, coin_apply,
    Bool.cond_true, Bool.cond_false]
  simp [← mul_lenientAccept hl0 hlt p q x]

/-- **For laws $p$ and $q$ on a set of tokens and $0 < \lambda' \le \lambda < \infty$, the lenient
step accepts at least as often with $\lambda'$ as with $\lambda$.** The acceptance probability
$a_\lambda$ does not decrease when $\lambda$ decreases; in particular $a_\lambda \ge a_1$ for
$\lambda \in (0, 1]$.

Source: derived here. -/
theorem lenientStep_accept_anti {l l' : ℝ≥0∞} (hl'0 : l' ≠ 0) (hlt : l ≠ ∞) (hll : l' ≤ l)
    (p q : PMF V) :
    (lenientStep l p q).map Prod.snd true ≤ (lenientStep l' p q).map Prod.snd true := by
  have hl0 : l ≠ 0 := ne_bot_of_le_ne_bot hl'0 hll
  have hl't : l' ≠ ∞ := ne_top_of_le_ne_top hlt hll
  rw [lenientStep_accept hl0 hlt, lenientStep_accept hl'0 hl't]
  exact tsum_le_tsum fun x => min_le_min_left _ (ENNReal.div_le_div_left hll _)

/-- **For laws $p$ and $q$ on a set of tokens and $\lambda \in (0, \infty)$, the lenient step keeps
a token $y$ with probability $\min(q(y), p(y)/\lambda) + (1 - a_\lambda)\, r(y)$.** For
$\lambda \ne 0$ and $\lambda \ne \infty$, the kept token has the law
$y \mapsto \min(q(y), p(y)/\lambda) + \bigl(\sum_x (q(x) - p(x)/\lambda)^+\bigr) r(y)$, where $r$ is
the residual of $p$ after $q$ and $\sum_x (q(x) - p(x)/\lambda)^+ = 1 - a_\lambda$ is the
probability of a rejection.

Source: derived here. -/
theorem lenientStep_law {l : ℝ≥0∞} (hl0 : l ≠ 0) (hlt : l ≠ ∞) (p q : PMF V) (y : V) :
    (lenientStep l p q).map Prod.fst y =
      min (q y) (p y / l) + (∑' x, (q x - p x / l)) * SpeculativeSampling.residual p q y := by
  have hmap : (lenientStep l p q).map Prod.fst = q.bind fun x =>
      (coin (lenientAccept l p q x) (min_le_left _ _)).bind fun b =>
        if b then PMF.pure x else SpeculativeSampling.residual p q := by
    simp only [lenientStep, PMF.map_bind]
    congr 1
    funext x
    congr 1
    funext b
    cases b
    · simp only [PMF.map_comp, Function.comp_def, Bool.false_eq_true, ↓reduceIte]
      exact PMF.map_id _
    · simp [PMF.pure_map]
  rw [hmap, PMF.bind_apply]
  have hterm : ∀ x, q x * ((coin (lenientAccept l p q x) (min_le_left _ _)).bind fun b =>
      if b then PMF.pure x else SpeculativeSampling.residual p q) y =
      PMF.pure x y * min (q x) (p x / l) +
        (q x - p x / l) * SpeculativeSampling.residual p q y := by
    intro x
    rw [PMF.bind_apply, tsum_bool]
    simp only [coin_apply, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ↓reduceIte]
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_one_sub_lenientAccept hl0 hlt,
      mul_lenientAccept hl0 hlt, add_comm, mul_comm (min _ _)]
  simp only [hterm]
  rw [tsum_add, ENNReal.tsum_mul_right]
  congr 1
  simp [PMF.pure_apply]


-- the total variation of the lenient law, for real vectors: the law is `min (Q, P / L)` plus the
-- rejected mass times a residual proportional to `(P - Q)⁺`
private theorem tv_real [Fintype V] {P Q res : V → ℝ} {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1)
    (hP : ∀ y, 0 ≤ P y) (hQ : ∀ y, 0 ≤ Q y) (hP1 : ∑ y, P y = 1) (hQ1 : ∑ y, Q y = 1)
    (hres : (∀ y, P y = Q y) ∨
      (0 < ∑ x, max (P x - Q x) 0 ∧ ∀ y, res y * ∑ x, max (P x - Q x) 0 = max (P y - Q y) 0)) :
    (1 / 2) * ∑ y, |min (Q y) (P y / L) + (1 - ∑ x, min (Q x) (P x / L)) * res y - P y| =
      ∑ x, min (Q x) (P x / L) - ∑ x, min (P x) (Q x) := by
  have hPL : ∀ y, P y ≤ P y / L := fun y => le_div_self (hP y) hL0 hL1
  set A := ∑ x, min (Q x) (P x / L)
  set A1 := ∑ x, min (P x) (Q x)
  rcases hres with heq | ⟨hD, hres⟩
  · -- equal laws: everything is accepted
    have hQL : ∀ y, Q y ≤ Q y / L := fun y => le_div_self (hQ y) hL0 hL1
    have hA : A = 1 := by
      rw [← hQ1]; exact Finset.sum_congr rfl fun y _ => by rw [heq y, min_eq_left (hQL y)]
    have hA1 : A1 = 1 := by
      rw [← hP1]; exact Finset.sum_congr rfl fun y _ => by rw [heq y, min_self]
    rw [hA, hA1]
    simp [heq, min_eq_left (hQL _)]
  set D := ∑ x, max (P x - Q x) 0
  have hDA1 : D = 1 - A1 := by
    have : ∀ x, max (P x - Q x) 0 = P x - min (P x) (Q x) := fun x => by
      rcases le_total (P x) (Q x) with h | h
      · rw [max_eq_right (by linarith), min_eq_left h, sub_self]
      · rw [max_eq_left (by linarith), min_eq_right h]
    simp only [D, this, Finset.sum_sub_distrib, hP1, A1]
  have hAA1 : A1 ≤ A := Finset.sum_le_sum fun x _ => by
    rw [min_comm]; exact min_le_min_left _ (hPL x)
  have hR : 1 - A ≤ D := by rw [hDA1]; linarith
  -- each term splits into the part above `P` and the part below
  have hterm : ∀ y, |min (Q y) (P y / L) + (1 - A) * res y - P y| =
      max (P y - Q y) 0 * (1 - (1 - A) / D) + (min (Q y) (P y / L) - min (P y) (Q y)) := by
    intro y
    have hy := hres y
    rcases le_total (Q y) (P y) with h | h
    · have hmin : min (Q y) (P y / L) = Q y := min_eq_left (h.trans (hPL y))
      have hres' : res y = (P y - Q y) / D := by
        rw [max_eq_left (by linarith)] at hy; field_simp; linarith
      rw [hmin, min_eq_right h, sub_self, add_zero, max_eq_left (by linarith), hres']
      have hfrac : (1 - A) / D ≤ 1 := (div_le_one hD).2 hR
      rw [abs_of_nonpos]
      · field_simp; ring
      · have : (1 - A) * ((P y - Q y) / D) ≤ P y - Q y := by
          rw [mul_div_assoc']
          rw [div_le_iff₀ hD]
          nlinarith
        linarith
    · have hres' : res y = 0 := by
        rw [max_eq_right (by linarith)] at hy
        exact (mul_eq_zero.1 hy).resolve_right hD.ne'
      rw [hres', mul_zero, add_zero, max_eq_right (by linarith), zero_mul, zero_add,
        min_eq_left h]
      exact abs_of_nonneg (by linarith [le_min h (hPL y)])
  simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
  change (1 / 2) * (D * (1 - (1 - A) / D) + (A - A1)) = A - A1
  field_simp
  rw [hDA1]
  ring

/-- **For laws $p$ and $q$ on a finite set of tokens and $\lambda \in (0, 1]$, the law $o_\lambda$
of the token kept by the lenient step has $\mathrm{TV}(o_\lambda, p) = a_\lambda - a_1$.** For
$0 < \lambda \le 1$, with $a_\lambda = \sum_x \min(q(x), p(x)/\lambda)$ and
$a_1 = \sum_x \min(p(x), q(x))$, the total variation distance $\frac12 \sum_y |o_\lambda(y) - p(y)|$
equals $a_\lambda - a_1$: the acceptance gained over exact speculative sampling equals the total
variation from $p$.

Source: derived here. -/
theorem tvDist_lenientStep [Fintype V] {l : ℝ≥0∞} (hl0 : 0 < l) (hl1 : l ≤ 1) (p q : PMF V) :
    MathlibExt.Probability.MarkovMixing.tvDist
        (fun y => ((lenientStep l p q).map Prod.fst y).toReal) (fun y => (p y).toReal) =
      (∑' x, min (q x) (p x / l)).toReal - (∑' x, min (p x) (q x)).toReal := by
  have hl0' : l ≠ 0 := hl0.ne'
  have hlt : l ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hl1
  set L := l.toReal
  have hL0 : 0 < L := ENNReal.toReal_pos hl0' hlt
  have hL1 : L ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hl1; simpa [L] using this
  have hpt : ∀ y, p y ≠ ∞ := fun y => PMF.apply_ne_top p y
  have hqt : ∀ y, q y ≠ ∞ := fun y => PMF.apply_ne_top q y
  have hdivt : ∀ y, p y / l ≠ ∞ := fun y => ENNReal.div_ne_top (hpt y) hl0'
  have hmint : ∀ y, min (q y) (p y / l) ≠ ∞ := fun y =>
    ne_top_of_le_ne_top (hqt y) (min_le_left _ _)
  -- the sums of the laws are one, in real numbers
  have hP1 : ∑ y, (p y).toReal = 1 := by
    have h := PMF.tsum_coe p
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum fun y _ => hpt y, h, ENNReal.toReal_one]
  have hQ1 : ∑ y, (q y).toReal = 1 := by
    have h := PMF.tsum_coe q
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum fun y _ => hqt y, h, ENNReal.toReal_one]
  -- the rejected mass is one minus the accepted mass
  have hS : (∑' x, (q x - p x / l)).toReal = 1 - ∑ x, min (q x).toReal ((p x).toReal / L) := by
    have h : ∀ x, (q x - p x / l).toReal = (q x).toReal - min (q x).toReal ((p x).toReal / L) := by
      intro x
      rw [← ENNReal.toReal_div, ← ENNReal.toReal_min (hqt x) (hdivt x)]
      rw [← ENNReal.toReal_sub_of_le (min_le_left _ _) (hqt x)]
      congr 1
      rcases le_total (q x) (p x / l) with h | h
      · rw [min_eq_left h, tsub_self, tsub_eq_zero_of_le h]
      · rw [min_eq_right h]
    rw [tsum_fintype, ENNReal.toReal_sum fun x _ => ne_top_of_le_ne_top (hqt x) tsub_le_self]
    simp only [h, Finset.sum_sub_distrib, hQ1]
  -- the residual, in real numbers
  set D := ∑' x, (p x - q x)
  have hDt : D ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((tsum_le_tsum fun x => tsub_le_self).trans_eq p.tsum_coe)
  have hsubr : ∀ y, (p y - q y).toReal = max ((p y).toReal - (q y).toReal) 0 := fun y => by
    rcases le_total (p y) (q y) with h | h
    · rw [tsub_eq_zero_of_le h, ENNReal.toReal_zero,
        max_eq_right (by linarith [ENNReal.toReal_mono (hqt y) h])]
    · rw [ENNReal.toReal_sub_of_le h (hpt y),
        max_eq_left (by linarith [ENNReal.toReal_mono (hpt y) h])]
  have hDr : D.toReal = ∑ x, max ((p x).toReal - (q x).toReal) 0 := by
    rw [show D = ∑ x, (p x - q x) from tsum_fintype _,
      ENNReal.toReal_sum fun x _ => ne_top_of_le_ne_top (hpt x) tsub_le_self]
    exact Finset.sum_congr rfl fun x _ => hsubr x
  have hres : (∀ y, (p y).toReal = (q y).toReal) ∨
      (0 < ∑ x, max ((p x).toReal - (q x).toReal) 0 ∧
        ∀ y, (SpeculativeSampling.residual p q y).toReal *
          ∑ x, max ((p x).toReal - (q x).toReal) 0 = max ((p y).toReal - (q y).toReal) 0) := by
    by_cases hD : D = 0
    · left
      have hle : ∀ y, (p y).toReal ≤ (q y).toReal := fun y => by
        have := hsubr y
        rw [tsum_eq_zero_iff.1 hD y, ENNReal.toReal_zero] at this
        linarith [le_max_left ((p y).toReal - (q y).toReal) 0]
      have hsum : ∑ y, ((q y).toReal - (p y).toReal) = 0 := by
        rw [Finset.sum_sub_distrib, hP1, hQ1, sub_self]
      intro y
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.2 (hle x)).1 hsum y
        (Finset.mem_univ y)
      linarith
    · right
      have hDpos : 0 < D.toReal := ENNReal.toReal_pos hD hDt
      refine ⟨hDr ▸ hDpos, fun y => ?_⟩
      have hres : SpeculativeSampling.residual p q y = (p y - q y) * D⁻¹ := by
        rw [SpeculativeSampling.residual]
        split_ifs with h
        · exact absurd h hD
        · rw [PMF.normalize_apply]
      rw [hres, ENNReal.toReal_mul, ENNReal.toReal_inv, hsubr, ← hDr]
      field_simp [hDpos.ne']
  -- the law of the kept token, in real numbers
  have hlaw : ∀ y, ((lenientStep l p q).map Prod.fst y).toReal =
      min (q y).toReal ((p y).toReal / L) +
        (1 - ∑ x, min (q x).toReal ((p x).toReal / L)) *
          (SpeculativeSampling.residual p q y).toReal := fun y => by
    rw [lenientStep_law hl0' hlt, ENNReal.toReal_add (hmint y)
      (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
        (PMF.apply_ne_top _ y)), ENNReal.toReal_mul, hS, ENNReal.toReal_min (hqt y) (hdivt y),
      ENNReal.toReal_div]
    calc ∑' x, (q x - p x / l) ≤ ∑' x, q x := tsum_le_tsum fun x => tsub_le_self
      _ = 1 := q.tsum_coe
  have hA : (∑' x, min (q x) (p x / l)).toReal = ∑ x, min (q x).toReal ((p x).toReal / L) := by
    rw [tsum_fintype, ENNReal.toReal_sum fun x _ => hmint x]
    exact Finset.sum_congr rfl fun x _ => by
      rw [ENNReal.toReal_min (hqt x) (hdivt x), ENNReal.toReal_div]
  have hA1 : (∑' x, min (p x) (q x)).toReal = ∑ x, min (p x).toReal (q x).toReal := by
    rw [tsum_fintype, ENNReal.toReal_sum fun x _ => ne_top_of_le_ne_top (hpt x) (min_le_left _ _)]
    exact Finset.sum_congr rfl fun x _ => ENNReal.toReal_min (hpt x) (hqt x)
  rw [MathlibExt.Probability.MarkovMixing.tvDist, hA, hA1]
  simp only [hlaw]
  exact tv_real hL0 hL1 (fun y => ENNReal.toReal_nonneg) (fun y => ENNReal.toReal_nonneg) hP1 hQ1
    hres

/-- **Draft and kept token of the lenient step.** For laws $p$ and $q$ on a set of tokens and
$\lambda \in [0, \infty]$, the law of the pair $(x, y)$ where $x$ is drawn from $q$ and accepted
with probability $\min(1, p(x)/(\lambda q(x)))$, and $y = x$ if it is accepted, $y$ drawn from the
normalized positive part of $p-q$ when $p\ne q$, or from $p$ when $p=q$, otherwise.

Source: introduced here, as notation. -/
noncomputable def lenientPair (l : ℝ≥0∞) (p q : PMF V) : PMF (V × V) :=
  q.bind fun x => (coin (lenientAccept l p q x) (min_le_left _ _)).bind fun b =>
    if b then PMF.pure (x, x) else (SpeculativeSampling.residual p q).map fun y => (x, y)

-- the draft of the lenient pair has the law `q`
private theorem map_fst_lenientPair (l : ℝ≥0∞) (p q : PMF V) :
    (lenientPair l p q).map Prod.fst = q := by
  have hc : ∀ a : V, (SpeculativeSampling.residual p q).map (fun _ => a) = PMF.pure a :=
    fun a => PMF.map_const _ _
  simp only [lenientPair, PMF.map_bind, apply_ite (PMF.map Prod.fst), PMF.pure_map,
    PMF.map_comp, Function.comp_def, hc, ite_self, PMF.bind_const]
  exact PMF.bind_pure q

-- the kept token of the lenient pair is the token kept by the lenient step
private theorem map_snd_lenientPair (l : ℝ≥0∞) (p q : PMF V) :
    (lenientPair l p q).map Prod.snd = (lenientStep l p q).map Prod.fst := by
  simp only [lenientPair, lenientStep, PMF.map_bind, apply_ite (PMF.map Prod.snd),
    apply_ite (PMF.map Prod.fst), PMF.pure_map, PMF.map_comp, Function.comp_def]

-- the draft is kept at least when it is accepted
private theorem le_lenientPair_diag {l : ℝ≥0∞} (hl0 : l ≠ 0) (hlt : l ≠ ∞) (p q : PMF V) :
    ∑' x, min (q x) (p x / l) ≤ (lenientPair l p q).toOuterMeasure {z | z.1 = z.2} := by
  rw [PMF.toOuterMeasure_apply]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective
    (f := fun x : V => (x, x)) (fun a b h => (Prod.mk.inj h).1) _)
  refine tsum_le_tsum fun x => ?_
  simp only [Set.indicator_of_mem (show (x, x) ∈ {z : V × V | z.1 = z.2} from rfl)]
  rw [← mul_lenientAccept hl0 hlt, lenientPair, PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ x)
  gcongr
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ true)
  simp [coin_apply]

/-- **For laws $p$, $q$, $o$ on a finite set of tokens and every coupling of $q$ and $o$, the draft
is kept with probability at most $\sum_x \min(p(x), q(x)) + \mathrm{TV}(o, p)$.** For a law $r$ on
pairs $(X, Y)$ whose first coordinate, the draft, has the law $q$ and whose second, the kept token,
has the law $o$, $\Pr(X = Y) \le \sum_x \min(p(x), q(x)) + \frac12 \sum_x |o(x) - p(x)|$: no scheme
that turns a draft of law $q$ into a token of law $o$ keeps the draft more often than exact
speculative sampling for $p$ plus the total variation that it allows from $p$. The proof applies the
coupling bound of exact speculative sampling to $o$ and $q$, its value $1 - \mathrm{TV}(o, q)$, and
the triangle inequality for the total variation.

Source: derived here, from the coupling bound of speculative sampling. -/
theorem coupling_le [Fintype V] (p q o : PMF V) {r : PMF (V × V)} (hr : IsCoupling q o r) :
    (r.toOuterMeasure {z | z.1 = z.2}).toReal ≤
      (∑' x, min (p x) (q x)).toReal + tvDist (fun x => (o x).toReal) (fun x => (p x).toReal) := by
  have h3 := (step_spec o q).2.2.1 r hr
  have h4o : (∑' x, min (o x) (q x)).toReal =
      1 - tvDist (fun x => (o x).toReal) (fun x => (q x).toReal) := (step_spec o q).2.2.2
  have h4p : (∑' x, min (p x) (q x)).toReal =
      1 - tvDist (fun x => (p x).toReal) (fun x => (q x).toReal) := (step_spec p q).2.2.2
  have hfin : ∑' x, min (o x) (q x) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((tsum_le_tsum fun x => min_le_right _ _).trans_eq q.tsum_coe)
  have hle := ENNReal.toReal_mono hfin h3
  have htri := MathlibExt.Probability.FiniteTransport.tvDist_triangle (fun x => (p x).toReal)
    (fun x => (o x).toReal) (fun x => (q x).toReal)
  rw [tvDist_comm (fun x => (p x).toReal) (fun x => (o x).toReal)] at htri
  linarith

/-- **For laws $p$ and $q$ on a finite set of tokens and $\lambda \in (0, 1]$, the lenient step
reaches this bound at its own law.** The draft and the kept token of the lenient step form a
coupling of $q$ and of the law $o_\lambda$ of the kept token, and the draft is kept with probability
exactly $\sum_x \min(p(x), q(x)) + \mathrm{TV}(o_\lambda, p)$, where $\mathrm{TV}$ is half the sum
of the absolute differences.

Source: derived here. -/
theorem lenientPair_spec [Fintype V] {l : ℝ≥0∞} (hl0 : 0 < l) (hl1 : l ≤ 1) (p q : PMF V) :
    IsCoupling q ((lenientStep l p q).map Prod.fst) (lenientPair l p q) ∧
    ((lenientPair l p q).toOuterMeasure {z | z.1 = z.2}).toReal =
      (∑' x, min (p x) (q x)).toReal +
        tvDist (fun x => ((lenientStep l p q).map Prod.fst x).toReal) (fun x => (p x).toReal) := by
  have hl0' : l ≠ 0 := hl0.ne'
  have hlt : l ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hl1
  have hc : IsCoupling q ((lenientStep l p q).map Prod.fst) (lenientPair l p q) :=
    ⟨map_fst_lenientPair l p q, map_snd_lenientPair l p q⟩
  refine ⟨hc, le_antisymm (coupling_le p q _ hc) ?_⟩
  rw [tvDist_lenientStep hl0 hl1 p q, add_sub_cancel]
  have hne : (lenientPair l p q).toOuterMeasure {z | z.1 = z.2} ≠ ∞ := by
    rw [PMF.toOuterMeasure_apply]; exact PMF.tsum_coe_indicator_ne_top _ _
  exact ENNReal.toReal_mono hne (le_lenientPair_diag hl0' hlt p q)

end Cslib.MachineLearning.Sampling.LenientSpeculative
