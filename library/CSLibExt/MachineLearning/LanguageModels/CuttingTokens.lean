/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.TokenLevelKL
public import MathlibExt.Probability.TotalVariationDistance
public import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.Probability.TotalVariationDistancePMF
import MathlibExt.InformationTheory.InformationMeasures
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cutting unlikely tokens: the law of whole texts

Many systems write text with nucleus or top-$k$ sampling: after every prefix, a set of tokens is
kept, the other tokens are cut, and the probabilities of the kept tokens are divided by their sum.
This file compares the law of whole texts of the model with the law of the cut model.

A model gives every prefix $h$ (a sequence of tokens of a finite vocabulary $V$) a probability law
$p(\cdot \mid h)$ on $V$. After $h$ only the tokens of a set $S(h) \subseteq V$ are kept, of kept
mass $m(h) = \sum_{v \in S(h)} p(v \mid h)$; when $m(h) > 0$ the cut model draws $v \in S(h)$ with
probability $p(v \mid h)/m(h)$. Let $P_T$ and $Q_T$ be the laws of texts of $T$ tokens of the model
and of the cut model, and $K$ the set of texts all of whose tokens are kept. The statements on the
total variation distance, on $\mathrm{KL}(P_T \,\|\, Q_T)$ and on a common bound of the kept masses
assume that $m(h) > 0$ after every prefix that the model writes with positive probability.

**Reading.** The total variation distance $d_{TV}(Q_T, P_T)$ is exactly $1 - P_T(K)$, the
probability that the model itself writes a text with a cut token. If every cut takes exactly 5% of
the probability after every prefix that the model writes with positive probability ($m = 0.95$
there), then for texts of $100$ tokens the model writes a text with no cut token with probability
$0.95^{100}$, the distance is $1 - 0.95^{100}$, and the divergence $\mathrm{KL}(Q_T \,\|\, P_T)$ is
$100 \log(1/0.95)$ nats. A nucleus rule at level $\nu$ keeps a set of mass at least $\nu$, so the
bounds $1 - \nu^T$ and $T \log(1/\nu)$ hold for it; a kept mass of exactly $\nu$ after every prefix
needs a model whose probabilities allow a kept set of that mass. The total variation distance is the
largest difference of the probabilities of an event under the two laws: a value near $1$ says that
the two laws give very different probabilities to some event, here a cut token somewhere in the
text, and not which of the two laws writes better texts. For one token, keeping a set of most likely
tokens lowers the entropy by at least $\log_2(1/m)$ bits; for whole texts the entropy can rise,
because the cut can remove a branch after which the text has little spread.

**Not claimed:** anything on the quality of texts; that the cut law is the model's law conditioned
on $K$ (the first theorem divides $P_T(x)$ by a product of kept masses that can depend on $x$);
texts of random length.

## Definitions and statements

* `keptMass`: the kept mass $m(h)$ after a prefix.
* `cutModel`: the cut model, which after a prefix of positive kept mass draws a kept token $v$ with
  probability $p(v \mid h)/m(h)$.
* `keptTexts`: the set $K$ of the texts all of whose tokens are kept.
* `cut_law_and_totalVariationDist`: if $m(h) > 0$ after every prefix that the model writes with
  positive probability, then $Q_T(x)$ is $P_T(x)$ divided by the product of the kept masses along
  $x$ for a kept text $x$ and $0$ for the other texts, and $d_{TV}(Q_T, P_T) = 1 - P_T(K)$.
* `klDiv_cut`: $\mathrm{KL}(Q_T \,\|\, P_T)$ is the mean under $Q_T$ of the sum of $\log(1/m)$ over
  the prefixes of a text, with no assumption; under the assumption above,
  $\mathrm{KL}(P_T \,\|\, Q_T) = \infty$ exactly when $P_T(K) < 1$.
* `cut_bounds`: with $m(h) \ge \nu > 0$ after every prefix that the model writes with positive
  probability, $P_T(K) \ge \nu^T$, $d_{TV}(Q_T, P_T) \le 1 - \nu^T$ and
  $\mathrm{KL}(Q_T \,\|\, P_T) \le T \log(1/\nu)$, with equality in all three when $m(h) = \nu$
  after every such prefix.
* `shannonEntropy_filter_le`: for one law and a set of most likely tokens with positive kept mass
  $m$, the entropy falls by at least $\log_2(1/m)$ bits; for another set it can rise.
* `shannonEntropy_cut_example`: for a model of texts of two tokens, keeping most likely tokens after
  every prefix raises the entropy of the law of texts.

## Implementation notes

Tokens are counted from $0$. The laws of texts are the sequence laws of autoregressive policies of
the token-level divergence file; the cut law after a prefix is Mathlib's conditioning of a
probability mass function on a set, and when the kept mass is $0$ the cut model keeps the law
$p(\cdot \mid h)$ unchanged. Entropies are Shannon entropies in bits, divergences are
Kullback–Leibler divergences in nats, and the total variation distance is the largest difference of
the probabilities of an event.

## References

* A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious Case of Neural Text
  Degeneration*, International Conference on Learning Representations (ICLR) 2020 (not read;
  unverified).
-/

@[expose] public section

open MeasureTheory InformationTheory Finset Cslib.MachineLearning.TokenLevelKL
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal

namespace Cslib.MachineLearning.LanguageModels

variable {V : Type*}

/-- **Kept mass.** Let a model give every prefix $h \in V^t$ a probability law $p(\cdot \mid h)$ on
a set of tokens $V$, and let $S(h) \subseteq V$ be a finite set of kept tokens after every prefix.
The kept mass after $h$ is $m(h) = \sum_{v \in S(h)} p(v \mid h)$, a number in $[0, 1]$.

Source: for a nucleus, the sum of the probabilities of its tokens is the normalizing mass in A.
Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious Case of Neural Text Degeneration*,
International Conference on Learning Representations (ICLR) 2020 (not read; unverified). Adapted
here to any finite kept set. -/
noncomputable def keptMass (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) (t : ℕ) (h : Fin t → V) : ℝ≥0∞ :=
  ∑ v ∈ S t h, p t h v

/-- **Cut model.** Let a model give every prefix $h \in V^t$ a probability law $p(\cdot \mid h)$ on
a set of tokens $V$, let $S(h) \subseteq V$ be a finite set of kept tokens after every prefix, and
let $m(h)$ be the kept mass. After a prefix $h$ with $m(h) > 0$, the cut model draws a token
$v \in S(h)$ with probability $p(v \mid h)/m(h)$ and a token outside $S(h)$ with probability $0$:
the law $p(\cdot \mid h)$ conditioned on $S(h)$. After a prefix with $m(h) = 0$ (no kept token has
positive probability) it keeps the law $p(\cdot \mid h)$ unchanged.

Source: the renormalization of the next-token law on a kept set of tokens, as in the nucleus
sampling of A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious Case of Neural Text
Degeneration*, International Conference on Learning Representations (ICLR) 2020 (not read;
unverified); adapted: any finite kept set after every prefix, and the law left unchanged when the
kept mass is $0$. -/
noncomputable def cutModel (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) (t : ℕ) (h : Fin t → V) : PMF V := by
  classical
  exact if hS : ∃ a ∈ (S t h : Set V), a ∈ (p t h).support then (p t h).filter (S t h) hS
    else p t h

/-- **Kept texts.** Let $V$ be a finite set of tokens, let $S(h) \subseteq V$ be a finite set of
kept tokens after every prefix $h$, and let $T \ge 0$ be an integer. The kept texts are the texts
$x = (x_0, \dots, x_{T-1}) \in V^T$ all of whose tokens are kept: $x_t \in S(x_0, \dots, x_{t-1})$
for every $t < T$.

Source: introduced here. -/
noncomputable def keptTexts [Fintype V] (S : (t : ℕ) → (Fin t → V) → Finset V) (T : ℕ) :
    Finset (Fin T → V) := by
  classical
  exact univ.filter fun x ↦ ∀ t : Fin T, x t ∈ S t (Fin.take t t.isLt.le x)

/-! ### One token -/

-- The kept mass is positive exactly when a kept token has positive probability.
private theorem keptMass_ne_zero_iff (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) (t : ℕ) (h : Fin t → V) :
    keptMass p S t h ≠ 0 ↔ ∃ a ∈ (S t h : Set V), a ∈ (p t h).support := by
  simp [keptMass, PMF.mem_support_iff]

-- The kept mass is at most one.
private theorem keptMass_le_one (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) (t : ℕ) (h : Fin t → V) :
    keptMass p S t h ≤ 1 := by
  rw [keptMass, ← (p t h).tsum_coe]
  exact sum_le_tsum _

-- The kept mass as a real number is in `[0, 1]`.
private theorem toReal_keptMass_le_one (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) (t : ℕ) (h : Fin t → V) :
    (keptMass p S t h).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using keptMass_le_one p S t h)

-- `log (1 / m) ≥ 0` for a kept mass `m`.
private theorem log_one_div_keptMass_nonneg (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) (t : ℕ) (h : Fin t → V) :
    0 ≤ Real.log (1 / (keptMass p S t h).toReal) := by
  rcases (ENNReal.toReal_nonneg (a := keptMass p S t h)).eq_or_lt with h0 | h0
  · rw [← h0, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_one_div h0 (toReal_keptMass_le_one p S t h)))

-- The probabilities of the cut model after a prefix.
private theorem cutModel_apply [DecidableEq V] (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) (t : ℕ) (h : Fin t → V) (v : V) :
    cutModel p S t h v = if keptMass p S t h ≠ 0 then
      (if v ∈ S t h then p t h v / keptMass p S t h else 0) else p t h v := by
  classical
  unfold cutModel
  by_cases hS : ∃ a ∈ (S t h : Set V), a ∈ (p t h).support
  · simp only [hS, dite_true, (keptMass_ne_zero_iff p S t h).2 hS, ne_eq, not_false_eq_true,
      ite_true, PMF.filter_apply]
    have hsum : ∑' a', (S t h : Set V).indicator (p t h) a' = keptMass p S t h := by
      rw [tsum_eq_sum (s := S t h) fun b hb ↦ Set.indicator_of_notMem (by simpa using hb) _]
      exact Finset.sum_congr rfl fun b hb ↦ Set.indicator_of_mem (by simpa using hb) _
    rw [hsum, div_eq_mul_inv]
    by_cases hv : v ∈ S t h
    · simp only [hv, ite_true, Set.indicator_of_mem (by simpa using hv : v ∈ (S t h : Set V))]
    · simp only [hv, ite_false, Set.indicator_of_notMem (by simpa using hv :
        v ∉ (S t h : Set V)), zero_mul]
  · have : ¬ keptMass p S t h ≠ 0 := by rwa [keptMass_ne_zero_iff]
    simp only [hS, dite_false, this, ite_false]

-- A token of probability `0` under the model has probability `0` under the cut model.
private theorem cutModel_eq_zero (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) (t : ℕ) (h : Fin t → V) (v : V)
    (hv : p t h v = 0) : cutModel p S t h v = 0 := by
  classical
  rw [cutModel_apply]
  split_ifs <;> simp [hv]

/-! ### Whole texts -/

variable [Fintype V]

omit [Fintype V] in
-- A prefix of a text of positive probability has positive probability.
private theorem seqLaw_take_ne_zero (p : (t : ℕ) → (Fin t → V) → PMF V) {T : ℕ}
    {x : Fin T → V} (hx : seqLaw p T x ≠ 0) (t : Fin T) :
    seqLaw p t (Fin.take t t.isLt.le x) ≠ 0 := by
  rw [← map_take_seqLaw p t.isLt.le, PMF.map_apply]
  refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hx) ?_)
  exact (le_tsum _ x).trans_eq' (by simp)

omit [Fintype V] in
-- Texts of probability `0` under the model have probability `0` under the cut model.
private theorem seqLaw_cut_eq_zero (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) {T : ℕ} {x : Fin T → V} (hx : seqLaw p T x = 0) :
    seqLaw (cutModel p S) T x = 0 :=
  seqLaw_eq_zero_of_eq_zero (fun t h v hv ↦ cutModel_eq_zero p S t h v hv) T x hx

-- The probability of a text under the cut model, as a real number.
private theorem toReal_seqLaw_cut [DecidableEq V] (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) {T : ℕ}
    (hm : ∀ t < T, ∀ h : Fin t → V, seqLaw p t h ≠ 0 → keptMass p S t h ≠ 0) (x : Fin T → V) :
    (seqLaw (cutModel p S) T x).toReal = if x ∈ keptTexts S T then
      (seqLaw p T x).toReal / ∏ t : Fin T, (keptMass p S t (Fin.take t t.isLt.le x)).toReal
    else 0 := by
  classical
  by_cases hx : seqLaw p T x = 0
  · rw [seqLaw_cut_eq_zero p S hx, hx]; simp
  have hmt : ∀ t : Fin T, keptMass p S t (Fin.take t t.isLt.le x) ≠ 0 := fun t ↦
    hm t t.isLt _ (seqLaw_take_ne_zero p hx t)
  rw [seqLaw_apply, ENNReal.toReal_prod]
  simp only [cutModel_apply, ne_eq, hmt, not_false_eq_true, ite_true]
  by_cases hK : x ∈ keptTexts S T
  · simp only [hK, ite_true]
    have hK' : ∀ t : Fin T, x t ∈ S t (Fin.take t t.isLt.le x) := by
      simpa [keptTexts] using hK
    simp only [hK', ite_true, ENNReal.toReal_div]
    rw [Finset.prod_div_distrib, seqLaw_apply, ENNReal.toReal_prod]
  · simp only [hK, ite_false]
    have : ∃ t : Fin T, x t ∉ S t (Fin.take t t.isLt.le x) := by
      simpa [keptTexts] using hK
    obtain ⟨t, ht⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

-- The probability of a set of texts, as a real number, and of its complement.
private theorem sum_toReal_seqLaw (π : (t : ℕ) → (Fin t → V) → PMF V) (T : ℕ) :
    ∑ x, (seqLaw π T x).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top _ _, ← tsum_fintype (L := .unconditional _),
    PMF.tsum_coe, ENNReal.toReal_one]

-- The cut model puts all its probability on the kept texts.
private theorem sum_keptTexts_cut (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) {T : ℕ}
    (hm : ∀ t < T, ∀ h : Fin t → V, seqLaw p t h ≠ 0 → keptMass p S t h ≠ 0) :
    ∑ x ∈ keptTexts S T, (seqLaw (cutModel p S) T x).toReal = 1 := by
  classical
  have hsb := sum_toReal_seqLaw (cutModel p S) T
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ keptTexts S T)] at hsb
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at hsb
  rw [Finset.sum_eq_zero (s := univ.filter fun x ↦ x ∉ keptTexts S T) (fun x hx ↦ by
    rw [toReal_seqLaw_cut p S hm]; simp only [(by simpa using hx : x ∉ keptTexts S T),
      ite_false]), add_zero] at hsb
  exact hsb

/-! ### Distance and divergence -/

section Divergence

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **The cut model gives a kept text the model's probability divided by the product of the kept
masses, and the total variation distance of the two laws of texts is the probability that the model
writes a text with a cut token, when some kept token has positive probability after every prefix
that the model writes with positive probability.** Let $V$ be a finite set of tokens in which every
set is measurable, let a model give every prefix $h \in V^t$ a probability law $p(\cdot \mid h)$ on
$V$, let $S(h) \subseteq V$ be the set of kept tokens after $h$,
$m(h) = \sum_{v \in S(h)} p(v \mid h)$ the kept mass, and let the cut model draw $v \in S(h)$ with
probability $p(v \mid h)/m(h)$ when $m(h) > 0$ (and keep $p(\cdot \mid h)$ when $m(h) = 0$). For an
integer $T \ge 0$ let $P_T$ and $Q_T$ be the laws of texts of $T$ tokens of the model and of the cut
model, each token drawn after the tokens before it, so that
$P_T(x) = \prod_{t<T} p(x_t \mid x_0, \dots, x_{t-1})$, let $P_t(h)$ and $Q_t(h)$ be the
probabilities that the first $t \le T$ tokens are $h$, and let $K$ be the set of texts all of whose
tokens are kept, $P_T(K) = \sum_{x \in K} P_T(x)$. Assume that $m(h) > 0$ for every prefix $h$ of
length $t < T$ with $P_t(h) > 0$. Then:

1. $Q_T(x) = P_T(x) / \prod_{t<T} m(x_0, \dots, x_{t-1})$ for $x \in K$, and $Q_T(x) = 0$ for
   $x \notin K$ (if $P_T(x) = 0$ both sides are $0$, with $0/0$ read as $0$; if $P_T(x) > 0$ the
   product is positive);
2. $d_{TV}(Q_T, P_T) = 1 - P_T(K)$, where $d_{TV}(\mu, \nu) = \sup_B |\mu(B) - \nu(B)|$ over the
   sets $B$ of texts.

Source: derived here. -/
theorem cut_law_and_totalVariationDist [DecidableEq V] (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) {T : ℕ}
    (hm : ∀ t < T, ∀ h : Fin t → V, seqLaw p t h ≠ 0 → keptMass p S t h ≠ 0) :
    (∀ x, (seqLaw (cutModel p S) T x).toReal = if x ∈ keptTexts S T then
      (seqLaw p T x).toReal / ∏ t : Fin T, (keptMass p S t (Fin.take t t.isLt.le x)).toReal
      else 0) ∧
    totalVariationDist (seqLaw (cutModel p S) T).toMeasure (seqLaw p T).toMeasure =
      1 - ∑ x ∈ keptTexts S T, (seqLaw p T x).toReal := by
  classical
  have hQ := toReal_seqLaw_cut p S hm
  refine ⟨hQ, ?_⟩
  set a : (Fin T → V) → ℝ := fun x ↦ (seqLaw p T x).toReal with ha
  set b : (Fin T → V) → ℝ := fun x ↦ (seqLaw (cutModel p S) T x).toReal with hb
  -- the cut model gives at least the model's probability to a kept text, and `0` to the others
  have hge : ∀ x ∈ keptTexts S T, a x ≤ b x := by
    intro x hx
    simp only [ha, hb, hQ x, hx, ite_true]
    by_cases h0 : seqLaw p T x = 0
    · simp [h0]
    have hmt : ∀ t : Fin T, keptMass p S t (Fin.take t t.isLt.le x) ≠ 0 := fun t ↦
      hm t t.isLt _ (seqLaw_take_ne_zero p h0 t)
    refine le_div_self ENNReal.toReal_nonneg (Finset.prod_pos fun t _ ↦ ?_) ?_
    · exact ENNReal.toReal_pos (hmt t) ((keptMass_le_one p S t _).trans_lt ENNReal.one_lt_top).ne
    · exact Finset.prod_le_one₀ (fun t _ ↦ ENNReal.toReal_nonneg) fun t _ ↦
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using keptMass_le_one p S t _)
  have hzero : ∀ x ∉ keptTexts S T, b x = 0 := fun x hx ↦ by simp only [hb, hQ x, hx, ite_false]
  have hsa : ∑ x, a x = 1 := sum_toReal_seqLaw p T
  have hsb : ∑ x, b x = 1 := sum_toReal_seqLaw _ T
  have hbK : ∑ x ∈ keptTexts S T, b x = 1 := by
    rw [← hsb, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ keptTexts S T)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_eq_zero (s := univ.filter fun x ↦ x ∉ keptTexts S T)
      fun x hx ↦ hzero x (by simpa using hx), add_zero]
  have habs : ∑ x, |b x - a x| = 2 * (1 - ∑ x ∈ keptTexts S T, a x) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ keptTexts S T)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h1 : ∑ x ∈ keptTexts S T, |b x - a x| = ∑ x ∈ keptTexts S T, (b x - a x) :=
      Finset.sum_congr rfl fun x hx ↦ abs_of_nonneg (sub_nonneg.2 (hge x hx))
    have h2 : ∑ x ∈ univ.filter (fun x ↦ x ∉ keptTexts S T), |b x - a x| =
        ∑ x ∈ univ.filter (fun x ↦ x ∉ keptTexts S T), a x :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [hzero x (by simpa using hx), zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
    have h3 : ∑ x ∈ univ.filter (fun x ↦ x ∉ keptTexts S T), a x =
        1 - ∑ x ∈ keptTexts S T, a x := by
      rw [← hsa, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ keptTexts S T)]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      ring
    rw [h1, h2, h3, Finset.sum_sub_distrib, hbK]
    ring
  have htv := MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist
    (seqLaw (cutModel p S) T).toMeasure (seqLaw p T).toMeasure
  rw [(tvDist_toMeasure_eq_tsum_abs_sub _ _).2, tsum_fintype] at htv
  change ∑ x, |b x - a x| = _ at htv
  rw [habs] at htv
  linarith

omit [Fintype V] in
-- One token: the divergence of the cut law from the model's law is `log (1 / m)`.
private theorem klDiv_cutModel [Finite V] (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) (t : ℕ) (h : Fin t → V) :
    klDiv (cutModel p S t h).toMeasure (p t h).toMeasure =
      ENNReal.ofReal (Real.log (1 / (keptMass p S t h).toReal)) := by
  classical
  have := Fintype.ofFinite V
  have hac : ∀ v, p t h v = 0 → cutModel p S t h v = 0 := cutModel_eq_zero p S t h
  have hne : klDiv (cutModel p S t h).toMeasure (p t h).toMeasure ≠ ∞ := by
    rw [Ne, klDiv_toMeasure_eq_top_iff]
    rintro ⟨v, hv, hv'⟩
    exact hv' (hac v hv)
  rw [← ENNReal.ofReal_toReal hne, toReal_klDiv_toMeasure hac]
  congr 1
  set m := keptMass p S t h with hmdef
  by_cases hm : m = 0
  · -- nothing is kept: the cut law is the model's law
    rw [hm, ENNReal.toReal_zero, div_zero, Real.log_zero]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [cutModel_apply, ite_eq_right (by simpa [hmdef] using hm)]
    rcases (ENNReal.toReal_nonneg (a := p t h v)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · rw [div_self h0.ne', Real.log_one, mul_zero]
  have hm1 : m ≠ ∞ := ((keptMass_le_one p S t h).trans_lt ENNReal.one_lt_top).ne
  have hmpos : 0 < m.toReal := ENNReal.toReal_pos hm hm1
  have hterm : ∀ v, (cutModel p S t h v).toReal *
      Real.log ((cutModel p S t h v).toReal / (p t h v).toReal) =
      (if v ∈ S t h then (p t h v).toReal / m.toReal else 0) * Real.log (1 / m.toReal) := by
    intro v
    rw [cutModel_apply, ite_eq_left (by simpa [hmdef] using hm)]
    by_cases hv : v ∈ S t h
    · simp only [hv, ite_true, ENNReal.toReal_div]
      rcases (ENNReal.toReal_nonneg (a := p t h v)).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · congr 1
        rw [div_div_cancel_left₀ h0.ne', one_div]
    · simp [hv]
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v, ← Finset.sum_mul, Finset.sum_ite_mem,
    Finset.univ_inter, ← Finset.sum_div]
  have hsum : ∑ v ∈ S t h, (p t h v).toReal = m.toReal := by
    rw [hmdef, keptMass, ENNReal.toReal_sum fun v _ ↦ PMF.apply_ne_top _ _]
  rw [hsum, div_self hmpos.ne', one_mul]

/-- **The divergence of the cut law of texts from the model's is the mean, under the cut model, of
the sum of $\log(1/m)$ over the prefixes of a text; the divergence in the other direction is
infinite exactly when the model writes a text with a cut token with positive probability, when some
kept token has positive probability after every prefix that the model writes with positive
probability.** Let $V$ be a finite set of tokens in which every set is measurable, let a model give
every prefix $h \in V^t$ a probability law $p(\cdot \mid h)$ on $V$, let $S(h) \subseteq V$ be the
set of kept tokens after $h$, $m(h) = \sum_{v \in S(h)} p(v \mid h)$ the kept mass, and let the cut
model draw $v \in S(h)$ with probability $p(v \mid h)/m(h)$ when $m(h) > 0$ (and keep
$p(\cdot \mid h)$ when $m(h) = 0$). For an integer $T \ge 0$ let $P_T$ and $Q_T$ be the laws of
texts of $T$ tokens of the model and of the cut model, each token drawn after the tokens before it,
so that $P_T(x) = \prod_{t<T} p(x_t \mid x_0, \dots, x_{t-1})$, let $P_t(h)$ and $Q_t(h)$ be the
probabilities that the first $t \le T$ tokens are $h$, and let $K$ be the set of texts all of whose
tokens are kept, $P_T(K) = \sum_{x \in K} P_T(x)$. Then:

1. with no assumption on the kept masses,
   $\mathrm{KL}(Q_T \,\|\, P_T) = \sum_{t=0}^{T-1} \sum_{h \in V^t} Q_t(h) \log(1/m(h))$, where a
   prefix with $m(h) = 0$ contributes $0$ (there the cut model keeps the law $p(\cdot \mid h)$, and
   $\log(1/0)$ is read as $0$); since $Q_t$ is the law of the first $t$ tokens of a text drawn from
   $Q_T$, the right side is the mean under $Q_T$ of $\sum_{t<T} \log(1/m(X_0, \dots, X_{t-1}))$;
2. if $m(h) > 0$ for every prefix $h$ of length $t < T$ with $P_t(h) > 0$, then
   $\mathrm{KL}(P_T \,\|\, Q_T) = \infty$ if and only if $P_T(K) < 1$.

Here $\mathrm{KL}$ is the Kullback–Leibler divergence, in nats, of the laws of two probability mass
functions.

Source: derived here. -/
theorem klDiv_cut (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) (T : ℕ) :
    klDiv (seqLaw (cutModel p S) T).toMeasure (seqLaw p T).toMeasure =
      ∑ t ∈ range T, ∑ h : Fin t → V, seqLaw (cutModel p S) t h *
        ENNReal.ofReal (Real.log (1 / (keptMass p S t h).toReal)) ∧
    ((∀ t < T, ∀ h : Fin t → V, seqLaw p t h ≠ 0 → keptMass p S t h ≠ 0) →
      (klDiv (seqLaw p T).toMeasure (seqLaw (cutModel p S) T).toMeasure = ∞ ↔
        ∑ x ∈ keptTexts S T, (seqLaw p T x).toReal < 1)) := by
  classical
  refine ⟨?_, fun hm ↦ ?_⟩
  · rw [klDiv_seqLaw_eq_sum (fun t h v hv ↦ cutModel_eq_zero p S t h v hv) T]
    simp only [klDiv_cutModel]
  · rw [klDiv_toMeasure_eq_top_iff]
    have hQ := toReal_seqLaw_cut p S hm
    -- a text of positive probability has positive probability under the cut model exactly
    -- when it is kept
    have hkey : ∀ x, seqLaw p T x ≠ 0 →
        (seqLaw (cutModel p S) T x = 0 ↔ x ∉ keptTexts S T) := by
      intro x hx
      have hmt : ∀ t : Fin T, keptMass p S t (Fin.take t t.isLt.le x) ≠ 0 := fun t ↦
        hm t t.isLt _ (seqLaw_take_ne_zero p hx t)
      have hQx := hQ x
      constructor
      · intro h0 hK
        have h0' : (seqLaw (cutModel p S) T x).toReal = 0 := by rw [h0]; rfl
        rw [hQx] at h0'
        simp only [hK, ite_true] at h0'
        have hpos : 0 < (seqLaw p T x).toReal :=
          ENNReal.toReal_pos hx (PMF.apply_ne_top _ _)
        have hprod : 0 < ∏ t : Fin T, (keptMass p S t (Fin.take t t.isLt.le x)).toReal :=
          Finset.prod_pos fun t _ ↦ ENNReal.toReal_pos (hmt t)
            ((keptMass_le_one p S t _).trans_lt ENNReal.one_lt_top).ne
        exact (div_pos hpos hprod).ne' h0'
      · intro hK
        have h0' : (seqLaw (cutModel p S) T x).toReal = 0 := by rw [hQx]; simp [hK]
        exact (ENNReal.toReal_eq_zero_iff _).1 h0' |>.resolve_right (PMF.apply_ne_top _ _)
    have hsa : ∑ x, (seqLaw p T x).toReal = 1 := sum_toReal_seqLaw p T
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ keptTexts S T)] at hsa
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at hsa
    constructor
    · rintro ⟨x, hx0, hx⟩
      have hxK := (hkey x hx).1 hx0
      have hpos : 0 < (seqLaw p T x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top _ _)
      have : (seqLaw p T x).toReal ≤
          ∑ y ∈ univ.filter (fun y ↦ y ∉ keptTexts S T), (seqLaw p T y).toReal :=
        Finset.single_le_sum (fun y _ ↦ ENNReal.toReal_nonneg) (by simpa using hxK)
      linarith
    · intro hlt
      have : 0 < ∑ y ∈ univ.filter (fun y ↦ y ∉ keptTexts S T), (seqLaw p T y).toReal := by
        linarith
      obtain ⟨x, hxm, hxpos⟩ :=
        (Finset.sum_pos_iff_of_nonneg fun y _ ↦ ENNReal.toReal_nonneg).1 this
      have hx : seqLaw p T x ≠ 0 := fun h ↦ by rw [h] at hxpos; simp at hxpos
      exact ⟨x, (hkey x hx).2 (by simpa using hxm), hx⟩

-- The divergence of the cut law of texts from the model's, as a real number.
private theorem toReal_klDiv_cut (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) (T : ℕ) :
    (klDiv (seqLaw (cutModel p S) T).toMeasure (seqLaw p T).toMeasure).toReal =
      ∑ t ∈ range T, ∑ h : Fin t → V, (seqLaw (cutModel p S) t h).toReal *
        Real.log (1 / (keptMass p S t h).toReal) := by
  rw [(klDiv_cut p S T).1, ENNReal.toReal_sum fun t _ ↦ ENNReal.sum_ne_top.2 fun h _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ENNReal.toReal_sum fun h _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (log_one_div_keptMass_nonneg p S t h)]

/-- **If the kept mass is at least $\nu > 0$ after every prefix that the model writes with positive
probability, then the model writes a text with no cut token with probability at least $\nu^T$, the
total variation distance is at most $1 - \nu^T$ and the divergence of the cut law from the model's
is at most $T \log(1/\nu)$, with equality in all three when the kept mass is exactly $\nu$ after
every such prefix.** Let $V$ be a finite set of tokens in which every set is measurable, let a model
give every prefix $h \in V^t$ a probability law $p(\cdot \mid h)$ on $V$, let $S(h) \subseteq V$ be
the set of kept tokens after $h$, $m(h) = \sum_{v \in S(h)} p(v \mid h)$ the kept mass, and let the
cut model draw $v \in S(h)$ with probability $p(v \mid h)/m(h)$ when $m(h) > 0$ (and keep
$p(\cdot \mid h)$ when $m(h) = 0$). For an integer $T \ge 0$ let $P_T$ and $Q_T$ be the laws of
texts of $T$ tokens of the model and of the cut model, each token drawn after the tokens before it,
so that $P_T(x) = \prod_{t<T} p(x_t \mid x_0, \dots, x_{t-1})$, let $P_t(h)$ and $Q_t(h)$ be the
probabilities that the first $t \le T$ tokens are $h$, and let $K$ be the set of texts all of whose
tokens are kept, $P_T(K) = \sum_{x \in K} P_T(x)$. Let $\nu > 0$ be such that $\nu \le m(h)$ for
every prefix $h$ of length $t < T$ with $P_t(h) > 0$ (for $T \ge 1$ this forces $\nu \le 1$, since
$m \le 1$ and the empty prefix has probability $1$). Then:

1. $\nu^T \le P_T(K)$, $d_{TV}(Q_T, P_T) \le 1 - \nu^T$ and
   $\mathrm{KL}(Q_T \,\|\, P_T) \le T \log(1/\nu)$;
2. if $m(h) = \nu$ for every prefix $h$ of length $t < T$ with $P_t(h) > 0$, then $P_T(K) = \nu^T$,
   $d_{TV}(Q_T, P_T) = 1 - \nu^T$ and $\mathrm{KL}(Q_T \,\|\, P_T) = T \log(1/\nu)$.

Here $d_{TV}(\mu, \nu') = \sup_B |\mu(B) - \nu'(B)|$ over the sets $B$ of texts, and $\mathrm{KL}$
is the Kullback–Leibler divergence in nats.

Source: derived here. -/
theorem cut_bounds (p : (t : ℕ) → (Fin t → V) → PMF V)
    (S : (t : ℕ) → (Fin t → V) → Finset V) {T : ℕ} {ν : ℝ} (hν : 0 < ν)
    (hle : ∀ t < T, ∀ h : Fin t → V, seqLaw p t h ≠ 0 → ν ≤ (keptMass p S t h).toReal) :
    (ν ^ T ≤ ∑ x ∈ keptTexts S T, (seqLaw p T x).toReal ∧
      totalVariationDist (seqLaw (cutModel p S) T).toMeasure (seqLaw p T).toMeasure ≤
        1 - ν ^ T ∧
      (klDiv (seqLaw (cutModel p S) T).toMeasure (seqLaw p T).toMeasure).toReal ≤
        T * Real.log (1 / ν)) ∧
    ((∀ t < T, ∀ h : Fin t → V, seqLaw p t h ≠ 0 → (keptMass p S t h).toReal = ν) →
      ∑ x ∈ keptTexts S T, (seqLaw p T x).toReal = ν ^ T ∧
      totalVariationDist (seqLaw (cutModel p S) T).toMeasure (seqLaw p T).toMeasure =
        1 - ν ^ T ∧
      (klDiv (seqLaw (cutModel p S) T).toMeasure (seqLaw p T).toMeasure).toReal =
        T * Real.log (1 / ν)) := by
  classical
  have hm : ∀ t < T, ∀ h : Fin t → V, seqLaw p t h ≠ 0 → keptMass p S t h ≠ 0 :=
    fun t ht h hh h0 ↦ by
      have := hle t ht h hh
      rw [h0, ENNReal.toReal_zero] at this
      linarith
  have hQ := toReal_seqLaw_cut p S hm
  have hsum := sum_keptTexts_cut p S hm
  have hTV := (cut_law_and_totalVariationDist p S hm).2
  have hνT : 0 < ν ^ T := pow_pos hν T
  -- the products of the kept masses along a text of positive probability
  have hprod : ∀ x, seqLaw p T x ≠ 0 →
      ν ^ T ≤ ∏ t : Fin T, (keptMass p S t (Fin.take t t.isLt.le x)).toReal := by
    intro x hx
    have := Finset.prod_le_prod₀ (s := (univ : Finset (Fin T))) (f := fun _ ↦ ν)
      (g := fun (t : Fin T) ↦ (keptMass p S t (Fin.take t t.isLt.le x)).toReal)
      (fun t _ ↦ hν.le) fun (t : Fin T) _ ↦ hle t t.isLt _ (seqLaw_take_ne_zero p hx t)
    simpa using this
  -- the probabilities of the prefixes under the cut model sum to one
  have hpre : ∀ t, ∑ h : Fin t → V, (seqLaw (cutModel p S) t h).toReal = 1 :=
    fun t ↦ sum_toReal_seqLaw _ t
  -- each prefix of positive probability under the cut model has kept mass in `[ν, 1]`
  have hstep : ∀ t ∈ range T, ∀ h : Fin t → V, seqLaw (cutModel p S) t h ≠ 0 →
      ν ≤ (keptMass p S t h).toReal := by
    intro t ht h hh
    refine hle t (Finset.mem_range.1 ht) h fun h0 ↦ hh ?_
    exact seqLaw_cut_eq_zero p S h0
  -- `1 = Q(K) ≤ P(K) / ν^T`
  have hK : ν ^ T ≤ ∑ x ∈ keptTexts S T, (seqLaw p T x).toReal := by
    have h1 : ∑ x ∈ keptTexts S T, (seqLaw (cutModel p S) T x).toReal ≤
        ∑ x ∈ keptTexts S T, (seqLaw p T x).toReal / ν ^ T := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [hQ x]; simp only [hx, ite_true]
      by_cases h0 : seqLaw p T x = 0
      · simp [h0]
      exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg hνT (hprod x h0)
    rw [hsum, ← Finset.sum_div, le_div_iff₀ hνT, one_mul] at h1
    exact h1
  -- the mean of `log (1 / m)` over the prefixes of length `t` under the cut model
  have hmean : ∀ t ∈ range T, ∑ h : Fin t → V, (seqLaw (cutModel p S) t h).toReal *
      Real.log (1 / (keptMass p S t h).toReal) ≤ Real.log (1 / ν) := by
    intro t ht
    calc ∑ h : Fin t → V, (seqLaw (cutModel p S) t h).toReal *
          Real.log (1 / (keptMass p S t h).toReal)
        ≤ ∑ h : Fin t → V, (seqLaw (cutModel p S) t h).toReal * Real.log (1 / ν) := by
          refine Finset.sum_le_sum fun h _ ↦ ?_
          by_cases h0 : seqLaw (cutModel p S) t h = 0
          · simp [h0]
          have hν' := hstep t ht h h0
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact Real.log_le_log (one_div_pos.2 (hν.trans_le hν'))
            (one_div_le_one_div_of_le hν hν')
      _ = Real.log (1 / ν) := by rw [← Finset.sum_mul, hpre, one_mul]
  refine ⟨⟨hK, by rw [hTV]; linarith, ?_⟩, fun heq ↦ ?_⟩
  · rw [toReal_klDiv_cut]
    calc _ ≤ ∑ t ∈ range T, Real.log (1 / ν) := Finset.sum_le_sum hmean
      _ = T * Real.log (1 / ν) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- `1 = Q(K) = P(K) / ν^T`
  have hKeq : ∑ x ∈ keptTexts S T, (seqLaw p T x).toReal = ν ^ T := by
    have h1 : ∑ x ∈ keptTexts S T, (seqLaw (cutModel p S) T x).toReal =
        ∑ x ∈ keptTexts S T, (seqLaw p T x).toReal / ν ^ T := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hQ x]; simp only [hx, ite_true]
      by_cases h0 : seqLaw p T x = 0
      · simp [h0]
      congr 1
      rw [Finset.prod_congr rfl fun (t : Fin T) _ ↦ heq t t.isLt _ (seqLaw_take_ne_zero p h0 t)]
      simp
    rw [hsum, ← Finset.sum_div, eq_div_iff hνT.ne', one_mul] at h1
    exact h1.symm
  refine ⟨hKeq, by rw [hTV, hKeq], ?_⟩
  rw [toReal_klDiv_cut]
  have : ∀ t ∈ range T, ∑ h : Fin t → V, (seqLaw (cutModel p S) t h).toReal *
      Real.log (1 / (keptMass p S t h).toReal) = Real.log (1 / ν) := by
    intro t ht
    calc ∑ h : Fin t → V, (seqLaw (cutModel p S) t h).toReal *
          Real.log (1 / (keptMass p S t h).toReal)
        = ∑ h : Fin t → V, (seqLaw (cutModel p S) t h).toReal * Real.log (1 / ν) := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          by_cases h0 : seqLaw (cutModel p S) t h = 0
          · simp [h0]
          rw [heq t (Finset.mem_range.1 ht) h fun hp ↦ h0 (seqLaw_cut_eq_zero p S hp)]
      _ = Real.log (1 / ν) := by rw [← Finset.sum_mul, hpre, one_mul]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Divergence

/-! ### Entropy -/

-- One token: cutting to a set of most likely tokens lowers the entropy, in nats.
private theorem sum_negMulLog_filter_le (p : PMF V) (S : Finset V)
    (hS : ∃ a ∈ (S : Set V), a ∈ p.support) (hmost : ∀ v ∉ S, ∀ w ∈ S, p v ≤ p w) :
    ∑ v, Real.negMulLog ((p.filter S hS) v).toReal ≤
      ∑ v, Real.negMulLog (p v).toReal + Real.log (∑ v ∈ S, (p v).toReal) := by
  classical
  set a : V → ℝ := fun v ↦ (p v).toReal with ha
  set m := ∑ v ∈ S, a v with hmdef
  have ha0 : ∀ v, 0 ≤ a v := fun v ↦ ENNReal.toReal_nonneg
  have hsa : ∑ v, a v = 1 := by
    rw [ha, ← ENNReal.toReal_sum fun v _ ↦ PMF.apply_ne_top _ _, ← tsum_fintype
      (L := .unconditional _), PMF.tsum_coe, ENNReal.toReal_one]
  obtain ⟨w₀, hw₀S, hw₀⟩ := hS
  have hmpos : 0 < m := lt_of_lt_of_le
    (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hw₀) (PMF.apply_ne_top _ _))
    (Finset.single_le_sum (fun v _ ↦ ha0 v) (by simpa using hw₀S))
  -- the filtered law
  have hq : ∀ v, ((p.filter S ⟨w₀, hw₀S, hw₀⟩) v).toReal = if v ∈ S then a v / m else 0 := by
    intro v
    rw [PMF.filter_apply]
    have hsum : ∑' a', (S : Set V).indicator p a' = ∑ v ∈ S, p v := by
      rw [tsum_eq_sum (s := S) fun b hb ↦ Set.indicator_of_notMem (by simpa using hb) _]
      exact Finset.sum_congr rfl fun b hb ↦ Set.indicator_of_mem (by simpa using hb) _
    rw [hsum]
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem (by simpa using hv), ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_sum fun v _ ↦ PMF.apply_ne_top _ _]
      simp [hv, ha, hmdef, div_eq_mul_inv]
    · rw [Set.indicator_of_notMem (by simpa using hv)]
      simp [hv]
  set L := (∑ v ∈ S, Real.negMulLog (a v)) / m with hL
  -- the entropy of the filtered law is `L + log m`
  have hHq : ∑ v, Real.negMulLog ((p.filter S ⟨w₀, hw₀S, hw₀⟩) v).toReal = L + Real.log m := by
    simp only [hq, apply_ite Real.negMulLog, Real.negMulLog_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    have : ∀ v ∈ S, Real.negMulLog (a v / m) =
        Real.negMulLog (a v) / m + a v / m * Real.log m := by
      intro v _
      rw [div_eq_mul_inv, Real.negMulLog_mul, Real.negMulLog, Real.negMulLog, Real.log_inv]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      ← Finset.sum_div, ← hmdef, div_self hmpos.ne', one_mul]
  -- a token outside `S` has surprisal at least `L`
  have hout : ∀ v ∉ S, a v * L ≤ Real.negMulLog (a v) := by
    intro v hv
    rcases (ha0 v).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have hle : ∑ w ∈ S, Real.negMulLog (a w) ≤ ∑ w ∈ S, a w * (-Real.log (a v)) := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      rcases (ha0 w).eq_or_lt with hw0 | hw0
      · rw [← hw0]; simp
      have hvw : a v ≤ a w := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hmost v hv w hw)
      rw [Real.negMulLog]
      have := Real.log_le_log h0 hvw
      nlinarith
    rw [← Finset.sum_mul, ← hmdef] at hle
    have hLle : L ≤ -Real.log (a v) := by
      rw [hL, div_le_iff₀ hmpos]; linarith
    rw [Real.negMulLog]
    nlinarith
  have hsplit : ∑ v, Real.negMulLog (a v) =
      ∑ v ∈ S, Real.negMulLog (a v) + ∑ v ∈ univ.filter (· ∉ S), Real.negMulLog (a v) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsplitA : ∑ v ∈ univ.filter (· ∉ S), a v = 1 - m := by
    rw [← hsa, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    ring
  have hrest : (1 - m) * L ≤ ∑ v ∈ univ.filter (· ∉ S), Real.negMulLog (a v) := by
    rw [← hsplitA, Finset.sum_mul]
    exact Finset.sum_le_sum fun v hv ↦ hout v (by simpa using hv)
  have hmL : m * L = ∑ v ∈ S, Real.negMulLog (a v) := by
    rw [hL]; field_simp
  rw [hHq]
  change L + Real.log m ≤ ∑ v, Real.negMulLog (a v) + Real.log m
  rw [hsplit]
  nlinarith

omit [Fintype V] in
-- The probabilities of a law conditioned on a set of tokens, as real numbers.
private theorem toReal_filter [DecidableEq V] (p : PMF V) (S : Finset V)
    (hS : ∃ a ∈ (S : Set V), a ∈ p.support) (v : V) : ((p.filter S hS) v).toReal =
      if v ∈ S then (p v).toReal / ∑ w ∈ S, (p w).toReal else 0 := by
  classical
  rw [PMF.filter_apply]
  have hsum : ∑' a', (S : Set V).indicator p a' = ∑ v ∈ S, p v := by
    rw [tsum_eq_sum (s := S) fun b hb ↦ Set.indicator_of_notMem (by simpa using hb) _]
    exact Finset.sum_congr rfl fun b hb ↦ Set.indicator_of_mem (by simpa using hb) _
  rw [hsum]
  by_cases hv : v ∈ S
  · rw [Set.indicator_of_mem (by simpa using hv), ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_sum fun v _ ↦ PMF.apply_ne_top _ _]
    simp [hv, div_eq_mul_inv]
  · rw [Set.indicator_of_notMem (by simpa using hv)]
    simp [hv]

/-- **Cutting one probability law to a set of most likely tokens of kept mass $m > 0$ lowers its
entropy by at least $\log_2(1/m)$ bits, and cutting it to another set can raise its entropy.** Let
$V$ be a finite set of tokens, $p$ a probability law on $V$, and $S \subseteq V$ a set of most
likely tokens: no token outside $S$ is more likely than a token inside, $p(v) \le p(w)$ for $v
\notin S$ and $w \in S$; let some token of $S$ have positive probability, let $m = \sum_{v \in S}
p(v) > 0$ be the kept mass and $q$ the law $p$ conditioned on $S$: $q(v) = p(v)/m$ for $v \in S$ and
$q(v) = 0$ otherwise (for texts of one token, $q$ is the law of the cut model). Let $H(r) = -\sum_v
r(v) \log_2 r(v)$ be the Shannon entropy in bits. Then:

1. $H(q) \le H(p) - \log_2(1/m)$;
2. for $V = \{0, 1, 2\}$, the law $p = (49/50, 1/100, 1/100)$ and the set $S = \{1, 2\}$, which is
   not a set of most likely tokens, some token of $S$ has positive probability, $H(q) = 1$ and
   $H(p) < 1$.

Source: derived here. -/
theorem shannonEntropy_filter_le (p : PMF V) (S : Finset V)
    (hS : ∃ a ∈ (S : Set V), a ∈ p.support) (hmost : ∀ v ∉ S, ∀ w ∈ S, p v ≤ p w) :
    shannonEntropy (p.filter S hS) ≤
      shannonEntropy p - Real.log (1 / ∑ v ∈ S, (p v).toReal) / Real.log 2 ∧
    let p₃ : PMF (Fin 3) := PMF.ofFintype ![ENNReal.ofReal (49 / 50), ENNReal.ofReal (1 / 100),
      ENNReal.ofReal (1 / 100)] (by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num)
    ∃ h₃ : ∃ a ∈ (({1, 2} : Finset (Fin 3)) : Set (Fin 3)), a ∈ p₃.support,
      shannonEntropy (p₃.filter ({1, 2} : Finset (Fin 3)) h₃) = 1 ∧ shannonEntropy p₃ < 1 := by
  refine ⟨?_, ?_⟩
  · have h := sum_negMulLog_filter_le p S hS hmost
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    unfold shannonEntropy
    rw [one_div, Real.log_inv, neg_div, sub_neg_eq_add, ← add_div,
      div_le_div_iff_of_pos_right hl2]
    exact h
  · intro p₃
    have hv : ∀ i, (p₃ i).toReal = ![(49 / 50 : ℝ), 1 / 100, 1 / 100] i := by
      intro i
      fin_cases i <;> simp [p₃]
      norm_num
    have h₃ : ∃ a ∈ (({1, 2} : Finset (Fin 3)) : Set (Fin 3)), a ∈ p₃.support :=
      ⟨1, by simp, by
        rw [PMF.mem_support_iff]; simp [p₃]⟩
    refine ⟨h₃, ?_, ?_⟩
    · unfold shannonEntropy
      have hq : ∀ i, ((p₃.filter ({1, 2} : Finset (Fin 3)) h₃) i).toReal =
          ![(0 : ℝ), 1 / 2, 1 / 2] i := by
        intro i
        rw [toReal_filter]
        simp only [hv, Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
          Finset.sum_singleton]
        fin_cases i <;> norm_num
      simp only [hq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Real.negMulLog, one_div,
        Real.log_inv]
      have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      field_simp
      ring
    · unfold shannonEntropy
      simp only [hv, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hl2 := Real.log_two_gt_d9
      rw [div_lt_one (by linarith)]
      -- `negMulLog (49/50) ≤ 1/50`
      have h1 : Real.negMulLog (49 / 50) ≤ 1 / 50 := by
        rw [Real.negMulLog, show -(49 / 50 : ℝ) * Real.log (49 / 50) =
          49 / 50 * Real.log (50 / 49) by
            rw [show (50 / 49 : ℝ) = (49 / 50)⁻¹ by norm_num, Real.log_inv]; ring]
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50 / 49)
        nlinarith
      -- `negMulLog (1/100) < 1/20`, from `log 100 < 5`
      have h2 : Real.negMulLog (1 / 100) < 1 / 20 := by
        rw [Real.negMulLog, show -(1 / 100 : ℝ) * Real.log (1 / 100) =
          1 / 100 * Real.log 100 by rw [one_div, Real.log_inv]; ring]
        have he : (100 : ℝ) < Real.exp 5 := by
          have h := Real.exp_one_gt_d9
          have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]
          nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) h.le 5]
        have := (Real.log_lt_log_iff (by norm_num) (Real.exp_pos 5)).2 he
        rw [Real.log_exp] at this
        linarith
      linarith

-- The entropy of a text of `T + 1` tokens, in nats: that of its first `T` tokens plus the mean
-- entropy of the last token given them.
private theorem sum_negMulLog_seqLaw_succ (π : (t : ℕ) → (Fin t → V) → PMF V) (T : ℕ) :
    ∑ x, Real.negMulLog (seqLaw π (T + 1) x).toReal =
      ∑ h, Real.negMulLog (seqLaw π T h).toReal +
        ∑ h, (seqLaw π T h).toReal * ∑ v, Real.negMulLog (π T h v).toReal := by
  rw [← (Fin.snocEquiv fun _ => V).sum_comp, Fintype.sum_prod_type_right, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  change ∑ v, Real.negMulLog (seqLaw π (T + 1) (Fin.snoc (α := fun _ => V) h v)).toReal = _
  simp only [seqLaw_succ_snoc, ENNReal.toReal_mul, Real.negMulLog_mul, sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← ENNReal.toReal_sum fun v _ ↦ PMF.apply_ne_top _ _, ← tsum_fintype
    (L := .unconditional _), PMF.tsum_coe, ENNReal.toReal_one, one_mul]

-- The entropy of a text of two tokens, in nats.
private theorem sum_negMulLog_seqLaw_two (π : (t : ℕ) → (Fin t → V) → PMF V) :
    ∑ x, Real.negMulLog (seqLaw π 2 x).toReal =
      ∑ v, Real.negMulLog (π 0 (fun i ↦ i.elim0) v).toReal +
        ∑ a, (π 0 (fun i ↦ i.elim0) a).toReal *
          ∑ v, Real.negMulLog (π 1 (fun _ ↦ a) v).toReal := by
  rw [sum_negMulLog_seqLaw_succ, sum_negMulLog_seqLaw_succ]
  have h0 : ∀ h : Fin 0 → V, h = fun i ↦ i.elim0 := fun h ↦ funext fun i ↦ i.elim0
  have hP0 : ∀ h : Fin 0 → V, seqLaw π 0 h = 1 := fun h ↦ by
    rw [seqLaw, PMF.pure_apply, ite_eq_left (funext fun i ↦ i.elim0)]
  simp only [hP0, ENNReal.toReal_one, Real.negMulLog_one, sum_const_zero, zero_add, one_mul]
  rw [Fintype.sum_unique, h0 default]
  congr 1
  rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hP1 : seqLaw π 1 ((Equiv.funUnique (Fin 1) V).symm a) = π 0 (fun i ↦ i.elim0) a := by
    rw [seqLaw_succ_apply, hP0, one_mul,
      h0 (Fin.init ((Equiv.funUnique (Fin 1) V).symm a))]
    rfl
  rw [hP1]
  rfl

/-- **Cutting to most likely tokens after every prefix can raise the entropy of the law of whole
texts.** Let $V = \{0, 1, 2, 3, 4\}$ and consider texts of two tokens. The first token is $0$ or $1$
with probability $1/2$ each; after the first token $0$ the second token is uniform on $V$, and after
any other first token it is $0$ (the laws after longer prefixes play no role for texts of two
tokens). After the empty prefix the kept set is $\{0\}$, and after a prefix of at least one token
every token is kept. Let $P$ and $Q$ be the laws of texts of two tokens of the model and of the cut
model, and $H$ the Shannon entropy in bits. Then:

1. after every prefix the kept set is a set of most likely tokens: no token outside it is more
   likely than a token inside (after the empty prefix the token $1$ is as likely as the kept token
   $0$, a tie that this definition allows);
2. the kept mass after the empty prefix is $1/2$;
3. $H(P) = 1 + \frac{1}{2} \log_2 5$;
4. $H(Q) = \log_2 5$;
5. $H(P) < H(Q)$: the difference is $\frac{1}{2} \log_2(5/4)$ bits.

Source: derived here. -/
theorem shannonEntropy_cut_example :
    let first : PMF (Fin 5) := PMF.ofFintype
      ![ENNReal.ofReal (1 / 2), ENNReal.ofReal (1 / 2), 0, 0, 0] (by
        simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
          Matrix.head_cons, add_zero]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num)
    let uniform : PMF (Fin 5) := PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 5)) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num)
    let p : (t : ℕ) → (Fin t → Fin 5) → PMF (Fin 5) := fun t h ↦
      if ht : t = 0 then first else if h ⟨0, Nat.pos_of_ne_zero ht⟩ = 0 then uniform
      else PMF.pure 0
    let S : (t : ℕ) → (Fin t → Fin 5) → Finset (Fin 5) := fun t _ ↦ if t = 0 then {0} else univ
    (∀ t (h : Fin t → Fin 5), ∀ v ∉ S t h, ∀ w ∈ S t h, p t h v ≤ p t h w) ∧
      (keptMass p S 0 (fun i ↦ i.elim0)).toReal = 1 / 2 ∧
      shannonEntropy (seqLaw p 2) = 1 + Real.log 5 / (2 * Real.log 2) ∧
      shannonEntropy (seqLaw (cutModel p S) 2) = Real.log 5 / Real.log 2 ∧
      shannonEntropy (seqLaw p 2) < shannonEntropy (seqLaw (cutModel p S) 2) := by
  intro first uniform p S
  have hfirst : ∀ v, (first v).toReal = ![(1 / 2 : ℝ), 1 / 2, 0, 0, 0] v := by
    intro v
    fin_cases v <;> simp [first]
  have hunif : ∀ v, (uniform v).toReal = 1 / 5 := by
    intro v
    simp only [uniform, PMF.ofFintype_apply]
    rw [ENNReal.toReal_ofReal (by norm_num)]
  have hp0 : ∀ h : Fin 0 → Fin 5, p 0 h = first := fun h ↦ by simp [p]
  have hp1 : ∀ a : Fin 5, p 1 (fun _ ↦ a) = if a = 0 then uniform else PMF.pure 0 := by
    intro a
    simp [p]
  have hS0 : ∀ h : Fin 0 → Fin 5, S 0 h = {0} := fun h ↦ by simp [S]
  have hS1 : ∀ h : Fin 1 → Fin 5, S 1 h = univ := fun h ↦ by simp [S]
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hl5 := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  -- entropies of the laws of one token, in nats
  have hHfirst : ∑ v, Real.negMulLog (first v).toReal = Real.log 2 := by
    simp only [hfirst, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
      Matrix.head_cons, Real.negMulLog, one_div, Real.log_inv]
    ring
  have hHunif : ∑ v, Real.negMulLog (uniform v).toReal = Real.log 5 := by
    simp only [hunif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.negMulLog, one_div, Real.log_inv]
    ring
  have hHpure : ∑ v, Real.negMulLog ((PMF.pure (0 : Fin 5)) v).toReal = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v = 0 <;> simp [PMF.pure_apply, hv]
  -- the cut model
  have hm0 : keptMass p S 0 (fun i ↦ i.elim0) = ENNReal.ofReal (1 / 2) := by
    simp [keptMass, hS0, hp0, first]
  have hc0 : ∀ v, (cutModel p S 0 (fun i ↦ i.elim0) v).toReal = if v = 0 then 1 else 0 := by
    intro v
    rw [cutModel_apply, hm0]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, (by norm_num : (0 : ℝ) < 1 / 2), ite_true,
      hS0 (fun i ↦ i.elim0), hp0 (fun i ↦ i.elim0)]
    by_cases hv : v = 0
    · subst hv
      simp only [Finset.mem_singleton, ite_true, first, PMF.ofFintype_apply, Matrix.cons_val_zero]
      rw [ENNReal.div_self (by simp) ENNReal.ofReal_ne_top, ENNReal.toReal_one]
    · simp [hv]
  have hc1 : ∀ a : Fin 5, cutModel p S 1 (fun _ ↦ a) = p 1 (fun _ ↦ a) := by
    intro a
    ext v
    have hm : keptMass p S 1 (fun _ ↦ a) = 1 := by
      rw [keptMass, hS1 (fun _ ↦ a), ← tsum_fintype (L := .unconditional _), PMF.tsum_coe]
    rw [cutModel_apply, hm]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, ite_true, hS1 (fun _ ↦ a),
      Finset.mem_univ, div_one]
  have hHP : ∑ x, Real.negMulLog (seqLaw p 2 x).toReal = Real.log 2 + Real.log 5 / 2 := by
    rw [sum_negMulLog_seqLaw_two, hp0, hHfirst]
    simp only [hp1, apply_ite (fun q : PMF (Fin 5) ↦ ∑ v, Real.negMulLog (q v).toReal), hHunif,
      hHpure, hfirst, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
    ring
  have hHQ : ∑ x, Real.negMulLog (seqLaw (cutModel p S) 2 x).toReal = Real.log 5 := by
    rw [sum_negMulLog_seqLaw_two]
    simp only [hc0, hc1, hp1, apply_ite (fun q : PMF (Fin 5) ↦ ∑ v, Real.negMulLog (q v).toReal),
      hHunif, hHpure, apply_ite Real.negMulLog, Real.negMulLog_one, Real.negMulLog_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.sum_univ_five]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t h v hv w hw
    by_cases ht : t = 0
    · subst ht
      rw [hS0 h, Finset.mem_singleton] at hv hw
      subst hw
      rw [hp0 h]
      fin_cases v <;> simp_all [first]
    · simp [S, ht] at hv
  · rw [hm0, ENNReal.toReal_ofReal (by norm_num)]
  · unfold shannonEntropy
    rw [hHP]
    field_simp
  · unfold shannonEntropy
    rw [hHQ]
  · unfold shannonEntropy
    rw [hHP, hHQ, div_lt_div_iff_of_pos_right hl2]
    -- `log 2 < log 5 / 2`, that is `4 < 5`
    have : Real.log 4 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith

end Cslib.MachineLearning.LanguageModels
