/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GumbelTopOrder

/-!
# Two models sampled with the same Gumbel noise agree with probability at least (1 − TV)/(1 + TV)

A language model samples its next token by adding independent Gumbel noise to its logits and taking
the token of largest value. Two models, with logits $a$ and $b$ and laws $p$ and $q$, can use the
same noise without communicating, for instance a large and a small model in speculative decoding.
With $\mathrm{TV} = \frac12 \sum_y |p_y - q_y|$ the total variation distance between their laws,
they pick the same token with probability at least $(1 - \mathrm{TV})/(1 + \mathrm{TV})$, and
exactly $\sum_y 1 / \sum_z \max(e^{(a_z - a_y)/\sigma}, e^{(b_z - b_y)/\sigma})$ for noise of scale
$\sigma$. A coupling that may draw the second token knowing the first reaches $1 - \mathrm{TV}$
(`SpeculativeSampling.step_spec`).

* `measureReal_both`: both models pick a given token $y$ with probability
  $1 / \sum_z \max(e^{(a_z - a_y)/\sigma}, e^{(b_z - b_y)/\sigma})$, by the law of the order of
  scores with Gumbel noise (`GumbelTopOrder.measureReal_isTopOrder`) for the logits
  $\max(a_z - a_y, b_z - b_y)$.
* `measureReal_agree`: the probability that they agree is the sum of these numbers.
* `le_measureReal_agree`, `sum_min_sum_max`: it is at least
  $\sum_y \min(p_y, q_y) / \sum_y \max(p_y, q_y)$, which is $(1 - \mathrm{TV})/(1 + \mathrm{TV})$.
* `measureReal_agree_self`: equal logits agree with probability $1$.

**Reading.** For two tokens with laws $(1/2, 1/2)$ and $(3/4, 1/4)$, $\mathrm{TV} = 1/4$: the models
agree with probability $3/4$, above the bound $3/5$ (tests).

## References

* R. Moulton and Y. Jiang, *Maximally Consistent Sampling and the Jaccard Index of Probability
  Distributions*, IEEE International Conference on Data Mining (ICDM), 2018.
* M. Daliri, C. Musco and A. T. Suresh, *Coupling without Communication and Drafter-Invariant
  Speculative Decoding*, 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.Sampling.GumbelCoupling

open MeasureTheory ProbabilityTheory Finset Real Cslib.MachineLearning.GumbelTopOrder

variable {K Ω : Type*} [Fintype K] [DecidableEq K] [MeasurableSpace Ω] {P : Measure Ω} {σ : ℝ}


-- `y` wins for both logits exactly when it wins for the larger of the two differences
private theorem both_iff (a b : K → ℝ) (e : K → ℝ) (y : K) :
    (IsTopOrder (fun k => a k + e k) [y] ∧ IsTopOrder (fun k => b k + e k) [y]) ↔
      IsTopOrder (fun k => max (a k - a y) (b k - b y) + e k) [y] := by
  simp only [IsTopOrder, IsTopOrderOn, mem_univ, true_and, and_true, sub_self, max_self,
    zero_add]
  have key : ∀ j, max (a j - a y) (b j - b y) + e j < e y ↔
      (a j + e j < a y + e y ∧ b j + e j < b y + e y) := fun j => by
    rw [← max_add_add_right, max_lt_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨ha, hb⟩ j _ hj
    exact (key j).2 ⟨ha j trivial hj, hb j trivial hj⟩
  · intro h
    exact ⟨fun j _ hj => ((key j).1 (h j trivial hj)).1,
      fun j _ hj => ((key j).1 (h j trivial hj)).2⟩

/-- **For independent noise with the Gumbel distribution function of scale σ > 0, two samplers with
logits $a$ and $b$ both pick a token $y$ with probability
$1 / \sum_z \max(e^{(a_z - a_y)/\sigma}, e^{(b_z - b_y)/\sigma})$.** For a finite set $K$ of tokens,
logits $a$ and $b$, independent real random variables $\varepsilon_k$, $k \in K$, each with the
Gumbel distribution function $F(x) = \exp(-e^{-x/\sigma})$ of scale $\sigma > 0$, and a token $y$,
the probability that $y$ wins strictly for both $a + \varepsilon$ and $b + \varepsilon$, with
$a_j + \varepsilon_j < a_y + \varepsilon_y$ and $b_j + \varepsilon_j < b_y + \varepsilon_y$ for
every $j \ne y$, is

$$\frac{1}{\sum_z \max(e^{(a_z - a_y)/\sigma}, e^{(b_z - b_y)/\sigma})}.$$

Source: derived here, from the law of the order of scores with Gumbel noise; in substance in R.
Moulton and Y. Jiang, *Maximally Consistent Sampling and the Jaccard Index of Probability
Distributions*, IEEE International Conference on Data Mining (ICDM), 2018. -/
theorem measureReal_both (a b : K → ℝ) (ε : K → Ω → ℝ) (hmeas : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) (y : K) :
    P.real {ω | IsTopOrder (fun k => a k + ε k ω) [y] ∧ IsTopOrder (fun k => b k + ε k ω) [y]} =
      1 / ∑ z, max (exp ((a z - a y) / σ)) (exp ((b z - b y) / σ)) := by
  have hσ : 0 < σ := scale_pos _ (hcdf y)
  have hset : {ω | IsTopOrder (fun k => a k + ε k ω) [y] ∧
      IsTopOrder (fun k => b k + ε k ω) [y]} =
      {ω | IsTopOrder (fun k => max (a k - a y) (b k - b y) + ε k ω) [y]} := by
    ext ω
    exact both_iff a b (fun k => ε k ω) y
  rw [hset, measureReal_isTopOrder _ ε hmeas hind hcdf [y], drawProb,
    Cslib.Crypto.Privacy.orderedDrawProb_cons]
  simp only [mem_univ, ↓reduceIte, Cslib.Crypto.Privacy.orderedDrawProb_nil, mul_one, sub_self,
    max_self, zero_div, exp_zero]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [← max_div_div_right hσ.le]
  exact Monotone.map_max exp_monotone

/-- **For independent noise with the Gumbel distribution function of scale σ > 0, two samplers with
logits $a$ and $b$ pick the same token with probability
$\sum_y 1 / \sum_z \max(e^{(a_z - a_y)/\sigma}, e^{(b_z - b_y)/\sigma})$.** For a finite set $K$ of
tokens, logits $a$ and $b$ and independent real random variables $\varepsilon_k$, $k \in K$, each
with the Gumbel distribution function $F(x) = \exp(-e^{-x/\sigma})$ of scale $\sigma > 0$, the
probability that some token wins strictly for both $a + \varepsilon$ and $b + \varepsilon$ is the
sum over the tokens $y$ of the probability that $y$ wins strictly for both.

Source: derived here; in substance in R. Moulton and Y. Jiang, *Maximally Consistent Sampling and
the Jaccard Index of Probability Distributions*, IEEE International Conference on Data Mining
(ICDM), 2018. -/
theorem measureReal_agree (a b : K → ℝ) (ε : K → Ω → ℝ) (hmeas : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) :
    P.real {ω | ∃ y, IsTopOrder (fun k => a k + ε k ω) [y] ∧
        IsTopOrder (fun k => b k + ε k ω) [y]} =
      ∑ y, 1 / ∑ z, max (exp ((a z - a y) / σ)) (exp ((b z - b y) / σ)) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set E : K → Set Ω := fun y => {ω | IsTopOrder (fun k => a k + ε k ω) [y] ∧
    IsTopOrder (fun k => b k + ε k ω) [y]} with hE
  have hU : {ω | ∃ y, IsTopOrder (fun k => a k + ε k ω) [y] ∧
      IsTopOrder (fun k => b k + ε k ω) [y]} = ⋃ y ∈ (univ : Finset K), E y := by
    ext ω; simp [hE]
  -- the events of two different tokens are disjoint, since a strict winner is unique
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset K)) E := by
    intro y _ y' _ hyy'
    refine Set.disjoint_left.2 fun ω h h' => ?_
    simp only [hE, Set.mem_ofPred_eq, IsTopOrder, IsTopOrderOn, mem_univ, true_and,
      and_true] at h h'
    have h1 := h.1 y' trivial (Ne.symm hyy')
    have h2 := h'.1 y trivial hyy'
    linarith
  have hmE : ∀ y ∈ (univ : Finset K), MeasurableSet (E y) := by
    intro y _
    have : E y = ⋂ j, {ω | j ≠ y → (a j + ε j ω < a y + ε y ω ∧ b j + ε j ω < b y + ε y ω)} := by
      ext ω
      simp only [hE, Set.mem_ofPred_eq, IsTopOrder, IsTopOrderOn, mem_univ, true_and, and_true,
        Set.mem_iInter]
      constructor
      · rintro ⟨ha, hb⟩ j hj
        exact ⟨ha j trivial hj, hb j trivial hj⟩
      · intro h
        exact ⟨fun j _ hj => (h j hj).1, fun j _ hj => (h j hj).2⟩
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    by_cases hj : j = y
    · simp [hj]
    · simp only [ne_eq, hj, not_false_eq_true, forall_const]
      exact (measurableSet_lt ((hmeas j).const_add _) ((hmeas y).const_add _)).inter
        (measurableSet_lt ((hmeas j).const_add _) ((hmeas y).const_add _))
  rw [hU, measureReal_biUnion_finset hdisj hmE]
  exact sum_congr rfl fun y _ => measureReal_both a b ε hmeas hind hcdf y

omit [DecidableEq K] in
-- each term of the agreement probability is at least `min (p y) (q y)` over the sum of the
-- larger probabilities, for the softmax laws `p` and `q` of `a/σ` and `b/σ`
private theorem sum_min_div_sum_max_le (a b : K → ℝ) (σ : ℝ) :
    (∑ y, min (exp (a y / σ) / ∑ z, exp (a z / σ)) (exp (b y / σ) / ∑ z, exp (b z / σ))) /
        ∑ y, max (exp (a y / σ) / ∑ z, exp (a z / σ)) (exp (b y / σ) / ∑ z, exp (b z / σ)) ≤
      ∑ y, 1 / ∑ z, max (exp ((a z - a y) / σ)) (exp ((b z - b y) / σ)) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · simp
  set SA := ∑ z, exp (a z / σ)
  set SB := ∑ z, exp (b z / σ)
  have hSA : 0 < SA := sum_pos (fun z _ => exp_pos _) univ_nonempty
  have hSB : 0 < SB := sum_pos (fun z _ => exp_pos _) univ_nonempty
  set p : K → ℝ := fun y => exp (a y / σ) / SA
  set q : K → ℝ := fun y => exp (b y / σ) / SB
  have hp : ∀ y, 0 < p y := fun y => div_pos (exp_pos _) hSA
  have hq : ∀ y, 0 < q y := fun y => div_pos (exp_pos _) hSB
  set M := ∑ y, max (p y) (q y)
  have hM : 0 < M := sum_pos (fun y _ => (hp y).trans_le (le_max_left _ _)) univ_nonempty
  -- the exponential of a difference of logits is a ratio of probabilities
  have hra : ∀ z y, exp ((a z - a y) / σ) = p z / p y := fun z y => by
    simp only [p, sub_div, exp_sub]; field_simp
  have hrb : ∀ z y, exp ((b z - b y) / σ) = q z / q y := fun z y => by
    simp only [q, sub_div, exp_sub]; field_simp
  -- each term is at least `min (p y) (q y) / M`
  have hterm : ∀ y, min (p y) (q y) / M ≤
      1 / ∑ z, max (exp ((a z - a y) / σ)) (exp ((b z - b y) / σ)) := fun y => by
    have hm : 0 < min (p y) (q y) := lt_min (hp y) (hq y)
    have hle : ∑ z, max (exp ((a z - a y) / σ)) (exp ((b z - b y) / σ)) ≤
        M / min (p y) (q y) := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_le_sum fun z _ => ?_
      rw [hra, hrb, ← div_eq_mul_inv]
      refine max_le ?_ ?_
      · exact div_le_div₀ ((hp z).le.trans (le_max_left _ _)) (le_max_left _ _) hm
          (min_le_left _ _)
      · exact div_le_div₀ ((hq z).le.trans (le_max_right _ _)) (le_max_right _ _) hm
          (min_le_right _ _)
    have hpos : 0 < ∑ z, max (exp ((a z - a y) / σ)) (exp ((b z - b y) / σ)) :=
      sum_pos (fun z _ => (exp_pos _).trans_le (le_max_left _ _)) univ_nonempty
    rw [div_le_div_iff₀ hM hpos, one_mul]
    calc min (p y) (q y) * ∑ z, max (exp ((a z - a y) / σ)) (exp ((b z - b y) / σ))
        ≤ min (p y) (q y) * (M / min (p y) (q y)) := mul_le_mul_of_nonneg_left hle hm.le
      _ = M := by field_simp
  rw [sum_div]
  exact sum_le_sum fun y _ => hterm y

/-- **For independent noise with the Gumbel distribution function of scale σ > 0, two samplers with
logits $a$ and $b$ pick the same token with probability at least
$\sum_y \min(p_y, q_y) / \sum_y \max(p_y, q_y)$, where $p$ and $q$ are their softmax laws.** For a
finite set $K$ of tokens, logits $a$ and $b$ and independent real random variables $\varepsilon_k$,
$k \in K$, each with the Gumbel distribution function $F(x) = \exp(-e^{-x/\sigma})$ of scale
$\sigma > 0$, let $p_y = e^{a_y/\sigma} / \sum_z e^{a_z/\sigma}$ and
$q_y = e^{b_y/\sigma} / \sum_z e^{b_z/\sigma}$, the softmax laws of $a/\sigma$ and $b/\sigma$. The
probability that some token wins strictly for both $a + \varepsilon$ and $b + \varepsilon$ is at
least $\sum_y \min(p_y, q_y) / \sum_y \max(p_y, q_y)$, which is
$(1 - \mathrm{TV})/(1 + \mathrm{TV})$ with $\mathrm{TV} = \frac12 \sum_y |p_y - q_y|$.

Source: derived here; in substance in M. Daliri, C. Musco and A. T. Suresh, *Coupling without
Communication and Drafter-Invariant Speculative Decoding*, 2024. -/
theorem le_measureReal_agree (a b : K → ℝ) (ε : K → Ω → ℝ) (hmeas : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) :
    (∑ y, min (exp (a y / σ) / ∑ z, exp (a z / σ)) (exp (b y / σ) / ∑ z, exp (b z / σ))) /
        ∑ y, max (exp (a y / σ) / ∑ z, exp (a z / σ)) (exp (b y / σ) / ∑ z, exp (b z / σ)) ≤
      P.real {ω | ∃ y, IsTopOrder (fun k => a k + ε k ω) [y] ∧
        IsTopOrder (fun k => b k + ε k ω) [y]} := by
  rw [measureReal_agree a b ε hmeas hind hcdf]
  exact sum_min_div_sum_max_le a b σ

omit [DecidableEq K] in
/-- **For two real functions $p$ and $q$ of sum $1$ on a finite set,
$\sum_y \min(p_y, q_y) = 1 - \mathrm{TV}$ and $\sum_y \max(p_y, q_y) = 1 + \mathrm{TV}$, with
$\mathrm{TV} = \frac12 \sum_y |p_y - q_y|$.** For a finite set $K$ and real functions $p$ and $q$ on
$K$ with $\sum_y p_y = \sum_y q_y = 1$, for instance two probability laws, both identities hold; for
laws, $\mathrm{TV}$ is their total variation distance.

Source: derived here. -/
theorem sum_min_sum_max {p q : K → ℝ} (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1) :
    ∑ y, min (p y) (q y) = 1 - (1 / 2) * ∑ y, |p y - q y| ∧
      ∑ y, max (p y) (q y) = 1 + (1 / 2) * ∑ y, |p y - q y| := by
  have hmin : ∀ y, min (p y) (q y) = (p y + q y - |p y - q y|) / 2 := fun y => by
    rcases le_total (p y) (q y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  have hmax : ∀ y, max (p y) (q y) = (p y + q y + |p y - q y|) / 2 := fun y => by
    rcases le_total (p y) (q y) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [hmin, hmax, ← sum_div, sum_sub_distrib, sum_add_distrib, hp, hq]
  constructor <;> ring

/-- **For independent noise with the Gumbel distribution function of scale σ > 0, two samplers with
the same logits on a nonempty finite set agree with probability 1.** For a nonempty finite set $K$
of tokens, logits $a$ and independent real random variables $\varepsilon_k$, $k \in K$, each with
the Gumbel distribution function $F(x) = \exp(-e^{-x/\sigma})$ of scale $\sigma > 0$, the
probability that some token wins strictly for $a + \varepsilon$, the agreement event of two samplers
with the same logits, is $1$.

Source: derived here. -/
theorem measureReal_agree_self (a : K → ℝ) (ε : K → Ω → ℝ) (hmeas : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) [Nonempty K] :
    P.real {ω | ∃ y, IsTopOrder (fun k => a k + ε k ω) [y] ∧
        IsTopOrder (fun k => a k + ε k ω) [y]} = 1 := by
  rw [measureReal_agree a a ε hmeas hind hcdf]
  have hS : 0 < ∑ z, exp (a z / σ) := sum_pos (fun z _ => exp_pos _) univ_nonempty
  calc ∑ y, 1 / ∑ z, max (exp ((a z - a y) / σ)) (exp ((a z - a y) / σ))
      = ∑ y, exp (a y / σ) / ∑ z, exp (a z / σ) := by
        refine sum_congr rfl fun y _ => ?_
        simp only [max_self, sub_div, exp_sub, ← sum_div]
        field_simp
    _ = 1 := by rw [← sum_div, div_self hS.ne']

end Cslib.MachineLearning.Sampling.GumbelCoupling
