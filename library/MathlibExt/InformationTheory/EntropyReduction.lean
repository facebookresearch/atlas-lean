/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.InformationMeasures

/-!
# Entropy reduction of features and bit queries on finite laws

Let `p` be a probability mass function on a finite type `α`, the outcomes of a finite
probability space `Ω`, and let `X : α → β` be a *feature*, a map to a finite type. The feature
splits `α` into the blocks `{X = b}`, and the law `p` renormalized to a block of probability
`q_b > 0` is `a ↦ p(a) / q_b`. Following Li and Reidys, the conditional entropy of `p` given `X`
is `H(Ω | X) = ∑_b q_b H(Ω_b)` and the entropy reduction of `X` is `R(Ω, X) = H(Ω) - H(Ω | X)`,
all in bits. A *bit query* is a feature with values in `Bool`, read as `0` (`false`) and `1`
(`true`).

## Main definitions

* `blockEntropy p X b`: the entropy `H(Ω_b)` of the renormalized law on the block `{X = b}`,
  with `x / 0` read as `0`, so that a block of probability `0` has entropy `0`
  (`blockEntropy_eq_zero_of_toReal_map_eq_zero`). Such a block has weight `0` in `H(Ω | X)`, so
  the convention changes no value of `H(Ω | X)`.
* `featureConditionalEntropy p X` and `entropyReduction p X`: `H(Ω | X)` and `R(Ω, X)`.
* `distinguishedBound E`: a point `q ∈ [1/2, 1]` with `h₂(q) = E`, chosen when one exists, where
  `h₂` is the binary entropy in bits; for `0 ≤ E ≤ 1` it exists and is unique
  (`distinguishedBound_spec`).

## Main results

* `featureConditionalEntropy_eq_finiteConditionalEntropy`: `H(Ω | X)` is the finite conditional
  entropy `finiteConditionalEntropy` of the joint law of `(X, ω)`.
* `entropyReduction_eq_shannonEntropy_map`: `R(Ω, X) = H(X)`, by the chain rule
  `shannonEntropy_eq_add_finiteConditionalEntropy`; hence `H(X) ≤ H(Ω)`
  (`shannonEntropy_map_le`).
* `entropyReduction_eq_finiteMutualInformation`: `R(Ω, X)` is the mutual information
  `finiteMutualInformation` of the joint law of `(X, ω)`.
* `entropyReduction_bool`: for a bit query with `p₁ = P(X = 1)`,
  `H(Ω | X) = (1 - p₁) H(Ω₀) + p₁ H(Ω₁)` and
  `R(Ω, X) = H(X) = -p₁ log₂ p₁ - (1 - p₁) log₂ (1 - p₁)`, with `0 log₂ 0` read as `0`.
* `maxEntropyQuery_optimal`: among the bit queries of a family, one of maximum entropy has the
  smallest difference `|P(Ω₀) - P(Ω₁)|` between the probabilities of its two blocks and the
  largest entropy reduction.
* `negLogb_le_shannonEntropy`: if every outcome has probability at most `M`, then
  `-log₂ M ≤ H(Ω)`.
* `distinguishedBound_spec`: for `0 ≤ E ≤ 1`, `distinguishedBound E` is the only `q ∈ [1/2, 1]`
  with `h₂(q) = E`.
* `exists_distinguishedBound_le`: if `H(Ω) ≤ 1`, some outcome has probability at least
  `distinguishedBound (H(Ω))`.
* `distinguishedBound_examples`: `distinguishedBound 1 = 1/2`,
  `0.8999 < distinguishedBound 0.469 < 0.9` and `0.95 < distinguishedBound 0.286 < 0.9501`.

## References

* T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
  Theory*, arXiv:1909.05744 (2019): Section 2.3 (bit queries), Section 4.1 (Propositions 1–3),
  Appendices F and G (proofs); published in Algorithms for Molecular Biology 15 (2020),
  article 15.
-/

@[expose] public section

namespace InformationTheory

open Real
open scoped ENNReal

variable {α β : Type*} [Fintype α]

/-- The probabilities of a probability mass function on a finite type sum to `1`. -/
private theorem sum_toReal_eq_one (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, h, ENNReal.toReal_one]

/-- A probability, as a real number, lies in `[0, 1]`. -/
private theorem toReal_mem_Icc {γ : Type*} (p : PMF γ) (c : γ) : (p c).toReal ∈ Set.Icc 0 1 :=
  ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one p c)⟩

/-! ### Features, blocks and the conditional entropy -/

section Feature

variable [DecidableEq β]

/-- **Entropy of a block of a feature.** Let $p$ be a probability mass function on a finite type
$\alpha$, let $X : \alpha \to \beta$, let $b \in \beta$, and let
$q_b = \sum_{a : X(a) = b} p(a)$ be the probability that $X = b$. The entropy in bits of the block
$\Omega_b = \{a : X(a) = b\}$ is the Shannon entropy of the renormalized law
$a \mapsto p(a) / q_b$ on it,
$$H(\Omega_b) = -\sum_{a : X(a) = b} \frac{p(a)}{q_b} \log_2 \frac{p(a)}{q_b},$$
with $x / 0$ read as $0$ and $0 \log_2 0$ read as $0$. The source's version: Li and Reidys take
the entropy of the induced distribution $p(a) / q_b$ on a block, which needs $q_b > 0$.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Section 2.3 and Appendix G (the induced spaces $\Omega_i$). -/
noncomputable def blockEntropy (p : PMF α) (X : α → β) (b : β) : ℝ :=
  (∑ a with X a = b, negMulLog ((p a).toReal / ((p.map X) b).toReal)) / log 2

-- A block of probability `0` has entropy `0`.
theorem blockEntropy_eq_zero_of_toReal_map_eq_zero (p : PMF α) (X : α → β) {b : β}
    (hb : ((p.map X) b).toReal = 0) : blockEntropy p X b = 0 := by
  rw [blockEntropy, hb]
  simp

theorem blockEntropy_nonneg (p : PMF α) (X : α → β) (b : β) : 0 ≤ blockEntropy p X b := by
  refine div_nonneg (Finset.sum_nonneg fun a ha ↦ ?_) (log_nonneg one_le_two)
  rw [← (Finset.mem_filter.mp ha).2]
  exact negMulLog_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (div_le_one_of_le₀ (toReal_le_map_apply p X a) ENNReal.toReal_nonneg)

variable [Fintype β]

/-- **Conditional entropy given a feature.** For a probability mass function $p$ on a finite type
$\alpha$ and a map $X : \alpha \to \beta$ to a finite type, the conditional entropy in bits of
$p$ given $X$ is
$$H(\Omega \mid X) = \sum_{b \in \beta} q_b \, H(\Omega_b),$$
where $q_b = \sum_{a : X(a) = b} p(a)$ is the probability that $X = b$ and $H(\Omega_b)$ is the
entropy of the block $\{a : X(a) = b\}$ (`blockEntropy`). The source's version: Li and Reidys
define it as $\sum_i q_i H(\Omega_i)$ over the values $x_i$ of a feature with finitely many values
on a discrete probability space.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Appendix G. -/
noncomputable def featureConditionalEntropy (p : PMF α) (X : α → β) : ℝ :=
  ∑ b, ((p.map X) b).toReal * blockEntropy p X b

theorem featureConditionalEntropy_nonneg (p : PMF α) (X : α → β) :
    0 ≤ featureConditionalEntropy p X :=
  Finset.sum_nonneg fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg (blockEntropy_nonneg p X b)

/-- **Entropy reduction of a feature.** For a probability mass function $p$ on a finite type
$\alpha$ and a map $X : \alpha \to \beta$ to a finite type, the entropy reduction of $X$ is
$$R(\Omega, X) = H(\Omega) - H(\Omega \mid X),$$
where $H(\Omega)$ is the Shannon entropy of $p$ in bits and $H(\Omega \mid X)$ is the conditional
entropy of $p$ given $X$ (`featureConditionalEntropy`).

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Section 4.1 and Appendix G. -/
noncomputable def entropyReduction (p : PMF α) (X : α → β) : ℝ :=
  shannonEntropy p - featureConditionalEntropy p X

omit [Fintype α] [Fintype β] in
/-- The joint law of `(X, ω)` charges `(b, a)` with `p a` when `X a = b`, and with `0`
otherwise. -/
private theorem toReal_map_graph_apply (p : PMF α) (X : α → β) (b : β) (a : α) :
    ((p.map fun a ↦ (X a, a)) (b, a)).toReal = if X a = b then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_eq_single a]
  · by_cases h : X a = b
    · simp [h]
    · simp [h, Ne.symm h]
  · intro a' ha'
    simp [Prod.ext_iff, Ne.symm ha']

/-- **The conditional entropy given a feature is a finite conditional entropy.** For a probability
mass function $p$ on a finite type $\alpha$ and a map $X : \alpha \to \beta$ to a finite type, the
conditional entropy $H(\Omega \mid X) = \sum_b q_b H(\Omega_b)$ of $p$ given $X$ equals the finite
conditional entropy $-\sum_{b, a} r(b, a) \log_2 (r(b, a) / r_X(b))$, a term with $r(b, a) = 0$
read as $0$, of the joint law $r$ of $(X(\omega), \omega)$ under $p$, whose first marginal $r_X$ is
the law of $X$.

Source: derived here; the proof of Proposition 2 in T. J. X. Li and C. M. Reidys,
arXiv:1909.05744 (2019), Appendix G, rewrites $H(\Omega \mid X)$ in this form. -/
theorem featureConditionalEntropy_eq_finiteConditionalEntropy (p : PMF α) (X : α → β) :
    featureConditionalEntropy p X = finiteConditionalEntropy (p.map fun a ↦ (X a, a)) := by
  have hfst : (p.map fun a ↦ (X a, a)).map Prod.fst = p.map X := by
    rw [PMF.map_comp]
    rfl
  rw [featureConditionalEntropy, finiteConditionalEntropy, hfst, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [toReal_map_graph_apply]
  rw [blockEntropy, Finset.sum_filter, mul_div_assoc', Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with h
  · subst h
    set q := ((p.map X) (X a)).toReal
    rcases eq_or_ne q 0 with hq | hq
    · have hpa : (p a).toReal = 0 :=
        le_antisymm (hq ▸ toReal_le_map_apply p X a) ENNReal.toReal_nonneg
      simp [hq, hpa]
    · rw [negMulLog, logb]
      field_simp
  · simp

/-- **Entropy reduction is the entropy of the feature.** For a probability mass function $p$ on a
finite type $\alpha$ and a map $X : \alpha \to \beta$ to a finite type, the entropy reduction of
$X$ equals the Shannon entropy of the law of $X$, both in bits:
$R(\Omega, X) = H(\Omega) - H(\Omega \mid X) = H(X)$. The proof applies the chain rule
$H(X, \omega) = H(X) + H(\omega \mid X)$ to the joint law of $(X(\omega), \omega)$, whose entropy
is $H(\Omega)$ since $\omega \mapsto (X(\omega), \omega)$ is injective. The source's version: Li and
Reidys prove it for a feature with finitely many values on a discrete probability space, with the
induced distributions $p(s) / q_i$ on its blocks.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Section 4.1, Proposition 2, proved in Appendix G for a feature
with finitely many values. -/
theorem entropyReduction_eq_shannonEntropy_map (p : PMF α) (X : α → β) :
    entropyReduction p X = shannonEntropy (p.map X) := by
  have hinj : Function.Injective fun a ↦ (X a, a) := fun a a' h ↦ congrArg Prod.snd h
  have hchain := shannonEntropy_eq_add_finiteConditionalEntropy (p.map fun a ↦ (X a, a))
  rw [shannonEntropy_map_of_injective p _ hinj, PMF.map_comp] at hchain
  have hcomp : (Prod.fst ∘ fun a ↦ (X a, a)) = X := rfl
  rw [hcomp] at hchain
  rw [entropyReduction, featureConditionalEntropy_eq_finiteConditionalEntropy]
  linarith

/-- **Entropy reduction is mutual information.** For a probability mass function $p$ on a finite
type $\alpha$ and a map $X : \alpha \to \beta$ to a finite type, the entropy reduction
$R(\Omega, X)$ equals the mutual information $I(X; \omega)$ in bits (`finiteMutualInformation`) of
the joint law of $(X(\omega), \omega)$ under $p$.

Source: derived here from `finiteMutualInformation_eq_sub_finiteConditionalEntropy`, as
$I(X; \omega) = H(\Omega) - H(\Omega \mid X)$. -/
theorem entropyReduction_eq_finiteMutualInformation (p : PMF α) (X : α → β) :
    entropyReduction p X = finiteMutualInformation (p.map fun a ↦ (X a, a)) := by
  have hsnd : (p.map fun a ↦ (X a, a)).map Prod.snd = p := by
    rw [PMF.map_comp]
    exact PMF.map_id p
  rw [finiteMutualInformation_eq_sub_finiteConditionalEntropy, hsnd, entropyReduction,
    featureConditionalEntropy_eq_finiteConditionalEntropy]

end Feature

/-- **A feature has no more entropy than the outcome.** For a probability mass function $p$ on a
finite type $\alpha$ and a map $X : \alpha \to \beta$ to a finite type, the Shannon entropy of the
law of $X$ is at most that of $p$, both in bits: $H(X) \le H(\Omega)$.

Source: derived here from `entropyReduction_eq_shannonEntropy_map`, since
$H(\Omega) - H(X) = H(\Omega \mid X) \ge 0$. -/
theorem shannonEntropy_map_le [Fintype β] (p : PMF α) (X : α → β) :
    shannonEntropy (p.map X) ≤ shannonEntropy p := by
  classical
  have h := entropyReduction_eq_shannonEntropy_map p X
  rw [entropyReduction] at h
  linarith [featureConditionalEntropy_nonneg p X]

/-! ### Bit queries -/

section Bool

/-- A law on `Bool` gives `false` the probability `1 - P(true)`. -/
private theorem toReal_false_eq_one_sub (r : PMF Bool) :
    (r false).toReal = 1 - (r true).toReal := by
  have h := sum_toReal_eq_one r
  rw [Fintype.sum_bool] at h
  linarith

-- Binary entropy in bits: `h(x) / log 2 = -x log₂ x - (1 - x) log₂ (1 - x)`.
theorem binEntropy_div_log_two (x : ℝ) :
    binEntropy x / log 2 = -x * logb 2 x - (1 - x) * logb 2 (1 - x) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog, logb, logb]
  ring

/-- **Entropy reduction of a bit query.** Let $p$ be a probability mass function on a finite type
$\alpha$, let $X : \alpha \to \mathrm{Bool}$ be a bit query and let $p_1$ be the probability that
$X = 1$ (`true`). Write $\Omega_0$ and $\Omega_1$ for the blocks $\{X = 0\}$ and $\{X = 1\}$. Then,
in bits,
$H(\Omega \mid X) = (1 - p_1) H(\Omega_0) + p_1 H(\Omega_1)$ and
$$R(\Omega, X) = H(X) = -p_1 \log_2 p_1 - (1 - p_1) \log_2 (1 - p_1),$$
with $0 \log_2 0$ read as $0$. This holds for every $p_1 \in [0, 1]$; when $p_1$ is $0$ or $1$, one
block has probability $0$ and its term vanishes. The source's version: Li and Reidys state these
identities for the bit query of a base pair of a structure ensemble, with the induced distributions
$p(s) / (1 - p_1)$ and $p(s) / p_1$ on its two blocks.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Sections 2.3 and 4.1, Proposition 2 and Appendix G. -/
theorem entropyReduction_bool (p : PMF α) (X : α → Bool) :
    featureConditionalEntropy p X = (1 - ((p.map X) true).toReal) * blockEntropy p X false +
        ((p.map X) true).toReal * blockEntropy p X true ∧
      entropyReduction p X = shannonEntropy (p.map X) ∧
      shannonEntropy (p.map X) = -((p.map X) true).toReal * logb 2 ((p.map X) true).toReal -
        (1 - ((p.map X) true).toReal) * logb 2 (1 - ((p.map X) true).toReal) := by
  refine ⟨?_, entropyReduction_eq_shannonEntropy_map p X, ?_⟩
  · rw [featureConditionalEntropy, Fintype.sum_bool, toReal_false_eq_one_sub]
    ring
  · rw [shannonEntropy_eq_binEntropy_div_log_two, binEntropy_div_log_two]

-- Binary entropy and balance: for `x, y ∈ [0, 1]`, if `h(x) ≤ h(y)` then `|1 - 2y| ≤ |1 - 2x|`.
private theorem abs_one_sub_two_mul_le_of_binEntropy_le {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (h : binEntropy x ≤ binEntropy y) :
    |1 - 2 * y| ≤ |1 - 2 * x| := by
  have key : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∃ z' ∈ Set.Icc (0 : ℝ) 2⁻¹,
      binEntropy z = binEntropy z' ∧ |1 - 2 * z| = 1 - 2 * z' := by
    intro z hz
    rcases le_total z 2⁻¹ with hz2 | hz2
    · exact ⟨z, ⟨hz.1, hz2⟩, rfl, abs_of_nonneg (by linarith)⟩
    · refine ⟨1 - z, ⟨by linarith [hz.2], by linarith⟩, (binEntropy_one_sub z).symm, ?_⟩
      rw [abs_of_nonpos (by linarith)]
      ring
  obtain ⟨x', hx', hxe, hxa⟩ := key x hx
  obtain ⟨y', hy', hye, hya⟩ := key y hy
  rw [hxe, hye] at h
  have hle := (binEntropy_strictMonoOn.le_iff_le hx' hy').mp h
  rw [hxa, hya]
  linarith

/-- **A maximum-entropy bit query is optimal.** Let $p$ be a probability mass function on a finite
type $\alpha$, let $(X_i)_{i \in \iota}$ be a family of bit queries $X_i : \alpha \to \mathrm{Bool}$
and let $i_0$ maximize the Shannon entropy $H(X_i)$ of the law of $X_i$ over $\iota$. Write
$\Omega_0^i$ and $\Omega_1^i$ for the blocks $\{X_i = 0\}$ and $\{X_i = 1\}$, and
$D_i = \lvert \mathbb P(\Omega_0^i) - \mathbb P(\Omega_1^i) \rvert$ for the difference of their
probabilities. Then for every $i \in \iota$, $D_{i_0} \le D_i$ and
$R(\Omega, X_{i_0}) \ge R(\Omega, X_i)$. The source's version: Li and Reidys state this for the bit
queries of the base pairs of a structure ensemble.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Section 4.1, Proposition 3, proved in Appendix G. -/
theorem maxEntropyQuery_optimal {ι : Type*} (p : PMF α) (X : ι → α → Bool) {i₀ : ι}
    (hmax : ∀ i, shannonEntropy (p.map (X i)) ≤ shannonEntropy (p.map (X i₀))) (i : ι) :
    |((p.map (X i₀)) false).toReal - ((p.map (X i₀)) true).toReal| ≤
        |((p.map (X i)) false).toReal - ((p.map (X i)) true).toReal| ∧
      entropyReduction p (X i) ≤ entropyReduction p (X i₀) := by
  refine ⟨?_, ?_⟩
  · have h := hmax i
    rw [shannonEntropy_eq_binEntropy_div_log_two, shannonEntropy_eq_binEntropy_div_log_two,
      div_le_div_iff_of_pos_right (log_pos one_lt_two)] at h
    rw [toReal_false_eq_one_sub, toReal_false_eq_one_sub]
    have e (t : ℝ) : 1 - t - t = 1 - 2 * t := by ring
    rw [e, e]
    exact abs_one_sub_two_mul_le_of_binEntropy_le (toReal_mem_Icc _ _) (toReal_mem_Icc _ _) h
  · rw [entropyReduction_eq_shannonEntropy_map, entropyReduction_eq_shannonEntropy_map]
    exact hmax i

end Bool

/-! ### Distinguished outcomes -/

/-- **Min-entropy bound for a finite law.** Let $p$ be a probability mass function on a finite
type $\alpha$ and let $M$ be a real number with $p(a) \le M$ for every $a \in \alpha$. Then
$-\log_2 M \le H(\Omega)$, where $H(\Omega)$ is the Shannon entropy of $p$ in bits.

Source: derived here, as $-\log_2 p(a) \ge -\log_2 M$ for every outcome $a$ of positive
probability; it is the bound of the min-entropy by the Shannon entropy. -/
theorem negLogb_le_shannonEntropy (p : PMF α) {M : ℝ} (hM : ∀ a, (p a).toReal ≤ M) :
    -logb 2 M ≤ shannonEntropy p := by
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have hpos : 0 < (p a₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff p a₀).mp ha₀) (p.apply_ne_top a₀)
  have hM0 : 0 < M := hpos.trans_le (hM a₀)
  have hterm (a : α) : (p a).toReal * -log M ≤ negMulLog (p a).toReal := by
    rcases (ENNReal.toReal_nonneg : 0 ≤ (p a).toReal).eq_or_lt with h | h
    · rw [← h]
      simp
    · have hlog := log_le_log h (hM a)
      rw [negMulLog]
      nlinarith [mul_le_mul_of_nonneg_left hlog h.le]
  have hsum : -log M ≤ ∑ a, negMulLog (p a).toReal :=
    calc -log M = ∑ a, (p a).toReal * -log M := by
          rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]
      _ ≤ ∑ a, negMulLog (p a).toReal := Finset.sum_le_sum fun a _ ↦ hterm a
  rw [shannonEntropy, logb, le_div_iff₀ (log_pos one_lt_two)]
  have hl : -(log M / log 2) * log 2 = -log M := by
    field_simp
  linarith

/-- **Distinguished-outcome bound.** For a real number $E$, `distinguishedBound E` is a point $q$
of $[1/2, 1]$ with $h_2(q) = E$, chosen when one exists, where
$h_2(q) = -q \log_2 q - (1 - q) \log_2 (1 - q)$, with $0 \log_2 0$ read as $0$, is the binary
entropy in bits; when $[1/2, 1]$ holds no such point, it is an unspecified real number. The
source's version: Li and Reidys define $f(E)$, for $0 \le E \le 1$, as the solution
$p \in [0.5, 1]$ of $h_2(p) = E$.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Section 4.1, Proposition 1 (the function $f$). -/
noncomputable def distinguishedBound (E : ℝ) : ℝ :=
  Function.invFunOn (fun q ↦ binEntropy q / log 2) (Set.Icc 2⁻¹ 1) E

private theorem strictAntiOn_binEntropy_div :
    StrictAntiOn (fun q ↦ binEntropy q / log 2) (Set.Icc 2⁻¹ 1) :=
  fun _ ha _ hb hab ↦ div_lt_div_of_pos_right (binEntropy_strictAntiOn ha hb hab)
    (log_pos one_lt_two)

/-- **The distinguished-outcome bound solves the binary entropy equation.** For a real number $E$
with $0 \le E \le 1$, `distinguishedBound E` lies in $[1/2, 1]$ and satisfies
$h_2(\mathrm{distinguishedBound}\,E) = E$, where $h_2$ is the binary entropy in bits, and it is the
only point $q$ of $[1/2, 1]$ with $h_2(q) = E$.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Section 4.1, Proposition 1, and Appendix F (the solution
$f(E) \ge 0.5$ of $H_{\min}(p) = E$). -/
theorem distinguishedBound_spec {E : ℝ} (hE₀ : 0 ≤ E) (hE₁ : E ≤ 1) :
    distinguishedBound E ∈ Set.Icc (2⁻¹ : ℝ) 1 ∧
      binEntropy (distinguishedBound E) / log 2 = E ∧
      ∀ q ∈ Set.Icc (2⁻¹ : ℝ) 1, binEntropy q / log 2 = E → q = distinguishedBound E := by
  have hex : ∃ q ∈ Set.Icc (2⁻¹ : ℝ) 1, binEntropy q / log 2 = E := by
    have hcont : ContinuousOn (fun q ↦ binEntropy q / log 2) (Set.Icc 2⁻¹ 1) :=
      (binEntropy_continuous.div_const _).continuousOn
    have hE : E ∈ Set.Icc ((fun q ↦ binEntropy q / log 2) 1)
        ((fun q ↦ binEntropy q / log 2) 2⁻¹) := by
      simp only [binEntropy_one, zero_div, binEntropy_two_inv, div_self (log_pos one_lt_two).ne']
      exact ⟨hE₀, hE₁⟩
    exact intermediate_value_Icc' (by norm_num) hcont hE
  obtain ⟨hmem, hval⟩ := Function.invFunOn_pos hex
  exact ⟨hmem, hval, fun q hq hqE ↦
    strictAntiOn_binEntropy_div.injOn hq hmem (hqE.trans hval.symm)⟩

/-- **A law of low entropy has a distinguished outcome.** Let $p$ be a probability mass function
on a finite type $\alpha$ whose Shannon entropy $E = H(\Omega)$ in bits satisfies $E \le 1$. Then
some outcome $a$ has probability $p(a) \ge f(E)$, where $f(E)$ is `distinguishedBound E`, the
point of $[1/2, 1]$ with $-f \log_2 f - (1 - f) \log_2 (1 - f) = E$. The source's version: Li and
Reidys state this for a sample of secondary structures with structural entropy $0 \le E \le 1$.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Section 4.1, Proposition 1, proved in Appendix F. -/
theorem exists_distinguishedBound_le (p : PMF α) (hp : shannonEntropy p ≤ 1) :
    ∃ a, distinguishedBound (shannonEntropy p) ≤ (p a).toReal := by
  obtain ⟨a₁, ha₁⟩ := p.support_nonempty
  have : Nonempty α := ⟨a₁⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a ↦ (p a).toReal
  refine ⟨a₀, ?_⟩
  have hpos : 0 < (p a₀).toReal :=
    (ENNReal.toReal_pos ((PMF.mem_support_iff p a₁).mp ha₁) (p.apply_ne_top a₁)).trans_le
      (ha₀ a₁)
  have hhalf : 2⁻¹ ≤ (p a₀).toReal := by
    by_contra hlt
    push Not at hlt
    have h1 := negLogb_le_shannonEntropy p ha₀
    have h2 : logb 2 (p a₀).toReal < logb 2 2⁻¹ := logb_lt_logb one_lt_two hpos hlt
    rw [logb_inv, logb_self_eq_one one_lt_two] at h2
    linarith
  have hgroup : binEntropy (p a₀).toReal / log 2 ≤ shannonEntropy p := by
    classical
    have h := shannonEntropy_map_le p fun a ↦ decide (a = a₀)
    have hP : ((p.map fun a ↦ decide (a = a₀)) true).toReal = (p a₀).toReal := by
      rw [PMF.map_apply, tsum_eq_single a₀]
      · simp
      · intro a ha
        simp [ha]
    rwa [shannonEntropy_eq_binEntropy_div_log_two, hP] at h
  obtain ⟨hmem, hval, -⟩ := distinguishedBound_spec (shannonEntropy_nonneg p) hp
  rw [← hval] at hgroup
  exact (strictAntiOn_binEntropy_div.le_iff_ge ⟨hhalf, (toReal_mem_Icc p a₀).2⟩ hmem).mp hgroup

/-! ### The values of the distinguished-outcome bound at `1`, `0.469` and `0.286` -/

/-- Binary entropy at a rational point `a / (a + b)`, times `a + b`. -/
private theorem binEntropy_natCast_div (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    binEntropy ((a : ℝ) / (a + b)) * (a + b) =
      (a + b) * log (a + b) - a * log a - b * log b := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hn : (0 : ℝ) < a + b := by positivity
  have h1 : 1 - (a : ℝ) / (a + b) = b / (a + b) := by
    field_simp
    ring
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1, negMulLog, negMulLog,
    log_div ha'.ne' hn.ne', log_div hb'.ne' hn.ne']
  field_simp
  ring

/-- Comparing `h₂(a / (a + b))` with `K / (a + b)` is comparing natural numbers. -/
private theorem binEntropy_natCast_div_lt_iff (a b K : ℕ) (ha : 0 < a) (hb : 0 < b) :
    binEntropy ((a : ℝ) / (a + b)) / log 2 < K / (a + b) ↔
      (a + b) ^ (a + b) < a ^ a * b ^ b * 2 ^ K := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hn : (0 : ℝ) < a + b := by positivity
  have hl : (0 : ℝ) < ((a + b) ^ (a + b) : ℕ) := Nat.cast_pos.mpr (pow_pos (by omega) _)
  have hr : (0 : ℝ) < (a ^ a * b ^ b * 2 ^ K : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (pow_pos ha a) (pow_pos hb b)) (pow_pos two_pos K))
  rw [div_lt_div_iff₀ (log_pos one_lt_two) hn, binEntropy_natCast_div a b ha hb,
    ← Nat.cast_lt (α := ℝ), ← log_lt_log_iff hl hr]
  push_cast
  rw [log_pow, log_mul (mul_ne_zero (pow_ne_zero _ ha'.ne') (pow_ne_zero _ hb'.ne'))
    (pow_ne_zero _ two_ne_zero), log_mul (pow_ne_zero _ ha'.ne') (pow_ne_zero _ hb'.ne'),
    log_pow, log_pow, log_pow]
  push_cast
  constructor <;> intro h <;> linarith

/-- Comparing `K / (a + b)` with `h₂(a / (a + b))` is comparing natural numbers. -/
private theorem lt_binEntropy_natCast_div_iff (a b K : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (K : ℝ) / (a + b) < binEntropy ((a : ℝ) / (a + b)) / log 2 ↔
      a ^ a * b ^ b * 2 ^ K < (a + b) ^ (a + b) := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hn : (0 : ℝ) < a + b := by positivity
  have hl : (0 : ℝ) < ((a + b) ^ (a + b) : ℕ) := Nat.cast_pos.mpr (pow_pos (by omega) _)
  have hr : (0 : ℝ) < (a ^ a * b ^ b * 2 ^ K : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (pow_pos ha a) (pow_pos hb b)) (pow_pos two_pos K))
  rw [div_lt_div_iff₀ hn (log_pos one_lt_two), binEntropy_natCast_div a b ha hb,
    ← Nat.cast_lt (α := ℝ), ← log_lt_log_iff hr hl]
  push_cast
  rw [log_pow, log_mul (mul_ne_zero (pow_ne_zero _ ha'.ne') (pow_ne_zero _ hb'.ne'))
    (pow_ne_zero _ two_ne_zero), log_mul (pow_ne_zero _ ha'.ne') (pow_ne_zero _ hb'.ne'),
    log_pow, log_pow, log_pow]
  push_cast
  constructor <;> intro h <;> linarith

set_option exponentiation.threshold 10000 in
-- `h₂(0.8999) > 0.469`, as an inequality of natural numbers.
private theorem nat_lt_8999 :
    8999 ^ 8999 * 1001 ^ 1001 * 2 ^ 4690 < (8999 + 1001) ^ (8999 + 1001) := by
  decide

set_option exponentiation.threshold 1000 in
-- `h₂(0.9) < 0.469`, as an inequality of natural numbers.
private theorem nat_lt_900 : (900 + 100) ^ (900 + 100) < 900 ^ 900 * 100 ^ 100 * 2 ^ 469 := by
  decide

set_option exponentiation.threshold 1000 in
-- `h₂(0.95) > 0.286`, as an inequality of natural numbers.
private theorem nat_lt_950 : 950 ^ 950 * 50 ^ 50 * 2 ^ 286 < (950 + 50) ^ (950 + 50) := by
  decide

set_option exponentiation.threshold 10000 in
-- `h₂(0.9501) < 0.286`, as an inequality of natural numbers.
private theorem nat_lt_9501 :
    (9501 + 499) ^ (9501 + 499) < 9501 ^ 9501 * 499 ^ 499 * 2 ^ 2860 := by
  decide

private theorem lt_distinguishedBound {E c : ℝ} (hE₀ : 0 ≤ E) (hE₁ : E ≤ 1)
    (hc : c ∈ Set.Icc (2⁻¹ : ℝ) 1) (h : E < binEntropy c / log 2) : c < distinguishedBound E := by
  obtain ⟨hmem, hval, -⟩ := distinguishedBound_spec hE₀ hE₁
  by_contra hle
  push Not at hle
  have := strictAntiOn_binEntropy_div.antitoneOn hmem hc hle
  linarith

private theorem distinguishedBound_lt {E c : ℝ} (hE₀ : 0 ≤ E) (hE₁ : E ≤ 1)
    (hc : c ∈ Set.Icc (2⁻¹ : ℝ) 1) (h : binEntropy c / log 2 < E) : distinguishedBound E < c := by
  obtain ⟨hmem, hval, -⟩ := distinguishedBound_spec hE₀ hE₁
  by_contra hle
  push Not at hle
  have := strictAntiOn_binEntropy_div.antitoneOn hc hmem hle
  linarith

/-- **Values of the distinguished-outcome bound.** The solution $f(E) \in [1/2, 1]$ of
$-f \log_2 f - (1 - f) \log_2 (1 - f) = E$ (`distinguishedBound`) satisfies $f(1) = 0.5$,
$0.8999 < f(0.469) < 0.9$ and $0.95 < f(0.286) < 0.9501$. So $f(0.469)$ and $f(0.286)$ are
within $10^{-4}$ of $0.9$ and $0.95$, and $f(0.469)$ is below $0.9$. The source's version:
$f(1) = 0.5$, $f(0.469) \approx 0.9$ and $f(0.286) \approx 0.95$.

Source: T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information
Theory*, arXiv:1909.05744 (2019), Section 4.1, Proposition 1; the bounds are derived here. -/
theorem distinguishedBound_examples :
    distinguishedBound 1 = 0.5 ∧
      (0.8999 < distinguishedBound 0.469 ∧ distinguishedBound 0.469 < 0.9) ∧
      (0.95 < distinguishedBound 0.286 ∧ distinguishedBound 0.286 < 0.9501) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨-, -, huniq⟩ := distinguishedBound_spec zero_le_one le_rfl
    have h := huniq 2⁻¹ ⟨le_rfl, by norm_num⟩
      (by rw [binEntropy_two_inv, div_self (log_pos one_lt_two).ne'])
    rw [← h]
    norm_num
  · refine lt_distinguishedBound (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ?_
    have h := (lt_binEntropy_natCast_div_iff 8999 1001 4690 (by norm_num) (by norm_num)).mpr
      nat_lt_8999
    have e1 : ((4690 : ℕ) : ℝ) / ((8999 : ℕ) + (1001 : ℕ)) = 0.469 := by norm_num
    have e2 : ((8999 : ℕ) : ℝ) / ((8999 : ℕ) + (1001 : ℕ)) = 0.8999 := by norm_num
    rwa [e1, e2] at h
  · refine distinguishedBound_lt (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ?_
    have h := (binEntropy_natCast_div_lt_iff 900 100 469 (by norm_num) (by norm_num)).mpr
      nat_lt_900
    have e1 : ((469 : ℕ) : ℝ) / ((900 : ℕ) + (100 : ℕ)) = 0.469 := by norm_num
    have e2 : ((900 : ℕ) : ℝ) / ((900 : ℕ) + (100 : ℕ)) = 0.9 := by norm_num
    rwa [e1, e2] at h
  · refine lt_distinguishedBound (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ?_
    have h := (lt_binEntropy_natCast_div_iff 950 50 286 (by norm_num) (by norm_num)).mpr
      nat_lt_950
    have e1 : ((286 : ℕ) : ℝ) / ((950 : ℕ) + (50 : ℕ)) = 0.286 := by norm_num
    have e2 : ((950 : ℕ) : ℝ) / ((950 : ℕ) + (50 : ℕ)) = 0.95 := by norm_num
    rwa [e1, e2] at h
  · refine distinguishedBound_lt (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ?_
    have h := (binEntropy_natCast_div_lt_iff 9501 499 2860 (by norm_num) (by norm_num)).mpr
      nat_lt_9501
    have e1 : ((2860 : ℕ) : ℝ) / ((9501 : ℕ) + (499 : ℕ)) = 0.286 := by norm_num
    have e2 : ((9501 : ℕ) : ℝ) / ((9501 : ℕ) + (499 : ℕ)) = 0.9501 := by norm_num
    rwa [e1, e2] at h

end InformationTheory
