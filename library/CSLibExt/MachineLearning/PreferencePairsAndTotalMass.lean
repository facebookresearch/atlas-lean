/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.LogSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field

/-!
# A loss on preference pairs and the total probability of the compared answers

A model is trained on pairs of a preferred and a rejected answer, with a loss that looks only at the
ratio of their probabilities. Can the preferred answers become unlikely while the loss gets better?

Answers form a finite set $Y$ with a reference law $\mu$ of positive weights. The pairs are
$(w_i, l_i)$, $i \in \iota$, for a finite set $\iota$ (a pair may be repeated, and $w_i = l_i$ is
allowed); $C$ is the set of the compared answers. For a real function $\ell$ and a policy $\pi$ with
positive probabilities the loss is
$L(\pi) = \sum_i \ell(\log(\pi(w_i)/\mu(w_i)) - \log(\pi(l_i)/\mu(l_i)))$; the DPO loss is the case
$\ell(u) = -\log \sigma(\beta u)$, with $\sigma(t) = 1/(1 + e^{-t})$. For one prompt a policy is a
law on $Y$; the theorems speak of laws.

* `compared`, `pairLoss`: the set of the compared answers and the loss.
* `pairLoss_mul`: multiplying a positive policy by positive factors that are equal on the two
  answers of every pair, for instance factors constant on each connected part of the graph of the
  pairs, leaves the loss unchanged.
* `pairLoss_eq_of_condLaw`: positive policies with the same conditional law on $C$ have the same
  loss.
* `exists_pairLoss_eq_of_mass`: when $C \ne \emptyset$ and some answer is in no pair, every value
  that the loss takes on positive laws is taken by a positive law that gives the compared answers
  together any probability $\varepsilon \in (0, 1)$, with the same conditional laws inside and
  outside $C$.
* `kl_ge_of_condLaw`: among the laws with a given conditional law $\rho$ on $C$, exactly one is
  closest to $\mu$; it gives $C$ the probability $\varepsilon = m e^{-K}/(m e^{-K} + 1 - m) \le m$,
  with $m = \mu(C)$, $K$ the divergence of $\rho$ from $\mu(\cdot \mid C)$, and $\varepsilon = m$
  exactly when $\rho = \mu(\cdot \mid C)$.
* `closest_preferred_of_one_pair`: for one pair $(w, l)$, the closest law gives $w$ more probability
  than $\mu$ exactly when $\rho(w) > \mu(w \mid C)$.

**Reading.** When some answer is in no pair, every value that the loss takes on positive laws,
however good, is compatible with any total probability of the compared answers, however small.
Keeping close to the reference makes them together less likely than before, never more. With one
pair, the closest policy raises the preferred answer exactly when the pair raises its share among
the two, $\rho(w) > \mu(w \mid C)$, while the two answers together lose. With several pairs an
answer preferred in one pair can lose: for four answers $a, b, c, d$ with
$\mu = (1/18, 1/144, 3/16, 3/4)$, the compared answers $a, b, c$ and $\rho = (1/3, 1/3, 1/3)$, where
$a$ is preferred in the pair $(a, c)$ and rejected in the pair $(b, a)$, the closest policy gives
$a$ the probability $1/21 < 1/18$ although $\rho(a) = 1/3 > 2/9 = \mu(a \mid C)$. If the probability
of the preferred answers matters, it must be in the loss. Not claimed: what gradient steps do,
models with shared parameters, losses that also use the probability of an answer itself.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 4, equation
  (4) and Appendix A.1 (not read; unverified).
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024,
  Appendix A.1 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferencePairsAndTotalMass

variable {Y ι : Type*} [Fintype Y] [Fintype ι] [DecidableEq Y]

/-- **Compared answers.** For pairs $(w_i, l_i)$, $i \in \iota$, of elements of a set $Y$, the set
of the answers that appear in some pair, $\{w_i\} \cup \{l_i\}$.

Source: introduced here. -/
def compared (w l : ι → Y) : Finset Y :=
  Finset.univ.image w ∪ Finset.univ.image l

/-- **Loss on pairs.** For a real function $\ell$, real weights $\mu$ and $\pi$ on a set $Y$ and
pairs $(w_i, l_i)$, $i$ in a finite set $\iota$, the loss is

$$L(\pi) = \sum_{i \in \iota}
  \ell\Bigl(\log\frac{\pi(w_i)}{\mu(w_i)} - \log\frac{\pi(l_i)}{\mu(l_i)}\Bigr).$$

For positive $\pi$ and $\mu$ it depends on $\pi$ only through the ratios $\pi(w_i)/\pi(l_i)$; the
DPO loss is the case $\ell(u) = -\log \sigma(\beta u)$ with $\sigma(t) = 1/(1 + e^{-t})$.

Source: introduced here. -/
noncomputable def pairLoss (ℓ : ℝ → ℝ) (μ : Y → ℝ) (w l : ι → Y) (π : Y → ℝ) : ℝ :=
  ∑ i, ℓ (Real.log (π (w i) / μ (w i)) - Real.log (π (l i) / μ (l i)))

omit [Fintype Y] [DecidableEq Y] in
/-- **For positive weights $\mu$ and $\pi$ and positive factors $c$ with $c(w_i) = c(l_i)$ for every
pair, the loss of the policy $c \pi$ is that of $\pi$.** Let $\ell$ be a real function, $\mu$, $\pi$
and $c$ positive real functions on a set $Y$, and $(w_i, l_i)$, $i$ in a finite set $\iota$, pairs
of elements of $Y$ with $c(w_i) = c(l_i)$ for every $i$, which holds for instance when $c$ is
constant on each connected part of the graph whose edges are the pairs. Then the loss of
$y \mapsto c(y) \pi(y)$ equals the loss of $\pi$.

Source: derived here. -/
theorem pairLoss_mul (ℓ : ℝ → ℝ) {μ : Y → ℝ} (hμ : ∀ y, 0 < μ y) (w l : ι → Y)
    {π c : Y → ℝ} (hπ : ∀ y, 0 < π y) (hc : ∀ y, 0 < c y) (hwl : ∀ i, c (w i) = c (l i)) :
    pairLoss ℓ μ w l (fun y ↦ c y * π y) = pairLoss ℓ μ w l π := by
  have key : ∀ y, Real.log (c y * π y / μ y) = Real.log (c y) + Real.log (π y / μ y) := by
    intro y
    rw [mul_div_assoc, Real.log_mul (hc y).ne' (div_pos (hπ y) (hμ y)).ne']
  unfold pairLoss
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [key, key, hwl i]
  ring_nf

omit [Fintype Y] in
/-- **Two positive policies with the same conditional law on the compared answers have the same
loss.** Let $\ell$ be a real function, $\mu$, $\pi$ and $\pi'$ positive real functions on a set $Y$,
$(w_i, l_i)$, $i$ in a finite set $\iota$, pairs of elements of $Y$, and $C$ the set of the compared
answers. If $\pi'(y)\, \pi(C) = \pi(y)\, \pi'(C)$ for every $y \in C$, then the losses of $\pi'$ and
$\pi$ are equal.

Source: derived here. -/
theorem pairLoss_eq_of_condLaw (ℓ : ℝ → ℝ) {μ : Y → ℝ} (hμ : ∀ y, 0 < μ y) (w l : ι → Y)
    {π π' : Y → ℝ} (hπ : ∀ y, 0 < π y) (hπ' : ∀ y, 0 < π' y)
    (h : ∀ y ∈ compared w l, π' y * ∑ z ∈ compared w l, π z = π y * ∑ z ∈ compared w l, π' z) :
    pairLoss ℓ μ w l π' = pairLoss ℓ μ w l π := by
  set C := compared w l with hCdef
  have hw : ∀ i, w i ∈ C := fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ i))
  have hl : ∀ i, l i ∈ C := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem l (Finset.mem_univ i))
  by_cases hC : C.Nonempty
  · have hS : 0 < ∑ z ∈ C, π z := Finset.sum_pos (fun z _ ↦ hπ z) hC
    have hS' : 0 < ∑ z ∈ C, π' z := Finset.sum_pos (fun z _ ↦ hπ' z) hC
    -- The factor `π'/π` is the constant `S'/S` on the compared answers.
    let c : Y → ℝ := fun y ↦ if y ∈ C then (∑ z ∈ C, π' z) / ∑ z ∈ C, π z else π' y / π y
    have hc : ∀ y, 0 < c y := fun y ↦ by
      simp only [c]
      split_ifs
      · exact div_pos hS' hS
      · exact div_pos (hπ' y) (hπ y)
    have hcπ : (fun y ↦ c y * π y) = π' := by
      funext y
      simp only [c]
      split_ifs with hy
      · have := h y hy
        field_simp
        linarith
      · field_simp [(hπ y).ne']
    have hwl : ∀ i, c (w i) = c (l i) := fun i ↦ by simp only [c, hw i, hl i, ↓reduceIte]
    rw [← hcπ, pairLoss_mul ℓ hμ w l hπ hc hwl]
  · -- Without compared answers there are no pairs.
    have hι : ∀ i : ι, False := fun i ↦ hC ⟨w i, hw i⟩
    unfold pairLoss
    exact Finset.sum_congr rfl fun i _ ↦ (hι i).elim

/-- **If some answer is compared and some answer is in no pair, then for every positive law $\pi$
and every $0 < \varepsilon < 1$ there is a positive law with the same loss that gives the compared
answers together the probability $\varepsilon$ and has the same conditional laws as $\pi$ inside and
outside them.** Let $\ell$ be a real function, $Y$ a finite set, $\mu$ positive weights on $Y$,
$(w_i, l_i)$, $i$ in a finite set $\iota$, pairs of elements of $Y$, and $C$ the set of the compared
answers, with $C \ne \emptyset$ and $C \ne Y$. Let $\pi$ be a law on $Y$ with $\pi(y) > 0$ for every
$y$, and $0 < \varepsilon < 1$. Then there is a law $\pi'$ on $Y$ with:

1. $\pi'(y) > 0$ for every $y$ and $\sum_y \pi'(y) = 1$;
2. $\pi'(C) = \varepsilon$;
3. the loss of $\pi'$ equals the loss of $\pi$;
4. $\pi'(y)/\varepsilon = \pi(y)/\pi(C)$ for $y \in C$ and
   $\pi'(y)/(1 - \varepsilon) = \pi(y)/\pi(Y \setminus C)$ for $y \notin C$.

So every value that the loss takes on positive laws is taken by positive laws that give the compared
answers together a probability as small as one likes.

Source: derived here. -/
theorem exists_pairLoss_eq_of_mass (ℓ : ℝ → ℝ) {μ : Y → ℝ} (hμ : ∀ y, 0 < μ y) (w l : ι → Y)
    (hC : (compared w l).Nonempty) (hCY : compared w l ≠ Finset.univ) {π : Y → ℝ}
    (hπ : ∀ y, 0 < π y) (hπ1 : ∑ y, π y = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ π' : Y → ℝ, (∀ y, 0 < π' y) ∧ ∑ y, π' y = 1 ∧ ∑ y ∈ compared w l, π' y = ε ∧
      pairLoss ℓ μ w l π' = pairLoss ℓ μ w l π ∧
      (∀ y ∈ compared w l, π' y / ε = π y / ∑ z ∈ compared w l, π z) ∧
      ∀ y ∉ compared w l, π' y / (1 - ε) = π y / ∑ z ∈ (compared w l)ᶜ, π z := by
  set C := compared w l with hCdef
  have hCc : Cᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hCY (by rw [← Finset.compl_eq_empty_iff, h])
  set S := ∑ z ∈ C, π z with hSdef
  set T := ∑ z ∈ Cᶜ, π z with hTdef
  have hS : 0 < S := Finset.sum_pos (fun z _ ↦ hπ z) hC
  have hT : 0 < T := Finset.sum_pos (fun z _ ↦ hπ z) hCc
  have hST : S + T = 1 := by rw [hSdef, hTdef, Finset.sum_add_sum_compl, hπ1]
  let π' : Y → ℝ := fun y ↦ if y ∈ C then ε * π y / S else (1 - ε) * π y / T
  have h1ε : 0 < 1 - ε := by linarith
  have hin : ∀ y ∈ C, π' y = ε * π y / S := fun y hy ↦ by simp only [π', hy, ↓reduceIte]
  have hout : ∀ y ∈ Cᶜ, π' y = (1 - ε) * π y / T := fun y hy ↦ by
    simp only [π', Finset.mem_compl.1 hy, ↓reduceIte]
  have hπ'C : ∑ y ∈ C, π' y = ε := by
    rw [Finset.sum_congr rfl hin, ← Finset.sum_div, ← Finset.mul_sum, ← hSdef]
    field_simp
  have hπ'Cc : ∑ y ∈ Cᶜ, π' y = 1 - ε := by
    rw [Finset.sum_congr rfl hout, ← Finset.sum_div, ← Finset.mul_sum, ← hTdef]
    field_simp
  have hpos : ∀ y, 0 < π' y := fun y ↦ by
    simp only [π']
    split_ifs
    · exact div_pos (mul_pos hε0 (hπ y)) hS
    · exact div_pos (mul_pos h1ε (hπ y)) hT
  refine ⟨π', hpos, ?_, hπ'C, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← Finset.sum_add_sum_compl C π', hπ'C, hπ'Cc]
    ring
  · refine pairLoss_eq_of_condLaw ℓ hμ w l hπ hpos fun y hy ↦ ?_
    rw [← hCdef, hπ'C, hin y hy, ← hSdef]
    field_simp
  · rw [hin y hy]
    field_simp
  · rw [hout y (Finset.mem_compl.2 hy)]
    field_simp

/-! ### The policy closest to the reference -/

-- Equality in the log-sum inequality, for positive second weights on a nonempty set.
private theorem logSum_eq_iff {κ : Type*} (T : Finset κ) (p q : κ → ℝ) (hp : ∀ i ∈ T, 0 ≤ p i)
    (hq : ∀ i ∈ T, 0 < q i) (hT : T.Nonempty) :
    (∑ i ∈ T, p i) * Real.log ((∑ i ∈ T, p i) / ∑ i ∈ T, q i) =
        ∑ i ∈ T, p i * Real.log (p i / q i) ↔
      ∀ i ∈ T, p i * ∑ j ∈ T, q j = (∑ j ∈ T, p j) * q i := by
  have hQ : 0 < ∑ i ∈ T, q i := Finset.sum_pos hq hT
  set P := ∑ i ∈ T, p i with hP
  set Q := ∑ i ∈ T, q i with hQdef
  have hJ := Real.strictConvexOn_mul_log.map_sum_eq_iff (t := T) (w := fun i ↦ q i / Q)
    (p := fun i ↦ p i / q i) (fun i hi ↦ div_pos (hq i hi) hQ)
    (by rw [← Finset.sum_div, div_self hQ.ne'])
    (fun i hi ↦ Set.mem_Ici.2 (div_nonneg (hp i hi) (hq i hi).le))
  have h1 : ∑ i ∈ T, (q i / Q) • (p i / q i) = P / Q := by
    rw [hP, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := (hq i hi).ne'
    rw [smul_eq_mul]
    field_simp
  have h2 : ∑ i ∈ T, (q i / Q) • (p i / q i * Real.log (p i / q i)) =
      (∑ i ∈ T, p i * Real.log (p i / q i)) / Q := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := (hq i hi).ne'
    rw [smul_eq_mul]
    field_simp
  simp only [h1, h2] at hJ
  have hL : P * Real.log (P / Q) = ∑ i ∈ T, p i * Real.log (p i / q i) ↔
      P / Q * Real.log (P / Q) = (∑ i ∈ T, p i * Real.log (p i / q i)) / Q := by
    rw [div_mul_eq_mul_div, div_left_inj₀ hQ.ne']
  rw [hL, hJ]
  refine forall₂_congr fun i hi ↦ ?_
  rw [div_eq_div_iff (hq i hi).ne' hQ.ne']

/-- **Among the laws whose conditional law on a set $C$ with $0 < \mu(C) < 1$ is $\rho$, exactly one
has the least divergence from $\mu$: it is proportional to $\mu$ off $C$, gives $C$ the probability
$\varepsilon = m e^{-K}/(m e^{-K} + 1 - m) \le m$, where $m = \mu(C)$ and $K \ge 0$ is the
divergence of $\rho$ from $\mu(\cdot \mid C)$, and has divergence $-\log(m e^{-K} + 1 - m)$; and
$\varepsilon = m$ exactly when $\rho = \mu(\cdot \mid C)$.** Let $Y$ be a finite set, $\mu$ a law on
$Y$ with $\mu(y) > 0$ for every $y$, and $C \subseteq Y$ a set with $C \ne \emptyset$ and $C \ne Y$;
let $m = \mu(C)$, so that $0 < m < 1$. Let $\rho$ be nonnegative weights on $C$ with
$\sum_{y \in C} \rho(y) = 1$, let $K = \sum_{y \in C} \rho(y) \log(\rho(y)/(\mu(y)/m))$ be the
divergence of $\rho$ from the conditional law $\mu(\cdot \mid C) = \mu/m$ on $C$, a term with
$\rho(y) = 0$ being $0$, and let $Z = m e^{-K} + 1 - m$ and $\varepsilon = m e^{-K}/Z$. Let
$\pi_0(y) = \varepsilon \rho(y)$ for $y \in C$ and $\pi_0(y) = (1 - \varepsilon)\, \mu(y)/(1 - m)$
for $y \notin C$. A law $\pi$ on $Y$ has the conditional law $\rho$ on $C$ when
$\pi(y) = \pi(C) \rho(y)$ for every $y \in C$; stated this way the condition also allows
$\pi(C) = 0$. The divergence of a law $\pi$ from $\mu$ is $\sum_y \pi(y) \log(\pi(y)/\mu(y))$, a
term with $\pi(y) = 0$ being $0$. Then:

1. $K \ge 0$;
2. $\pi_0(y) \ge 0$ for every $y$ and $\sum_y \pi_0(y) = 1$;
3. $\pi_0$ has the conditional law $\rho$ on $C$;
4. $\pi_0(C) = \varepsilon$;
5. the divergence of $\pi_0$ from $\mu$ is $-\log Z$;
6. every law $\pi$ with the conditional law $\rho$ on $C$ has divergence at least $-\log Z$ from
   $\mu$;
7. with equality exactly when $\pi = \pi_0$;
8. $\varepsilon \le m$;
9. $\varepsilon = m$ exactly when $\rho(y) = \mu(y)/m$ for every $y \in C$.

Source: derived here, except that, for $\rho > 0$ on $C$, items 6 and 7 follow from the optimality
of the KL-regularized policy for the reward $\log(m \rho(y)/\mu(y)) - K$ on $C$ and $0$ off $C$,
whose mean under every such $\pi$ is $0$: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S.
Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*,
NeurIPS 2023, Section 4, equation (4), with its derivation in Appendix A.1 of the supplementary
material, for the unique maximizer, through Gibbs' inequality (not read; unverified); M. Gheshlaghi
Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical
Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Appendix A.1, for the
identity of the objective and its maximizer, for distributions on a finite set (not read;
unverified). -/
theorem kl_ge_of_condLaw {μ : Y → ℝ} (hμ : ∀ y, 0 < μ y) (hμ1 : ∑ y, μ y = 1) (C : Finset Y)
    (hC : C.Nonempty) (hCY : C ≠ Finset.univ) {ρ : Y → ℝ} (hρ : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∑ y ∈ C, ρ y = 1) :
    let m := ∑ y ∈ C, μ y
    let K := ∑ y ∈ C, ρ y * Real.log (ρ y / (μ y / m))
    let ε := m * Real.exp (-K) / (m * Real.exp (-K) + 1 - m)
    let π₀ : Y → ℝ := fun y ↦ if y ∈ C then ε * ρ y else (1 - ε) * (μ y / (1 - m))
    0 ≤ K ∧ (∀ y, 0 ≤ π₀ y) ∧ ∑ y, π₀ y = 1 ∧ (∀ y ∈ C, π₀ y = (∑ z ∈ C, π₀ z) * ρ y) ∧
      ∑ y ∈ C, π₀ y = ε ∧
      ∑ y, π₀ y * Real.log (π₀ y / μ y) = -Real.log (m * Real.exp (-K) + 1 - m) ∧
      (∀ π : Y → ℝ, (∀ y, 0 ≤ π y) → ∑ y, π y = 1 → (∀ y ∈ C, π y = (∑ z ∈ C, π z) * ρ y) →
        -Real.log (m * Real.exp (-K) + 1 - m) ≤ ∑ y, π y * Real.log (π y / μ y) ∧
        (∑ y, π y * Real.log (π y / μ y) = -Real.log (m * Real.exp (-K) + 1 - m) ↔ π = π₀)) ∧
      ε ≤ m ∧ (ε = m ↔ ∀ y ∈ C, ρ y = μ y / m) := by
  intro m K ε π₀
  have hmd : m = ∑ y ∈ C, μ y := rfl
  have hKd : K = ∑ y ∈ C, ρ y * Real.log (ρ y / (μ y / m)) := rfl
  have hCc : Cᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hCY (by rw [← Finset.compl_eq_empty_iff, h])
  have hm0 : 0 < m := Finset.sum_pos (fun y _ ↦ hμ y) hC
  have hmc : ∑ y ∈ Cᶜ, μ y = 1 - m := by
    rw [hmd, ← hμ1, ← Finset.sum_add_sum_compl C μ]
    ring
  have hm1 : 0 < 1 - m := hmc ▸ Finset.sum_pos (fun y _ ↦ hμ y) hCc
  -- `K ≥ 0`, with equality exactly when `ρ = μ(· | C)`: the log-sum inequality on `C`.
  have hμm : ∑ y ∈ C, μ y / m = 1 := by rw [← Finset.sum_div, ← hmd, div_self hm0.ne']
  have hK0 : 0 ≤ K := by
    have h := Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div C ρ (fun y ↦ μ y / m)
      (fun y _ ↦ hρ y) (fun y _ ↦ div_pos (hμ y) hm0)
    rw [hρ1, hμm, div_one, Real.log_one, mul_zero] at h
    exact h
  have hK0iff : K = 0 ↔ ∀ y ∈ C, ρ y = μ y / m := by
    have h := logSum_eq_iff C ρ (fun y ↦ μ y / m) (fun y _ ↦ hρ y)
      (fun y _ ↦ div_pos (hμ y) hm0) hC
    rw [hρ1, hμm, div_one, Real.log_one, mul_zero, eq_comm] at h
    rw [hKd, h]
    exact forall₂_congr fun y _ ↦ by rw [mul_one, one_mul]
  -- The normalizer `Z` and the share `ε`.
  set Z := m * Real.exp (-K) + 1 - m with hZ
  have he : 0 < Real.exp (-K) := Real.exp_pos _
  have hZpos : 0 < Z := by rw [hZ]; nlinarith [mul_pos hm0 he]
  have hεd : ε = m * Real.exp (-K) / Z := rfl
  have hε0 : 0 < ε := div_pos (mul_pos hm0 he) hZpos
  have hε1 : ε < 1 := by
    rw [hεd, div_lt_one hZpos, hZ]
    linarith
  -- The divergence on `C` of a policy with conditional law `ρ` there.
  have hinC : ∀ π : Y → ℝ, (∀ y, 0 ≤ π y) → (∀ y ∈ C, π y = (∑ z ∈ C, π z) * ρ y) →
      ∑ y ∈ C, π y * Real.log (π y / μ y) =
        (∑ z ∈ C, π z) * Real.log ((∑ z ∈ C, π z) / m) + (∑ z ∈ C, π z) * K := by
    intro π hπ hcond
    set s := ∑ z ∈ C, π z with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun y _ ↦ hπ y
    have hpt : ∀ y ∈ C, π y * Real.log (π y / μ y) =
        s * (ρ y * Real.log (ρ y / (μ y / m))) + ρ y * (s * Real.log (s / m)) := by
      intro y hy
      rw [hcond y hy]
      rcases (hρ y).eq_or_lt with hρ0 | hρ0
      · rw [← hρ0]
        simp
      rcases hs0.eq_or_lt with hs00 | hs00
      · rw [← hs00]
        simp
      have : s * ρ y / μ y = (ρ y / (μ y / m)) * (s / m) := by
        field_simp
      rw [this, Real.log_mul (div_pos hρ0 (div_pos (hμ y) hm0)).ne' (div_pos hs00 hm0).ne']
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← hKd, hρ1]
    ring
  -- The two-point bound: `s log(s/m) + sK + (1 - s) log((1 - s)/(1 - m)) ≥ -log Z`.
  have htwo : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      -Real.log Z ≤ s * Real.log (s / m) + s * K + (1 - s) * Real.log ((1 - s) / (1 - m)) ∧
      (-Real.log Z = s * Real.log (s / m) + s * K + (1 - s) * Real.log ((1 - s) / (1 - m)) ↔
        s = ε) := by
    intro s hs0 hs1
    let p : Fin 2 → ℝ := ![s, 1 - s]
    let q : Fin 2 → ℝ := ![m * Real.exp (-K), 1 - m]
    have hp : ∀ i ∈ Finset.univ, 0 ≤ p i := fun i _ ↦ by
      fin_cases i
      · exact hs0
      · simp only [p]; simp; linarith
    have hq : ∀ i ∈ Finset.univ, 0 < q i := fun i _ ↦ by
      fin_cases i
      · exact mul_pos hm0 he
      · exact hm1
    have hfirst : s * Real.log (s / (m * Real.exp (-K))) = s * Real.log (s / m) + s * K := by
      rcases hs0.eq_or_lt with h | h
      · rw [← h]
        simp
      rw [show s / (m * Real.exp (-K)) = (s / m) * Real.exp K by
          rw [Real.exp_neg]; field_simp,
        Real.log_mul (div_pos h hm0).ne' (Real.exp_pos K).ne', Real.log_exp]
      ring
    have hsumq : ∑ i, q i = Z := by simp [q, Fin.sum_univ_two, hZ]; ring
    have hsump : ∑ i, p i = 1 := by simp [p, Fin.sum_univ_two]
    have hR : ∑ i, p i * Real.log (p i / q i) =
        s * Real.log (s / m) + s * K + (1 - s) * Real.log ((1 - s) / (1 - m)) := by
      simp only [Fin.sum_univ_two, p, q, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hfirst]
    have hL : (∑ i, p i) * Real.log ((∑ i, p i) / ∑ i, q i) = -Real.log Z := by
      rw [hsump, hsumq, one_mul, one_div, Real.log_inv]
    have hineq := Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div Finset.univ p q hp hq
    have heq := logSum_eq_iff Finset.univ p q hp hq Finset.univ_nonempty
    rw [hL, hR] at hineq heq
    refine ⟨hineq, heq.trans ?_⟩
    rw [hsumq, hsump]
    constructor
    · intro h
      have h0 := h 0 (Finset.mem_univ _)
      simp only [p, q, Matrix.cons_val_zero, one_mul] at h0
      rw [hεd, eq_div_iff hZpos.ne']
      exact h0
    · intro h i _
      have hZe : Z = m * Real.exp (-K) + 1 - m := hZ
      fin_cases i
      · change s * Z = 1 * (m * Real.exp (-K))
        rw [h, hεd]
        field_simp
      · change (1 - s) * Z = 1 * (1 - m)
        rw [h, hεd]
        field_simp
        linarith
  -- The bound and its equality case for a policy with conditional law `ρ` on `C`.
  have hclosest : ∀ π : Y → ℝ, (∀ y, 0 ≤ π y) → ∑ y, π y = 1 →
      (∀ y ∈ C, π y = (∑ z ∈ C, π z) * ρ y) →
      -Real.log Z ≤ ∑ y, π y * Real.log (π y / μ y) ∧
      (∑ y, π y * Real.log (π y / μ y) = -Real.log Z ↔ π = π₀) := by
    intro π hπ hπ1 hcond
    set s := ∑ z ∈ C, π z with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun y _ ↦ hπ y
    have hsc : ∑ y ∈ Cᶜ, π y = 1 - s := by
      rw [hs, ← hπ1, ← Finset.sum_add_sum_compl C π]
      ring
    have hs1 : s ≤ 1 := by
      have := Finset.sum_nonneg (s := Cᶜ) fun y _ ↦ hπ y
      linarith
    have hC' := hinC π hπ hcond
    have hout := Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div Cᶜ π μ (fun y _ ↦ hπ y)
      (fun y _ ↦ hμ y)
    have houteq := logSum_eq_iff Cᶜ π μ (fun y _ ↦ hπ y) (fun y _ ↦ hμ y) hCc
    rw [hsc, hmc] at hout houteq
    obtain ⟨h2, h2eq⟩ := htwo s hs0 hs1
    have hsplit : ∑ y, π y * Real.log (π y / μ y) =
        ∑ y ∈ C, π y * Real.log (π y / μ y) + ∑ y ∈ Cᶜ, π y * Real.log (π y / μ y) :=
      (Finset.sum_add_sum_compl C _).symm
    rw [hsplit, hC']
    refine ⟨by linarith, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · -- Both inequalities are equalities.
      have ho : (1 - s) * Real.log ((1 - s) / (1 - m)) =
          ∑ y ∈ Cᶜ, π y * Real.log (π y / μ y) := by linarith
      have ht : -Real.log Z =
          s * Real.log (s / m) + s * K + (1 - s) * Real.log ((1 - s) / (1 - m)) := by linarith
      have hsε := h2eq.1 ht
      have hcondo := houteq.1 ho
      funext y
      by_cases hy : y ∈ C
      · simp only [π₀, hy, ↓reduceIte]
        rw [hcond y hy, hsε]
      · simp only [π₀, hy, ↓reduceIte]
        have := hcondo y (Finset.mem_compl.2 hy)
        rw [← hsε]
        field_simp
        linarith
    · -- The policy `π₀` attains both equalities.
      have hsε : s = ε := by
        rw [hs, h]
        rw [Finset.sum_congr rfl fun y hy ↦ show π₀ y = ε * ρ y by
          simp only [π₀, hy, ↓reduceIte], ← Finset.mul_sum, hρ1, mul_one]
      have ho : (1 - s) * Real.log ((1 - s) / (1 - m)) =
          ∑ y ∈ Cᶜ, π y * Real.log (π y / μ y) := houteq.2 fun y hy ↦ by
        rw [h, hsε]
        simp only [π₀, Finset.mem_compl.1 hy, ↓reduceIte]
        field_simp
      have ht := (h2eq.2 hsε)
      linarith
  -- The policy `π₀` has conditional law `ρ` on `C` and share `ε`.
  have hπ₀C : ∀ y ∈ C, π₀ y = ε * ρ y := fun y hy ↦ by simp only [π₀, hy, ↓reduceIte]
  have hπ₀Cc : ∀ y ∈ Cᶜ, π₀ y = (1 - ε) * (μ y / (1 - m)) := fun y hy ↦ by
    simp only [π₀, Finset.mem_compl.1 hy, ↓reduceIte]
  have hsum₀C : ∑ y ∈ C, π₀ y = ε := by
    rw [Finset.sum_congr rfl hπ₀C, ← Finset.mul_sum, hρ1, mul_one]
  have hsum₀Cc : ∑ y ∈ Cᶜ, π₀ y = 1 - ε := by
    rw [Finset.sum_congr rfl hπ₀Cc, ← Finset.mul_sum, ← Finset.sum_div, hmc, div_self hm1.ne',
      mul_one]
  have hπ₀n : ∀ y, 0 ≤ π₀ y := fun y ↦ by
    simp only [π₀]
    split_ifs
    · exact mul_nonneg hε0.le (hρ y)
    · exact mul_nonneg (by linarith) (div_nonneg (hμ y).le hm1.le)
  have hπ₀1 : ∑ y, π₀ y = 1 := by
    rw [← Finset.sum_add_sum_compl C π₀, hsum₀C, hsum₀Cc]
    ring
  have hπ₀cond : ∀ y ∈ C, π₀ y = (∑ z ∈ C, π₀ z) * ρ y := fun y hy ↦ by
    rw [hsum₀C, hπ₀C y hy]
  have hKL₀ := ((hclosest π₀ hπ₀n hπ₀1 hπ₀cond).2).2 rfl
  -- `ε ≤ m`, with equality exactly when `K = 0`.
  have hεm : ε ≤ m := by
    rw [hεd, div_le_iff₀ hZpos, hZ]
    have : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [mul_nonneg (mul_nonneg hm0.le hm1.le) (sub_nonneg.2 this)]
  have hεmiff : ε = m ↔ K = 0 := by
    rw [hεd, div_eq_iff hZpos.ne', hZ]
    constructor
    · intro h
      have h1 : m * ((1 - m) * (1 - Real.exp (-K))) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 h1 with h' | h'
      · exact absurd h' hm0.ne'
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' hm1.ne'
      · have : Real.exp (-K) = 1 := by linarith
        rw [Real.exp_eq_one_iff] at this
        linarith
    · intro h
      rw [h, neg_zero, Real.exp_zero]
      ring
  exact ⟨hK0, hπ₀n, hπ₀1, hπ₀cond, hsum₀C, hKL₀, hclosest, hεm, hεmiff.trans hK0iff⟩

/-- **For one pair $(w, l)$ of distinct answers with $\{w, l\} \ne Y$, the law closest to $\mu$
among those with the conditional law $\rho$ on $\{w, l\}$ gives $w$ more probability than $\mu$, the
same, or less exactly when $\rho(w)$ is larger than $\mu(w \mid \{w, l\})$, equal to it, or
smaller.** Let $Y$ be a finite set, $\mu$ a law on $Y$ with $\mu(y) > 0$ for every $y$, $w \ne l$
two answers with $\{w, l\} \ne Y$, $C = \{w, l\}$ and $m = \mu(C)$, and let $\rho \ge 0$ with
$\rho(w) + \rho(l) = 1$. Let $K$, $\varepsilon$ and $\pi_0$ be defined from $\mu$, $C$ and $\rho$ as
in the previous theorem, so that $\pi_0$ is the law closest to $\mu$ with the conditional law $\rho$
on $C$. Then:

1. $\mu(w) < \pi_0(w)$ exactly when $\mu(w)/m < \rho(w)$;
2. $\pi_0(w) = \mu(w)$ exactly when $\rho(w) = \mu(w)/m$;
3. $\pi_0(w) < \mu(w)$ exactly when $\rho(w) < \mu(w)/m$.

Source: derived here. -/
theorem closest_preferred_of_one_pair {μ : Y → ℝ} (hμ : ∀ y, 0 < μ y) (hμ1 : ∑ y, μ y = 1)
    {w l : Y} (hwl : w ≠ l) (hCY : ({w, l} : Finset Y) ≠ Finset.univ) {ρ : Y → ℝ}
    (hρ : ∀ y, 0 ≤ ρ y) (hρ1 : ρ w + ρ l = 1) :
    let C : Finset Y := {w, l}
    let m := ∑ y ∈ C, μ y
    let K := ∑ y ∈ C, ρ y * Real.log (ρ y / (μ y / m))
    let ε := m * Real.exp (-K) / (m * Real.exp (-K) + 1 - m)
    let π₀ : Y → ℝ := fun y ↦ if y ∈ C then ε * ρ y else (1 - ε) * (μ y / (1 - m))
    (μ w < π₀ w ↔ μ w / m < ρ w) ∧ (π₀ w = μ w ↔ ρ w = μ w / m) ∧
      (π₀ w < μ w ↔ ρ w < μ w / m) := by
  intro C m K ε π₀
  have hρC : ∑ y ∈ C, ρ y = 1 := by simp [C, Finset.sum_pair hwl, hρ1]
  have hmC : m = μ w + μ l := Finset.sum_pair hwl
  obtain ⟨hK0', -, -, -, -, -, -, hεm', hεmiff'⟩ :=
    kl_ge_of_condLaw hμ hμ1 C (by simp [C]) hCY hρ hρC
  have hK0 : 0 ≤ K := hK0'
  have hεm : ε ≤ m := hεm'
  have hεmiff : ε = m ↔ ∀ y ∈ C, ρ y = μ y / m := hεmiff'
  have hm0 : 0 < m := by rw [hmC]; linarith [hμ w, hμ l]
  have hCc : Cᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hCY (by rw [← Finset.compl_eq_empty_iff, h])
  have hm1 : m < 1 := by
    obtain ⟨z, hz⟩ := hCc
    have := Finset.single_le_sum (fun y _ ↦ (hμ y).le) hz
    have h2 := Finset.sum_add_sum_compl C μ
    rw [hμ1] at h2
    change ∑ y ∈ C, μ y < 1
    linarith [hμ z]
  have hπ₀w : π₀ w = ε * ρ w := by simp [π₀, C]
  have he : 0 < Real.exp (-K) := Real.exp_pos _
  set Z := m * Real.exp (-K) + 1 - m with hZ
  have hZpos : 0 < Z := by rw [hZ]; nlinarith [mul_pos hm0 he]
  have hεd : ε = m * Real.exp (-K) / Z := rfl
  set x := μ w / m with hx
  have hx0 : 0 < x := div_pos (hμ w) hm0
  have hx1 : x < 1 := by
    rw [hx, div_lt_one hm0, hmC]
    linarith [hμ l]
  have hlx : μ l / m = 1 - x := by
    rw [hx, eq_sub_iff_add_eq, ← add_div, add_comm, ← hmC, div_self hm0.ne']
  have hKd : K = ρ w * Real.log (ρ w / x) + ρ l * Real.log (ρ l / (1 - x)) := by
    change ∑ y ∈ C, ρ y * Real.log (ρ y / (μ y / m)) = _
    rw [Finset.sum_pair hwl, ← hx, hlx]
  -- The case `ρ w > μ(w | C)`: the share of `w` rises.
  have hup : x < ρ w → μ w < π₀ w := by
    intro hy
    have hy1 : ρ w ≤ 1 := by linarith [hρ l]
    have hyl : ρ l = 1 - ρ w := by linarith
    -- `K ≤ log (ρ w / x)`.
    have hKle : K ≤ Real.log (ρ w / x) := by
      rw [hKd, hyl]
      rcases hy1.eq_or_lt with h1 | h1
      · rw [h1]
        simp
      have hlog : Real.log ((1 - ρ w) / (1 - x)) ≤ Real.log (ρ w / x) := by
        apply Real.log_le_log (div_pos (by linarith) (by linarith))
        rw [div_le_div_iff₀ (by linarith) hx0]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 - ρ w by linarith)]
    have hKpos : 0 < K := by
      rcases hK0.eq_or_lt with h | h
      · have := (hεmiff.1 (by
          rw [hεd, div_eq_iff hZpos.ne', hZ, ← h, neg_zero, Real.exp_zero]
          ring)) w (by simp [C])
        rw [← hx] at this
        linarith
      · exact h
    have hexp : x ≤ Real.exp (-K) * ρ w := by
      have h1 : Real.log x ≤ -K + Real.log (ρ w) := by
        rw [Real.log_div (by linarith) hx0.ne'] at hKle
        linarith
      have h2 := Real.exp_le_exp.2 h1
      rw [Real.exp_log hx0, Real.exp_add, Real.exp_log (by linarith)] at h2
      exact h2
    have hZ1 : Z < 1 := by
      have : Real.exp (-K) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      rw [hZ]
      nlinarith
    have hμw : μ w = m * x := by rw [hx]; field_simp
    rw [hπ₀w, hεd, hμw]
    have h1 : m * x / Z ≤ m * Real.exp (-K) / Z * ρ w := by
      rw [div_mul_eq_mul_div, mul_assoc]
      exact (div_le_div_iff_of_pos_right hZpos).2 (mul_le_mul_of_nonneg_left hexp hm0.le)
    have h2 : m * x < m * x / Z := by
      rw [lt_div_iff₀ hZpos]
      nlinarith [mul_pos hm0 hx0]
    linarith
  -- The case `ρ w < μ(w | C)`: the share of `w` falls.
  have hdown : ρ w < x → π₀ w < μ w := by
    intro hy
    rw [hπ₀w]
    have hμw : μ w = m * x := by rw [hx]; field_simp
    rw [hμw]
    calc ε * ρ w ≤ m * ρ w := mul_le_mul_of_nonneg_right hεm (hρ w)
      _ < m * x := mul_lt_mul_of_pos_left hy hm0
  -- The case `ρ w = μ(w | C)`: nothing changes.
  have heq : ρ w = x → π₀ w = μ w := by
    intro hy
    have hall : ∀ y ∈ C, ρ y = μ y / m := by
      intro y hy'
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hy'
      rcases hy' with rfl | rfl
      · exact hy
      · rw [hlx]
        linarith
    rw [hπ₀w, hεmiff.2 hall, hy, hx]
    field_simp
  refine ⟨⟨fun h ↦ ?_, hup⟩, ⟨fun h ↦ ?_, heq⟩, ⟨fun h ↦ ?_, hdown⟩⟩
  · rcases lt_trichotomy (ρ w) x with h' | h' | h'
    · linarith [hdown h']
    · linarith [heq h']
    · exact h'
  · rcases lt_trichotomy (ρ w) x with h' | h' | h'
    · linarith [hdown h']
    · exact h'
    · linarith [hup h']
  · rcases lt_trichotomy (ρ w) x with h' | h' | h'
    · exact h'
    · linarith [heq h']
    · linarith [hup h']

end Cslib.MachineLearning.PreferencePairsAndTotalMass
