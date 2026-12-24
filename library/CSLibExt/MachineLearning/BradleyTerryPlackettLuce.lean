/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
import MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds

/-!
# Bradley–Terry and Plackett–Luce preference models

Let `X` be a type of prompts, `Y` a type of responses and `r : X × Y → ℝ` a reward, and write `σ`
for the logistic function `σ t = 1 / (1 + exp (-t))`, Mathlib's `Real.sigmoid`.

* The Bradley–Terry model (`bradleyTerry`) gives a prompt `x` and responses `y₁`, `y₂` the
  preference `p_r(y₁ ≻ y₂ | x) = exp (r (x, y₁)) / (exp (r (x, y₁)) + exp (r (x, y₂)))` of `y₁`
  over `y₂`. A preference `p : X → Y → Y → ℝ` follows the Bradley–Terry model
  (`FollowsBradleyTerry`) when `p = bradleyTerry r` for some reward `r`.
* The Plackett–Luce model (`plackettLuce`) gives a prompt `x`, responses `y : Fin K → Y` and a
  ranking `τ : Equiv.Perm (Fin K)`, which ranks `y (τ 0)` first, the weight
  `∏ k, exp (r (x, y (τ k))) / ∑ j ∈ Finset.Ici k, exp (r (x, y (τ j)))`.
* Reward learning fits a reward by minimizing the Bradley–Terry negative log-likelihood of a
  dataset of comparisons (`bradleyTerryLoss`), or its population form
  (`bradleyTerryPopulationLoss`).

## Main definitions

* `bradleyTerry r x y₁ y₂`: the Bradley–Terry preference of `y₁` over `y₂` at the prompt `x`.
* `FollowsBradleyTerry p`: the preference `p` is `bradleyTerry r` for some reward `r`.
* `plackettLuce r x y τ`: the Plackett–Luce weight of the ranking `τ` of the responses `y`.
* `bradleyTerryLoss r D`: the negative log-likelihood `-𝔼 i, log (σ (r (x, y_w) - r (x, y_l)))`,
  minus an average over a nonempty dataset `D : Fin N → X × Y × Y` of comparisons
  `D i = (x, y_w, y_l)` in which `y_w` was preferred to `y_l`.
* `bradleyTerryPopulationLoss ρ μ p r`: its population form, the expectation of
  `-p x y y' * log (σ (r (x, y) - r (x, y')))` over a prompt `x ∼ ρ` and two independent
  responses `y, y' ∼ μ x`, for preference weights `p`.

## Main results

* `bradleyTerry_eq_sigmoid`: `bradleyTerry r x y₁ y₂ = σ (r (x, y₁) - r (x, y₂))`.
* `FollowsBradleyTerry.mem_Ioo`: a preference that follows the Bradley–Terry model takes its
  values in `(0, 1)`.
* `FollowsBradleyTerry.add_swap`: such a preference has `p x y₁ y₂ + p x y₂ y₁ = 1`.
* `plackettLuce_two`: for two responses, the Plackett–Luce weight of a ranking `τ` is the
  Bradley–Terry preference `bradleyTerry r x (y (τ 0)) (y (τ 1))`.
* `sum_plackettLuce`: the Plackett–Luce weights of the `K!` rankings sum to `1`.

With `plackettLuce_pos` (each weight is positive), `sum_plackettLuce` makes the Plackett–Luce
weights a probability distribution on rankings. `bradleyTerryLoss_eq_neg_expect_log` writes the
dataset loss as the average of `-log (bradleyTerry r x y_w y_l)`, and
`bradleyTerryPopulationLoss_eq_neg_expect` writes the population loss with the expectation
`PMF.expect` of `MathlibExt`.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3,
equations (1) and (2), Section 4, and Appendix A.3 of the supplementary material, equation (18);
M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General
Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Section 2,
Section 3.1.1, equations (1) and (2), and Appendix B, Proposition 4.
-/

@[expose] public section

namespace Cslib.MachineLearning

open Real Finset
open scoped BigOperators

variable {X Y : Type*}

/-! ### The Bradley–Terry model -/

/-- **Bradley–Terry preference model.** Let $X$ be a type of prompts, $Y$ a type of responses and
$r : X \times Y \to \mathbb{R}$ a reward. The Bradley–Terry model with reward $r$ assigns to a
prompt $x$ and responses $y_1, y_2$ the preference of $y_1$ over $y_2$

$$p_r(y_1 \succ y_2 \mid x) = \frac{e^{r(x,y_1)}}{e^{r(x,y_1)} + e^{r(x,y_2)}}.$$

Source claims: Rafailov and coauthors note that the model sees two responses only through the
difference of their rewards (Section 4, p. 4); this is the result *Bradley–Terry preferences as a
logistic function of the reward difference*. Gheshlaghi Azar and coauthors remark that if a
response $y$ wins against a response $y'$ with probability $1$, that is $p^*(y \succ y') = 1$, the
model can fit this in their equation (1) only as $r(y) - r(y')$ grows to $+\infty$ (Section 4.2,
p. 4). The source states this without proof.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3,
equation (1), Section 4, and Appendix A.2 of the supplementary material, equation (16);
M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General
Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, PMLR 238,
Section 3.1.1, equation (1), and Section 4.2. -/
noncomputable def bradleyTerry (r : X × Y → ℝ) (x : X) (y₁ y₂ : Y) : ℝ :=
  exp (r (x, y₁)) / (exp (r (x, y₁)) + exp (r (x, y₂)))

/-- **Bradley–Terry preferences as a logistic function of the reward difference.** Let $X$ be a
type of prompts, $Y$ a type of responses and $r : X \times Y \to \mathbb{R}$ a reward. For every
prompt $x$ and responses $y_1, y_2$, the Bradley–Terry preference (`bradleyTerry`) is the logistic
function $\sigma(t) = 1/(1 + e^{-t})$ (`Real.sigmoid`) of the reward difference:

$$p_r(y_1 \succ y_2 \mid x) = \frac{e^{r(x,y_1)}}{e^{r(x,y_1)} + e^{r(x,y_2)}}
  = \sigma\bigl(r(x,y_1) - r(x,y_2)\bigr).$$

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3,
equation (1), and Section 4, which notes that the model depends only on the reward difference,
$p^*(y_1 \succ y_2 \mid x) = \sigma(r^*(x, y_1) - r^*(x, y_2))$; M. Gheshlaghi Azar, M. Rowland,
B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to
Understand Learning from Human Preferences*, AISTATS 2024, Section 3.1.1, equation (1). -/
theorem bradleyTerry_eq_sigmoid (r : X × Y → ℝ) (x : X) (y₁ y₂ : Y) :
    bradleyTerry r x y₁ y₂ = sigmoid (r (x, y₁) - r (x, y₂)) := by
  rw [bradleyTerry, ← sigmoid_log_sub_log (exp_pos _) (exp_pos _), log_exp, log_exp]

-- Every Bradley–Terry preference is positive.
theorem bradleyTerry_pos (r : X × Y → ℝ) (x : X) (y₁ y₂ : Y) : 0 < bradleyTerry r x y₁ y₂ := by
  rw [bradleyTerry_eq_sigmoid]
  exact sigmoid_pos _

-- Every Bradley–Terry preference is less than `1`.
theorem bradleyTerry_lt_one (r : X × Y → ℝ) (x : X) (y₁ y₂ : Y) : bradleyTerry r x y₁ y₂ < 1 := by
  rw [bradleyTerry_eq_sigmoid]
  exact sigmoid_lt_one _

-- The Bradley–Terry preferences of `y₁` over `y₂` and of `y₂` over `y₁` add up to `1`.
theorem bradleyTerry_add_bradleyTerry (r : X × Y → ℝ) (x : X) (y₁ y₂ : Y) :
    bradleyTerry r x y₁ y₂ + bradleyTerry r x y₂ y₁ = 1 := by
  rw [bradleyTerry_eq_sigmoid, bradleyTerry_eq_sigmoid,
    show r (x, y₂) - r (x, y₁) = -(r (x, y₁) - r (x, y₂)) by ring, sigmoid_neg, add_sub_cancel]

/-- **Preferences that follow the Bradley–Terry model.** Let $X$ be a type of prompts and $Y$ a
type of responses. A preference $p : X \to Y \to Y \to \mathbb{R}$, whose value $p(x, y_1, y_2)$
stands for the preference $p(y_1 \succ y_2 \mid x)$ of $y_1$ over $y_2$ at the prompt $x$, follows
the Bradley–Terry model if there is a latent reward $r^* : X \times Y \to \mathbb{R}$ with

$$p(x, y_1, y_2) = \frac{e^{r^*(x,y_1)}}{e^{r^*(x,y_1)} + e^{r^*(x,y_2)}}$$

for every prompt $x$ and responses $y_1, y_2$.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3,
in which a reward $r^*$ that is not observed underlies the preferences, and equation (1) gives their
law $p^*$ under the Bradley–Terry model; M. Gheshlaghi Azar, M. Rowland,
B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to
Understand Learning from Human Preferences*, AISTATS 2024, Section 4.1, Proposition 1, without the
prompt. -/
def FollowsBradleyTerry (p : X → Y → Y → ℝ) : Prop :=
  ∃ r : X × Y → ℝ, p = bradleyTerry r

/-- **Bradley–Terry preferences lie in the open interval (0, 1).** Let $X$ be a type of prompts,
$Y$ a type of responses and $p : X \to Y \to Y \to \mathbb{R}$ a preference that follows the
Bradley–Terry model (`FollowsBradleyTerry`). Then for every prompt $x$ and responses $y_1, y_2$,

$$0 < p(y_1 \succ y_2 \mid x) < 1.$$

Source: the model is that of R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and
C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*,
NeurIPS 2023, Section 3, equation (1). That section does not state the bounds, which hold as the
preference is a ratio of positive exponentials. -/
theorem FollowsBradleyTerry.mem_Ioo {p : X → Y → Y → ℝ} (hp : FollowsBradleyTerry p) (x : X)
    (y₁ y₂ : Y) : p x y₁ y₂ ∈ Set.Ioo 0 1 := by
  obtain ⟨r, rfl⟩ := hp
  exact ⟨bradleyTerry_pos r x y₁ y₂, bradleyTerry_lt_one r x y₁ y₂⟩

/-- **Bradley–Terry preferences of the two orders sum to one.** Let $X$ be a type of prompts, $Y$
a type of responses and $p : X \to Y \to Y \to \mathbb{R}$ a preference that follows the
Bradley–Terry model (`FollowsBradleyTerry`). Then for every prompt $x$ and responses $y_1, y_2$,

$$p(y_1 \succ y_2 \mid x) + p(y_2 \succ y_1 \mid x) = 1.$$

Source: the model is that of R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and
C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*,
NeurIPS 2023, Section 3, equation (1). That section does not state the identity, which holds as
the two preferences share their denominator. -/
theorem FollowsBradleyTerry.add_swap {p : X → Y → Y → ℝ} (hp : FollowsBradleyTerry p) (x : X)
    (y₁ y₂ : Y) : p x y₁ y₂ + p x y₂ y₁ = 1 := by
  obtain ⟨r, rfl⟩ := hp
  exact bradleyTerry_add_bradleyTerry r x y₁ y₂

/-! ### The Plackett–Luce model -/

/-- **Plackett–Luce ranking model.** Let $X$ be a type of prompts, $Y$ a type of responses and
$r : X \times Y \to \mathbb{R}$ a reward. The Plackett–Luce model with reward $r$ assigns to a
prompt $x$, responses $y_0, \dots, y_{K-1}$, not necessarily distinct, and a ranking given by a
permutation $\tau$ of $\{0, \dots, K-1\}$, with $y_{\tau(0)}$ ranked first, the weight

$$p_r(\tau \mid y_0, \dots, y_{K-1}, x) = \prod_{k=0}^{K-1}
  \frac{e^{r(x, y_{\tau(k)})}}{\sum_{j=k}^{K-1} e^{r(x, y_{\tau(j)})}}.$$

Positions are numbered from $0$: the source's $y_1, \dots, y_K$ and
$\tau(1), \dots, \tau(K)$ are $y_0, \dots, y_{K-1}$ and $\tau(0), \dots, \tau(K-1)$ here. For
$K = 0$ the product is empty and the weight is $1$.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023,
Appendix A.3 of the supplementary material, equation (18). -/
noncomputable def plackettLuce (r : X × Y → ℝ) (x : X) {K : ℕ} (y : Fin K → Y)
    (τ : Equiv.Perm (Fin K)) : ℝ :=
  ∏ k, exp (r (x, y (τ k))) / ∑ j ∈ Ici k, exp (r (x, y (τ j)))

-- Every Plackett–Luce weight is positive.
theorem plackettLuce_pos (r : X × Y → ℝ) (x : X) {K : ℕ} (y : Fin K → Y)
    (τ : Equiv.Perm (Fin K)) : 0 < plackettLuce r x y τ :=
  prod_pos fun k _ => div_pos (exp_pos _)
    (sum_pos (fun _ _ => exp_pos _) ⟨k, mem_Ici.2 le_rfl⟩)

/-- **The Plackett–Luce model for two responses is the Bradley–Terry model.** Let $X$ be a type of
prompts, $Y$ a type of responses and $r : X \times Y \to \mathbb{R}$ a reward. For a prompt $x$,
two responses $y_0, y_1$ (a family `y : Fin 2 → Y`) and either of their two rankings $\tau$, the
Plackett–Luce weight of $\tau$ (`plackettLuce`) is the Bradley–Terry preference
(`bradleyTerry`) of the response ranked first over the other:

$$p_r(\tau \mid y_0, y_1, x) = p_r(y_{\tau(0)} \succ y_{\tau(1)} \mid x).$$

For the identity ranking this is $p_r(y_0 \succ y_1 \mid x)$.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023,
Appendix A.3 of the supplementary material, the remark after equation (18). -/
theorem plackettLuce_two (r : X × Y → ℝ) (x : X) (y : Fin 2 → Y) (τ : Equiv.Perm (Fin 2)) :
    plackettLuce r x y τ = bradleyTerry r x (y (τ 0)) (y (τ 1)) := by
  have h0 : Ici (0 : Fin 2) = {0, 1} := by decide
  have h1 : Ici (1 : Fin 2) = {1} := by decide
  rw [plackettLuce, Fin.prod_univ_two, h0, h1, sum_pair (by decide), sum_singleton,
    div_self (exp_pos _).ne', mul_one, bradleyTerry]

/-- **Plackett–Luce weights sum to one over all rankings.** Let $X$ be a type of prompts, $Y$ a
type of responses and $r : X \times Y \to \mathbb{R}$ a reward. For every prompt $x$ and responses
$y_0, \dots, y_{K-1}$ (a family `y : Fin K → Y`), the Plackett–Luce weights (`plackettLuce`) of
the $K!$ rankings, the permutations $\tau$ of $\{0, \dots, K-1\}$, sum to one:

$$\sum_{\tau} p_r(\tau \mid y_0, \dots, y_{K-1}, x) = 1.$$

Source: the model is that of R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and
C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*,
NeurIPS 2023, Appendix A.3 of the supplementary material, equation (18), which gives it as the
law of the ranking a user outputs. That appendix does not state the identity, which follows by
induction on $K$, splitting the rankings by the response ranked first. -/
theorem sum_plackettLuce (r : X × Y → ℝ) (x : X) {K : ℕ} (y : Fin K → Y) :
    ∑ τ : Equiv.Perm (Fin K), plackettLuce r x y τ = 1 := by
  induction K with
  | zero => simp [plackettLuce]
  | succ K ih =>
    -- Split a ranking `τ` into the response `τ 0` ranked first and a ranking of the others.
    have key (p : Fin (K + 1)) (e : Equiv.Perm (Fin K)) :
        plackettLuce r x y (Equiv.Perm.decomposeFin.symm (p, e)) =
          exp (r (x, y p)) / (∑ j, exp (r (x, y j))) *
            plackettLuce r x (fun m => y (Equiv.swap 0 p m.succ)) e := by
      have h0 : Ici (0 : Fin (K + 1)) = univ := by
        ext j
        simp
      rw [plackettLuce, Fin.prod_univ_succ, plackettLuce, Equiv.Perm.decomposeFin_symm_apply_zero,
        h0, Equiv.sum_comp (Equiv.Perm.decomposeFin.symm (p, e)) fun j => exp (r (x, y j))]
      congr 1
      refine prod_congr rfl fun k _ => ?_
      rw [← Fin.map_succEmb_Ici, sum_map]
      simp only [Fin.coe_succEmb, Equiv.Perm.decomposeFin_symm_apply_succ]
    rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
    simp only [key, ← mul_sum, ih, mul_one, ← sum_div]
    exact div_self (sum_pos (fun _ _ => exp_pos _) univ_nonempty).ne'

/-! ### Reward learning -/

/-- **Bradley–Terry negative log-likelihood of a comparison dataset.** Let $X$ be a type of
prompts, $Y$ a type of responses, $r : X \times Y \to \mathbb{R}$ a reward and
$\mathcal{D} = \bigl((x^{(i)}, y_w^{(i)}, y_l^{(i)})\bigr)_{i=1}^{N}$ a dataset of $N \ge 1$
comparisons, not necessarily distinct, in each of which the response $y_w^{(i)}$ was preferred to
$y_l^{(i)}$ at the prompt $x^{(i)}$. The Bradley–Terry negative log-likelihood of $r$ on
$\mathcal{D}$ is

$$\mathcal{L}_R(r, \mathcal{D}) = -\frac{1}{N} \sum_{i=1}^{N}
  \log \sigma\bigl(r(x^{(i)}, y_w^{(i)}) - r(x^{(i)}, y_l^{(i)})\bigr),$$

that is, minus the average over the $N$ comparisons of $\log \sigma(r(x, y_w) - r(x, y_l))$,
where $\sigma(t) = 1/(1 + e^{-t})$ is the logistic function and $\log$ is the natural logarithm.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3,
equation (2); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and
R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*,
AISTATS 2024, Section 2 (the empirical expectation over a dataset) and Section 3.1.1,
equation (2), which writes the summand as $\log p(y_w \succ y_l \mid x)$ for the Bradley–Terry
preference $p$. -/
noncomputable def bradleyTerryLoss {N : ℕ} [NeZero N] (r : X × Y → ℝ) (D : Fin N → X × Y × Y) :
    ℝ :=
  -𝔼 i, log (sigmoid (r ((D i).1, (D i).2.1) - r ((D i).1, (D i).2.2)))

-- The dataset loss as `-(1 / N) ∑ i, log σ (r (x, y_w) - r (x, y_l))`.
theorem bradleyTerryLoss_eq_sum {N : ℕ} [NeZero N] (r : X × Y → ℝ) (D : Fin N → X × Y × Y) :
    bradleyTerryLoss r D =
      -(∑ i, log (sigmoid (r ((D i).1, (D i).2.1) - r ((D i).1, (D i).2.2)))) / N := by
  rw [bradleyTerryLoss, Fintype.expect_eq_sum_div_card, Fintype.card_fin, neg_div]

-- The dataset loss is minus the average log Bradley–Terry preference of the preferred responses.
theorem bradleyTerryLoss_eq_neg_expect_log {N : ℕ} [NeZero N] (r : X × Y → ℝ)
    (D : Fin N → X × Y × Y) :
    bradleyTerryLoss r D = -𝔼 i, log (bradleyTerry r (D i).1 (D i).2.1 (D i).2.2) := by
  simp only [bradleyTerryLoss, bradleyTerry_eq_sigmoid]

/-- **Population Bradley–Terry loss.** Let $X$ and $Y$ be finite types of prompts and responses
(nonempty, as they carry the probability mass functions below), $\rho$ a probability mass function
on $X$, the prompt distribution, $\mu$ the policy that generates the compared responses, a map
assigning to each prompt $x$ a probability mass function $\mu(\cdot \mid x)$ on $Y$,
$p : X \to Y \to Y \to \mathbb{R}$ preference weights, standing for the preference probabilities
$p^*(y \succ y' \mid x)$ (every real value is allowed), and $r : X \times Y \to \mathbb{R}$ a
reward. The population Bradley–Terry loss of $r$ is

$$\mathcal{L}_{\mathrm{BT}}(r) = -\sum_{x \in X} \rho(x) \sum_{y \in Y} \sum_{y' \in Y}
  \mu(y \mid x)\, \mu(y' \mid x)\, p(x, y, y') \log \sigma\bigl(r(x,y) - r(x,y')\bigr),$$

the expectation of $-p(x, y, y') \log \sigma(r(x,y) - r(x,y'))$ over a prompt $x \sim \rho$ and
two responses $y, y' \sim \mu(\cdot \mid x)$ drawn independently, where
$\sigma(t) = 1/(1 + e^{-t})$ is the logistic function and $\log$ is the natural logarithm.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos,
*A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024,
Section 2 (finite prompts and responses, two responses drawn independently from the behaviour
policy $\mu$, and the expectation under a finite distribution as a sum) and Appendix B,
Proposition 4. -/
noncomputable def bradleyTerryPopulationLoss [Fintype X] [Fintype Y] (ρ : PMF X) (μ : X → PMF Y)
    (p : X → Y → Y → ℝ) (r : X × Y → ℝ) : ℝ :=
  -∑ x, (ρ x).toReal * ∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
    (p x y y' * log (sigmoid (r (x, y) - r (x, y'))))

-- The population loss is minus the nested expectation `PMF.expect` over `x ∼ ρ` and independent
-- `y, y' ∼ μ x` of `p x y y' * log (σ (r (x, y) - r (x, y')))`.
theorem bradleyTerryPopulationLoss_eq_neg_expect [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y] (ρ : PMF X)
    (μ : X → PMF Y) (p : X → Y → Y → ℝ) (r : X × Y → ℝ) :
    bradleyTerryPopulationLoss ρ μ p r =
      -ρ.expect fun x => (μ x).expect fun y => (μ x).expect fun y' =>
        p x y y' * log (sigmoid (r (x, y) - r (x, y'))) := by
  simp only [bradleyTerryPopulationLoss, PMF.expect_eq_sum, mul_sum, mul_assoc]

end Cslib.MachineLearning
