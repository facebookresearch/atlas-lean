/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce

/-!
# Direct preference optimization loss

Direct preference optimization fits a policy $\pi$ to comparisons of responses by maximum likelihood
in the Bradley–Terry model whose reward is the implicit reward
$\hat r(x, y) = \beta \log(\pi(y \mid x)/\pi_{\mathrm{ref}}(y \mid x))$, for a reference policy
$\pi_{\mathrm{ref}}$ and $\beta > 0$. These are the definitions of that reward and of the loss on a
dataset of comparisons, in its population form and on a dataset of rankings.

* `implicitReward`: the implicit reward $\beta \log(\pi(y \mid x)/\pi_{\mathrm{ref}}(y \mid x))$,
  with $t/0 = 0$ and $\log 0 = 0$.
* `dpoLoss`: the Bradley–Terry negative log-likelihood of the implicit reward on a dataset of
  $N \ge 1$ comparisons.
* `dpoPopulationLoss`: the population Bradley–Terry loss of the implicit reward, for finite sets of
  prompts and responses.
* `dpoPlackettLuceLoss`: minus the mean logarithm of the Plackett–Luce probabilities of the observed
  rankings, computed with the implicit reward.

## References

R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023.

M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General
Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024.
-/

@[expose] public section

open Real (log exp sigmoid)
open Finset
open scoped BigOperators

namespace Cslib.MachineLearning

variable {X Y : Type*}

/-- **Implicit reward of a policy relative to a reference policy.** Let $X$ be a type of prompts,
$Y$ a type of responses, $\beta$ a real number, and $\pi$ and $\pi_{\mathrm{ref}}$ policies, each of
which gives to every prompt $x$ a probability mass function $\pi(\cdot \mid x)$ on $Y$. The implicit
reward of $\pi$ is

$$\hat r(x, y) = \beta \log \frac{\pi(y \mid x)}{\pi_{\mathrm{ref}}(y \mid x)}.$$

The source takes $\beta > 0$ and positive $\pi(y \mid x)$ and $\pi_{\mathrm{ref}}(y \mid x)$ at the
pairs it uses; otherwise the formula is read with $t/0 = 0$ and $\log 0 = 0$, which gives the
implicit reward $0$ at a response that one of the two policies does not charge.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023. -/
noncomputable def implicitReward (β : ℝ) (π πref : X → PMF Y) : X × Y → ℝ :=
  fun p => β * log ((π p.1 p.2).toReal / (πref p.1 p.2).toReal)

/-- **Direct preference optimization loss of a policy on a dataset of comparisons.** Let $X$ be a
type of prompts, $Y$ a type of responses, $\beta$ a real number, and $\pi$ and $\pi_{\mathrm{ref}}$
policies, each of which gives to every prompt $x$ a probability mass function $\pi(\cdot \mid x)$ on
$Y$. Let $\mathcal{D} = ((x_i, w_i, l_i))_{i < N}$ be a dataset of $N \ge 1$ comparisons, not
necessarily distinct, in each of which the response $w_i$ was preferred to $l_i$ at the prompt
$x_i$. With the implicit reward
$\hat r(x, y) = \beta \log(\pi(y \mid x)/\pi_{\mathrm{ref}}(y \mid x))$ and the logistic function
$\sigma(t) = 1/(1 + e^{-t})$, the loss is

$$\mathcal{L}(\pi) =
  -\frac{1}{N} \sum_{i < N} \log \sigma\bigl(\hat r(x_i, w_i) - \hat r(x_i, l_i)\bigr),$$

the Bradley–Terry negative log-likelihood of the implicit reward on $\mathcal{D}$. The source takes
$\beta > 0$ and positive $\pi(y \mid x)$ and $\pi_{\mathrm{ref}}(y \mid x)$ at the pairs of the
dataset; otherwise the quotients and logarithms are read with $t/0 = 0$ and $\log 0 = 0$, which
gives the implicit reward $0$ at a response that one of the two policies does not charge.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023; M. Gheshlaghi Azar, M.
Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to
Understand Learning from Human Preferences*, AISTATS 2024. -/
noncomputable def dpoLoss {N : ℕ} [NeZero N] (β : ℝ) (π πref : X → PMF Y)
    (D : Fin N → X × Y × Y) : ℝ :=
  bradleyTerryLoss (implicitReward β π πref) D

/-- **Population direct preference optimization loss of a policy.** Let $X$ and $Y$ be finite types
of prompts and responses, $\rho$ a probability mass function on $X$, $\mu$ a policy that generates
the compared responses, $p(x, y, y')$ preference weights, any real numbers, standing for the
probability that $y$ is preferred to $y'$ at $x$, $\beta$ a real number, and $\pi$ and
$\pi_{\mathrm{ref}}$ policies; each policy gives to every prompt $x$ a probability mass function on
$Y$. With the implicit reward
$\hat r(x, y) = \beta \log(\pi(y \mid x)/\pi_{\mathrm{ref}}(y \mid x))$ and the logistic function
$\sigma(t) = 1/(1 + e^{-t})$, the loss is

$$\mathcal{L}(\pi) = -\sum_{x \in X} \rho(x) \sum_{y, y' \in Y} \mu(y \mid x)\, \mu(y' \mid x)\,
  p(x, y, y') \log \sigma\bigl(\hat r(x, y) - \hat r(x, y')\bigr),$$

the population Bradley–Terry loss of the implicit reward. The source takes $\beta > 0$, preference
probabilities in $[0, 1]$ and policies $\pi$ and $\pi_{\mathrm{ref}}$ that charge every response at
every prompt; otherwise the quotients and logarithms are read with $t/0 = 0$ and $\log 0 = 0$, which
gives the implicit reward $0$ at a response that one of the two policies does not charge.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024; R.
Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023. -/
noncomputable def dpoPopulationLoss [Fintype X] [Fintype Y] (ρ : PMF X) (μ : X → PMF Y)
    (p : X → Y → Y → ℝ) (β : ℝ) (π πref : X → PMF Y) : ℝ :=
  bradleyTerryPopulationLoss ρ μ p (implicitReward β π πref)

/-- **Direct preference optimization loss of a policy on a dataset of rankings.** Let $X$ be a type
of prompts, $Y$ a type of responses, $\beta$ a real number, and $\pi$ and $\pi_{\mathrm{ref}}$
policies, each of which gives to every prompt $x$ a probability mass function $\pi(\cdot \mid x)$ on
$Y$. Let $\mathcal{D} = ((x_i, y_i, \tau_i))_{i < N}$ be a dataset of $N$ rankings, not necessarily
distinct: at the prompt $x_i$ the responses $y_{i,0}, \dots, y_{i,K-1}$ were ranked in the order
given by the permutation $\tau_i$ of $\{0, \dots, K-1\}$, with $y_{i,\tau_i(0)}$ first. With the
implicit reward $\hat r(x, y) = \beta \log(\pi(y \mid x)/\pi_{\mathrm{ref}}(y \mid x))$, the
Plackett–Luce probability of a ranking $\tau$ of responses $y_0, \dots, y_{K-1}$ at a prompt $x$ is

$$p(\tau \mid y, x) =
  \prod_{k=0}^{K-1} \frac{e^{\hat r(x, y_{\tau(k)})}}{\sum_{j=k}^{K-1} e^{\hat r(x, y_{\tau(j)})}}$$

and the loss is $-\frac{1}{N}\sum_{i < N} \log p(\tau_i \mid y_i, x_i)$, the mean over an empty
dataset, $N = 0$, being read as $0$. The source takes $\beta > 0$ and positive $\pi(y \mid x)$ and
$\pi_{\mathrm{ref}}(y \mid x)$ at the pairs of the dataset; otherwise the formula is read with
$t/0 = 0$ and $\log 0 = 0$, which gives the implicit reward $0$ at a response that one of the two
policies does not charge.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023. -/
noncomputable def dpoPlackettLuceLoss {N K : ℕ} (β : ℝ) (π πref : X → PMF Y)
    (D : Fin N → X × (Fin K → Y) × Equiv.Perm (Fin K)) : ℝ :=
  -𝔼 i, log (plackettLuce (implicitReward β π πref) (D i).1 (D i).2.1 (D i).2.2)

end Cslib.MachineLearning
