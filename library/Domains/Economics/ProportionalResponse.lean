/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.LinearFisherMarket
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Proportional response dynamics and Shmyrev's objective

For a linear Fisher market: the feasible bid matrices (`bidSet`) and the prices of a bid matrix
(`bidPrice`), the proportional response dynamics (`proportionalResponse`), Shmyrev's objective
(`shmyrevObjective`), the Kullback–Leibler divergence of bid matrices (`bidDivergence`) and the
linearization of Shmyrev's objective (`shmyrevLinearization`).

## References

* [B. Birnbaum, N. R. Devanur and L. Xiao, *Distributed algorithms via gradient descent for Fisher
  markets*][birnbaum2011distributed] (not read; unverified)
-/

@[expose] public section

namespace Domains.Economics.ProportionalResponse

open MathlibExt.Economics

variable {B G : Type*} [Fintype B] [Fintype G]

/-- **Feasible bid matrices.** In a linear Fisher market with buyers $i$, budgets $B_i > 0$ and
goods $j$ in unit supply, a bid matrix is $b = (b_{ij}) \in \mathbb{R}^{n \times m}$, and the
feasible bid matrices form the set

$$S = \Bigl\{ b \in \mathbb{R}^{n\times m} : b_{ij} \ge 0 \text{ for all } i,j,\
\sum_{j} b_{ij} = B_i \text{ for all } i \Bigr\}.$$

Here buyers and goods are indexed by finite types. Allowing any linear Fisher market, without the
normalization $\sum_i B_i = 1$ and with zero utility rates, is introduced here; the page's
assumptions are the intended ones.

Source: as defined on the repository page `proportional-response-dynamics-and-shmyrev-objective.md`
in the folder `proportional-response-dynamics/` of
`graph/roadmap/Economics/general-equilibrium/computational-market-equilibrium/`, which credits
[B. Birnbaum, N. R. Devanur and L. Xiao, *Distributed algorithms via gradient descent for Fisher
markets*
(Sections 1.1–1.2 (linear Fisher market and the dynamics (1)), Section 2 (program (2), the
generalized gradient method (7), condition (8), Theorems 3 and 6, Lemma 7), Sections 3–4 (proofs,
Lemma 11) and Lemma 13 with the bounds (13)–(15))][birnbaum2011distributed] (not read;
unverified). -/
def bidSet (M : LinearFisherMarket B G) : Set (B → G → ℝ) :=
  {b | (∀ i j, 0 ≤ b i j) ∧ ∀ i, ∑ j, b i j = M.budget i}

/-- **Prices of a bid matrix.** For a bid matrix $b = (b_{ij})$, the price of good $j$ is
$p_j(b) = \sum_i b_{ij}$, the money bid on it.

The page defines it on the feasible bid matrices and, in Shmyrev's objective, on every bid matrix.

Source: as defined on the repository page `proportional-response-dynamics-and-shmyrev-objective.md`
in the folder `proportional-response-dynamics/` of
`graph/roadmap/Economics/general-equilibrium/computational-market-equilibrium/`, which credits
[B. Birnbaum, N. R. Devanur and L. Xiao, *Distributed algorithms via gradient descent for Fisher
markets*
(Sections 1.1–1.2 (linear Fisher market and the dynamics (1)), Section 2 (program (2), the
generalized gradient method (7), condition (8), Theorems 3 and 6, Lemma 7), Sections 3–4 (proofs,
Lemma 11) and Lemma 13 with the bounds (13)–(15))][birnbaum2011distributed] (not read;
unverified). -/
def bidPrice (b : B → G → ℝ) (j : G) : ℝ :=
  ∑ i, b i j

/-- **Proportional response dynamics.** In a linear Fisher market with budgets $B_i$ and utility
rates $u_{ij}$, the proportional response dynamics start from a bid matrix $b(0)$. At round $t$
the prices are $p_j(t) = p_j(b(t))$, buyer $i$ receives $x_{ij}(t) = b_{ij}(t)/p_j(t)$ of good
$j$, and the next bids split each budget in proportion to the utility just received:

$$b_{ij}(t+1) = B_i\, \frac{u_{ij}\, x_{ij}(t)}{\sum_{j'} u_{ij'}\, x_{ij'}(t)}.$$

Here `proportionalResponse M b₀ t` is $b(t)$, and divisions by zero are read as $0$. The page
starts from a feasible bid matrix $b(0)$ with all entries positive. Allowing any starting bid
matrix and any linear Fisher market, without the normalization $\sum_i B_i = 1$ and with zero
utility rates, is introduced here; the page's assumptions are the intended ones.

Source: as defined on the repository page `proportional-response-dynamics-and-shmyrev-objective.md`
in the folder `proportional-response-dynamics/` of
`graph/roadmap/Economics/general-equilibrium/computational-market-equilibrium/`, which credits
[B. Birnbaum, N. R. Devanur and L. Xiao, *Distributed algorithms via gradient descent for Fisher
markets*
(Sections 1.1–1.2 (linear Fisher market and the dynamics (1)), Section 2 (program (2), the
generalized gradient method (7), condition (8), Theorems 3 and 6, Lemma 7), Sections 3–4 (proofs,
Lemma 11) and Lemma 13 with the bounds (13)–(15))][birnbaum2011distributed] (not read;
unverified). -/
noncomputable def proportionalResponse (M : LinearFisherMarket B G) (b₀ : B → G → ℝ) :
    ℕ → B → G → ℝ
  | 0 => b₀
  | t + 1 =>
    let b := proportionalResponse M b₀ t
    fun i j => M.budget i * (M.utility i j * (b i j / bidPrice b j)) /
      ∑ j', M.utility i j' * (b i j' / bidPrice b j')

/-- **Shmyrev's objective.** In a linear Fisher market with utility rates $u_{ij}$, Shmyrev's
objective is the function

$$\varphi(b) = -\sum_{i,j} b_{ij} \log u_{ij} + \sum_j g(p_j(b))$$

on the bid matrices $b \in \mathbb{R}^{n \times m}$, where $p_j(b) = \sum_i b_{ij}$,
$g(t) = t \log t$ for $t > 0$ and $g(t) = 0$ for $t \le 0$.

Here the logarithm is `Real.log`. The page assumes every utility rate positive, so that
$\log u_{ij}$ is defined; for a zero utility rate the formula reads $\log 0$ as $0$. Allowing any
linear Fisher market, without the normalization $\sum_i B_i = 1$ and with zero utility rates, is
introduced here; the page's assumptions are the intended ones.

Source: as defined on the repository page `proportional-response-dynamics-and-shmyrev-objective.md`
in the folder `proportional-response-dynamics/` of
`graph/roadmap/Economics/general-equilibrium/computational-market-equilibrium/`, which credits
[B. Birnbaum, N. R. Devanur and L. Xiao, *Distributed algorithms via gradient descent for Fisher
markets*
(Sections 1.1–1.2 (linear Fisher market and the dynamics (1)), Section 2 (program (2), the
generalized gradient method (7), condition (8), Theorems 3 and 6, Lemma 7), Sections 3–4 (proofs,
Lemma 11) and Lemma 13 with the bounds (13)–(15))][birnbaum2011distributed] (not read;
unverified). -/
noncomputable def shmyrevObjective (M : LinearFisherMarket B G) (b : B → G → ℝ) : ℝ :=
  -∑ i, ∑ j, b i j * Real.log (M.utility i j) +
    ∑ j, if 0 < bidPrice b j then bidPrice b j * Real.log (bidPrice b j) else 0

/-- **Kullback–Leibler divergence of bid matrices.** For feasible bid matrices $a, b \in S$, with
$b$ positive, the Kullback–Leibler divergence is

$$D(a \,\|\, b) = \sum_{i,j} a_{ij} \log \frac{a_{ij}}{b_{ij}},$$

with $0 \log 0 = 0$.

Here the logarithm is `Real.log`, with divisions by zero read as $0$. Allowing any bid matrices
$a$ and $b$ is introduced here; the page's assumptions are the intended ones.

Source: as defined on the repository page `proportional-response-dynamics-and-shmyrev-objective.md`
in the folder `proportional-response-dynamics/` of
`graph/roadmap/Economics/general-equilibrium/computational-market-equilibrium/`, which credits
[B. Birnbaum, N. R. Devanur and L. Xiao, *Distributed algorithms via gradient descent for Fisher
markets*
(Sections 1.1–1.2 (linear Fisher market and the dynamics (1)), Section 2 (program (2), the
generalized gradient method (7), condition (8), Theorems 3 and 6, Lemma 7), Sections 3–4 (proofs,
Lemma 11) and Lemma 13 with the bounds (13)–(15))][birnbaum2011distributed] (not read;
unverified). -/
noncomputable def bidDivergence (a b : B → G → ℝ) : ℝ :=
  ∑ i, ∑ j, a i j * Real.log (a i j / b i j)

/-- **Linearization of Shmyrev's objective.** In a linear Fisher market, the linearization of
Shmyrev's objective $\varphi$ at a positive feasible bid matrix $b$, for a feasible bid matrix $a$,
is

$$\ell_\varphi(a; b) = \varphi(b) + \langle \nabla \varphi(b), a - b \rangle.$$

Here $\langle \nabla \varphi(b), a - b \rangle$ is the derivative of $\varphi$ at $b$ in the
direction $a - b$, read as $0$ where $\varphi$ is not differentiable. Allowing any bid matrices $a$
and $b$ and any linear Fisher market, without the normalization $\sum_i B_i = 1$ and with zero
utility rates, is introduced here; the page's assumptions are the intended ones.

Source: as defined on the repository page `proportional-response-dynamics-and-shmyrev-objective.md`
in the folder `proportional-response-dynamics/` of
`graph/roadmap/Economics/general-equilibrium/computational-market-equilibrium/`, which credits
[B. Birnbaum, N. R. Devanur and L. Xiao, *Distributed algorithms via gradient descent for Fisher
markets*
(Sections 1.1–1.2 (linear Fisher market and the dynamics (1)), Section 2 (program (2), the
generalized gradient method (7), condition (8), Theorems 3 and 6, Lemma 7), Sections 3–4 (proofs,
Lemma 11) and Lemma 13 with the bounds (13)–(15))][birnbaum2011distributed] (not read;
unverified). -/
noncomputable def shmyrevLinearization (M : LinearFisherMarket B G) (a b : B → G → ℝ) : ℝ :=
  shmyrevObjective M b + fderiv ℝ (shmyrevObjective M) b (a - b)

end Domains.Economics.ProportionalResponse
