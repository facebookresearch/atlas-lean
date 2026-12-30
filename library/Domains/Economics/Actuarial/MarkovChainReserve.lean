/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.KolmogorovCycleNecessity

/-!
# State-wise reserves in a discrete-time Markov chain model

The state-wise actuarial reserve of a life contract whose state moves as a discrete-time Markov
chain, as a finite sum over the paths of the chain.

## Conventions

The states are `Fin (M + 1)`, that is $0, 1, \dots, M$. A path started at date `τ` is a function
on `Fin (n - τ + 1)` whose value at `m` is the state at date `τ + m`. The transition payment
$a_{jl}(k)$ at date $k \in \{1, \dots, n\}$ is `transitionPayment (k - 1) j l`, indexed by the
year `k - 1` in which the move happens.
-/

public section

noncomputable section

namespace Domains.Economics.Actuarial

open Finset

/-- **Discrete-time Markov chain model of a life contract.** Let $M$ and $n$ be natural numbers.
The model has the finite nonempty set of states $S = \{0, 1, \dots, M\}$, the integer horizon
$n \ge 0$, a flat annual interest rate $i > -1$ (`interest`) with discount factor
$v = 1/(1+i)$, and for each date $k = 0, 1, \dots, n-1$ a stochastic matrix
$p(k) = (p_{jl}(k))_{j, l \in S}$ (`transition k`) of one-step transition probabilities: its
entries are real with $p_{jl}(k) \ge 0$, and its rows sum to $1$, $\sum_{l \in S} p_{jl}(k) = 1$
for every $j \in S$. A contract makes two kinds of payments, all real numbers:

* a payment $a_j(k) = b_j(k) - \pi_j(k)$ at date $k \in \{0, \dots, n\}$ if it is in state $j$
  at date $k$, where $b_j(k)$ is the benefit (`benefit k j`) and $\pi_j(k) \ge 0$ the premium
  (`premium k j`);
* a payment $a_{jl}(k)$ at date $k \in \{1, \dots, n\}$ if it was in state $j$ at date $k - 1$
  and is in state $l$ at date $k$ (`transitionPayment (k - 1) j l`), with $a_{jj}(k) = 0$: there
  is no payment without a change of state.

No payment is made after date $n$.

Source: as defined on the repository page
[State-wise actuarial reserve in a discrete-time Markov chain model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/actuarial-mathematics/multiple-state-models/state-wise-reserve-in-a-markov-chain-model.md),
which credits [W. Hürlimann, *Biometric Solvency Risk for Portfolios of General Life
Contracts (II) The Markov Chain Approach* (Section 3, pp. 6–7; Section 7.2,
pp. 21–22)][hurlimann2012biometric] (not read; unverified). -/
structure MarkovChainContract (M n : ℕ) where
  /-- The flat annual interest rate $i$. -/
  interest : ℝ
  /-- The interest rate exceeds $-1$, so the discount factor $1/(1+i)$ is defined. -/
  neg_one_lt_interest : -1 < interest
  /-- The stochastic matrix $p(k)$ of the transitions from date $k$ to date $k + 1$. -/
  transition : Fin n → StochasticMatrix M
  /-- The benefit $b_j(k)$ paid at date $k$ in state $j$. -/
  benefit : Fin (n + 1) → Fin (M + 1) → ℝ
  /-- The premium $\pi_j(k)$ received at date $k$ in state $j$. -/
  premium : Fin (n + 1) → Fin (M + 1) → ℝ
  /-- Premiums are nonnegative. -/
  premium_nonneg : ∀ k j, 0 ≤ premium k j
  /-- The payment $a_{jl}(k + 1)$ at date $k + 1$ on a move from $j$ at date $k$ to $l$. -/
  transitionPayment : Fin n → Fin (M + 1) → Fin (M + 1) → ℝ
  /-- There is no transition payment without a change of state. -/
  transitionPayment_self : ∀ k j, transitionPayment k j j = 0

namespace MarkovChainContract

variable {M n : ℕ} (c : MarkovChainContract M n)

-- The probability of the path `x` of the chain started at date `τ`: the product of the one-step
-- transition probabilities from date `τ + m` to date `τ + m + 1`.
private def pathProbability (τ : Fin (n + 1)) (x : Fin (n - τ + 1) → Fin (M + 1)) : ℝ :=
  ∏ m : Fin (n - τ), (c.transition ⟨τ + m, by omega⟩).prob (x m.castSucc) (x m.succ)

-- The cash flow `C_{τ+m}` of the year starting at date `τ + m` along the path `x`, valued at
-- that date; the year starting at date `n` has no transition.
private def cashFlow (τ : Fin (n + 1)) (x : Fin (n - τ + 1) → Fin (M + 1))
    (m : Fin (n - τ + 1)) : ℝ :=
  c.benefit ⟨τ + m, by omega⟩ (x m) - c.premium ⟨τ + m, by omega⟩ (x m) +
    if h : (m : ℕ) < n - τ then
      (1 + c.interest)⁻¹ * c.transitionPayment ⟨τ + m, by omega⟩ (x m) (x ⟨m + 1, by omega⟩)
    else 0

-- The time-`τ` prospective loss along the path `x`.
private def prospectiveLoss (τ : Fin (n + 1)) (x : Fin (n - τ + 1) → Fin (M + 1)) : ℝ :=
  ∑ m : Fin (n - τ + 1), (1 + c.interest)⁻¹ ^ (m : ℕ) * c.cashFlow τ x m

/-- **State-wise actuarial reserve in a discrete-time Markov chain model.** Let $c$ be a
discrete-time Markov chain model of a life contract (`MarkovChainContract M n`): the finite
nonempty set of states $S = \{0, 1, \dots, M\}$, an integer horizon $n \ge 0$, a flat annual
interest rate $i > -1$ with discount factor $v = 1/(1+i)$, for each date $k = 0, \dots, n - 1$ a
stochastic matrix $p(k) = (p_{jl}(k))_{j, l \in S}$ of one-step transition probabilities (real
entries $p_{jl}(k) \ge 0$, with $\sum_{l \in S} p_{jl}(k) = 1$ for every $j \in S$), real
payments $a_j(k) = b_j(k) - \pi_j(k)$ at dates $k \in \{0, \dots, n\}$ in state $j$, with benefits
$b_j(k)$ and premiums $\pi_j(k) \ge 0$, and real payments $a_{jl}(k)$ at dates
$k \in \{1, \dots, n\}$ on a move from state $j$ at date $k - 1$ to state $l$ at date $k$, with
$a_{jj}(k) = 0$; no payment is made after date $n$.

For a start date $\tau \in \{0, \dots, n\}$ and a start state $s \in S$, the chain started in $s$
at $\tau$ is the random path $(X_\tau, X_{\tau+1}, \dots, X_n)$ in $S$ with $X_\tau = s$ and

$$\mathbb P(X_{\tau+1} = j_{\tau+1}, \dots, X_n = j_n) = \prod_{k=\tau}^{n-1} p_{j_k j_{k+1}}(k),
\qquad j_\tau = s,$$

for all $j_{\tau+1}, \dots, j_n \in S$; for $\tau = n$ the path is the single state $s$. The cash
flow of the year $[k, k+1]$, valued at date $k$, is $C_k = a_{X_k}(k) + v\, a_{X_k X_{k+1}}(k+1)$
for $\tau \le k \le n - 1$ and $C_n = a_{X_n}(n)$; the time-$\tau$ prospective loss is
$L_\tau = \sum_{k=\tau}^{n} v^{k-\tau} C_k$, which is $a_s(n)$ when $\tau = n$. The state-$s$
time-$\tau$ actuarial reserve `c.stateReserve τ s` is the expectation
$V_\tau^s = \mathbb E[L_\tau]$, the finite sum over the paths of $L_\tau$ weighted by the
probabilities above.

Source: as defined on the repository page
[State-wise actuarial reserve in a discrete-time Markov chain model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/actuarial-mathematics/multiple-state-models/state-wise-reserve-in-a-markov-chain-model.md),
which credits [W. Hürlimann, *Biometric Solvency Risk for Portfolios of General Life
Contracts (II) The Markov Chain Approach* (Section 3, pp. 6–7; Section 7.2,
pp. 21–22)][hurlimann2012biometric] (not read; unverified). -/
def stateReserve (τ : Fin (n + 1)) (s : Fin (M + 1)) : ℝ :=
  ∑ y : Fin (n - τ) → Fin (M + 1),
    c.pathProbability τ (Fin.cons s y) * c.prospectiveLoss τ (Fin.cons s y)

/-- **The state-wise reserve as an explicit sum over paths.** Let $c$ be a discrete-time Markov
chain model of a life contract (`MarkovChainContract M n`): states $S = \{0, 1, \dots, M\}$, a
horizon $n$, an interest rate $i > -1$ with discount factor $v = 1/(1+i)$, stochastic matrices
$p(k) = (p_{jl}(k))_{j, l \in S}$ for the dates $k = 0, \dots, n - 1$, benefits $b_j(k)$ and
premiums $\pi_j(k)$ at the dates $k = 0, \dots, n$ in state $j$, and transition payments
$a_{jl}(k)$ at the dates $k = 1, \dots, n$ on a move from state $j$ at date $k - 1$ to state $l$
at date $k$. Let $\tau \in \{0, \dots, n\}$ be a start date and $s \in S$ a start state, and put
$j_\tau = s$. Then the state-$s$ time-$\tau$ actuarial reserve $V_\tau^s$ (`c.stateReserve τ s`)
is

$$V_\tau^s = \sum_{j_{\tau+1}, \dots, j_n \in S} \Bigl(\prod_{k=\tau}^{n-1} p_{j_k j_{k+1}}(k)\Bigr)
\sum_{k=\tau}^{n} v^{k-\tau} \bigl(b_{j_k}(k) - \pi_{j_k}(k) + [k < n]\, v\,
a_{j_k j_{k+1}}(k+1)\bigr),$$

where $[k < n]$ is $1$ when $k < n$ and $0$ when $k = n$. For $\tau = n$ the outer sum has the
single term of the path $(s)$, and its empty product is $1$. In the Lean statement the states
$j_{\tau+1}, \dots, j_n$ form a function `y` on `Fin (n - τ)`, the path is `Fin.cons s y`, and
the date $k$ is $\tau + m$ for `m : Fin (n - τ + 1)`.

Source: derived here. -/
theorem stateReserve_eq (τ : Fin (n + 1)) (s : Fin (M + 1)) :
    c.stateReserve τ s = ∑ y : Fin (n - τ) → Fin (M + 1),
      (∏ m : Fin (n - τ), (c.transition ⟨τ + m, by omega⟩).prob
          ((Fin.cons s y : Fin (n - τ + 1) → Fin (M + 1)) m.castSucc)
          ((Fin.cons s y : Fin (n - τ + 1) → Fin (M + 1)) m.succ)) *
        ∑ m : Fin (n - τ + 1), (1 + c.interest)⁻¹ ^ (m : ℕ) *
          (c.benefit ⟨τ + m, by omega⟩ ((Fin.cons s y : Fin (n - τ + 1) → Fin (M + 1)) m) -
            c.premium ⟨τ + m, by omega⟩ ((Fin.cons s y : Fin (n - τ + 1) → Fin (M + 1)) m) +
            if h : (m : ℕ) < n - τ then
              (1 + c.interest)⁻¹ * c.transitionPayment ⟨τ + m, by omega⟩
                ((Fin.cons s y : Fin (n - τ + 1) → Fin (M + 1)) m)
                ((Fin.cons s y : Fin (n - τ + 1) → Fin (M + 1)) ⟨m + 1, by omega⟩)
            else 0) := by
  simp only [stateReserve, pathProbability, prospectiveLoss, cashFlow]

end MarkovChainContract

end Domains.Economics.Actuarial
