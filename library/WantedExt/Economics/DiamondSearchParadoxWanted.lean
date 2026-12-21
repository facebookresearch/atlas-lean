/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

/-!
# Diamond's search paradox

This module fixes the sequential consumer search model with a cost per price quote, recall and
passive beliefs, and states Diamond's paradox.
-/

set_option autoImplicit false

namespace WantedExt.Economics.DiamondSearchParadoxWanted

-- Belief update after a quote. Consumers know the equilibrium prices as a multiset but not which
-- firm charges which. Their beliefs are the list $R$ of equilibrium prices not yet accounted for;
-- the remaining unvisited firms' quotes are believed to be draws without replacement from $R$.
-- After observing a quote $x$ that occurs in $R$, one copy of $x$ is removed; after an off-path
-- quote $x \notin R$, $R$ is kept (passive beliefs: the unvisited firms' quotes are then believed
-- to be the first draws without replacement from $R$). The update uses only the observed quote.
private noncomputable def updateBeliefs (R : List ℝ) (x : ℝ) : List ℝ :=
  if x ∈ R then R.erase x else R

-- Optimal search value. With $r$ unvisited firms, belief list $R$ and best recalled offer $b$,
-- the optimal value is the larger of the stopping value $\max\{v - b, 0\}$ and, if $r > 0$, the
-- value of paying $s$ for one more quote drawn uniformly without replacement from $R$, $-s +
-- \frac{1}{|R|} \sum_{i} W(r - 1, R \setminus R_i, \min\{b, R_i\})$.
private noncomputable def searchValue (s v : ℝ) : ℕ → List ℝ → ℝ → ℝ
  | 0, _, b => max (v - b) 0
  | r + 1, R, b =>
    max (max (v - b) 0)
      (-s + (∑ i : Fin R.length, searchValue s v r (R.eraseIdx i) (min b R[i])) /
        (R.length : ℝ))

-- Value of continuing to search. With $r \ge 1$ unvisited firms, belief list $R$ and best
-- recalled offer $b$, the expected value of paying $s$ for one more quote and then searching
-- optimally, $-s + \frac{1}{|R|} \sum_{i} W(r - 1, R \setminus R_i, \min\{b, R_i\})$.
private noncomputable def continueValue (s v : ℝ) (r : ℕ) (R : List ℝ) (b : ℝ) : ℝ :=
  -s + (∑ i : Fin R.length, searchValue s v (r - 1) (R.eraseIdx i) (min b R[i])) /
    (R.length : ℝ)

-- Purchase share at stopping. A consumer who stops with visited set $V$ and best recalled offer
-- $b$ buys if $b \le v$, from a visited firm charging $b$, splitting equally among such firms;
-- this is the share bought from firm $k$.
private noncomputable def buyShare {n : ℕ} (q : Fin n → ℝ) (v : ℝ) (k : Fin n) (V : Finset (Fin n))
    (b : ℝ) : ℝ :=
  if b ≤ v ∧ k ∈ V ∧ q k = b then 1 / ((V.filter fun j => q j = b).card : ℝ) else 0

-- Purchase probability from firm $k$ under optimal sequential search. At actual prices $q$, a
-- consumer with visited set $V$, best recalled offer $b$ and belief list $R$ decides from
-- observables only: the number of unvisited firms, $b$ and $R$, which depends only on the quotes
-- seen (so a firm's deviation does not change what consumers expect of the other firms). The
-- consumer stops when no firm is unvisited or stopping is at least as good as continuing (ties
-- broken toward stopping); otherwise the next firm is a uniformly random unvisited firm $j$, and
-- the beliefs are updated with its quote $q_j$.
private noncomputable def purchaseShare {n : ℕ} (q : Fin n → ℝ) (s v : ℝ) (k : Fin n) :
    ℕ → Finset (Fin n) → ℝ → List ℝ → ℝ
  | 0, V, b, _ => buyShare q v k V b
  | m + 1, V, b, R =>
    if Finset.univ \ V = ∅ ∨
        continueValue s v (Finset.univ \ V).card R b ≤ max (v - b) 0 then
      buyShare q v k V b
    else
      (∑ j ∈ Finset.univ \ V,
          purchaseShare q s v k m (insert j V) (min b (q j)) (updateBeliefs R (q j))) /
        ((Finset.univ \ V).card : ℝ)

-- Sales of firm $k$. A unit mass of consumers each sample one of the $n$ firms uniformly at
-- random for free, start from the beliefs $p_1, \dots, p_n$ updated with that first quote, and
-- then search optimally with recall: $\mathrm{sales}_k = \frac{1}{n} \sum_j \Pr(\text{buy from }
-- k \mid \text{first sample } j)$.
private noncomputable def searchSales {n : ℕ} (p q : Fin n → ℝ) (s v : ℝ) (k : Fin n) : ℝ :=
  (∑ j, purchaseShare q s v k n {j} (q j) (updateBeliefs (List.ofFn p) (q j))) / (n : ℝ)

-- Search equilibrium. A price vector $p$ is an equilibrium with unit cost $c$ when no firm $k$
-- raises its profit $(x - c) \cdot \mathrm{sales}_k$ by charging any other price $x$, given
-- optimal consumer search under the equilibrium beliefs $p$.
private noncomputable def IsSearchEquilibrium {n : ℕ} (p : Fin n → ℝ) (s v c : ℝ) : Prop :=
  ∀ (k : Fin n) (x : ℝ),
    (x - c) * searchSales p (Function.update p k x) s v k ≤ (p k - c) * searchSales p p s v k

/-- **Diamond's paradox in sequential consumer search.**

Paul Belleflamme and Martin Peitz, Industrial Organization: Markets and Strategies, Cambridge
University Press, 2010 (Section 7.1.2, consumer search and the Diamond paradox;
not read; unverified) states that when every further price quote has a positive cost, the only
equilibrium has every firm charging the monopoly price, crediting Peter A. Diamond, *A model of
price adjustment*, Journal of Economic Theory 3(2), 1971,
https://doi.org/10.1016/0022-0531(71)90013-5 (not read; unverified). The statement to prove here:

There are $n \ge 1$ firms $k \in \{1, \dots, n\}$ selling a homogeneous good at unit cost $c$
to a unit mass of consumers who each value one unit at $v > c$; each further price quote costs
$s > 0$. Consumers know the equilibrium price vector $p = (p_1, \dots, p_n)$ only as a list of
prices; their beliefs are the list $B$ of equilibrium prices not yet accounted for. After
observing a quote $x$ that occurs in $B$ they remove one copy of $x$ from $B$, and after a quote
not in $B$ they keep $B$. With $m$ unvisited firms, beliefs $B$ and best recalled offer $b$, the
optimal search value $W(m, B, b)$ is $\max \{ v - b, 0 \}$ when $m = 0$, and for $m \ge 1$ is
the larger of $\max \{ v - b, 0 \}$ and
$-s + \frac{1}{|B|} \sum_{\ell} W(m - 1, B \setminus B_\ell, \min \{ b, B_\ell \})$, the sum
running over the positions $\ell$ of the list $B$ and $B \setminus B_\ell$ being $B$ with its
$\ell$-th entry removed; the value of continuing is the second expression. At actual prices
$q = (q_1, \dots, q_n)$, a consumer who stops with visited set $S$ and best recalled offer $b$
buys from firm $k$ with probability $1 / |\{ j \in S : q_j = b \}|$ if $b \le v$, $k \in S$ and
$q_k = b$, and with probability $0$ otherwise. The probability $\Pi_k(d, S, b, B)$ of buying
from firm $k$ with at most $d$ further steps is this stopping share when $d = 0$; for $d \ge 1$
it is the stopping share if every firm is visited or the value of continuing with $|N \setminus
S|$ unvisited firms is at most $\max \{ v - b, 0 \}$ (ties broken toward stopping), and
otherwise it is the average over the unvisited firms $j$ of
$\Pi_k(d - 1, S \cup \{ j \}, \min \{ b, q_j \}, B')$, where $B'$ is $B$ updated with the quote
$q_j$. Firm $k$'s sales at actual prices $q$ when consumers hold the equilibrium beliefs $p$ are
$\mathrm{sales}_k(p, q) = \frac{1}{n} \sum_j \Pi_k(n, \{ j \}, q_j, B_j)$, where $B_j$ is the
list $p_1, \dots, p_n$ updated with the free first quote $q_j$. The price vector $p$ is an
equilibrium when, for every firm $k$ and every price $x$, $(x - c) \, \mathrm{sales}_k(p, q) \le
(p_k - c) \, \mathrm{sales}_k(p, p)$, where $q$ is $p$ with $p_k$ replaced by $x$.

Then $p$ is an equilibrium if and only if $p_1 = \dots = p_n = v$. Moreover, if
$p_1 = \dots = p_n = v$, then a consumer whose free first quote comes from firm $j$ buys from
firm $j$ with probability one and from every other firm with probability zero (that is,
$\Pi_k(n, \{ j \}, p_j, B_j)$ is $1$ for $k = j$ and $0$ for $k \ne j$), and consumer surplus
$\sum_k \mathrm{sales}_k(p, p) (v - p_k)$ is zero.

Sources: Paul Belleflamme and Martin Peitz, Industrial Organization: Markets and Strategies,
Cambridge University Press, 2010, Section 7.1.2 (consumer search; the Diamond paradox) (not read;
unverified), crediting Peter A. Diamond, *A model of price adjustment*, Journal of Economic Theory
3(2), 1971, https://doi.org/10.1016/0022-0531(71)90013-5 (not read; unverified). -/
public theorem_wanted diamond_paradox {n : ℕ} (hn : 1 ≤ n) (c v s : ℝ)
    (hcv : c < v) (hs : 0 < s) (p : Fin n → ℝ) :
    (IsSearchEquilibrium p s v c ↔ ∀ k : Fin n, p k = v) ∧
      ((∀ k : Fin n, p k = v) →
        (∀ j k : Fin n, purchaseShare p s v k n {j} (p j) (updateBeliefs (List.ofFn p) (p j)) =
          if k = j then 1 else 0) ∧
        ∑ k, searchSales p p s v k * (v - p k) = 0)

end WantedExt.Economics.DiamondSearchParadoxWanted
