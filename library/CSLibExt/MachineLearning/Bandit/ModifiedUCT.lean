/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.TreeSearch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Modified UCT

Modified UCT is the bandit tree search on the binary tree of depth $D$ whose bound of a node $i$ of
depth $d$ visited $n_i \ge 1$ times is

$$B_i = X_{i,n_i} + (k_d + 1) \sqrt{\frac{\log(1/\beta_{n_i})}{2 n_i}} + \frac{k'_d}{n_i},$$

with $D \ge 1$, $0 < \beta < 1$, $N = 2^{D+1} - 1$, $\beta_n = \beta / (2N n(n+1))$,
$k_d = \frac{1 + \sqrt 2}{\sqrt 2}((1 + \sqrt 2)^{D-d} - 1)$ and $k'_d = (3^{D-d} - 1)/2$. At a
leaf, $k_D = k'_D = 0$, so the bound is the empirical mean plus
$\sqrt{\log(1/\beta_{n_i})/(2 n_i)}$. The bound of a node uses its own count only, not that of its
parent.

**Setting.** The tree, the visit counts $n_i$, the empirical means $X_{i,n_i}$ and bandit tree
search, with the bound $+\infty$ for an unvisited node, are those of `TreeSearch`, with $K = 2$. The
definitions take any $D$ and $\beta$; the algorithm is meant for $D \ge 1$ and $0 < \beta < 1$.

* `modifiedUCTLevel`, `modifiedUCTCoeff`, `modifiedUCTCoeff'`: $\beta_n$, $k_d$ and $k'_d$.
* `modifiedUCTBound`, `IsModifiedUCT`: the bound and the policies of modified UCT.
* `modifiedUCTCoeff_self`, `modifiedUCTCoeff'_self`, `modifiedUCTBound_leaf`: the coefficients
  vanish at a leaf, and the bound of a leaf.

## References

* P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on Uncertainty in
  Artificial Intelligence (UAI 2007), Section 3, the bound (4) and the coefficients (5), in
  substance.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.TreeSearch

open Node

/-- **The confidence levels of modified UCT.** For $D \ge 0$, a real $\beta$ and $n \ge 0$,
$\beta_n = \beta / (2N n(n+1))$ with $N = 2^{D+1} - 1$, the number of nodes of the binary tree of
depth $D$. It is $0$ at $n = 0$.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 3, in substance. Introduced here, as
notation: this definition. -/
noncomputable def modifiedUCTLevel (D : ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  β / (2 * (2 ^ (D + 1) - 1) * (n * (n + 1)))

/-- **The first depth coefficient of modified UCT.** For $D, d \ge 0$,
$k_d = \frac{1 + \sqrt 2}{\sqrt 2}((1 + \sqrt 2)^{D-d} - 1)$, with $D - d$ truncated at $0$.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 3, in substance. Introduced here, as
notation: this definition. -/
noncomputable def modifiedUCTCoeff (D d : ℕ) : ℝ := (1 + √2) / √2 * ((1 + √2) ^ (D - d) - 1)

/-- **The second depth coefficient of modified UCT.** For $D, d \ge 0$, $k'_d = (3^{D-d} - 1)/2$,
with $D - d$ truncated at $0$.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 3, in substance. Introduced here, as
notation: this definition. -/
noncomputable def modifiedUCTCoeff' (D d : ℕ) : ℝ := (3 ^ (D - d) - 1) / 2

/-- **The bound of modified UCT.** For $D \ge 0$, a real $\beta$, a history $h$ of $t$ rounds of the
bandit whose arms are the leaves of the binary tree of depth $D$, and a node $i$ of depth $d$
visited $n_i$ times in $h$,
$B_i = X_{i,n_i} + (k_d + 1)\sqrt{\log(1/\beta_{n_i})/(2 n_i)} + k'_d/n_i$, with $X_{i,n_i}$ the
empirical mean of the rewards of the rounds through $i$. Bandit tree search replaces it by $+\infty$
when $n_i = 0$. By Lean's conventions $x/0 = 0$ and $\log 0 = 0$ it is $0$ when $n_i = 0$, and a
negative number under the square root gives $0$; for $0 < \beta < 1$ and $n_i \ge 1$,
$\beta_{n_i} < 1$ and the square root is that of a positive number.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 3, in substance. Introduced here, as
notation: this definition. -/
noncomputable def modifiedUCTBound (D : ℕ) (β : ℝ) (t : ℕ) (h : History (2 ^ D) t)
    (v : Node 2 D) : ℝ :=
  nodeMean h (visitCount v h) v +
    (modifiedUCTCoeff D v.1 + 1) *
      √(Real.log (1 / modifiedUCTLevel D β (visitCount v h)) / (2 * visitCount v h)) +
    modifiedUCTCoeff' D v.1 / visitCount v h

/-- **Modified UCT.** For $D \ge 0$ and a real $\beta$, a policy is modified UCT when it is a bandit
tree search on the binary tree of depth $D$ whose bound of a node of depth $d$ visited $n \ge 1$
times is its empirical mean plus $(k_d + 1) \sqrt{\log(1/\beta_n)/(2n)} + k'_d/n$: every trajectory
moves from each internal node to a child of largest bound, the bound of an unvisited node being
$+\infty$, with ties broken in any way.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 3, in substance. Introduced here, as
notation: this definition. -/
def IsModifiedUCT (D : ℕ) (β : ℝ) (π : Policy (2 ^ D)) : Prop :=
  IsBanditTreeSearch (modifiedUCTBound D β) π

/-- **For every $D \ge 0$, $k_D = 0$.**

Source: derived here. -/
theorem modifiedUCTCoeff_self (D : ℕ) : modifiedUCTCoeff D D = 0 := by
  simp [modifiedUCTCoeff]

/-- **For every $D \ge 0$, $k'_D = 0$.**

Source: derived here. -/
theorem modifiedUCTCoeff'_self (D : ℕ) : modifiedUCTCoeff' D D = 0 := by
  simp [modifiedUCTCoeff']

/-- **For $D \ge 0$, a real $\beta$ and a history $h$, the bound of modified UCT at a leaf $j$
visited $n_j \ge 1$ times is $X_{j,n_j} + \sqrt{\log(1/\beta_{n_j})/(2 n_j)}$, with $X_{j,n_j}$ its
empirical mean, $\beta_n = \beta / (2N n(n+1))$ and $N = 2^{D+1} - 1$.**

Source: derived here. -/
theorem modifiedUCTBound_leaf (D : ℕ) (β : ℝ) {t : ℕ} (h : History (2 ^ D) t) (j : Fin (2 ^ D)) :
    modifiedUCTBound D β t h (leaf j) =
      nodeMean h (visitCount (leaf j) h) (leaf j) +
        √(Real.log (1 / modifiedUCTLevel D β (visitCount (leaf j) h)) /
          (2 * visitCount (leaf j) h)) := by
  simp [modifiedUCTBound, leaf, modifiedUCTCoeff_self, modifiedUCTCoeff'_self]

end Cslib.MachineLearning.Bandit.TreeSearch
