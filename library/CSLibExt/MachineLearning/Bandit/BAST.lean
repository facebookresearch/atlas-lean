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
# BAST, the bandit algorithm for smooth trees

BAST, the bandit algorithm for smooth trees, is the bandit tree search on the binary tree of depth
$D$ whose bound of a leaf $i$ visited $n_i \ge 1$ times is $B_i = X_{i,n_i} + c_{n_i}$, and whose
bound of a node $i$ of depth $d < D$ visited $n_i \ge 1$ times, with children $i_1$ and $i_2$, is

$$B_i = \min\big\{\max(B_{i_1}, B_{i_2}),\ X_{i,n_i} + \delta_d + c_{n_i}\big\},$$

with $D \ge 1$, $0 < \beta < 1$, $N = 2^{D+1} - 1$, positive smoothness coefficients
$\delta_0, \dots, \delta_{D-1}$ and $c_n = \sqrt{\log(2N n(n+1)/\beta)/(2n)}$. An unvisited node has
the bound $+\infty$, so the bound of a visited node is finite: the second term of the minimum is.

**Setting.** The tree, the visit counts $n_i$, the empirical means $X_{i,n_i}$ and bandit tree
search, with the bound $+\infty$ for an unvisited node, are those of `TreeSearch`, with $K = 2$. The
definitions take any $D$, $\beta$ and $\delta$; the algorithm is meant for $D \ge 1$,
$0 < \beta < 1$ and positive $\delta_d$.

* `bastRadius`, `childNode`: the confidence term $c_n$ and the two children of a node.
* `bastValue`, `bastBound`, `IsBAST`: the bounds in $\mathbb{R} \cup \{+\infty\}$, their real
  values, and the policies of BAST.
* `isChild_childNode`, `eq_childNode_of_isChild`: the children of a node are its two child nodes.
* `treeBound_bastBound`, `treeBound_bastBound_of_lt`, `treeBound_bastBound_leaf`: the bounds that
  bandit tree search uses are those of the display above.

## References

* P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on Uncertainty in
  Artificial Intelligence (UAI 2007), Section 5, the bound (7) and its confidence term, in
  substance.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.TreeSearch

open Node

variable {D : ℕ}

/-- **The confidence term of BAST.** For $D \ge 0$, a real $\beta$ and $n \ge 0$,
$c_n = \sqrt{\log(2N n(n+1)/\beta)/(2n)}$ with $N = 2^{D+1} - 1$, the number of nodes of the binary
tree of depth $D$. Lean's conventions make it $0$ at $n = 0$, and $0$ when the logarithm is
negative; for $0 < \beta < 1$ and $n \ge 1$ the logarithm is positive.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 5, in substance. Introduced here, as
notation: this definition. -/
noncomputable def bastRadius (D : ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  √(Real.log (2 * (2 ^ (D + 1) - 1) * (n * (n + 1)) / β) / (2 * n))

/-- **The children of a node of the binary tree.** For a node $(d, p)$ of depth $d < D$ of the
binary tree of depth $D$ and $b \in \{0, 1\}$, the node $(d + 1, 2p + b)$.

Source: introduced here, as notation: this definition. -/
def childNode (v : Node 2 D) (hd : (v.1 : ℕ) < D) (b : Fin 2) : Node 2 D :=
  ⟨⟨v.1 + 1, by omega⟩, ⟨2 * v.2 + b, by
    have h1 := v.2.isLt
    have h2 := b.isLt
    rw [pow_succ]
    omega⟩⟩

/-- **The bounds of BAST.** For $D \ge 0$, a real $\beta$, reals $\delta_d$, a history $h$ of the
bandit whose arms are the leaves of the binary tree of depth $D$, and a node $i$ visited $n_i$ times
in $h$: $+\infty$ if $n_i = 0$; $X_{i,n_i} + c_{n_i}$ if $i$ is a leaf; and
$\min\{\max(B_{i_1}, B_{i_2}), X_{i,n_i} + \delta_d + c_{n_i}\}$ if $i$ has depth $d < D$ and
children $i_1$, $i_2$. It is defined from the leaves upward.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 5, in substance. Introduced here, as
notation: this definition. -/
noncomputable def bastValue (D : ℕ) (β : ℝ) (δ : ℕ → ℝ) {t : ℕ} (h : History (2 ^ D) t)
    (v : Node 2 D) : WithTop ℝ :=
  if visitCount v h = 0 then ⊤
  else if hd : (v.1 : ℕ) < D then
    min (max (bastValue D β δ h (childNode v hd 0)) (bastValue D β δ h (childNode v hd 1)))
      ↑(nodeMean h (visitCount v h) v + δ v.1 + bastRadius D β (visitCount v h))
  else ↑(nodeMean h (visitCount v h) v + bastRadius D β (visitCount v h))
termination_by D - v.1
decreasing_by all_goals simp only [childNode]; omega

/-- **The real bounds of BAST.** The bound of BAST at a node as a real number, read as $0$ for
$+\infty$, which happens only at unvisited nodes; bandit tree search gives those nodes the bound
$+\infty$ again.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 5, in substance. Introduced here, as
notation: this definition. -/
noncomputable def bastBound (D : ℕ) (β : ℝ) (δ : ℕ → ℝ) (t : ℕ) (h : History (2 ^ D) t)
    (v : Node 2 D) : ℝ :=
  WithTop.untopD 0 (bastValue D β δ h v)

/-- **BAST.** For $D \ge 0$, a real $\beta$ and reals $\delta_d$, a policy is BAST when it is a
bandit tree search on the binary tree of depth $D$ with the bounds of BAST at the visited nodes:
every trajectory moves from each internal node to a child of largest bound, with ties broken in any
way.

Source: P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, Conference on
Uncertainty in Artificial Intelligence (UAI 2007), Section 5, in substance. Introduced here, as
notation: this definition. -/
def IsBAST (D : ℕ) (β : ℝ) (δ : ℕ → ℝ) (π : Policy (2 ^ D)) : Prop :=
  IsBanditTreeSearch (bastBound D β δ) π

/-- **For a node of depth $d < D$ of the binary tree of depth $D$, both child nodes are children of
it.**

Source: derived here. -/
theorem isChild_childNode (v : Node 2 D) (hd : (v.1 : ℕ) < D) (b : Fin 2) :
    IsChild (childNode v hd b) v := by
  refine ⟨rfl, ?_⟩
  simp only [childNode]
  omega

/-- **For $D \ge 0$, a real $\beta$, reals $\delta_d$ and a history, the bound that bandit tree
search uses at each node, $+\infty$ at an unvisited node and the real bound at a visited one, is the
bound of BAST in $\mathbb{R} \cup \{+\infty\}$.** The bound of BAST is $+\infty$ at an unvisited
node and finite at a visited one.

Source: derived here. -/
theorem treeBound_bastBound (β : ℝ) (δ : ℕ → ℝ) {t : ℕ} (h : History (2 ^ D) t)
    (v : Node 2 D) : treeBound (bastBound D β δ) h v = bastValue D β δ h v := by
  unfold treeBound bastBound
  by_cases h0 : visitCount v h = 0
  · rw [ite_eq_left h0, bastValue, ite_eq_left h0]
  · rw [ite_eq_right h0]
    have hne : bastValue D β δ h v ≠ ⊤ := by
      rw [bastValue, ite_eq_right h0]
      split
      · exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
      · exact WithTop.coe_ne_top
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hy, WithTop.untopD_coe]

/-- **For a node of depth $d < D$ of the binary tree of depth $D$, every child is one of its two
child nodes.**

Source: derived here. -/
theorem eq_childNode_of_isChild {v c : Node 2 D} (hd : (v.1 : ℕ) < D) (hc : IsChild c v) :
    c = childNode v hd 0 ∨ c = childNode v hd 1 := by
  obtain ⟨h1, h2⟩ := hc
  -- a node with the depth and the index of a child is that child
  have key : ∀ b : Fin 2, (c.2 : ℕ) = 2 * v.2 + b → c = childNode v hd b := by
    intro b hb
    refine Sigma.ext (Fin.ext (by simp [childNode, h1])) ((Fin.heq_ext_iff (by
      simp [childNode, h1])).2 (by simp [childNode, hb]))
  rcases Nat.mod_two_eq_zero_or_one c.2 with h | h
  · exact Or.inl (key 0 (by simp; omega))
  · exact Or.inr (key 1 (by simp; omega))

/-- **For $D \ge 0$, a real $\beta$, reals $\delta_d$, a history and a visited node $i$ of depth
$d < D$, the bound of $i$ is $\min\{\max(B_{i_1}, B_{i_2}), X_{i,n_i} + \delta_d + c_{n_i}\}$, with
$B_{i_1}, B_{i_2}$ the bounds of its children, $X_{i,n_i}$ its empirical mean,
$c_n = \sqrt{\log(2N n(n+1)/\beta)/(2n)}$ and $N = 2^{D+1} - 1$.**

Source: derived here. -/
theorem treeBound_bastBound_of_lt (β : ℝ) (δ : ℕ → ℝ) {t : ℕ} (h : History (2 ^ D) t)
    {v : Node 2 D} (hv : visitCount v h ≠ 0) (hd : (v.1 : ℕ) < D) :
    treeBound (bastBound D β δ) h v =
      min (max (treeBound (bastBound D β δ) h (childNode v hd 0))
          (treeBound (bastBound D β δ) h (childNode v hd 1)))
        ↑(nodeMean h (visitCount v h) v + δ v.1 + bastRadius D β (visitCount v h)) := by
  simp only [treeBound_bastBound]
  rw [bastValue, ite_eq_right hv, dite_eq_left hd]

/-- **For $D \ge 0$, a real $\beta$, reals $\delta_d$, a history and a visited leaf $j$, the bound
of $j$ is $X_{j,n_j} + c_{n_j}$, with $X_{j,n_j}$ its empirical mean,
$c_n = \sqrt{\log(2N n(n+1)/\beta)/(2n)}$ and $N = 2^{D+1} - 1$.**

Source: derived here. -/
theorem treeBound_bastBound_leaf (β : ℝ) (δ : ℕ → ℝ) {t : ℕ} (h : History (2 ^ D) t)
    {j : Fin (2 ^ D)} (hj : visitCount (leaf j) h ≠ 0) :
    treeBound (bastBound D β δ) h (leaf j) =
      ↑(nodeMean h (visitCount (leaf j) h) (leaf j) + bastRadius D β (visitCount (leaf j) h)) := by
  rw [treeBound_bastBound, bastValue, ite_eq_right hj, dite_eq_right (by simp [leaf])]

end Cslib.MachineLearning.Bandit.TreeSearch
