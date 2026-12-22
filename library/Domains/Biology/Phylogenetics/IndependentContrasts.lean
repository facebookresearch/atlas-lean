/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Brownian motion on a tree and Felsenstein's independent contrasts

A continuous character evolves along the branches of a rooted binary tree with branch lengths
(`Cslib.Bioinformatics.Phylogenetics.BranchLengthTree`) by independent Brownian motions with
rate $\sigma^2$: the branch of length $a$ from a node to a child adds to the value at the node an
independent normal increment with mean $0$ and variance $\sigma^2 a$. Felsenstein's pruning
algorithm computes from the leaf values one standardized contrast per internal node.

This module defines the law of the leaf values and the pruning recursion. The leaves are numbered
from left to right: at every internal node, the leaves below its left child come first.

## Main definitions

* `leafCount`, `internalCount`: the numbers of leaves and of internal nodes of a tree.
* `centeredLeafLaw`: the law of the leaf values minus the value at the root.
* `extraLength`, `rootEstimate`, `contrasts`: Felsenstein's pruning recursion.

## References

* J. Felsenstein, *Phylogenies and the comparative method*, Amer. Nat. 125 (1985), 1–15,
  https://doi.org/10.1086/284325.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Domains.Biology.Phylogenetics.IndependentContrasts

open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)

variable {Lf : Type*}

/-- **Number of leaves.** The number $n(T)$ of leaves of a rooted binary tree $T$ with branch
lengths: $n(T) = 1$ when $T$ is a single leaf, and $n(T) = n(T_1) + n(T_2)$ when the root of $T$
has a left subtree $T_1$ and a right subtree $T_2$. -/
def leafCount : BranchLengthTree Lf → ℕ
  | .leaf _ => 1
  | .node _ l _ r => leafCount l + leafCount r

/-- **Number of internal nodes.** The number $m(T)$ of internal nodes of a rooted binary tree $T$
with branch lengths: $m(T) = 0$ when $T$ is a single leaf, and $m(T) = m(T_1) + m(T_2) + 1$ when
the root of $T$ has a left subtree $T_1$ and a right subtree $T_2$. -/
def internalCount : BranchLengthTree Lf → ℕ
  | .leaf _ => 0
  | .node _ l _ r => internalCount l + internalCount r + 1

/-- **Brownian motion on a tree, centered at the root.** Fix a rate $\sigma^2 \ge 0$. For a rooted
binary tree $T$ with $n$ leaves and real branch lengths, the measure $P_T$ on $\mathbb R^n$ has
one coordinate per leaf of $T$, the leaves being numbered from left to right (at every internal
node, the leaves below its left child come first), and is defined recursively. When $T$ is a
single leaf, $P_T$ is the point mass at $0$. When the root of $T$ has a left subtree $T_1$ with
$n_1$ leaves on a branch of length $a$ and a right subtree $T_2$ with $n_2$ leaves on a branch of
length $b$, $P_T$ is the joint law of

$$(Z_1 + Y_1, \dots, Z_1 + Y_{n_1}, Z_2 + W_1, \dots, Z_2 + W_{n_2}),$$

where $Z_1$, $Y = (Y_1, \dots, Y_{n_1})$, $Z_2$ and $W = (W_1, \dots, W_{n_2})$ are independent,
$Z_1$ and $Z_2$ are normal with mean $0$ and variances $\sigma^2 \max(a, 0)$ and
$\sigma^2 \max(b, 0)$, $Y$ has law $P_{T_1}$ and $W$ has law $P_{T_2}$. A normal law with
variance $0$ is the point mass at its mean.

Source: the model of J. Felsenstein, *Phylogenies and the comparative method*, Amer. Nat. 125
(1985), 1–15, p. 8, https://doi.org/10.1086/284325, in which the character undergoes Brownian
motion independently along each lineage, so that its change along a branch of length $v$ is
normal with mean $0$ and variance the rate times $v$. The recursion above builds this
model one branch at a time. Centering the law at the value at the root, numbering the leaves
from left to right and reading a negative length as $0$ are conventions of this formalization. -/
noncomputable def centeredLeafLaw (σ2 : ℝ≥0) :
    (T : BranchLengthTree Lf) → Measure (Fin (leafCount T) → ℝ)
  | .leaf _ => Measure.dirac 0
  | .node a l b r =>
      (((gaussianReal 0 (σ2 * a.toNNReal)).prod (centeredLeafLaw σ2 l)).prod
        ((gaussianReal 0 (σ2 * b.toNNReal)).prod (centeredLeafLaw σ2 r))).map
        fun p => Fin.append (fun i => p.1.1 + p.1.2 i) (fun i => p.2.1 + p.2.2 i)

/-- **Felsenstein's lengthening of the branch above a subtree.** For a rooted binary tree $T$ with
real branch lengths, the number $\delta(T)$ is defined recursively: $\delta(T) = 0$ when $T$ is a
single leaf and, when the root of $T$ has a left subtree $T_1$ on a branch of length $a$ and a
right subtree $T_2$ on a branch of length $b$,

$$\delta(T) = \frac{v_1 v_2}{v_1 + v_2}, \qquad v_1 = a + \delta(T_1), \qquad
v_2 = b + \delta(T_2),$$

where a quotient with denominator $0$ is read as $0$.

Source: step (4) of the algorithm on p. 10 of J. Felsenstein, *Phylogenies and the comparative
method*, Amer. Nat. 125 (1985), 1–15, https://doi.org/10.1086/284325: once two adjacent tips on
branches of lengths $v_1$ and $v_2$ are pruned, the branch leading to their common ancestor is
made longer by $v_1 v_2 / (v_1 + v_2)$. The algorithm lengthens no branch that ends at a leaf,
hence $\delta(T) = 0$ for a single leaf. Reading a quotient by $0$ as $0$ is a convention of this
formalization. -/
noncomputable def extraLength : BranchLengthTree Lf → ℝ
  | .leaf _ => 0
  | .node a l b r =>
      (a + extraLength l) * (b + extraLength r) / (a + extraLength l + (b + extraLength r))

/-- **Felsenstein's estimate of the value at the root.** For a rooted binary tree $T$ with $n$
leaves and real branch lengths, and values $x \in \mathbb R^n$ at its leaves numbered from left
to right (at every internal node, the leaves below its left child come first), the number
$\hat X(T, x)$ is defined recursively. When $T$ is a single leaf, $\hat X(T, x) = x_1$. When the
root of $T$ has a left subtree $T_1$ with $n_1$ leaves on a branch of length $a$ and a right
subtree $T_2$ on a branch of length $b$, write $x = (x', x'')$ with $x' \in \mathbb R^{n_1}$ the
values at the leaves of $T_1$ and $x''$ the values at the leaves of $T_2$; then

$$\hat X(T, x) = \frac{v_2 \hat X(T_1, x') + v_1 \hat X(T_2, x'')}{v_1 + v_2}, \qquad
v_1 = a + \delta(T_1), \qquad v_2 = b + \delta(T_2).$$

Here $\delta$ is Felsenstein's lengthening of the branch above a subtree: $\delta(S) = 0$ when
$S$ is a single leaf, and $\delta(S) = u_1 u_2 / (u_1 + u_2)$ with $u_1 = c + \delta(S_1)$ and
$u_2 = d + \delta(S_2)$ when the root of $S$ has a left subtree $S_1$ on a branch of length $c$
and a right subtree $S_2$ on a branch of length $d$. A quotient with denominator $0$ is read
as $0$.

Source: step (3) and equation (3) on p. 10 of J. Felsenstein, *Phylogenies and the comparative
method*, Amer. Nat. 125 (1985), 1–15, https://doi.org/10.1086/284325, where the common ancestor
of two pruned tips is given the average of their values with weights $1/v_1$ and $1/v_2$, the
branch lengths after the lengthening of step (4). For positive $v_1$ and $v_2$ this average is
the quotient above, the form that Table 1 on p. 11 uses. Reading a quotient by $0$ as $0$ is a
convention of this formalization. -/
noncomputable def rootEstimate : (T : BranchLengthTree Lf) → (Fin (leafCount T) → ℝ) → ℝ
  | .leaf _, x => x ⟨0, Nat.zero_lt_one⟩
  | .node a l b r, x =>
      let x₁ : Fin (leafCount l) → ℝ := fun i => x (Fin.castAdd (leafCount r) i)
      let x₂ : Fin (leafCount r) → ℝ := fun i => x (Fin.natAdd (leafCount l) i)
      let v₁ := a + extraLength l
      let v₂ := b + extraLength r
      (v₂ * rootEstimate l x₁ + v₁ * rootEstimate r x₂) / (v₁ + v₂)

/-- **Felsenstein's standardized contrasts.** For a rooted binary tree $T$ with $n$ leaves and
real branch lengths, and values $x \in \mathbb R^n$ at its leaves numbered from left to right (at
every internal node, the leaves below its left child come first), the vector $C(T, x)$ has one
coordinate per internal node of $T$ and is defined recursively. When $T$ is a single leaf,
$C(T, x)$ is the empty vector. When the root of $T$ has a left subtree $T_1$ on a branch of
length $a$ and a right subtree $T_2$ on a branch of length $b$, and $x = (x', x'')$ splits the
values between the leaves of $T_1$ and those of $T_2$, the vector $C(T, x)$ lists the coordinates
of $C(T_1, x')$, then those of $C(T_2, x'')$, then the contrast of the root,

$$\frac{\hat X(T_1, x') - \hat X(T_2, x'')}{\sqrt{v_1 + v_2}}, \qquad v_1 = a + \delta(T_1),
\qquad v_2 = b + \delta(T_2).$$

Here $\delta$ is Felsenstein's lengthening of the branch above a subtree and $\hat X$ his
estimate of the value at the root of a subtree. For a single leaf $S$ with value $y$,
$\delta(S) = 0$ and $\hat X(S, y) = y$. When the root of $S$ has a left subtree $S_1$ on a branch
of length $c$ and a right subtree $S_2$ on a branch of length $d$, and $y = (y', y'')$ splits the
values between the leaves of $S_1$ and those of $S_2$, put $u_1 = c + \delta(S_1)$ and
$u_2 = d + \delta(S_2)$; then

$$\delta(S) = \frac{u_1 u_2}{u_1 + u_2}, \qquad
\hat X(S, y) = \frac{u_2 \hat X(S_1, y') + u_1 \hat X(S_2, y'')}{u_1 + u_2}.$$

A quotient with denominator $0$ is read as $0$, and so is the square root of a negative number.

Source: steps (1)–(4) on p. 10 of J. Felsenstein, *Phylogenies and the comparative method*,
Amer. Nat. 125 (1985), 1–15, https://doi.org/10.1086/284325. Step (2) takes the difference of
the values at two adjacent tips, whose variance is proportional to $v_1 + v_2$, and the paragraph
after step (4) divides each contrast by the square root of the variance, which Table 1 on p. 11
writes as the sum $v_1 + v_2$ for each contrast of a tree with five leaves. The paper leaves free
which of the two tips comes first in a difference and in which order pairs of tips are pruned.
Taking the left subtree first, listing the coordinates in the order above, and reading a quotient
by $0$ and the square root of a negative number as $0$ are conventions of this formalization. -/
noncomputable def contrasts :
    (T : BranchLengthTree Lf) → (Fin (leafCount T) → ℝ) → Fin (internalCount T) → ℝ
  | .leaf _, _ => fun _ => 0
  | .node a l b r, x =>
      let x₁ : Fin (leafCount l) → ℝ := fun i => x (Fin.castAdd (leafCount r) i)
      let x₂ : Fin (leafCount r) → ℝ := fun i => x (Fin.natAdd (leafCount l) i)
      let v₁ := a + extraLength l
      let v₂ := b + extraLength r
      Fin.append (Fin.append (contrasts l x₁) (contrasts r x₂)) fun _ : Fin 1 =>
        (rootEstimate l x₁ - rootEstimate r x₂) / Real.sqrt (v₁ + v₂)

end Domains.Biology.Phylogenetics.IndependentContrasts
