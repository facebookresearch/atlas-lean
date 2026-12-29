/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GraphTheory.CayleyReturn.Walk
public import MathlibExt.Probability.DirichletForm.SpectralGap
public import MathlibExt.Probability.RandomWalkFiniteGroup
public import MathlibExt.Probability.SymmetricGroupRandomWalkShared

/-!
# Comparison of simple random walks on two Cayley graphs of a finite group

Let `S₁` and `S₂` be two symmetric generating sets of a finite group with at least two elements,
both avoiding the identity; they are then nonempty. Writing each element of `S₂` as a word in `S₁`
bounds the Dirichlet form and the spectral gap of simple random walk with steps in `S₂` by an
explicit multiple of those of simple random walk with steps in `S₁`.

The walks multiply the current state on the right by a uniform element of the generating set. Their
Dirichlet forms and spectral gaps are those of `MathlibExt.Probability.DirichletForm` with respect
to the uniform probability on the group.

The definitions also apply to the group with one element, whose only such generating set is empty.
There is no walk in that case: `cayleyWalk` is the zero matrix, `cayleyDirichletEnergy` sends `f` to
`f(1)²`, and `cayleySpectralGap` is `0`, the infimum of the empty set. The comparison theorem
excludes this group.

## References

* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed.
  (§13.4)][levin2017markov]
* P. Diaconis and L. Saloff-Coste, *Comparison techniques for random walk on finite groups*,
  Ann. Probab. 21(4) (1993), 2131–2156 (not read; unverified)
-/

@[expose] public section

namespace WantedExt.GroupTheory.CayleyWalkComparison

open MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33
open MathlibExt.Probability.DirichletForm
open MathlibExt.Probability.RandomWalkFiniteGroup (uniform)
open MathlibExt.Probability.SymmetricGroupRandomWalkShared

universe u

variable {G : Type u} [Group G] [DecidableEq G]

/-- **Simple random walk on a regular Cayley graph.** Let $S$ be the generating set, with $d$
elements, of a $d$-regular Cayley graph on a group $G$. The matrix $P$ of the walk, with rows and
columns indexed by $G$, has $P(x, y) = 1/d$ if $x^{-1} y \in S$, and $P(x, y) = 0$ otherwise.

If $G$ has at least two elements, then $d \ge 1$ and $P$ is the transition matrix of simple random
walk: a step multiplies the current state on the right by a uniform element of $S$. If $G$ has one
element, then $S$ is empty, $d = 0$, and $P$ is the zero matrix, which is not a transition
matrix. -/
noncomputable def cayleyWalk {d : ℕ} (Γ : RegularCayleyGraph G d) : Matrix G G ℝ :=
  walkMatrix fun g => if g ∈ Γ.gen then (d : ℝ)⁻¹ else 0

/-- **Dirichlet form of simple random walk on a finite Cayley graph.** Let $S$ be the generating
set, with $d$ elements, of a $d$-regular Cayley graph on a finite group $G$, and let
$P(x, y) = 1/d$ if $x^{-1} y \in S$ and $P(x, y) = 0$ otherwise. For $f : G \to \mathbb{R}$, the
form of $P - I$ with respect to the uniform probability on $G$ is

$$\mathcal{E}_S(f, f) = \frac{1}{2 |G|} \sum_{x, y \in G} P(x, y) (f(x) - f(y))^2
  + \frac{1}{|G|} \sum_{x \in G} \Bigl(1 - \sum_{y \in G} P(x, y)\Bigr) f(x)^2 .$$

If $G$ has at least two elements, then $d \ge 1$, the rows of $P$ sum to $1$, and this is the
Dirichlet form of simple random walk,

$$\mathcal{E}_S(f, f) = \frac{1}{2 |G| d} \sum_{x \in G} \sum_{s \in S} (f(x) - f(xs))^2 .$$

If $G$ has one element, then $S$ is empty, $P = 0$, and $\mathcal{E}_S(f, f) = f(1)^2$. -/
noncomputable def cayleyDirichletEnergy [Fintype G] {d : ℕ} (Γ : RegularCayleyGraph G d)
    (f : G → ℝ) : ℝ :=
  form (uniform G) (cayleyWalk Γ - 1) f f

/-- **Spectral gap of simple random walk on a finite Cayley graph.** Let $S$ be the generating set
of a regular Cayley graph on a finite group $G$. If $G$ has at least two elements, the one-sided
spectral gap $\gamma(S)$ is the infimum of $\mathcal{E}_S(f, f) / \operatorname{Var}(f)$ over the
functions $f : G \to \mathbb{R}$ with $\operatorname{Var}(f) \ne 0$, where $\mathcal{E}_S$ is the
Dirichlet form of simple random walk and $\operatorname{Var}$ is the variance under the uniform
probability on $G$.

If $G$ has one element, then $S$ is empty and there is no walk. Every variance is then $0$, and
$\gamma(S) = 0$ by the convention that the infimum of the empty set is $0$. -/
noncomputable def cayleySpectralGap [Fintype G] {d : ℕ} (Γ : RegularCayleyGraph G d) : ℝ :=
  spectralGap (uniform G) (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (by simp [uniform, Fintype.card_ne_zero]) (cayleyWalk Γ)

/-- **Choice of words for one generating set in another.** Let $S_1$ and $S_2$ be the generating
sets of two regular Cayley graphs on a group $G$. A function that assigns a finite list of elements
of $G$ to every element of $G$ is a choice of words when, for every $y \in S_2$, the letters of the
list of $y$ lie in $S_1$ and their product, in the order of the list, is $y$. The lists of elements
outside $S_2$ are arbitrary. Since $1 \notin S_2$, the list of $y \in S_2$ is not empty. -/
def IsWordChoice {d₁ d₂ : ℕ} (Γ₁ : RegularCayleyGraph G d₁) (Γ₂ : RegularCayleyGraph G d₂)
    (word : G → List G) : Prop :=
  ∀ y ∈ Γ₂.gen, (∀ x ∈ word y, x ∈ Γ₁.gen) ∧ (word y).prod = y

/-- **Comparison constant of a choice of words.** Let $S_1$ and $S_2$ be the generating sets, with
$d_1$ and $d_2$ elements, of two regular Cayley graphs on a group, and let a list of group elements
be given for every element. Writing $|y|$ for the length of the list of $y$ and $N(x, y)$ for the
number of times $x$ occurs in it, the comparison constant is

$$A = \max_{x \in S_1} \frac{d_1}{d_2} \sum_{y \in S_2} |y| \, N(x, y) .$$

It is written as a supremum over the finite set $S_1$, which is $0$ if $S_1$ is empty. -/
noncomputable def wordComparisonConstant {d₁ d₂ : ℕ} (Γ₁ : RegularCayleyGraph G d₁)
    (Γ₂ : RegularCayleyGraph G d₂) (word : G → List G) : ℝ :=
  ⨆ x : Γ₁.gen, (d₁ : ℝ) / (d₂ : ℝ) *
    ∑ y ∈ Γ₂.gen, ((word y).length : ℝ) * ((word y).count (x : G) : ℝ)

/-- **Diaconis–Saloff-Coste spectral comparison between generating sets of a finite group.** Let
$G$ be a finite group with at least two elements, and let $S_1, S_2 \subseteq G \setminus \{1\}$ be
two generating sets that are closed under inverses, with $d_1$ and $d_2$ elements; both are
nonempty because $G$ is not trivial. For each $y \in S_2$ choose a word
$y = x_1 x_2 \cdots x_{|y|}$ of length $|y|$ with letters in $S_1$, let $N(x, y)$ be the number of
times $x \in S_1$ occurs in it, and put

$$A = \max_{x \in S_1} \frac{d_1}{d_2} \sum_{y \in S_2} |y| \, N(x, y) .$$

Then the Dirichlet forms and the one-sided spectral gaps of simple random walk on the Cayley graphs
of $S_1$ and $S_2$, with respect to the uniform probability on $G$, satisfy
$\mathcal{E}_{S_2}(f, f) \le A \, \mathcal{E}_{S_1}(f, f)$ for every $f : G \to \mathbb{R}$, and
$\gamma(S_2) \le A \, \gamma(S_1)$.

The convention used here is that a step multiplies the current state on the right by a uniform
element of $S_1$ or $S_2$.

Source: [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed.
(§13.4)][levin2017markov]; P. Diaconis and L. Saloff-Coste, *Comparison techniques for random walk
on finite groups*, Ann. Probab. 21(4) (1993), 2131–2156, Section 3, Theorem 1
(not read; unverified). -/
theorem_wanted cayleyWalk_spectral_comparison [Fintype G] [Nontrivial G] {d₁ d₂ : ℕ}
    (Γ₁ : RegularCayleyGraph G d₁) (Γ₂ : RegularCayleyGraph G d₂) (word : G → List G)
    (hword : IsWordChoice Γ₁ Γ₂ word) :
    (∀ f : G → ℝ, cayleyDirichletEnergy Γ₂ f ≤
        wordComparisonConstant Γ₁ Γ₂ word * cayleyDirichletEnergy Γ₁ f) ∧
      cayleySpectralGap Γ₂ ≤ wordComparisonConstant Γ₁ Γ₂ word * cayleySpectralGap Γ₁

end WantedExt.GroupTheory.CayleyWalkComparison
