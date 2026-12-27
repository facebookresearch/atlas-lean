/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Monotone and maximally monotone operators

A set-valued operator on a real inner product space `H` is a map `A : H → Set H`, sending each
point `x` to a possibly empty set `A x`; its graph is the set of pairs `(x, u)` with `u ∈ A x`.
This file defines monotone, strongly monotone and maximally monotone set-valued operators, and
cocoercive maps `H → H`.

## Main definitions

* `IsMonotone A`: `0 ≤ ⟪u - v, x - y⟫` whenever `u ∈ A x` and `v ∈ A y`.
* `IsStronglyMonotone μ A`: `μ * ‖x - y‖ ^ 2 ≤ ⟪u - v, x - y⟫` whenever `u ∈ A x` and
  `v ∈ A y`.
* `IsCocoercive β B`: `β * ‖B x - B y‖ ^ 2 ≤ ⟪B x - B y, x - y⟫` for all `x` and `y`.
* `IsMaximallyMonotone A`: `A` is monotone, and `u ∈ A x` for every pair `(x, u)` such that
  `0 ≤ ⟪u - v, x - y⟫` whenever `v ∈ A y`.

## Main results

* `isMaximallyMonotone_iff_maximal`: `A` is maximally monotone if and only if it is maximal
  (`Maximal`) among the monotone operators, ordered pointwise by inclusion, that is, by
  inclusion of graphs.

## Implementation notes

* `H` is a real inner product space, not necessarily complete: no definition uses completeness.
  It is not required to be separated either: `H` carries only `[SeminormedAddCommGroup H]`, so the
  inner product may be degenerate (Mathlib's `InnerProductSpace ℝ H` over a seminormed group).
  The definitions and the result read verbatim, and a real inner product space over a normed group,
  in particular a real Hilbert space as in the sources, is the special case.
* The constants `μ` and `β` are arguments of the predicates, as the modulus of Mathlib's
  `StrongConvexOn` is. The notions are meant for positive constants, and a result that needs
  positivity takes it as a hypothesis.

## References

* [H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed. (Definition 20.1, p. 349)][bauschke2017convex]
* [E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via Monotone
  Operators*, authors' PDF of 20 April 2023 (§2.1, p. 25; §2.2, pp. 27–28; §2.2.1,
  p. 29)][ryu2023largescale]
-/

@[expose] public section

open scoped InnerProductSpace

namespace MathlibExt.Analysis.Convex.MonotoneOperator

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Monotone set-valued operator.** Let $H$ be a real inner product space, with inner product
$\langle \cdot, \cdot \rangle$, and let $A$ be a set-valued operator on $H$: a map that assigns
to each $x \in H$ a subset $Ax \subseteq H$, possibly empty, with graph
$\operatorname{gra} A = \{(x, u) \in H \times H : u \in Ax\}$. Then $A$ is monotone if
$\langle u - v, x - y \rangle \ge 0$ for all $(x, u), (y, v) \in \operatorname{gra} A$.

Sources:
- [H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed. (Definition 20.1, p. 349)][bauschke2017convex];
- [E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via Monotone
  Operators*, authors' PDF of 20 April 2023 (§2.1, p. 25, and §2.2, p. 27)][ryu2023largescale],
  for operators on $\mathbb{R}^n$. -/
def IsMonotone (A : H → Set H) : Prop :=
  ∀ ⦃x u : H⦄, u ∈ A x → ∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪u - v, x - y⟫_ℝ

/-- **Strongly monotone set-valued operator.** Let $H$ be a real inner product space, with inner
product $\langle \cdot, \cdot \rangle$ and norm $\|\cdot\|$, let $\mu$ be a real number, and let
$A$ be a set-valued operator on $H$: a map that assigns to each $x \in H$ a subset
$Ax \subseteq H$, possibly empty, with graph
$\operatorname{gra} A = \{(x, u) \in H \times H : u \in Ax\}$. Then $A$ is $\mu$-strongly
monotone if $\langle u - v, x - y \rangle \ge \mu \|x - y\|^2$ for all
$(x, u), (y, v) \in \operatorname{gra} A$.

Source: [E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via
Monotone Operators*, authors' PDF of 20 April 2023 (§2.2.1, p. 29)][ryu2023largescale], for
operators on $\mathbb{R}^n$ and $\mu > 0$; the definition here allows every real $\mu$. -/
def IsStronglyMonotone (μ : ℝ) (A : H → Set H) : Prop :=
  ∀ ⦃x u : H⦄, u ∈ A x → ∀ ⦃y v : H⦄, v ∈ A y → μ * ‖x - y‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ

/-- **Cocoercive operator.** Let $H$ be a real inner product space, with inner product
$\langle \cdot, \cdot \rangle$ and norm $\|\cdot\|$, let $\beta$ be a real number, and let
$B \colon H \to H$ be a map. Then $B$ is $\beta$-cocoercive, or $\beta$-inverse strongly
monotone, if $\langle Bx - By, x - y \rangle \ge \beta \|Bx - By\|^2$ for all $x, y \in H$.

Source: [E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via
Monotone Operators*, authors' PDF of 20 April 2023 (§2.2.1, p. 29)][ryu2023largescale], in this
form for single-valued operators on $\mathbb{R}^n$ and for $\beta > 0$; the definition here allows
every real $\beta$. -/
def IsCocoercive (β : ℝ) (B : H → H) : Prop :=
  ∀ x y : H, β * ‖B x - B y‖ ^ 2 ≤ ⟪B x - B y, x - y⟫_ℝ

/-- **Maximally monotone set-valued operator.** Let $H$ be a real inner product space, with
inner product $\langle \cdot, \cdot \rangle$, and let $A$ be a set-valued operator on $H$: a map
that assigns to each $x \in H$ a subset $Ax \subseteq H$, possibly empty, with graph
$\operatorname{gra} A = \{(x, u) \in H \times H : u \in Ax\}$. Then $A$ is maximally monotone if
both of the following hold:
- $A$ is monotone: $\langle u - v, x - y \rangle \ge 0$ for all
  $(x, u), (y, v) \in \operatorname{gra} A$;
- every $(x, u) \in H \times H$ such that $\langle u - v, x - y \rangle \ge 0$ for all
  $(y, v) \in \operatorname{gra} A$ belongs to $\operatorname{gra} A$.

Sources:
- [E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via Monotone
  Operators*, authors' PDF of 20 April 2023 (§2.2, p. 28)][ryu2023largescale], who define a
  monotone operator on $\mathbb{R}^n$ to be maximal when its graph is not strictly contained in
  the graph of any monotone operator; the equivalence of that form with the one here is derived
  here;
- [H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed. (Definition 20.20)][bauschke2017convex] (not read; unverified). -/
def IsMaximallyMonotone (A : H → Set H) : Prop :=
  IsMonotone A ∧ ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪u - v, x - y⟫_ℝ) → u ∈ A x

/-- **Maximal monotonicity is maximality among monotone operators.** Let $H$ be a real inner
product space, with inner product $\langle \cdot, \cdot \rangle$, and let $A$ be a set-valued
operator on $H$: a map that assigns to each $x \in H$ a subset $Ax \subseteq H$, possibly empty,
with graph $\operatorname{gra} A = \{(x, u) \in H \times H : u \in Ax\}$. Call a set-valued
operator $B$ on $H$ monotone if $\langle u - v, x - y \rangle \ge 0$ for all
$(x, u), (y, v) \in \operatorname{gra} B$. Then the following are equivalent:
- $A$ is maximally monotone: $A$ is monotone, and every $(x, u) \in H \times H$ such that
  $\langle u - v, x - y \rangle \ge 0$ for all $(y, v) \in \operatorname{gra} A$ belongs to
  $\operatorname{gra} A$;
- $A$ is monotone, and every monotone set-valued operator $B$ on $H$ with
  $\operatorname{gra} A \subseteq \operatorname{gra} B$ satisfies
  $\operatorname{gra} B = \operatorname{gra} A$.

Source: derived here, after [E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms
& Analyses via Monotone Operators*, authors' PDF of 20 April 2023 (§2.2,
p. 28)][ryu2023largescale]. -/
theorem isMaximallyMonotone_iff_maximal (A : H → Set H) :
    IsMaximallyMonotone A ↔ Maximal IsMonotone A := by
  constructor
  · rintro ⟨hA, hmax⟩
    exact ⟨hA, fun B hB hAB x u hu => hmax x u fun y v hv => hB hu (hAB y hv)⟩
  · rintro ⟨hA, hmax⟩
    refine ⟨hA, fun x u hxu => ?_⟩
    -- Adding the pair `(x, u)` to the graph of `A` keeps it monotone.
    have hB : IsMonotone fun z => {w | w ∈ A z ∨ (z = x ∧ w = u)} := by
      rintro z w (hw | ⟨rfl, rfl⟩) z' w' (hw' | ⟨rfl, rfl⟩)
      · exact hA hw hw'
      · rw [← inner_neg_neg, neg_sub, neg_sub]
        exact hxu hw
      · exact hxu hw'
      · simp
    exact hmax hB (fun z w hw => Or.inl hw) x (Or.inr ⟨rfl, rfl⟩)

end MathlibExt.Analysis.Convex.MonotoneOperator
