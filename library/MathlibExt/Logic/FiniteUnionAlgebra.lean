/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Set.Operations

/-!
# The algebra of sets of finite sets of natural numbers under union

The sets of finite sets of natural numbers carry the Boolean operations of the powerset, pointwise
union as a multiplication, its residual, and the set containing only the empty set as a unit. This
module defines that algebra, $\mathcal P_\omega(\mathbb N)^+$.

## Main definitions

* `MathlibExt.Logic.BunchedImplications.finiteUnionAlgebra`: the algebra
  $\mathcal P_\omega(\mathbb N)^+$.

## Implementation notes

* A finite set of natural numbers is a `Finset ℕ`, so the universe of the algebra is
  `Set (Finset ℕ)`, and complements of sets of finite sets are taken in `Finset ℕ`.
* `Operations` bundles the eight operations of an algebra in the signature
  $(\cap, \cup, \to, \top, \bot, \ast, \mathrel{-\!\!\ast}, 1)$, in that order, and imposes no
  laws on them.
-/

@[expose] public section

namespace MathlibExt.Logic.BunchedImplications

-- The operations of an algebra on a carrier `A` in the signature of meet, join, implication, top,
-- bottom, multiplication, a residual of the multiplication and a unit, in that order. No laws are
-- imposed.
structure Operations (A : Type*) where
  meet : A → A → A
  join : A → A → A
  imp : A → A → A
  top : A
  bot : A
  mul : A → A → A
  residual : A → A → A
  unit : A

-- The docstring of `finiteUnionAlgebra` describes these declarations.
attribute [nolint docBlame] Operations Operations.meet Operations.join Operations.imp
  Operations.top Operations.bot Operations.mul Operations.residual Operations.unit

/-- **The algebra of sets of finite sets of natural numbers under union.** The algebra
$\mathcal P_\omega(\mathbb N)^+$ is defined on the sets of finite sets of natural numbers: the
Boolean operations of the powerset, with pointwise union as multiplication, its residual, and the
set containing only the empty set as unit.

Write $\mathcal P_\omega(\mathbb N) = \{X \subseteq \mathbb N : X \text{ is finite}\}$ for the set
of all finite subsets of $\mathbb N$. The algebra

$$\mathcal P_\omega(\mathbb N)^+ = \big(\mathcal P(\mathcal P_\omega(\mathbb N)), \cap, \cup, \to,
\mathcal P_\omega(\mathbb N), \varnothing, \ast, \mathrel{-\!\!\ast}, \{\varnothing\}\big)$$

has as universe the set of all sets $X \subseteq \mathcal P_\omega(\mathbb N)$, with intersection,
union, greatest element $\mathcal P_\omega(\mathbb N)$, least element $\varnothing$, unit
$\{\varnothing\}$, and, for $X, Y \subseteq \mathcal P_\omega(\mathbb N)$,

$$X \to Y = X^c \cup Y, \qquad X \ast Y = \{x \cup y : x \in X,\ y \in Y\}, \qquad
X \mathrel{-\!\!\ast} Y = \{z \in \mathcal P_\omega(\mathbb N) : z \cup x \in Y
\text{ for all } x \in X\},$$

where $X^c = \mathcal P_\omega(\mathbb N) \setminus X$. Here a finite subset of $\mathbb N$ is a
`Finset ℕ`, the universe is `Set (Finset ℕ)`, and the eight components after the universe are, in
this order, the fields `meet`, `join`, `imp`, `top`, `bot`, `mul`, `residual` and `unit`.

Source: N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, *The logic of bunched
implications is undecidable*, in 41st Annual Symposium on Logic in Computer Science (LICS 2026),
Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46,
pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>: Section 2, Remark 3,
pp. 46:3–46:4 (not read; unverified). -/
def finiteUnionAlgebra : Operations (Set (Finset ℕ)) where
  meet X Y := X ∩ Y
  join X Y := X ∪ Y
  imp X Y := Xᶜ ∪ Y
  top := Set.univ
  bot := ∅
  mul X Y := Set.image2 (· ∪ ·) X Y
  residual X Y := {z | ∀ x ∈ X, z ∪ x ∈ Y}
  unit := {∅}

end MathlibExt.Logic.BunchedImplications
