/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# Moraschini's commutative-ring Hilbert calculus

The formulas are syntactic ring terms, and substitutions act on terms, not on their values in a
ring. Every rule has one premise.
-/

@[expose] public section

open FirstOrder

namespace Cslib.Logic.Moraschini

/- The list of paired rule sides, before taking both orientations and instantiating variables. -/
def commutativeRingRulePairs : List (Language.ring.Term ℕ × Language.ring.Term ℕ) :=
  let x : Language.ring.Term ℕ := .var 0
  let y : Language.ring.Term ℕ := .var 1
  let z : Language.ring.Term ℕ := .var 2
  let u : Language.ring.Term ℕ := .var 3
  let w : Language.ring.Term ℕ := .var 4
  let wrap (t : Language.ring.Term ℕ) := w + u * t
  [((x * y) * z, x * (y * z)), (x * y, y * x), (x * 1, x),
    ((x + y) + z, x + (y + z)), (x + y, y + x), (x + 0, x),
    (x + -x, 0), (x * (y + z), x * y + x * z),
    (-(x + y), -x + -y), (-(x * y), -x * y), (-(x * y), x * -y)].map (Prod.map wrap wrap) ++
  [(0 + x, x), (x + 1 * y, x + y)]

/-- **Moraschini’s commutative-ring Hilbert calculus.** Formulas are syntactic terms over variables
indexed by `ℕ`, with operations $+,\cdot,-,0,1$. For distinct variables $x,y,z,u,w$, apply
$C(t)=w+u\cdot t$ to both sides of each of the following pairs:

$$
\begin{aligned}
&((x\cdot y)\cdot z,x\cdot(y\cdot z)),\quad (x\cdot y,y\cdot x),\quad (x\cdot 1,x),\\
&((x+y)+z,x+(y+z)),\quad (x+y,y+x),\quad (x+0,x),\\
&(x+(-x),0),\quad (x\cdot(y+z),x\cdot y+x\cdot z),\\
&(-(x+y),(-x)+(-y)),\quad (-(x\cdot y),(-x)\cdot y),\quad (-(x\cdot y),x\cdot(-y)).
\end{aligned}
$$

Add the pairs $(0+x,x)$ and $(x+(1\cdot y),x+y)$ without applying $C$. Each pair gives a
one-premise rule in both directions, instantiated by simultaneous substitution. A term is derivable
from `Γ` if it is reachable from a member of `Γ` by a finite chain of these instances, allowing a
chain of length zero.

Source: [T. Moraschini, *A computational glimpse at the Leibniz and Frege hierarchies*
(arXiv:1908.00922v1, Definition 4.3, pp. 10–11)][moraschini2018computational]
(not read; unverified). -/
def commutativeRingHilbertCalculus (Γ : Set (Language.ring.Term ℕ))
    (t : Language.ring.Term ℕ) : Prop :=
  ∃ s ∈ Γ, Relation.ReflTransGen (fun a b ↦
    ∃ r q : Language.ring.Term ℕ,
      ((r, q) ∈ commutativeRingRulePairs ∨ (q, r) ∈ commutativeRingRulePairs) ∧
      ∃ σ : ℕ → Language.ring.Term ℕ, a = r.subst σ ∧ b = q.subst σ) s t

end Cslib.Logic.Moraschini
