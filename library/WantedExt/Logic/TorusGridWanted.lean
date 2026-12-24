/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Defs

/-! # The torus grid -/

namespace WantedExt.Logic.TorusGridWanted

/-- **The torus grid.** For an integer $m \ge 1$, write $\mathbb Z_m = \{0,\ldots,m-1\}$
with arithmetic modulo $m$. The $m \times m$ torus grid is the bi-binary structure
$\mathcal G_m = (G_m,H_m,V_m)$ with finite carrier $G_m = \mathbb Z_m \times \mathbb Z_m$
and relations defined, for all $i,j,i',j' \in \mathbb Z_m$, by
$((i,j),(i',j')) \in H_m \iff j'=j \land i'-i \equiv 1 \pmod m$ and
$((i,j),(i',j')) \in V_m \iff i'=i \land j'-j \equiv 1 \pmod m$.

Sources: B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order
Logics with Data", *Logical Methods in Computer Science* 20(3:1), 2024,
[Section 3.2.1, p. 1:23](https://arxiv.org/abs/2307.00831v4);
M. Otto, "Two variable first-order logic over ordered domains", *Journal of Symbolic Logic*
66(2), 2001, 685–702, Section 2.2, p. 8 of the
[preprint](https://www2.mathematik.tu-darmstadt.de/~otto/papers/fotord.ps). -/
def_wanted torusGrid (m : ℕ) (hm : 1 ≤ m) :
    { HV : ((ZMod m × ZMod m) → (ZMod m × ZMod m) → Prop) ×
        ((ZMod m × ZMod m) → (ZMod m × ZMod m) → Prop) //
      Finite (ZMod m × ZMod m) ∧
      (∀ i j i' j' : ZMod m, HV.1 (i, j) (i', j') ↔ j' = j ∧ i' - i = 1) ∧
      (∀ i j i' j' : ZMod m, HV.2 (i, j) (i', j') ↔ i' = i ∧ j' - j = 1) }

end WantedExt.Logic.TorusGridWanted
