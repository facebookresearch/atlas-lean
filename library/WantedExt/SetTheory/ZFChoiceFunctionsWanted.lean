/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.ZFC

/-! # Choice functions in first-order ZF (wanted) -/

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

local notation "#ₛ" i => Term.var (Sum.inr i)
local notation:50 i:51 " ∈ₒ " j:51 => Language.adj.boundedFormula₂ (#ₛ i) (#ₛ j)
local notation:50 i:51 " =ₒ " j:51 => Term.bdEqual (#ₛ i) (#ₛ j)

/-- **Choice and choice functions over ZF.** In the first-order language of equality and
membership, ZF (including all instances of Separation and Replacement, without choice) proves
the equivalence of the following sentences:

* Every family of pairwise disjoint nonempty sets admits a set meeting each member in exactly
  one element.
* For every set $A$ there is a function $f$ with domain exactly the nonempty members of $A$
  such that $f(x) \in x$ throughout its domain. The graph consists of Kuratowski pairs
  $(x,y) = \{\{x\},\{x,y\}\}$ and is empty if $A$ has no nonempty members.

Source: [P. Koepke, *Set Theory* (§7, Definition 71 and Theorem 72(a)–(b),
pp. 28–29)][koepke2018settheory] (not read; unverified). -/
theorem_wanted zfTheory_provable_choice_iff_choiceFunctions :
    -- Levels 0 and 1 denote A and f. For p = (x,y), levels 5 and 6 witness {x} and {x,y}.
    let isPair (p x y : Fin 5) : Language.graph.BoundedFormula Empty 5 :=
      let singleton : Language.graph.BoundedFormula Empty 7 :=
        ((7 ∈ₒ 5).iff (7 =ₒ (x.castAdd 3))).all
      let doubleton : Language.graph.BoundedFormula Empty 7 :=
        ((7 ∈ₒ 6).iff ((7 =ₒ (x.castAdd 3)) ⊔ (7 =ₒ (y.castAdd 3)))).all
      let outer : Language.graph.BoundedFormula Empty 7 :=
        ((7 ∈ₒ (p.castAdd 3)).iff ((7 =ₒ 5) ⊔ (7 =ₒ 6))).all
      (singleton ⊓ (doubleton ⊓ outer)).ex.ex
    -- Every p ∈ f has the form (x,y) with x ∈ A and y ∈ x.
    let validPairs : Language.graph.BoundedFormula Empty 2 :=
      ((2 ∈ₒ 1).imp ((3 ∈ₒ 0) ⊓ ((4 ∈ₒ 3) ⊓ isPair 2 3 4)).ex.ex).all
    -- For x at level 2, mapsTo uses y at level 3; lifting shifts y to level 4 for uniqueness.
    let mapsTo : Language.graph.BoundedFormula Empty 4 := ((4 ∈ₒ 1) ⊓ isPair 4 2 3).ex
    let domain : Language.graph.BoundedFormula Empty 3 :=
      (2 ∈ₒ 0) ⊓ ((3 ∈ₒ 2) : Language.graph.BoundedFormula Empty 4).ex
    let uniqueValue : Language.graph.BoundedFormula Empty 3 :=
      (mapsTo ⊓ ((mapsTo.liftAt 1 3).imp (4 =ₒ 3)).all).ex
    let choiceFunctions := (validPairs ⊓ (domain.imp uniqueValue).all).ex.all
    Provable (α := ℕ) (Formula.relabel Empty.elim '' ZFTheory)
      (Formula.relabel Empty.elim (ZFCAxiom.choice.iff choiceFunctions))

end Cslib.Logic.FOL
