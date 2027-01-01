/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.DeltaZero
public import CSLibExt.Logics.FirstOrder.ZFRelativization

@[expose] public section

set_option autoImplicit false

namespace WantedExt.SetTheory.DeltaZeroAbsolutenessWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

-- Membership between two variable slots in the current context.
local notation:50 x:51 " ∈ᵥ " y:51 =>
  Language.adj.boundedFormula₂ (Term.var x) (Term.var y)

/-- **Bounded formulas are absolute for transitive classes.** Let $C(z,\vec p)$ be any
formula of set theory defining a class $C_{\vec p}$, and let $\varphi(x_1,\ldots,x_n)$
be a $\Delta_0$ formula. The boundedness hypothesis restricts the quantifiers of $\varphi$,
not those of $C$. Then $\mathrm{ZF}$ proves the sentence
$\forall\vec p\,(\operatorname{Trans}(C_{\vec p})\to
\forall x_1,\ldots,x_n\in C_{\vec p}\,
(\varphi^{C_{\vec p}}(\vec x)\leftrightarrow\varphi(\vec x)))$.
Here transitivity means that whenever $u\in v$ and $v\in C_{\vec p}$, also $u\in C_{\vec p}$.

Source: Alexandre Miquel, *An Introduction to Forcing* (2014), Chapter 1, Definition 1.26
and Proposition 1.27. -/
theorem_wanted provable_deltaZero_absoluteness {k n : ℕ}
    (C : Language.graph.Formula (Fin k ⊕ Unit)) (φ : Language.graph.Formula (Fin n))
    (_hφ : IsDeltaZero φ) :
    let classAt (m : ℕ) (i : Fin m) : Language.graph.BoundedFormula (Fin k) m :=
      BoundedFormula.relabel
        (Sum.elim (Sum.inl : Fin k → Fin k ⊕ Fin m) (fun _ : Unit ↦ Sum.inr i)) C
    let transitive : Language.graph.Formula (Fin k) :=
      (((Sum.inr (0 : Fin 2) ∈ᵥ Sum.inr (1 : Fin 2)).imp
        ((classAt 2 1).imp (classAt 2 0))).all).all
    let body : Language.graph.BoundedFormula (Fin k) n :=
      BoundedFormula.relabel (Sum.inr : Fin n → Fin k ⊕ Fin n) φ
    let agree := (relativizeSetTheory C body).iff body
    let guards := List.ofFn (fun i : Fin n ↦ classAt n i)
    let onClass : Language.graph.Formula (Fin k) :=
      (guards.foldr BoundedFormula.imp agree).alls
    let σ : Language.graph.Sentence :=
      (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) (transitive.imp onClass)).alls
    Provable (Formula.relabel (Empty.elim : Empty → ℕ) '' ZFTheory)
      (Formula.relabel (Empty.elim : Empty → ℕ) σ)

end WantedExt.SetTheory.DeltaZeroAbsolutenessWanted
