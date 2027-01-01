/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.Consistency
public import CSLibExt.Logics.FirstOrder.RelativizeMembership
public import CSLibExt.Logics.FirstOrder.ZFRelativization

@[expose] public section

namespace WantedExt.SetTheory.RelativizeDerivationsWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

/-- **Relativizing derivations to a nonempty class.** Let $T$ be a first-order theory with
a designated membership relation. Let $C(x,\vec p)$ and $\theta(\vec p)$ be formulas of its
language, where the parameter tuple is finite and may be empty. Suppose
$T\vdash\forall\vec p\,(\theta(\vec p)\to\exists x\,C(x,\vec p))$.
If a finite list $\Gamma$ of pure membership sentences derives a sentence $\psi$ in classical
first-order logic with equality, then
$T\vdash\forall\vec p\,(\theta(\vec p)\to
((\bigwedge_{\varphi\in\Gamma}\varphi^{C_{\vec p}})\to\psi^{C_{\vec p}}))$.
The empty conjunction is true.

Consequently, let $T'$ be a theory in the pure membership language. Suppose $T$ proves
$\forall\vec p\,(\theta(\vec p)\to\varphi^{C_{\vec p}})$ for every axiom $\varphi$ of $T'$
and proves $\exists\vec p\,\theta(\vec p)$. If $T$ is consistent, then $T'$ is consistent.
Here derivations use a countably infinite supply of variable names, consistency means
nonderivability of $\bot$, and existential closure abbreviates negated universal closure
of the negation.

Sources: Alexandre Miquel, *An Introduction to Forcing* (2014), Chapter 1, Propositions 1.17
and 1.23; Peter Koepke, *Models of Set Theory I* (2013), §2, Lemma 2. -/
theorem_wanted provable_relativization_and_relative_consistency
    {L : Language} (E : L.Relations 2) (T : L.Theory) {k : ℕ}
    (C : L.Formula (Fin k ⊕ Unit)) (θ : L.Formula (Fin k)) :
    let e : Empty → ℕ := Empty.elim
    let S : Set (L.Formula ℕ) := Formula.relabel e '' T
    let proves (σ : L.Sentence) : Prop := Provable S (Formula.relabel e σ)
    let close (χ : L.Formula (Fin k)) : L.Sentence :=
      (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) χ).alls
    let underTheta (χ : L.Formula (Fin k)) : Prop := proves (close (θ.imp χ))
    let relative (σ : Language.graph.Sentence) : L.Formula (Fin k) :=
      relativizeMembershipFormula E C (Formula.relabel (Empty.elim : Empty → Fin k) σ)
    let conjoin (Γ : List Language.graph.Sentence) : L.Formula (Fin k) :=
      Γ.foldr (fun σ χ ↦ relative σ ⊓ χ) (⊥ : L.Formula (Fin k)).not
    let classBody : L.BoundedFormula (Fin k) 1 :=
      BoundedFormula.relabel (Sum.elim Sum.inl (fun _ : Unit ↦ Sum.inr (0 : Fin 1))) C
    ∀ (_hne : underTheta classBody.ex),
      (∀ (Γ : List Language.graph.Sentence) (ψ : Language.graph.Sentence)
          (_hder : Derivable (Γ.map (Formula.relabel e)) (Formula.relabel e ψ)),
        underTheta ((conjoin Γ).imp (relative ψ))) ∧
      (∀ (T' : Language.graph.Theory)
          (_hax : ∀ σ ∈ T', underTheta (relative σ))
          (_hex : proves ((close θ.not).not)) (_hcon : Consistent S),
        Consistent (Formula.relabel e '' T'))

end WantedExt.SetTheory.RelativizeDerivationsWanted
