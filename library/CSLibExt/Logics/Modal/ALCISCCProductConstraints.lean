/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ALCSCCPlusPlus

/-!
# Multiplication constraints in ALCISCC++

The multiplication constraints are concept inclusions and equivalences of ALCISCC++, the
description logic ALCSCC++ with inverse roles, that relate three concept names $A$, $B$, $C$
through two role names $r$ and $s$.

## Conventions

Concepts are `ExtendedConcept ConceptName RoleName true`; the role term $r$ is
`RoleTerm.forward r` and $r^-$ is `RoleTerm.inverse r rfl`. A concept name $X$ is `.alc (.atom X)`,
and inside `sat` a concept $X$ or a role term $t$ is `.var (.inr X)` or `.var (.inl t)`. An
inclusion or an equivalence is an inclusion or an equality of extensions under a `Semantics`.

## References

* [F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and Query Answering in Description
  Logics with Global and Local Cardinality Constraints*][baader2020alcsccpp] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Logic.Modal.ALCSCCPlusPlusWanted

namespace ExtendedConcept

variable {ConceptName RoleName : Type} {inverseRoles : Bool}

/-- **The concept $\top$.** For a concept name $A$, the concept $\top$ is $A \sqcup \neg A$.

Source: [F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and Query Answering in
Description Logics with Global and Local Cardinality Constraints* (§2, Definition 1 and the
preceding paragraph, p. 617) (not read; unverified)][baader2020alcsccpp]. -/
def top (A : ConceptName) : ExtendedConcept ConceptName RoleName inverseRoles :=
  .or (.alc (.atom A)) (.not (.alc (.atom A)))

/-- **The concept $\exists t.\top$.** For a role term $t$, which may be an inverse role, the concept
$\exists t.\top$ is $\mathrm{sat}(0 < |t|)$.

Source: [F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and Query Answering in
Description Logics with Global and Local Cardinality Constraints* (p. 616, and §5, p. 620, for
inverse roles) (not read; unverified)][baader2020alcsccpp]. -/
def existsTop (t : RoleTerm RoleName inverseRoles) :
    ExtendedConcept ConceptName RoleName inverseRoles :=
  .sat (.atom (.lt (.constant 0) (.card (.var (.inl t)))))

end ExtendedConcept

variable {ConceptName RoleName : Type}

/-- **Multiplication constraints of ALCISCC++.** Let $A$, $B$, $C$ be concept names and $r$, $s$
role names of ALCISCC++, the description logic ALCSCC++ with inverse roles. A finite
interpretation satisfies the multiplication constraints when it satisfies the inclusions and
equivalences

$$
\begin{aligned}
 A &\equiv \exists r.\top, & B &\equiv \exists r^-.\top,\\
 A &\sqsubseteq \mathrm{sat}(B=r), & B &\sqsubseteq \mathrm{sat}(A=r^-),\\
 \top &\sqsubseteq \mathrm{sat}(|r|=|s|), & C &\equiv \exists s^-.\top,\\
 \top &\sqsubseteq \mathrm{sat}(|s^-|\leq 1), &&
\end{aligned}
$$

where $\top$ is $A \sqcup \neg A$, $\exists t.\top$ is $\mathrm{sat}(0 < |t|)$ for a role term $t$,
and $|s^-| \leq 1$ stands for the constraint $|s^-| < 2$. An inclusion $X \sqsubseteq Y$ holds when
the extension of $X$ is contained in the extension of $Y$, and an equivalence $X \equiv Y$ holds
when the two extensions are equal.

Source: [F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and Query Answering in
Description Logics with Global and Local Cardinality Constraints* (§5, Example 8, p. 620) (not
read; unverified)][baader2020alcsccpp]. -/
structure Semantics.ProductConstraints {Individual : Type}
    (S : Semantics ConceptName RoleName true)
    (I : FiniteInterpretation ConceptName RoleName Individual)
    (A B C : ConceptName) (r s : RoleName) : Prop where
  /-- $A \equiv \exists r.\top$. -/
  domain_r : S.extension I (.alc (.atom A)) = S.extension I (.existsTop (.forward r))
  /-- $B \equiv \exists r^-.\top$. -/
  range_r : S.extension I (.alc (.atom B)) = S.extension I (.existsTop (.inverse r rfl))
  /-- $A \sqsubseteq \mathrm{sat}(B = r)$. -/
  successors_r : S.extension I (.alc (.atom A)) ⊆
    S.extension I (.sat (.atom (.setEq (.var (.inr (.alc (.atom B)))) (.var (.inl (.forward r))))))
  /-- $B \sqsubseteq \mathrm{sat}(A = r^-)$. -/
  predecessors_r : S.extension I (.alc (.atom B)) ⊆
    S.extension I
      (.sat (.atom (.setEq (.var (.inr (.alc (.atom A)))) (.var (.inl (.inverse r rfl))))))
  /-- $\top \sqsubseteq \mathrm{sat}(|r| = |s|)$. -/
  card_r_eq_card_s : S.extension I (.top A) ⊆
    S.extension I (.sat (.atom
      (.intEq (.card (.var (.inl (.forward r)))) (.card (.var (.inl (.forward s)))))))
  /-- $C \equiv \exists s^-.\top$. -/
  range_s : S.extension I (.alc (.atom C)) = S.extension I (.existsTop (.inverse s rfl))
  /-- $\top \sqsubseteq \mathrm{sat}(|s^-| \leq 1)$, with $|s^-| \leq 1$ standing for
  $|s^-| < 2$. -/
  predecessors_s : S.extension I (.top A) ⊆
    S.extension I (.sat (.atom (.lt (.card (.var (.inl (.inverse s rfl)))) (.constant 2))))

end Cslib.Logic.Modal.ALCSCCPlusPlusWanted
