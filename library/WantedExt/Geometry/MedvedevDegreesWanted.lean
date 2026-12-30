/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Geometry.MedvedevDegreesWanted

/-- **Medvedev degrees of mass problems.** A mass problem is a subset of
$X=\{0,1\}^{\mathbb{N}}$. For a finite binary word $w$, its cylinder $[w]$ consists
of the sequences beginning with $w$. Write $P\leq_M Q$ if there are a domain
$Q\subseteq D\subseteq X$ and a map $F:D\to X$ such that $F(Q)\subseteq P$ and
$F$ is computable on $D$. This means that one computably enumerable relation $E$
on pairs of finite binary words satisfies
$F^{-1}([v])=D\cap\left(\bigcup_{w:\,(v,w)\in E}[w]\right)$ for every finite
binary word $v$. No extension of $F$ outside $Q$ is required.

The degree $m(P)$ is the class of $P$ under mutual reducibility. The order on
degrees is given by $m(P)\leq_M m(Q)$ if and only if $P\leq_M Q$, and
$0_M=m(X)$. A degree is $\Pi^0_1$ if it has a representative $P\ne\varnothing$
such that $X\setminus P=\bigcup_{w\in W}[w]$ for some computably enumerable set
$W$ of finite binary words.

Source: S. Barbieri and N. Carrasco-Vargas, *Medvedev degrees of subshifts on groups*,
Theoretical Computer Science 1086 (2026), 116251. -/
def_wanted medvedevDegrees :
    let X := ℕ → Bool
    let Problem := Set X
    let cylinder (w : List Bool) : Set X :=
      {x | (List.range w.length).map x = w}
    let computableOn (D : Set X) (F : D → X) : Prop :=
      ∃ E : (List Bool × List Bool) → Prop,
        Cslib.Decidability.TM2Recognizable E ∧
          ∀ (v : List Bool) (x : D),
            F x ∈ cylinder v ↔ ∃ w : List Bool, E (v, w) ∧ x.1 ∈ cylinder w
    let reduces (P Q : Problem) : Prop :=
      ∃ (D : Set X) (F : D → X),
        Q ⊆ D ∧ computableOn D F ∧ ∀ x : D, x.1 ∈ Q → F x ∈ P
    let effectivelyClosed (P : Problem) : Prop :=
      ∃ W : List Bool → Prop,
        Cslib.Decidability.TM2Recognizable W ∧
          ∀ x : X, x ∉ P ↔ ∃ w : List Bool, W w ∧ x ∈ cylinder w
    { data : (Σ s : Setoid Problem,
        PartialOrder (Quotient s) × Quotient s × Set (Quotient s)) //
      let s := data.1
      let m : Problem → Quotient s := Quotient.mk s
      letI : PartialOrder (Quotient s) := data.2.1
      let zeroM := data.2.2.1
      let pi01 := data.2.2.2
      (∀ P Q : Problem, s.r P Q ↔ reduces P Q ∧ reduces Q P) ∧
        (∀ P Q : Problem, m P ≤ m Q ↔ reduces P Q) ∧
        zeroM = m Set.univ ∧
        (∀ a : Quotient s, a ∈ pi01 ↔
          ∃ P : Problem, m P = a ∧ P.Nonempty ∧ effectivelyClosed P) }

end WantedExt.Geometry.MedvedevDegreesWanted
