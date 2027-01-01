/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.RelevantLambek.OverOnly
public import Mathlib.Data.Finset.Lattice.Basic

@[expose] public section

namespace WantedExt.Logic.RightDivisionCalculusWithMarkedAntecedentsWanted

open MathlibExt.Logic.LambekCalculusWithRelevantModalityWanted (Formula)

/-- **Right-division calculus with a set of marked antecedent formulas.**
Let $F$ consist of the formulas generated from primitive types by right division alone.
In $\mathcal S;\Pi\to C$, the finite set $\mathcal S\subseteq F$ records the formulas
to be marked by $!$, $\Pi$ is a finite ordered list of elements of $F$, possibly empty,
and $C\in F$. Derivability is the least relation containing $\varnothing;p\to p$ for
each primitive type $p$ and closed under the following rules:

* From $\mathcal S;\Pi,E\to D$, infer $\mathcal S;\Pi\to (D/E)$.
* From $\mathcal S;\Pi\to E$ and $\mathcal T;\Delta_1,D,\Delta_2\to C$, infer
  $(\mathcal S\cup\mathcal T);\Delta_1,(D/E),\Pi,\Delta_2\to C$.
* From $\mathcal S;\Delta_1,D,\Delta_2\to C$, infer
  $(\mathcal S\cup\{D\});\Delta_1,\Delta_2\to C$, even if $D\in\mathcal S$.

Source: M. Kanovich, S. Kuznetsov and A. Scedrov, *Undecidability of the Lambek calculus
with a relevant modality*, arXiv:1601.06303v4, §4, converse proof of Theorem 5, p. 12. -/
def_wanted rightDivisionCalculusWithMarkedAntecedents :
    let onlyRight (A : Formula) : Prop :=
      ∀ P : Formula → Prop,
        (∀ p : Nat, P (.atom p)) →
        (∀ D E : Formula, P D → P E → P (.over D E)) → P A
    let F : Type := { A : Formula // onlyRight A }
    let Rel : Type := Finset F → List F → F → Prop
    let closed (R : Rel) : Prop :=
      (∀ (p : Nat) (A : F) (S : Finset F),
        A.val = .atom p → (∀ B : F, B ∉ S) → R S [A] A) ∧
      (∀ (S : Finset F) (Γ : List F) (D E DE : F),
        DE.val = .over D.val E.val →
        R S (Γ ++ [E]) D → R S Γ DE) ∧
      (∀ (S T U : Finset F) (Γ Δ₁ Δ₂ : List F) (D E DE C : F),
        DE.val = .over D.val E.val →
        (∀ B : F, B ∈ U ↔ B ∈ S ∨ B ∈ T) →
        R S Γ E → R T (Δ₁ ++ (D :: Δ₂)) C →
        R U (Δ₁ ++ (DE :: (Γ ++ Δ₂))) C) ∧
      (∀ (S U : Finset F) (Δ₁ Δ₂ : List F) (D C : F),
        (∀ B : F, B ∈ U ↔ B ∈ S ∨ B = D) →
        R S (Δ₁ ++ (D :: Δ₂)) C → R U (Δ₁ ++ Δ₂) C)
    { R : Rel // closed R ∧
      ∀ Q : Rel, closed Q →
        ∀ (S : Finset F) (Γ : List F) (C : F), R S Γ C → Q S Γ C }

end WantedExt.Logic.RightDivisionCalculusWithMarkedAntecedentsWanted
