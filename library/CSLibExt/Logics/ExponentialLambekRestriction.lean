/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.RelevantLambek.OverOnly

/-!
# The calculus EL⁻: an exponential under Lambek's restriction

Derivability in the product-free Lambek calculus with the exponential `!`, where Lambek's
restriction is imposed by requiring a non-bang-formula in the antecedent for the two rules that
introduce a division on the right and for the rule that introduces `!` on the left, and in its
right-division fragment. Types and the predicate of using only right division and `!` are those
of `CSLibExt.Logics.RelevantLambek.OverOnly`.

## References

* [M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction,
  cut-elimination, and substitution in the presence of exponential
  modalities*][kanovich2019reconciling]
-/

public section

namespace Cslib.ExponentialLambekRestriction

open MathlibExt.Logic.LambekCalculusWithRelevantModalityWanted

/-- **The calculus $\mathbf{EL}^-$: an exponential under Lambek's restriction.** Types are built
from primitive types $p_k$, $k \in \mathbb{N}$ (`atom k`), by left division $A \backslash B$
(`under A B`), right division $B / A$ (`over B A`) and the unary exponential $!A$ (`bang A`). A
type of the form $!B$ is a bang-formula; every other type is a non-bang-formula, even when $!$
occurs inside it. A sequent $\Gamma \to A$ pairs a finite, possibly empty sequence $\Gamma$ of
types, its antecedent, with a type $A$, its succedent; commas concatenate sequences, and
$\Delta, \Delta_1, \Delta_2$ stand for finite sequences of types, possibly empty.
`Derivable true Γ A` holds exactly when $\Gamma \to A$ is derivable in $\mathbf{EL}^-$ from
the axioms $A \to A$, one for each type $A$, by the following rules:

* $(\to \backslash)$: from $A, \Gamma \to B$ infer $\Gamma \to A \backslash B$, and
  $(\to /)$: from $\Gamma, A \to B$ infer $\Gamma \to B / A$, each only when $\Gamma$ contains
  a non-bang-formula;
* $(\backslash \to)$: from $\Gamma \to A$ and $\Delta_1, B, \Delta_2 \to C$ infer
  $\Delta_1, \Gamma, A \backslash B, \Delta_2 \to C$, and $(/ \to)$: from the same two premises
  infer $\Delta_1, B / A, \Gamma, \Delta_2 \to C$;
* $(! \to)$: from $\Delta_1, A, \Delta_2 \to B$ infer $\Delta_1, !A, \Delta_2 \to B$, only when
  $\Delta_1, \Delta_2$ contains a non-bang-formula;
* weakening and contraction at the left end of the antecedent: from $\Delta \to B$ infer
  $!A, \Delta \to B$, and from $!A, !A, \Delta \to B$ infer $!A, \Delta \to B$;
* permutation of a bang-formula with a neighbouring type: from $\Delta_1, B, !A, \Delta_2 \to C$
  infer $\Delta_1, !A, B, \Delta_2 \to C$, and from $\Delta_1, !B, A, \Delta_2 \to C$ infer
  $\Delta_1, A, !B, \Delta_2 \to C$.

No rule introduces $!$ in the succedent, and cut is not a rule. `Derivable false Γ A` holds
exactly when $\Gamma \to A$ is derivable in the right-division fragment $\mathbf{EL}^-_{/}$,
which has only the types built from primitive types by $/$ and $!$, the axioms $A \to A$ for
these types, and all the rules above except $(\to \backslash)$ and $(\backslash \to)$.

Source: [M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction,
cut-elimination, and substitution in the presence of exponential modalities* (§1.1, p. 2;
§1.2, p. 3; §3, pp. 5–6; §9, p. 17)][kanovich2019reconciling], published in J. Logic Comput.
30(1) (2020), 239–256 (not read; unverified). -/
inductive Derivable (allowUnder : Bool) : List Formula → Formula → Prop where
  /-- The axiom $A \to A$; in the right-division fragment only for types built by $/$ and $!$
  alone. -/
  | ax (A : Formula) : (allowUnder = false → OverOnly A) → Derivable allowUnder [A] A
  /-- The rule $(/ \to)$. -/
  | overL {Γ Δ₁ Δ₂ : List Formula} {A B C : Formula} :
      Derivable allowUnder Γ A → Derivable allowUnder (Δ₁ ++ B :: Δ₂) C →
      Derivable allowUnder (Δ₁ ++ .over B A :: Γ ++ Δ₂) C
  /-- The rule $(\to /)$, when the antecedent $\Gamma$ contains a non-bang-formula. -/
  | overR {Γ : List Formula} {A B : Formula} :
      (∃ X ∈ Γ, ∀ Y, X ≠ .bang Y) →
      Derivable allowUnder (Γ ++ [A]) B → Derivable allowUnder Γ (.over B A)
  /-- The rule $(\backslash \to)$, absent from the right-division fragment. -/
  | underL {Γ Δ₁ Δ₂ : List Formula} {A B C : Formula} :
      allowUnder = true →
      Derivable allowUnder Γ A → Derivable allowUnder (Δ₁ ++ B :: Δ₂) C →
      Derivable allowUnder (Δ₁ ++ Γ ++ .under A B :: Δ₂) C
  /-- The rule $(\to \backslash)$, when the antecedent $\Gamma$ contains a non-bang-formula,
  absent from the right-division fragment. -/
  | underR {Γ : List Formula} {A B : Formula} :
      allowUnder = true → (∃ X ∈ Γ, ∀ Y, X ≠ .bang Y) →
      Derivable allowUnder (A :: Γ) B → Derivable allowUnder Γ (.under A B)
  /-- The rule $(! \to)$, when $\Delta_1, \Delta_2$ contains a non-bang-formula. -/
  | bangL {Δ₁ Δ₂ : List Formula} {A B : Formula} :
      (∃ X ∈ Δ₁ ++ Δ₂, ∀ Y, X ≠ .bang Y) →
      Derivable allowUnder (Δ₁ ++ A :: Δ₂) B → Derivable allowUnder (Δ₁ ++ .bang A :: Δ₂) B
  /-- Weakening at the left end of the antecedent; in the right-division fragment only for
  types built by $/$ and $!$ alone. -/
  | weak {Δ : List Formula} {A B : Formula} :
      (allowUnder = false → OverOnly A) →
      Derivable allowUnder Δ B → Derivable allowUnder (.bang A :: Δ) B
  /-- Contraction at the left end of the antecedent. -/
  | contr {Δ : List Formula} {A B : Formula} :
      Derivable allowUnder (.bang A :: .bang A :: Δ) B → Derivable allowUnder (.bang A :: Δ) B
  /-- Permutation moving a bang-formula one place to the left. -/
  | perm₁ {Δ₁ Δ₂ : List Formula} {A B C : Formula} :
      Derivable allowUnder (Δ₁ ++ B :: .bang A :: Δ₂) C →
      Derivable allowUnder (Δ₁ ++ .bang A :: B :: Δ₂) C
  /-- Permutation moving a bang-formula one place to the right. -/
  | perm₂ {Δ₁ Δ₂ : List Formula} {A B C : Formula} :
      Derivable allowUnder (Δ₁ ++ .bang B :: A :: Δ₂) C →
      Derivable allowUnder (Δ₁ ++ A :: .bang B :: Δ₂) C

end Cslib.ExponentialLambekRestriction
