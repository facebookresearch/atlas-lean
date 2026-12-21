/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Basic

/-!
# Lambek calculi extended by Buszkowski rules

Derivability in the Lambek calculus with a finite set of Buszkowski rules, and in its
right-division fragment, are given by the cut-free derivation relation: the full calculus uses
all its rules, and the fragment restricts to right-division sequents derived without the two
left-division rules.
-/

@[expose] public section

namespace MathlibExt.Logic.LambekCalculusWithBuszkowskiRulesWanted

inductive Formula : Type where
  | prim (k : ℕ) : Formula
  | over (B A : Formula) : Formula
  | under (A B : Formula) : Formula
  deriving DecidableEq

inductive BuszkowskiRule : Type where
  | b1 (p q r : ℕ) : BuszkowskiRule
  | b2 (p q r : ℕ) : BuszkowskiRule
  deriving DecidableEq

def OverOnly : Formula → Prop
  | .prim _ => True
  | .over B A => OverOnly B ∧ OverOnly A
  | .under _ _ => False

inductive Derivation (Rs : Finset BuszkowskiRule) (allowUnder : Bool) :
    List Formula → Formula → Prop where
  | ax (A : Formula) : Derivation Rs allowUnder [A] A
  | leftOver {Γ Δ₁ Δ₂ : List Formula} {A B C : Formula} :
      Derivation Rs allowUnder Γ A → Derivation Rs allowUnder (Δ₁ ++ B :: Δ₂) C →
      Derivation Rs allowUnder (Δ₁ ++ .over B A :: Γ ++ Δ₂) C
  | rightOver {Γ : List Formula} {A B : Formula} :
      Derivation Rs allowUnder (Γ ++ [A]) B → Derivation Rs allowUnder Γ (.over B A)
  | leftUnder {Γ Δ₁ Δ₂ : List Formula} {A B C : Formula} :
      allowUnder = true →
      Derivation Rs allowUnder Γ A → Derivation Rs allowUnder (Δ₁ ++ B :: Δ₂) C →
      Derivation Rs allowUnder (Δ₁ ++ Γ ++ .under A B :: Δ₂) C
  | rightUnder {Γ : List Formula} {A B : Formula} :
      allowUnder = true →
      Derivation Rs allowUnder (A :: Γ) B → Derivation Rs allowUnder Γ (.under A B)
  | b1 {Γ₁ Γ₂ : List Formula} {p q r : ℕ} :
      BuszkowskiRule.b1 p q r ∈ Rs →
      Derivation Rs allowUnder Γ₁ (.prim p) → Derivation Rs allowUnder Γ₂ (.prim q) →
      Derivation Rs allowUnder (Γ₁ ++ Γ₂) (.prim r)
  | b2 {Γ : List Formula} {p q r : ℕ} :
      BuszkowskiRule.b2 p q r ∈ Rs →
      Derivation Rs allowUnder (Γ ++ [.prim q]) (.prim p) →
      Derivation Rs allowUnder Γ (.prim r)

/-- The pair $P = (P_1, P_2)$ of derivability relations of the Lambek calculus $L^* + R$ and
of its right-division fragment $L^*_/ + R$, for a finite set $R$ (the argument `Rs`) of
Buszkowski rules. Formulas are built from primitive types $p_k$, $k \in \mathbb{N}$
(`prim k`), with right division $B/A$ (`over B A`) and left division $A\backslash B$
(`under A B`); an antecedent is a finite, possibly empty sequence of formulas. For every
antecedent $\Gamma$ and formula $A$, $P_1(\Gamma, A)$ holds exactly when the sequent
$\Gamma \to A$ is derivable from the identity axioms $D \to D$ (for every formula $D$), the
four division rules and the rules in $R$: $(/\to)$: from $\Gamma \to A$ and
$\Delta_1, B, \Delta_2 \to C$ derive $\Delta_1, B/A, \Gamma, \Delta_2 \to C$; $(\to/)$: from
$\Gamma, A \to B$ derive $\Gamma \to B/A$; $(\backslash\to)$: from $\Gamma \to A$ and
$\Delta_1, B, \Delta_2 \to C$ derive $\Delta_1, \Gamma, A\backslash B, \Delta_2 \to C$;
$(\to\backslash)$: from $A, \Gamma \to B$ derive $\Gamma \to A\backslash B$. $P_2(\Gamma, A)$
holds exactly when $A$ and every formula of $\Gamma$ use only right division $/$ and
$\Gamma \to A$ is derivable without the two $\backslash$ rules. There is no primitive cut
rule. Each Buszkowski rule fixes primitive types $p, q, r$, with premises $\Gamma_1 \to p$,
$\Gamma_2 \to q$ and conclusion $\Gamma_1, \Gamma_2 \to r$ ($B_1$), or premise
$\Gamma, q \to p$ and conclusion $\Gamma \to r$ ($B_2$), over possibly empty antecedents.

Source: M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus
with a relevant modality", Formal Grammar 2015/2016, LNCS 9804 (2016), pp. 240–256,
doi:10.1007/978-3-662-53042-9_14; arXiv:1601.06303v4, §1, pp. 1–2 and §3, pp. 5 and 10,
https://arxiv.org/abs/1601.06303v4. -/
public def lambekCalculusWithBuszkowskiRules (Rs : Finset BuszkowskiRule) :
    { P : (List Formula → Formula → Prop) × (List Formula → Formula → Prop) //
      (∀ Γ A, P.1 Γ A ↔ Derivation Rs true Γ A) ∧
      (∀ Γ A, P.2 Γ A ↔
        (OverOnly A ∧ (∀ B ∈ Γ, OverOnly B) ∧ Derivation Rs false Γ A)) } :=
  ⟨(Derivation Rs true,
      fun Γ A => OverOnly A ∧ (∀ B ∈ Γ, OverOnly B) ∧ Derivation Rs false Γ A),
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end MathlibExt.Logic.LambekCalculusWithBuszkowskiRulesWanted
