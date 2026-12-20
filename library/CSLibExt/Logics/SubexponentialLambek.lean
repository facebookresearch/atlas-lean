/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Defs.Unbundled

/-!
# The Lambek calculus with subexponentials

The cut-free calculus `SMALC` has ordered, possibly empty antecedents and a family of labeled
modalities. The structural permissions determine which labels admit weakening, either direction
of non-local contraction, and exchange. Promotion can use only marked assumptions whose labels
dominate the conclusion label. The calculus `SMALC_Σ` of a signature `S` is
`Derivable S.toPermissions`.

Source: M. Kanovich, S. Kuznetsov, V. Nigam and A. Scedrov, *Subexponentials in non-commutative
linear logic*, §2, pp. 3–5 of arXiv:1709.03607v1, DOI: 10.1017/S0960129518000117.
-/

@[expose] public section

namespace Cslib.SubexponentialLambek

/-- Structural permissions on a finite preordered set of labels: the upper sets of labels that
admit weakening, non-local contraction and exchange. -/
structure Permissions (I : Type*) [Preorder I] [Finite I] where
  weakening : Set I
  contraction : Set I
  exchange : Set I
  weakening_upper : IsUpperSet weakening
  contraction_upper : IsUpperSet contraction
  exchange_upper : IsUpperSet exchange

/-- A subexponential signature: structural permissions on a finite preordered set of labels in
which every label that admits weakening and contraction also admits exchange. Non-local
contraction together with weakening suffices for exchange, hence the inclusion among the three
upper sets. -/
structure Signature (I : Type*) [Preorder I] [Finite I] extends Permissions I where
  inter_subset : weakening ∩ contraction ⊆ exchange

/-- Multiplicative-additive types with left and right division and a subexponential per label. -/
inductive Formula (I Atom : Type*) where
  | atom (a : Atom)
  | unit
  | prod (A B : Formula I Atom)
  | over (B A : Formula I Atom)
  | under (A B : Formula I Atom)
  | meet (A B : Formula I Atom)
  | join (A B : Formula I Atom)
  | bang (s : I) (A : Formula I Atom)
  deriving DecidableEq

variable {I Atom : Type*} [Preorder I] [Finite I]

omit [Preorder I] [Finite I] in
/-- Attach the labels in a list of labeled assumptions, preserving their order. -/
def marked (Γ : List (I × Formula I Atom)) : List (Formula I Atom) :=
  Γ.map fun (s, A) ↦ .bang s A

/-- Derivability without cut in the ordered multiplicative-additive Lambek calculus. Weakening,
contraction and exchange below always test the label of the formula being acted on. -/
inductive Derivable (S : Permissions I) : List (Formula I Atom) → Formula I Atom → Prop where
  | ax (A) : Derivable S [A] A
  | prodL {Γ₁ Γ₂ A B C} : Derivable S (Γ₁ ++ A :: B :: Γ₂) C →
      Derivable S (Γ₁ ++ .prod A B :: Γ₂) C
  | prodR {Γ₁ Γ₂ A B} : Derivable S Γ₁ A → Derivable S Γ₂ B → Derivable S (Γ₁ ++ Γ₂) (.prod A B)
  | overL {Γ Γ₁ Γ₂ A B C} : Derivable S Γ A → Derivable S (Γ₁ ++ B :: Γ₂) C →
      Derivable S (Γ₁ ++ .over B A :: Γ ++ Γ₂) C
  | overR {Γ A B} : Derivable S (Γ ++ [A]) B → Derivable S Γ (.over B A)
  | underL {Γ Γ₁ Γ₂ A B C} : Derivable S Γ A → Derivable S (Γ₁ ++ B :: Γ₂) C →
      Derivable S (Γ₁ ++ Γ ++ .under A B :: Γ₂) C
  | underR {Γ A B} : Derivable S (A :: Γ) B → Derivable S Γ (.under A B)
  | unitL {Γ₁ Γ₂ C} : Derivable S (Γ₁ ++ Γ₂) C → Derivable S (Γ₁ ++ .unit :: Γ₂) C
  | unitR : Derivable S [] .unit
  | meetL₁ {Γ₁ Γ₂ A B C} : Derivable S (Γ₁ ++ A :: Γ₂) C → Derivable S (Γ₁ ++ .meet A B :: Γ₂) C
  | meetL₂ {Γ₁ Γ₂ A B C} : Derivable S (Γ₁ ++ B :: Γ₂) C → Derivable S (Γ₁ ++ .meet A B :: Γ₂) C
  | meetR {Γ A B} : Derivable S Γ A → Derivable S Γ B → Derivable S Γ (.meet A B)
  | joinL {Γ₁ Γ₂ A B C} : Derivable S (Γ₁ ++ A :: Γ₂) C → Derivable S (Γ₁ ++ B :: Γ₂) C →
      Derivable S (Γ₁ ++ .join A B :: Γ₂) C
  | joinR₁ {Γ A B} : Derivable S Γ A → Derivable S Γ (.join A B)
  | joinR₂ {Γ A B} : Derivable S Γ B → Derivable S Γ (.join A B)
  | derelict {Γ₁ Γ₂ s A C} : Derivable S (Γ₁ ++ A :: Γ₂) C → Derivable S (Γ₁ ++ .bang s A :: Γ₂) C
  | promote {Γ : List (I × Formula I Atom)} {s B} : (∀ p ∈ Γ, s ≤ p.1) →
      Derivable S (marked Γ) B → Derivable S (marked Γ) (.bang s B)
  | weaken {Γ₁ Γ₂ s A C} : s ∈ S.weakening → Derivable S (Γ₁ ++ Γ₂) C →
      Derivable S (Γ₁ ++ .bang s A :: Γ₂) C
  | contractLeft {Γ₁ Γ₂ Δ s A C} : s ∈ S.contraction →
      Derivable S (Γ₁ ++ .bang s A :: Δ ++ .bang s A :: Γ₂) C →
      Derivable S (Γ₁ ++ .bang s A :: Δ ++ Γ₂) C
  | contractRight {Γ₁ Γ₂ Δ s A C} : s ∈ S.contraction →
      Derivable S (Γ₁ ++ .bang s A :: Δ ++ .bang s A :: Γ₂) C →
      Derivable S (Γ₁ ++ Δ ++ .bang s A :: Γ₂) C
  | exchangeLeft {Γ₁ Γ₂ Δ s A C} : s ∈ S.exchange →
      Derivable S (Γ₁ ++ Δ ++ .bang s A :: Γ₂) C → Derivable S (Γ₁ ++ .bang s A :: Δ ++ Γ₂) C
  | exchangeRight {Γ₁ Γ₂ Δ s A C} : s ∈ S.exchange →
      Derivable S (Γ₁ ++ .bang s A :: Δ ++ Γ₂) C → Derivable S (Γ₁ ++ Δ ++ .bang s A :: Γ₂) C

/-- **Weakening and contraction give rightward exchange.** If the label `s` admits weakening and
contraction, then any derivation of `Γ₁, !ˢA, Δ, Γ₂ ⇒ C` gives a derivation of
`Γ₁, Δ, !ˢA, Γ₂ ⇒ C`, whatever labels admit exchange. The proof adds one weakening and one
non-local contraction; it adds no exchange step. -/
theorem Derivable.exchangeRight_of_weaken_contract {S : Permissions I} {s : I}
    {A C : Formula I Atom} {Γ₁ Γ₂ Δ : List (Formula I Atom)}
    (hw : s ∈ S.weakening) (hc : s ∈ S.contraction)
    (d : Derivable S (Γ₁ ++ .bang s A :: Δ ++ Γ₂) C) :
    Derivable S (Γ₁ ++ Δ ++ .bang s A :: Γ₂) C := by
  apply Derivable.contractRight (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ := Δ) hc
  simpa only [List.append_assoc, List.cons_append] using
    (Derivable.weaken (Γ₁ := Γ₁ ++ .bang s A :: Δ) (Γ₂ := Γ₂) (A := A) hw d)

end Cslib.SubexponentialLambek
