/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.SubexponentialLambek
import Mathlib.Tactic.Tauto

/-! # Conservative multiplicative fragments of the Lambek calculus with subexponentials -/

@[expose] public section

namespace Cslib.SubexponentialLambek

/-- The two multiplicative fragments: without the unit (`slc`) and with it (`slcOne`). -/
inductive MultiplicativeFragment
  | slc
  | slcOne
  deriving DecidableEq

/-- Membership in the language of the fragment, including inside the scopes of bangs. -/
def Formula.InFragment {I Atom : Type*} (f : MultiplicativeFragment) : Formula I Atom → Prop
  | .atom _ => True
  | .unit => f = .slcOne
  | .prod A B | .under A B | .over A B => A.InFragment f ∧ B.InFragment f
  | .meet _ _ | .join _ _ => False
  | .bang _ A => A.InFragment f

variable {I Atom : Type*} [Preorder I] [Finite I]

omit [Preorder I] [Finite I] in
/-- All antecedent formulas and the succedent are in the language of `f`. -/
def SequentInFragment (f : MultiplicativeFragment) (Γ : List (Formula I Atom))
    (C : Formula I Atom) : Prop :=
  (∀ A ∈ Γ, A.InFragment f) ∧ C.InFragment f

/-- The sequent has a derivation that uses only the language and rules of the indicated fragment.
The index `d : Derivable S Γ C` is irrelevant: `Derivable` is a proposition, so the predicate does
not inspect a particular proof. Its constructors follow those of `Derivable`; the additive rules
are omitted, and the unit rules are present only in the fragment with unit. -/
inductive FragmentProof (f : MultiplicativeFragment) (S : Permissions I) :
    {Γ : List (Formula I Atom)} → {C : Formula I Atom} → Derivable S Γ C → Prop where
  | ax {A : Formula I Atom} : A.InFragment f → FragmentProof f S (Derivable.ax A)
  | prodL {Γ₁ Γ₂ A B C} {d : Derivable S (Γ₁ ++ A :: B :: Γ₂) C} :
      FragmentProof f S d → FragmentProof f S (Derivable.prodL (Γ₁ := Γ₁) (Γ₂ := Γ₂) d)
  | prodR {Γ₁ Γ₂ A B} {d : Derivable S Γ₁ A} {e : Derivable S Γ₂ B} :
      FragmentProof f S d → FragmentProof f S e → FragmentProof f S (Derivable.prodR d e)
  | underL {Γ₁ Γ₂ P A B C} {d : Derivable S P A} {e : Derivable S (Γ₁ ++ B :: Γ₂) C} :
      FragmentProof f S d → FragmentProof f S e →
      FragmentProof f S (Derivable.underL (Γ₁ := Γ₁) (Γ₂ := Γ₂) d e)
  | underR {P A B} {d : Derivable S (A :: P) B} :
      FragmentProof f S d → FragmentProof f S (Derivable.underR d)
  | overL {Γ₁ Γ₂ P A B C} {d : Derivable S P A} {e : Derivable S (Γ₁ ++ B :: Γ₂) C} :
      FragmentProof f S d → FragmentProof f S e →
      FragmentProof f S (Derivable.overL (Γ₁ := Γ₁) (Γ₂ := Γ₂) d e)
  | overR {P A B} {d : Derivable S (P ++ [A]) B} :
      FragmentProof f S d → FragmentProof f S (Derivable.overR (Γ := P) d)
  | unitL {Γ₁ Γ₂ C} {d : Derivable S (Γ₁ ++ Γ₂) C} : f = .slcOne → FragmentProof f S d →
      FragmentProof f S (Derivable.unitL (Γ₁ := Γ₁) (Γ₂ := Γ₂) d)
  | unitR : f = .slcOne → FragmentProof f S (Derivable.unitR (S := S) (Atom := Atom))
  | derelict {Γ₁ Γ₂ s A C} {d : Derivable S (Γ₁ ++ A :: Γ₂) C} :
      FragmentProof f S d → FragmentProof f S (Derivable.derelict (Γ₁ := Γ₁) (Γ₂ := Γ₂) (s := s) d)
  | promote {Γ : List (I × Formula I Atom)} {s B} {d : Derivable S (marked Γ) B}
      (h : ∀ p ∈ Γ, s ≤ p.1) : FragmentProof f S d → FragmentProof f S (Derivable.promote h d)
  | weaken {Γ₁ Γ₂ s A C} {d : Derivable S (Γ₁ ++ Γ₂) C} (h : s ∈ S.weakening) :
      A.InFragment f → FragmentProof f S d →
      FragmentProof f S (Derivable.weaken (Γ₁ := Γ₁) (Γ₂ := Γ₂) (A := A) h d)
  | contractLeft {Γ₁ Γ₂ Δ s A C} {d : Derivable S (Γ₁ ++ .bang s A :: Δ ++ .bang s A :: Γ₂) C}
      (h : s ∈ S.contraction) : FragmentProof f S d →
      FragmentProof f S (Derivable.contractLeft (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ := Δ) h d)
  | contractRight {Γ₁ Γ₂ Δ s A C} {d : Derivable S (Γ₁ ++ .bang s A :: Δ ++ .bang s A :: Γ₂) C}
      (h : s ∈ S.contraction) : FragmentProof f S d →
      FragmentProof f S (Derivable.contractRight (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ := Δ) h d)
  | exchangeLeft {Γ₁ Γ₂ Δ s A C} {d : Derivable S (Γ₁ ++ Δ ++ .bang s A :: Γ₂) C}
      (h : s ∈ S.exchange) : FragmentProof f S d →
      FragmentProof f S (Derivable.exchangeLeft (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ := Δ) h d)
  | exchangeRight {Γ₁ Γ₂ Δ s A C} {d : Derivable S (Γ₁ ++ .bang s A :: Δ ++ Γ₂) C}
      (h : s ∈ S.exchange) : FragmentProof f S d →
      FragmentProof f S (Derivable.exchangeRight (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ := Δ) h d)

local macro "fragment_from " h:ident : tactic =>
  `(tactic| (simp only [SequentInFragment, List.forall_mem_append, List.forall_mem_cons,
    Formula.InFragment] at $h ⊢; tauto))

private theorem FragmentProof.of_derivable {f : MultiplicativeFragment} {S : Permissions I}
    {Γ : List (Formula I Atom)} {C : Formula I Atom} (d : Derivable S Γ C)
    (h : SequentInFragment f Γ C) : FragmentProof f S d := by
  induction d with
  | ax _ => exact .ax h.2
  | prodL _ ih => exact .prodL (ih (by fragment_from h))
  | prodR _ _ ih₁ ih₂ => exact .prodR (ih₁ (by fragment_from h)) (ih₂ (by fragment_from h))
  | underL _ _ ih₁ ih₂ => exact .underL (ih₁ (by fragment_from h)) (ih₂ (by fragment_from h))
  | underR _ ih => exact .underR (ih (by fragment_from h))
  | overL _ _ ih₁ ih₂ => exact .overL (ih₁ (by fragment_from h)) (ih₂ (by fragment_from h))
  | overR _ ih => exact .overR (ih (by fragment_from h))
  | unitL _ ih => exact .unitL (by fragment_from h) (ih (by fragment_from h))
  | unitR => exact .unitR h.2
  | meetL₁ _ _ => exact False.elim (by fragment_from h)
  | meetL₂ _ _ => exact False.elim (by fragment_from h)
  | meetR _ _ _ _ => exact False.elim (by fragment_from h)
  | joinL _ _ _ _ => exact False.elim (by fragment_from h)
  | joinR₁ _ _ => exact False.elim (by fragment_from h)
  | joinR₂ _ _ => exact False.elim (by fragment_from h)
  | derelict _ ih => exact .derelict (ih (by fragment_from h))
  | promote hp _ ih => exact .promote hp (ih ⟨h.1, h.2⟩)
  | weaken hp _ ih => exact .weaken hp (by fragment_from h) (ih (by fragment_from h))
  | contractLeft hp _ ih => exact .contractLeft hp (ih (by fragment_from h))
  | contractRight hp _ ih => exact .contractRight hp (ih (by fragment_from h))
  | exchangeLeft hp _ ih => exact .exchangeLeft hp (ih (by fragment_from h))
  | exchangeRight hp _ ih => exact .exchangeRight hp (ih (by fragment_from h))

/-- **SLC.** The unit-free multiplicative Lambek calculus with subexponentials admits atoms,
product, both divisions and bangs. The sequent must have a derivation that uses only those
formulas and rules; the ordered antecedent may be empty.

Source: [M. Kanovich, S. Kuznetsov, V. Nigam and A. Scedrov,
*Subexponentials in non-commutative linear logic*
(arXiv:1709.03607v1, §2, p. 5)][kanovich2019subexponentials]. -/
def SLC (S : Signature I) (Γ : List (Formula I Atom)) (C : Formula I Atom) : Prop :=
  SequentInFragment .slc Γ C ∧ ∃ d : Derivable S.toPermissions Γ C,
    FragmentProof .slc S.toPermissions d

/-- **SLC with unit.** The fragment of SMALC with product, both divisions, bangs and the unit,
with no additive connectives. The sequent must have a derivation that uses only the rules of that
fragment.

Source: [M. Kanovich, S. Kuznetsov, V. Nigam and A. Scedrov,
*Subexponentials in non-commutative linear logic*
(arXiv:1709.03607v1, §2, p. 5)][kanovich2019subexponentials]. -/
def SLCOne (S : Signature I) (Γ : List (Formula I Atom)) (C : Formula I Atom) : Prop :=
  SequentInFragment .slcOne Γ C ∧ ∃ d : Derivable S.toPermissions Γ C,
    FragmentProof .slcOne S.toPermissions d

/-- **The unit-free fragment is conservative.** On sequents in the language of SLC,
SLC derivability is equivalent to cut-free SMALC derivability.

Source: [M. Kanovich, S. Kuznetsov, V. Nigam and A. Scedrov,
*Subexponentials in non-commutative linear logic*
(arXiv:1709.03607v1, §2, p. 5)][kanovich2019subexponentials]. -/
theorem slc_conservative (S : Signature I) {Γ : List (Formula I Atom)} {C : Formula I Atom}
    (h : SequentInFragment .slc Γ C) : SLC S Γ C ↔ Derivable S.toPermissions Γ C :=
  ⟨fun ⟨_, d, _⟩ ↦ d, fun d ↦ ⟨h, d, FragmentProof.of_derivable d h⟩⟩

/-- **The multiplicative fragment with unit is conservative.** On sequents in the language
of SLC with unit, its derivability is equivalent to cut-free SMALC derivability.

Source: [M. Kanovich, S. Kuznetsov, V. Nigam and A. Scedrov,
*Subexponentials in non-commutative linear logic*
(arXiv:1709.03607v1, §2, p. 5)][kanovich2019subexponentials]. -/
theorem slcOne_conservative (S : Signature I) {Γ : List (Formula I Atom)} {C : Formula I Atom}
    (h : SequentInFragment .slcOne Γ C) : SLCOne S Γ C ↔ Derivable S.toPermissions Γ C :=
  ⟨fun ⟨_, d, _⟩ ↦ d, fun d ↦ ⟨h, d, FragmentProof.of_derivable d h⟩⟩

end Cslib.SubexponentialLambek
