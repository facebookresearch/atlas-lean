/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Init

/-!
# The Lambek calculus with a relevant modality

The cut-free calculus `!L*` has two divisions and a unary modality. Antecedents are ordered lists
and may be empty. A marked formula can cross a whole list in either direction or contract with an
adjacent copy, but there is no weakening rule.

Source: M. Kanovich, S. Kuznetsov and A. Scedrov, *Undecidability of the Lambek calculus with a
relevant modality*, §1, pp. 1–2 of arXiv:1601.06303v4, DOI: 10.1007/978-3-662-53042-9_14.
-/

@[expose] public section

namespace Cslib.RelevantLambek

/-- Product-free types: `over B A` is right division, `under A B` is left division, and `bang A`
marks an assumption as permitting contraction and permutation. -/
inductive Formula (Atom : Type*) where
  | atom (a : Atom)
  | over (B A : Formula Atom)
  | under (A B : Formula Atom)
  | bang (A : Formula Atom)
  deriving DecidableEq

variable {Atom : Type*}

/-- Derivability in `!L*`, with ordered, possibly empty antecedents. Promotion requires all
antecedent formulas to be marked. Neither cut nor weakening is a primitive rule. -/
inductive Derivable : List (Formula Atom) → Formula Atom → Prop where
  | ax (A) : Derivable [A] A
  | overL {Γ Δ₁ Δ₂ A B C} : Derivable Γ A → Derivable (Δ₁ ++ B :: Δ₂) C →
      Derivable (Δ₁ ++ .over B A :: Γ ++ Δ₂) C
  | overR {Γ A B} : Derivable (Γ ++ [A]) B → Derivable Γ (.over B A)
  | underL {Γ Δ₁ Δ₂ A B C} : Derivable Γ A → Derivable (Δ₁ ++ B :: Δ₂) C →
      Derivable (Δ₁ ++ Γ ++ .under A B :: Δ₂) C
  | underR {Γ A B} : Derivable (A :: Γ) B → Derivable Γ (.under A B)
  | derelict {Γ₁ Γ₂ A C} : Derivable (Γ₁ ++ A :: Γ₂) C → Derivable (Γ₁ ++ .bang A :: Γ₂) C
  | promote {Γ : List (Formula Atom)} {B} : Derivable (Γ.map Formula.bang) B →
      Derivable (Γ.map Formula.bang) (.bang B)
  | permRight {Δ₁ Δ₂ Γ A C} : Derivable (Δ₁ ++ .bang A :: Γ ++ Δ₂) C →
      Derivable (Δ₁ ++ Γ ++ .bang A :: Δ₂) C
  | permLeft {Δ₁ Δ₂ Γ A C} : Derivable (Δ₁ ++ Γ ++ .bang A :: Δ₂) C →
      Derivable (Δ₁ ++ .bang A :: Γ ++ Δ₂) C
  | contract {Δ₁ Δ₂ A C} : Derivable (Δ₁ ++ .bang A :: .bang A :: Δ₂) C →
      Derivable (Δ₁ ++ .bang A :: Δ₂) C

/-- Substitute formulas for atoms, extending through both divisions and the modality. -/
def Formula.subst {β : Type*} (f : Atom → Formula β) : Formula Atom → Formula β
  | .atom a => f a
  | .over b a => .over (b.subst f) (a.subst f)
  | .under a b => .under (a.subst f) (b.subst f)
  | .bang a => .bang (a.subst f)

/-- A derivation remains a derivation after uniform substitution on both sides of its sequent. -/
theorem Derivable.subst {β : Type*} {Γ : List (Formula Atom)} {A : Formula Atom}
    (d : Derivable Γ A) (f : Atom → Formula β) :
    Derivable (Γ.map (Formula.subst f)) (A.subst f) := by
  induction d with
  | ax => exact .ax _
  | overL _ _ ih₁ ih₂ =>
    simp only [List.map_append, List.map_cons, Formula.subst] at *
    exact .overL ih₁ ih₂
  | overR _ ih =>
    simp only [List.map_append, List.map_cons, List.map_nil] at ih
    exact .overR ih
  | underL _ _ ih₁ ih₂ =>
    simp only [List.map_append, List.map_cons, Formula.subst] at *
    exact .underL ih₁ ih₂
  | underR _ ih => exact .underR ih
  | derelict _ ih =>
    simp only [List.map_append, List.map_cons, Formula.subst] at *
    exact .derelict ih
  | promote d ih =>
    have swap : Formula.subst f ∘ Formula.bang = Formula.bang ∘ Formula.subst f := by
      funext a
      rfl
    simpa only [List.map_map, swap, Formula.subst] using
      (Derivable.promote (Γ := List.map (Formula.subst f) _)
        (by simpa only [List.map_map, swap] using ih))
  | permRight _ ih =>
    simp only [List.map_append, List.map_cons, Formula.subst] at *
    exact .permRight ih
  | permLeft _ ih =>
    simp only [List.map_append, List.map_cons, Formula.subst] at *
    exact .permLeft ih
  | contract _ ih =>
    simp only [List.map_append, List.map_cons, Formula.subst] at *
    exact .contract ih

end Cslib.RelevantLambek
