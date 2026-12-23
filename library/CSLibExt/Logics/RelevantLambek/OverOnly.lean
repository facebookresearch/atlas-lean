/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.RelevantLambek

/-!
# The right-division fragment of the Lambek calculus with a relevant modality

In a cut-free derivation, absence of left division in the conclusion propagates to every
premise. In particular, neither left-division rule can occur in a proof of such a sequent.
-/

@[expose] public section

namespace MathlibExt.Logic.LambekCalculusWithRelevantModalityWanted

open Cslib.RelevantLambek (Derivable)

/-- Formulas of `!L*`: primitive types, `B / A` (`over B A`), `A \ B` (`under A B`),
and the relevant modality `!A` (`bang A`). -/
abbrev Formula := Cslib.RelevantLambek.Formula Nat

/-- The primitive type with index `k`. -/
abbrev Formula.prim (k : Nat) : Formula := .atom k

/-- Formulas of the fragment with only `/` and `!`. -/
def OverOnly : Formula → Prop
  | .atom _ => True
  | .over B A => OverOnly B ∧ OverOnly A
  | .under _ _ => False
  | .bang A => OverOnly A

/-- Derivations using all rules of `!L*` except the two left-division rules. The restriction
on the rules is separate from the restriction `OverOnly` on the formulas of a sequent. -/
inductive OverDerivation : List Formula → Formula → Prop where
  | ax (A) : OverDerivation [A] A
  | overL {Γ Δ₁ Δ₂ A B C} : OverDerivation Γ A → OverDerivation (Δ₁ ++ B :: Δ₂) C →
      OverDerivation (Δ₁ ++ .over B A :: Γ ++ Δ₂) C
  | overR {Γ A B} : OverDerivation (Γ ++ [A]) B → OverDerivation Γ (.over B A)
  | derelict {Γ₁ Γ₂ A C} : OverDerivation (Γ₁ ++ A :: Γ₂) C →
      OverDerivation (Γ₁ ++ .bang A :: Γ₂) C
  | promote {Γ : List Formula} {B} : OverDerivation (Γ.map (.bang ·)) B →
      OverDerivation (Γ.map (.bang ·)) (.bang B)
  | permRight {Δ₁ Δ₂ Γ A C} : OverDerivation (Δ₁ ++ .bang A :: Γ ++ Δ₂) C →
      OverDerivation (Δ₁ ++ Γ ++ .bang A :: Δ₂) C
  | permLeft {Δ₁ Δ₂ Γ A C} : OverDerivation (Δ₁ ++ Γ ++ .bang A :: Δ₂) C →
      OverDerivation (Δ₁ ++ .bang A :: Γ ++ Δ₂) C
  | contract {Δ₁ Δ₂ A C} : OverDerivation (Δ₁ ++ .bang A :: .bang A :: Δ₂) C →
      OverDerivation (Δ₁ ++ .bang A :: Δ₂) C

/-- The cut-free rules of `!L*`, on finite ordered, possibly empty antecedents.
Setting `allowUnder` to `false` removes the two backslash rules; on `OverOnly` sequents
this is the `/`, `!` fragment. There are no cut or weakening constructors. -/
def Derivation (allowUnder : Bool) : List Formula → Formula → Prop :=
  if allowUnder then Derivable else OverDerivation

/-- A derivation not using the left-division rules is a derivation in the full calculus. -/
theorem OverDerivation.derivable {Γ : List Formula} {A : Formula} (d : OverDerivation Γ A) :
    Derivable Γ A := by
  induction d with
  | ax => exact .ax _
  | overL _ _ ih₁ ih₂ => exact .overL ih₁ ih₂
  | overR _ ih => exact .overR ih
  | derelict _ ih => exact .derelict ih
  | promote _ ih => exact .promote ih
  | permRight _ ih => exact .permRight ih
  | permLeft _ ih => exact .permLeft ih
  | contract _ ih => exact .contract ih

/-- If neither the succedent nor any antecedent formula contains left division, a derivation
in `!L*` can be carried out without the two left-division rules. -/
theorem overDerivation_of_derivable {Γ : List Formula} {A : Formula} (d : Derivable Γ A)
    (hA : OverOnly A) (hΓ : ∀ B ∈ Γ, OverOnly B) : OverDerivation Γ A := by
  induction d with
  | ax => exact .ax _
  | overL _ _ ih₁ ih₂ =>
    simp only [List.forall_mem_append, List.forall_mem_cons, OverOnly] at hΓ ih₂
    obtain ⟨⟨h₁, ⟨hB, hArg⟩, hArgs⟩, h₂⟩ := hΓ
    exact .overL (ih₁ hArg hArgs) (ih₂ hA ⟨h₁, hB, h₂⟩)
  | overR _ ih =>
    simp only [OverOnly] at hA
    apply OverDerivation.overR
    apply ih hA.1
    rw [List.forall_mem_append]
    exact ⟨hΓ, by simpa using hA.2⟩
  | @underL Γ Δ₁ Δ₂ A B C => exact (hΓ (.under A B) (by simp)).elim
  | underR => cases hA
  | derelict _ ih =>
    simp only [List.forall_mem_append, List.forall_mem_cons, OverOnly] at hΓ ih
    exact .derelict (ih hA hΓ)
  | promote _ ih => exact .promote (ih hA hΓ)
  | permRight _ ih => exact .permRight (ih hA (by grind))
  | permLeft _ ih => exact .permLeft (ih hA (by grind))
  | contract _ ih => exact .contract (ih hA (by grind))

/-- A sequent relation R satisfies this predicate when (1) for every Γ and A, R(Γ, A) holds
exactly when Γ ⇒ A is derivable with all the rules of `!L*`, and (2) whenever A and every
formula in Γ contain no left division `\`, R(Γ, A) holds exactly when Γ ⇒ A is derivable
without the two left-division rules. -/
def IsRelevantLambekCalculus (R : List Formula → Formula → Prop) : Prop :=
  (∀ (Γ : List Formula) (A : Formula), R Γ A ↔ Derivation true Γ A) ∧
  (∀ (Γ : List Formula) (A : Formula), OverOnly A → (∀ B ∈ Γ, OverOnly B) →
    (R Γ A ↔ Derivation false Γ A))

/-- The Lambek calculus with a relevant modality `!L*` on finite, possibly empty ordered
antecedents, and its conservative `/`, `!` fragment `!L*_/`. When the succedent and all
antecedent formulas omit left division, derivability is equivalent to derivability without
its two rules. The full calculus is generated by identity, the four division rules,
dereliction, promotion with an entirely marked antecedent (including the empty antecedent),
permutation of a marked formula across any sequence in either direction, and adjacent
contraction of marked formulas. Neither weakening nor cut is a primitive rule.

Source: [M. Kanovich, S. Kuznetsov and A. Scedrov, *Undecidability of the Lambek calculus
with a relevant modality* (arXiv:1601.06303v4, §1) (not read; unverified)][kanovich2016relevant]. -/
def lambekCalculusWithRelevantModality :
    { R : List Formula → Formula → Prop // IsRelevantLambekCalculus R } :=
  ⟨Derivable, fun _ _ => Iff.rfl, fun _ _ hA hΓ =>
    ⟨fun d => overDerivation_of_derivable d hA hΓ, OverDerivation.derivable⟩⟩

end MathlibExt.Logic.LambekCalculusWithRelevantModalityWanted
