/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LambekCalculusDerivabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# LAMBEK CALCULUS DERIVABILITY belongs to NP

Membership of `lambekCalculusDerivabilityDec` in `Cslib.Complexity.NP`, derived here by cut
elimination for the Lambek calculus `L` ([M. Pentus, *Lambek calculus is NP-complete*
(Section 1)][pentus2006lambek] (not read; unverified)) together with a quadratic-size proof-table
certificate verified in polynomial time.

Every derivable sequent `Γ → A` of `L` has a cut-free derivation whose axioms are primitive
`pₖ → pₖ`, because composite axioms expand inductively and the cut rule is admissible in the
cut-free calculus (induction on the cut-formula size, then on the sum of derivation sizes). In the
postfix encoding `parse`, each type `T` has a unique token list `toTokens T` satisfying
`parse t [] = some T ↔ t = toTokens T`, and every non-axiom cut-free rule strictly decreases the
total token count of a sequent by at least one. A certificate lists one row per node of a cut-free
derivation, recording its sequent, rule tag, active subtype token lists, and context split. The
verifier checks every row locally against the table, so soundness follows by strong induction on
the sequent token count, while completeness and a quadratic bit-length bound follow from the
subformula and linear node-count properties of cut-free derivations.

Domain of raw helpers: the raw bit-string comparisons and row checks agree with their decoded
counterparts on all bit strings that decode under `MetaMathlibExt.BitstringEncoding` (including
noncanonical binary `ℕ` payloads), and `verify` checks decodability of both the instance and the
certificate before running `checkRaw`.

## References

- [M. Pentus, *Lambek calculus is NP-complete*][pentus2006lambek] (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Cut-free calculus and cut elimination -/

private def typeSize : LType → ℕ
  | .prim _ => 1
  | .mul A B => typeSize A + typeSize B + 1
  | .over B A => typeSize B + typeSize A + 1
  | .under A B => typeSize A + typeSize B + 1

private def connCount : LType → ℕ
  | .prim _ => 0
  | .mul A B => connCount A + connCount B + 1
  | .over B A => connCount B + connCount A + 1
  | .under A B => connCount A + connCount B + 1

private theorem typeSize_eq_two_mul_connCount (T : LType) :
    typeSize T = 2 * connCount T + 1 := by
  induction T with
  | prim _ => rfl
  | mul A B ihA ihB => simp [typeSize, connCount, ihA, ihB]; omega
  | over B A ihB ihA => simp [typeSize, connCount, ihB, ihA]; omega
  | under A B ihA ihB => simp [typeSize, connCount, ihA, ihB]; omega

private inductive CFProof : List LType → LType → Type where
  | ax (k : ℕ) : CFProof [.prim k] (.prim k)
  | rightOver {Ψ : List LType} {A B : LType} :
      Ψ ≠ [] → CFProof (Ψ ++ [A]) B → CFProof Ψ (.over B A)
  | leftOver {Φ Γ Δ : List LType} {A B C : LType} :
      CFProof Φ A → CFProof (Γ ++ B :: Δ) C → CFProof (Γ ++ .over B A :: Φ ++ Δ) C
  | rightUnder {Ψ : List LType} {A B : LType} :
      Ψ ≠ [] → CFProof (A :: Ψ) B → CFProof Ψ (.under A B)
  | leftUnder {Φ Γ Δ : List LType} {A B C : LType} :
      CFProof Φ A → CFProof (Γ ++ B :: Δ) C → CFProof (Γ ++ Φ ++ .under A B :: Δ) C
  | rightMul {Γ Δ : List LType} {A B : LType} :
      CFProof Γ A → CFProof Δ B → CFProof (Γ ++ Δ) (.mul A B)
  | leftMul {Γ Δ : List LType} {A B C : LType} :
      CFProof (Γ ++ A :: B :: Δ) C → CFProof (Γ ++ .mul A B :: Δ) C

private def CFProof.size : {Γ : List LType} → {A : LType} → CFProof Γ A → ℕ
  | _, _, .ax _ => 1
  | _, _, .rightOver _ d => d.size + 1
  | _, _, .leftOver d₁ d₂ => d₁.size + d₂.size + 1
  | _, _, .rightUnder _ d => d.size + 1
  | _, _, .leftUnder d₁ d₂ => d₁.size + d₂.size + 1
  | _, _, .rightMul d₁ d₂ => d₁.size + d₂.size + 1
  | _, _, .leftMul d => d.size + 1

private theorem CFProof.nonempty {Γ : List LType} {A : LType} (d : CFProof Γ A) : Γ ≠ [] := by
  induction d with
  | ax _ => simp
  | rightOver h _ _ => exact h
  | leftOver _ _ _ _ => simp
  | rightUnder h _ _ => exact h
  | leftUnder _ _ _ _ => simp
  | rightMul _ _ ih₁ _ => exact List.append_ne_nil_of_left_ne_nil ih₁ _
  | leftMul _ _ => simp

private def etaExpand : (A : LType) → CFProof [A] A
  | .prim k => .ax k
  | .mul A B =>
    .leftMul (Γ := []) (Δ := []) (.rightMul (Γ := [A]) (Δ := [B]) (etaExpand A) (etaExpand B))
  | .over B A =>
    .rightOver (Ψ := [.over B A]) (by simp)
      (.leftOver (Γ := []) (Φ := [A]) (Δ := []) (etaExpand A) (etaExpand B))
  | .under A B =>
    .rightUnder (Ψ := [.under A B]) (by simp)
      (.leftUnder (Γ := []) (Φ := [A]) (Δ := []) (etaExpand A) (etaExpand B))

private theorem append_cons_eq_singleton {α : Type} {Γ Δ : List α} {B A : α}
    (h : Γ ++ B :: Δ = [A]) : Γ = [] ∧ B = A ∧ Δ = [] := by
  cases Γ with
  | nil => simpa using h
  | cons x xs =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact absurd h.2 (by simp)

private theorem append_cons_eq_append {α : Type} {Γ Δ Λ₁ Λ₂ : List α} {B : α}
    (h : Γ ++ B :: Δ = Λ₁ ++ Λ₂) :
    (∃ Δ₁, Λ₁ = Γ ++ B :: Δ₁ ∧ Δ = Δ₁ ++ Λ₂) ∨
    (∃ Γ₂, Λ₂ = Γ₂ ++ B :: Δ ∧ Γ = Λ₁ ++ Γ₂) := by
  rcases List.append_eq_append_iff.mp h with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩
  · cases a with
    | nil => exact Or.inr ⟨[], by simpa using ha.symm, by simp⟩
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at ha
      exact Or.inl ⟨xs, by simp [ha.1], ha.2⟩
  · exact Or.inr ⟨a, ha, rfl⟩

private theorem append_cons_eq_append_cons {α : Type} {Γ Δ Γ' Δ' : List α} {B F : α}
    (h : Γ ++ B :: Δ = Γ' ++ F :: Δ') :
    (∃ M, Γ' = Γ ++ B :: M ∧ Δ = M ++ F :: Δ') ∨
    (Γ = Γ' ∧ B = F ∧ Δ = Δ') ∨
    (∃ M, Δ' = M ++ B :: Δ ∧ Γ = Γ' ++ F :: M) := by
  rcases List.append_eq_append_iff.mp h with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩
  · cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at ha
      exact Or.inr (Or.inl ⟨by simp, ha.1, ha.2⟩)
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at ha
      exact Or.inl ⟨xs, by simp [ha.1], ha.2⟩
  · cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at ha
      exact Or.inr (Or.inl ⟨by simp, ha.1.symm, ha.2.symm⟩)
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at ha
      exact Or.inr (Or.inr ⟨xs, ha.2, by simp [ha.1]⟩)

private def CFProof.castCtx {Γ Γ' : List LType} {A : LType} (h : Γ = Γ') (d : CFProof Γ A) :
    CFProof Γ' A := h ▸ d

private theorem CFProof.size_castCtx {Γ Γ' : List LType} {A : LType} (h : Γ = Γ')
    (d : CFProof Γ A) : (d.castCtx h).size = d.size := by
  subst h; rfl

private def CFProof.isRight : {Γ : List LType} → {A : LType} → CFProof Γ A → Bool
  | _, _, .rightOver _ _ => true
  | _, _, .rightUnder _ _ => true
  | _, _, .rightMul _ _ => true
  | _, _, _ => false

private theorem cut_admissible (m : ℕ) :
    ∀ (n : ℕ) {Φ Γ Δ : List LType} {A B : LType}
      (d₁ : CFProof Φ B) (d₂ : CFProof (Γ ++ B :: Δ) A),
      typeSize B ≤ m → d₁.size + d₂.size ≤ n → Nonempty (CFProof (Γ ++ Φ ++ Δ) A) := by
  induction m using Nat.strong_induction_on with
  | ind m ihm =>
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro Φ Γ Δ A B d₁ d₂ hm hn
      by_cases hR : d₁.isRight
      · -- `d₁` is a right rule (`rightOver`, `rightUnder`, `rightMul`), so `B` is principal.
        generalize hseq : Γ ++ B :: Δ = Λ at d₂
        cases d₂ with
        | ax k =>
          obtain ⟨rfl, rfl, rfl⟩ := append_cons_eq_singleton hseq
          exact ⟨by simpa using d₁⟩
        | @rightOver Ψ X Y hne d₂' =>
          subst hseq
          let d₂'' : CFProof (Γ ++ B :: (Δ ++ [X])) Y :=
            d₂'.castCtx (by simp [List.append_assoc])
          have ⟨d⟩ := ihn (d₁.size + d₂''.size)
            (by simp only [d₂'', CFProof.size_castCtx, CFProof.size] at hn ⊢; omega)
            d₁ d₂'' hm le_rfl
          have d' : CFProof ((Γ ++ Φ ++ Δ) ++ [X]) Y :=
            d.castCtx (by simp [List.append_assoc])
          have hne' : Γ ++ Φ ++ Δ ≠ [] := by
            intro h
            have hΦ : Φ = [] := by
              simp only [List.append_eq_nil_iff] at h
              exact h.1.2
            exact d₁.nonempty hΦ
          exact ⟨CFProof.rightOver hne' d'⟩
        | @rightUnder Ψ X Y hne d₂' =>
          subst hseq
          let d₂'' : CFProof ((X :: Γ) ++ B :: Δ) Y :=
            d₂'.castCtx (by simp [List.cons_append])
          have ⟨d⟩ := ihn (d₁.size + d₂''.size)
            (by simp only [d₂'', CFProof.size_castCtx, CFProof.size] at hn ⊢; omega)
            d₁ d₂'' hm le_rfl
          have d' : CFProof (X :: (Γ ++ Φ ++ Δ)) Y :=
            d.castCtx (by simp [List.cons_append])
          have hne' : Γ ++ Φ ++ Δ ≠ [] := by
            intro h
            have hΦ : Φ = [] := by
              simp only [List.append_eq_nil_iff] at h
              exact h.1.2
            exact d₁.nonempty hΦ
          exact ⟨CFProof.rightUnder hne' d'⟩
        | @rightMul Λ₁ Λ₂ X Y d₂a d₂b =>
          rcases append_cons_eq_append hseq with ⟨Δ₁, rfl, rfl⟩ | ⟨Γ₂, rfl, rfl⟩
          · have ⟨d⟩ := ihn (d₁.size + d₂a.size) (by simp only [CFProof.size] at hn; omega)
              d₁ d₂a hm le_rfl
            exact ⟨(CFProof.rightMul d d₂b).castCtx (by simp [List.append_assoc])⟩
          · have ⟨d⟩ := ihn (d₁.size + d₂b.size) (by simp only [CFProof.size] at hn; omega)
              d₁ d₂b hm le_rfl
            exact ⟨(CFProof.rightMul d₂a d).castCtx (by simp [List.append_assoc])⟩
        | @leftMul Γ' Δ' X Y _ d₂' =>
          rcases append_cons_eq_append_cons hseq with
            ⟨M, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
          · let d₂'' : CFProof (Γ ++ B :: (M ++ X :: Y :: Δ')) A :=
              d₂'.castCtx (by simp [List.append_assoc])
            have ⟨d⟩ := ihn (d₁.size + d₂''.size)
              (by simp only [d₂'', CFProof.size_castCtx, CFProof.size] at hn ⊢; omega)
              d₁ d₂'' hm le_rfl
            have d' : CFProof ((Γ ++ Φ ++ M) ++ X :: Y :: Δ') A :=
              d.castCtx (by simp [List.append_assoc])
            exact ⟨(CFProof.leftMul d').castCtx (by simp [List.append_assoc])⟩
          · cases d₁ with
            | @rightMul Φ₁ Φ₂ _ _ d₁a d₁b =>
              have d₂'' : CFProof ((Γ ++ [X]) ++ Y :: Δ) A :=
                d₂'.castCtx (by simp [List.append_assoc])
              have ⟨d₃⟩ := ihm (typeSize Y) (by simp only [typeSize] at hm; omega)
                (d₁b.size + d₂''.size) d₁b d₂'' le_rfl le_rfl
              have d₃' : CFProof (Γ ++ X :: (Φ₂ ++ Δ)) A :=
                d₃.castCtx (by simp [List.append_assoc])
              have ⟨d₄⟩ := ihm (typeSize X) (by simp only [typeSize] at hm; omega)
                (d₁a.size + d₃'.size) d₁a d₃' le_rfl le_rfl
              exact ⟨d₄.castCtx (by simp [List.append_assoc])⟩
            | _ => simp [CFProof.isRight] at hR
          · let d₂'' : CFProof ((Γ' ++ X :: Y :: M) ++ B :: Δ) A :=
              d₂'.castCtx (by simp [List.append_assoc])
            have ⟨d⟩ := ihn (d₁.size + d₂''.size)
              (by simp only [d₂'', CFProof.size_castCtx, CFProof.size] at hn ⊢; omega)
              d₁ d₂'' hm le_rfl
            have d' : CFProof (Γ' ++ X :: Y :: (M ++ Φ ++ Δ)) A :=
              d.castCtx (by simp [List.append_assoc])
            exact ⟨(CFProof.leftMul d').castCtx (by simp [List.append_assoc])⟩
        | @leftOver Θ Γ' Δ' X Y _ d₂a d₂b =>
          have hseq' : Γ ++ B :: Δ = Γ' ++ LType.over Y X :: (Θ ++ Δ') := by
            simpa [List.append_assoc] using hseq
          rcases append_cons_eq_append_cons hseq' with
            ⟨M, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨M, hM, rfl⟩
          · let d₂b' : CFProof (Γ ++ B :: (M ++ Y :: Δ')) A :=
              d₂b.castCtx (by simp [List.append_assoc])
            have ⟨d⟩ := ihn (d₁.size + d₂b'.size)
              (by simp only [d₂b', CFProof.size_castCtx, CFProof.size] at hn ⊢; omega)
              d₁ d₂b' hm le_rfl
            have d' : CFProof ((Γ ++ Φ ++ M) ++ Y :: Δ') A :=
              d.castCtx (by simp [List.append_assoc])
            exact ⟨(CFProof.leftOver d₂a d').castCtx (by simp [List.append_assoc])⟩
          · cases d₁ with
            | @rightOver _ _ _ _ d₁' =>
              have d₁'' : CFProof (Φ ++ X :: []) Y := d₁'.castCtx (by simp)
              have ⟨d₃⟩ := ihm (typeSize X) (by simp only [typeSize] at hm; omega)
                (d₂a.size + d₁''.size) d₂a d₁'' le_rfl le_rfl
              have d₃' : CFProof (Φ ++ Θ) Y := d₃.castCtx (by simp)
              have ⟨d₄⟩ := ihm (typeSize Y) (by simp only [typeSize] at hm; omega)
                (d₃'.size + d₂b.size) d₃' d₂b le_rfl le_rfl
              exact ⟨d₄.castCtx (by simp [List.append_assoc])⟩
            | _ => simp [CFProof.isRight] at hR
          · rcases append_cons_eq_append hM.symm with ⟨Θ₂, rfl, rfl⟩ | ⟨Δ'₁, rfl, rfl⟩
            · have ⟨d⟩ := ihn (d₁.size + d₂a.size) (by simp only [CFProof.size] at hn; omega)
                d₁ d₂a hm le_rfl
              exact ⟨(CFProof.leftOver d d₂b).castCtx (by simp [List.append_assoc])⟩
            · let d₂b' : CFProof ((Γ' ++ Y :: Δ'₁) ++ B :: Δ) A :=
                d₂b.castCtx (by simp [List.append_assoc])
              have ⟨d⟩ := ihn (d₁.size + d₂b'.size)
                (by simp only [d₂b', CFProof.size_castCtx, CFProof.size] at hn ⊢; omega)
                d₁ d₂b' hm le_rfl
              have d' : CFProof (Γ' ++ Y :: (Δ'₁ ++ Φ ++ Δ)) A :=
                d.castCtx (by simp [List.append_assoc])
              exact ⟨(CFProof.leftOver d₂a d').castCtx (by simp [List.append_assoc])⟩
        | @leftUnder Θ Γ' Δ' X Y _ d₂a d₂b =>
          rcases append_cons_eq_append_cons hseq with
            ⟨M, hM, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
          · rcases append_cons_eq_append hM.symm with ⟨Γ'₂, rfl, rfl⟩ | ⟨Θ₁, rfl, rfl⟩
            · let d₂b' : CFProof (Γ ++ B :: (Γ'₂ ++ Y :: Δ')) A :=
                d₂b.castCtx (by simp [List.append_assoc])
              have ⟨d⟩ := ihn (d₁.size + d₂b'.size)
                (by simp only [d₂b', CFProof.size_castCtx, CFProof.size] at hn ⊢; omega)
                d₁ d₂b' hm le_rfl
              have d' : CFProof ((Γ ++ Φ ++ Γ'₂) ++ Y :: Δ') A :=
                d.castCtx (by simp [List.append_assoc])
              exact ⟨(CFProof.leftUnder d₂a d').castCtx (by simp [List.append_assoc])⟩
            · have ⟨d⟩ := ihn (d₁.size + d₂a.size) (by simp only [CFProof.size] at hn; omega)
                d₁ d₂a hm le_rfl
              exact ⟨(CFProof.leftUnder d d₂b).castCtx (by simp [List.append_assoc])⟩
          · cases d₁ with
            | @rightUnder _ _ _ _ d₁' =>
              have d₁'' : CFProof ([] ++ X :: Φ) Y := d₁'
              have ⟨d₃⟩ := ihm (typeSize X) (by simp only [typeSize] at hm; omega)
                (d₂a.size + d₁''.size) d₂a d₁'' le_rfl le_rfl
              have d₃' : CFProof (Θ ++ Φ) Y := d₃.castCtx (by simp)
              have ⟨d₄⟩ := ihm (typeSize Y) (by simp only [typeSize] at hm; omega)
                (d₃'.size + d₂b.size) d₃' d₂b le_rfl le_rfl
              exact ⟨d₄.castCtx (by simp [List.append_assoc])⟩
            | _ => simp [CFProof.isRight] at hR
          · let d₂b' : CFProof ((Γ' ++ Y :: M) ++ B :: Δ) A :=
              d₂b.castCtx (by simp [List.append_assoc])
            have ⟨d⟩ := ihn (d₁.size + d₂b'.size)
              (by simp only [d₂b', CFProof.size_castCtx, CFProof.size] at hn ⊢; omega)
              d₁ d₂b' hm le_rfl
            have d' : CFProof (Γ' ++ Y :: (M ++ Φ ++ Δ)) A :=
              d.castCtx (by simp [List.append_assoc])
            exact ⟨(CFProof.leftUnder d₂a d').castCtx (by simp [List.append_assoc])⟩
      · -- `d₁` is an axiom or a left rule.
        cases d₁ with
        | ax k =>
          exact ⟨by simpa using d₂⟩
        | @leftOver Φ₁ Γ₁ Δ₁ X Y _ d₁a d₁b =>
          have ⟨d⟩ := ihn (d₁b.size + d₂.size) (by simp only [CFProof.size] at hn; omega)
            d₁b d₂ hm le_rfl
          have d' : CFProof ((Γ ++ Γ₁) ++ Y :: (Δ₁ ++ Δ)) A := by
            simpa [List.append_assoc] using d
          exact ⟨by simpa [List.append_assoc] using CFProof.leftOver d₁a d'⟩
        | @leftUnder Φ₁ Γ₁ Δ₁ X Y _ d₁a d₁b =>
          have ⟨d⟩ := ihn (d₁b.size + d₂.size) (by simp only [CFProof.size] at hn; omega)
            d₁b d₂ hm le_rfl
          have d' : CFProof ((Γ ++ Γ₁) ++ Y :: (Δ₁ ++ Δ)) A := by
            simpa [List.append_assoc] using d
          exact ⟨by simpa [List.append_assoc] using CFProof.leftUnder d₁a d'⟩
        | @leftMul Γ₁ Δ₁ X Y _ d₁' =>
          have ⟨d⟩ := ihn (d₁'.size + d₂.size) (by simp only [CFProof.size] at hn; omega)
            d₁' d₂ hm le_rfl
          have d' : CFProof ((Γ ++ Γ₁) ++ X :: Y :: (Δ₁ ++ Δ)) A := by
            simpa [List.append_assoc] using d
          exact ⟨by simpa [List.append_assoc] using CFProof.leftMul d'⟩
        | _ => simp [CFProof.isRight] at hR

private theorem derivable_to_cf {Γ : List LType} {A : LType} (h : Derivable Γ A) :
    Nonempty (CFProof Γ A) := by
  induction h with
  | ax A => exact ⟨etaExpand A⟩
  | cut _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁
    obtain ⟨d₂⟩ := ih₂
    exact cut_admissible _ _ d₁ d₂ le_rfl le_rfl
  | rightOver hne _ ih =>
    obtain ⟨d⟩ := ih
    exact ⟨CFProof.rightOver hne d⟩
  | leftOver _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁
    obtain ⟨d₂⟩ := ih₂
    exact ⟨CFProof.leftOver d₁ d₂⟩
  | rightUnder hne _ ih =>
    obtain ⟨d⟩ := ih
    exact ⟨CFProof.rightUnder hne d⟩
  | leftUnder _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁
    obtain ⟨d₂⟩ := ih₂
    exact ⟨CFProof.leftUnder d₁ d₂⟩
  | rightMul _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁
    obtain ⟨d₂⟩ := ih₂
    exact ⟨CFProof.rightMul d₁ d₂⟩
  | leftMul _ ih =>
    obtain ⟨d⟩ := ih
    exact ⟨CFProof.leftMul d⟩

/-! ### Unique postfix representation -/

private def toTokens : LType → List ℕ
  | .prim k => [k + 3]
  | .mul A B => toTokens A ++ toTokens B ++ [0]
  | .over B A => toTokens B ++ toTokens A ++ [1]
  | .under A B => toTokens A ++ toTokens B ++ [2]

private theorem toTokens_length (T : LType) : (toTokens T).length = typeSize T := by
  induction T with
  | prim _ => rfl
  | mul A B ihA ihB => simp [toTokens, typeSize, ihA, ihB]; omega
  | over B A ihB ihA => simp [toTokens, typeSize, ihB, ihA]; omega
  | under A B ihA ihB => simp [toTokens, typeSize, ihA, ihB]; omega

private theorem parse_toTokens_append (T : LType) (rest : List ℕ) (stack : List LType) :
    parse (toTokens T ++ rest) stack = parse rest (T :: stack) := by
  induction T generalizing rest stack with
  | prim k => rfl
  | mul A B ihA ihB =>
    simp only [toTokens, List.append_assoc, List.singleton_append]
    rw [ihA, ihB]
    rfl
  | over B A ihB ihA =>
    simp only [toTokens, List.append_assoc, List.singleton_append]
    rw [ihB, ihA]
    rfl
  | under A B ihA ihB =>
    simp only [toTokens, List.append_assoc, List.singleton_append]
    rw [ihA, ihB]
    rfl

private theorem parse_toTokens (T : LType) : parse (toTokens T) [] = some T := by
  rw [← List.append_nil (toTokens T), parse_toTokens_append]
  rfl

private theorem toTokens_eq_of_parse (t : List ℕ) (stack : List LType) (T : LType)
    (h : parse t stack = some T) :
    toTokens T = (stack.reverse.map toTokens).flatten ++ t := by
  induction t generalizing stack with
  | nil =>
    cases stack with
    | nil => simp [parse] at h
    | cons X s =>
      cases s with
      | nil =>
        simp only [parse, Option.some.injEq] at h
        subst h
        simp
      | cons _ _ => simp [parse] at h
  | cons tok rest ih =>
    match tok with
    | 0 =>
      cases stack with
      | nil => simp [parse] at h
      | cons Y s =>
        cases s with
        | nil => simp [parse] at h
        | cons X s' =>
          have h' := ih (.mul X Y :: s') h
          simpa [toTokens, List.append_assoc] using h'
    | 1 =>
      cases stack with
      | nil => simp [parse] at h
      | cons Y s =>
        cases s with
        | nil => simp [parse] at h
        | cons X s' =>
          have h' := ih (.over X Y :: s') h
          simpa [toTokens, List.append_assoc] using h'
    | 2 =>
      cases stack with
      | nil => simp [parse] at h
      | cons Y s =>
        cases s with
        | nil => simp [parse] at h
        | cons X s' =>
          have h' := ih (.under X Y :: s') h
          simpa [toTokens, List.append_assoc] using h'
    | k + 3 =>
      have h' := ih (.prim k :: stack) h
      simpa [toTokens, List.append_assoc] using h'

private theorem parse_eq_some_iff (t : List ℕ) (T : LType) :
    parse t [] = some T ↔ t = toTokens T := by
  constructor
  · intro h
    simpa using (toTokens_eq_of_parse t [] T h).symm
  · rintro rfl
    exact parse_toTokens T

private theorem mapM_parse_eq_some_iff (ts : List (List ℕ)) (Γ : List LType) :
    ts.mapM (fun t => parse t []) = some Γ ↔ ts = Γ.map toTokens := by
  induction ts generalizing Γ with
  | nil =>
    cases Γ <;> simp
  | cons t ts ih =>
    cases Γ with
    | nil =>
      simp only [List.mapM_cons, bind, Option.bind, List.map_nil, reduceCtorEq, iff_false]
      cases parse t [] <;> simp
      cases ts.mapM (fun t => parse t []) <;> simp
    | cons T Ts =>
      simp only [List.mapM_cons, bind, Option.bind, List.map_cons, List.cons.injEq]
      constructor
      · intro h
        cases ht : parse t [] with
        | none => simp [ht] at h
        | some T' =>
          cases hts : ts.mapM (fun t => parse t []) with
          | none => simp [ht, hts] at h
          | some Ts' =>
            simp only [ht, hts] at h
            obtain ⟨rfl, rfl⟩ : T' = T ∧ Ts' = Ts := by
              simpa [Option.map] using h
            exact ⟨(parse_eq_some_iff t T').mp ht, (ih Ts').mp hts⟩
      · rintro ⟨rfl, rfl⟩
        rw [parse_toTokens, (ih Ts).mpr rfl]
        rfl

/-! ### Proof-table certificate, soundness, and completeness -/

private abbrev Tok := List ℕ
private abbrev Seq := List Tok × Tok
private abbrev Row := Seq × ℕ × Tok × Tok × List Tok × List Tok × List Tok
private abbrev Certificate := List Row

private def seqWeight (Γ : List Tok) (C : Tok) : ℕ :=
  (Γ.map List.length).sum + C.length

private def hasSeq (P : Certificate) (s : Seq) : Bool :=
  P.any fun r => decide (r.1 = s)

private def isPrimTok (t : Tok) : Bool :=
  decide (t.length = 1) && t.all fun k => !decide (k < 3)

private def validRow (P : Certificate) (r : Row) : Bool :=
  let (s, k, A, B, p1, p2, p3) := r
  let (Γ, C) := s
  (decide (k = 0) && isPrimTok A && decide (Γ = [A]) && decide (C = A)) ||
  (decide (k = 1) && !decide (Γ = []) && decide (C = B ++ A ++ [1]) &&
    hasSeq P (Γ ++ [A], B)) ||
  (decide (k = 2) && !decide (Γ = []) && decide (C = A ++ B ++ [2]) &&
    hasSeq P (A :: Γ, B)) ||
  (decide (k = 3) && decide (Γ = p1 ++ p2) && decide (C = A ++ B ++ [0]) &&
    hasSeq P (p1, A) && hasSeq P (p2, B)) ||
  (decide (k = 4) && decide (Γ = p1 ++ [A ++ B ++ [0]] ++ p2) &&
    hasSeq P (p1 ++ [A, B] ++ p2, C)) ||
  (decide (k = 5) && decide (Γ = p1 ++ [B ++ A ++ [1]] ++ p2 ++ p3) &&
    hasSeq P (p2, A) && hasSeq P (p1 ++ [B] ++ p3, C)) ||
  (decide (k = 6) && decide (Γ = p1 ++ p2 ++ [A ++ B ++ [2]] ++ p3) &&
    hasSeq P (p2, A) && hasSeq P (p1 ++ [B] ++ p3, C))

private def check (i : LambekCalculusDerivabilityInstance) (P : Certificate) : Bool :=
  P.all (validRow P) && hasSeq P i

private theorem row_sound {P : Certificate} (hP : ∀ r ∈ P, validRow P r = true) (w : ℕ) :
    ∀ r ∈ P, seqWeight r.1.1 r.1.2 = w →
      ∃ Γ_L A_L, r.1.1 = Γ_L.map toTokens ∧ r.1.2 = toTokens A_L ∧ Derivable Γ_L A_L := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro r hr hw
    rcases r with ⟨⟨Γ, C⟩, k, A, B, p1, p2, p3⟩
    have hv := hP _ hr
    simp only [validRow, hasSeq, isPrimTok, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true] at hv
    dsimp only at hw
    rcases hv with (((((⟨⟨⟨-, hlen, hge⟩, rfl⟩, rfl⟩ |
      ⟨⟨⟨-, hne⟩, rfl⟩, r', hr', heq⟩) |
      ⟨⟨⟨-, hne⟩, rfl⟩, r', hr', heq⟩) |
      ⟨⟨⟨⟨-, rfl⟩, rfl⟩, r₁, hr₁, heq₁⟩, r₂, hr₂, heq₂⟩) |
      ⟨⟨-, rfl⟩, r', hr', heq⟩) |
      ⟨⟨⟨-, rfl⟩, r₁, hr₁, heq₁⟩, r₂, hr₂, heq₂⟩) |
      ⟨⟨⟨-, rfl⟩, r₁, hr₁, heq₁⟩, r₂, hr₂, heq₂⟩
    · -- k = 0: atomic axiom
      cases C with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil =>
          have ha : 3 ≤ a := Nat.le_of_not_lt (hge a (by simp))
          refine ⟨[.prim (a - 3)], .prim (a - 3), ?_, ?_, .ax _⟩
          · simp [toTokens, Nat.sub_add_cancel ha]
          · simp [toTokens, Nat.sub_add_cancel ha]
        | cons _ _ => simp at hlen
    · -- k = 1: rightOver
      have hlt : seqWeight r'.1.1 r'.1.2 < w := by
        rw [heq]
        simp only [seqWeight, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, List.length_append, List.length_singleton] at hw ⊢
        omega
      obtain ⟨Λ, B_L, hΛ, hB, hd⟩ := ih _ hlt r' hr' rfl
      rw [heq] at hΛ hB
      dsimp only at hΛ hB
      obtain ⟨Ψ, As, rfl, hΓ, hAs⟩ := List.map_eq_append_iff.mp hΛ.symm
      obtain ⟨A_L, rfl, hA⟩ := List.map_eq_singleton_iff.mp hAs
      have hΨ : Ψ ≠ [] := by
        rintro rfl
        exact hne hΓ.symm
      refine ⟨Ψ, .over B_L A_L, hΓ.symm, ?_, .rightOver hΨ hd⟩
      simp [toTokens, hB, hA]
    · -- k = 2: rightUnder
      have hlt : seqWeight r'.1.1 r'.1.2 < w := by
        rw [heq]
        simp only [seqWeight, List.map_cons, List.sum_cons, List.length_append,
          List.length_singleton] at hw ⊢
        omega
      obtain ⟨Λ, B_L, hΛ, hB, hd⟩ := ih _ hlt r' hr' rfl
      rw [heq] at hΛ hB
      dsimp only at hΛ hB
      obtain ⟨A_L, Ψ, rfl, hA, hΓ⟩ := List.map_eq_cons_iff.mp hΛ.symm
      have hΨ : Ψ ≠ [] := by
        rintro rfl
        exact hne hΓ.symm
      refine ⟨Ψ, .under A_L B_L, hΓ.symm, ?_, .rightUnder hΨ hd⟩
      simp [toTokens, hA, hB]
    · -- k = 3: rightMul
      have hlt₁ : seqWeight r₁.1.1 r₁.1.2 < w := by
        rw [heq₁]
        simp only [seqWeight, List.map_append, List.sum_append, List.length_append,
          List.length_singleton] at hw ⊢
        omega
      have hlt₂ : seqWeight r₂.1.1 r₂.1.2 < w := by
        rw [heq₂]
        simp only [seqWeight, List.map_append, List.sum_append, List.length_append,
          List.length_singleton] at hw ⊢
        omega
      obtain ⟨Γ₁, A_L, hΓ₁, hA, hd₁⟩ := ih _ hlt₁ r₁ hr₁ rfl
      obtain ⟨Γ₂, B_L, hΓ₂, hB, hd₂⟩ := ih _ hlt₂ r₂ hr₂ rfl
      rw [heq₁] at hΓ₁ hA
      rw [heq₂] at hΓ₂ hB
      dsimp only at hΓ₁ hA hΓ₂ hB
      refine ⟨Γ₁ ++ Γ₂, .mul A_L B_L, ?_, ?_, .rightMul hd₁ hd₂⟩
      · simp [hΓ₁, hΓ₂]
      · simp [toTokens, hA, hB]
    · -- k = 4: leftMul
      have hlt : seqWeight r'.1.1 r'.1.2 < w := by
        rw [heq]
        simp only [seqWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil, List.length_append, List.length_singleton] at hw ⊢
        omega
      obtain ⟨Λ, C_L, hΛ, hC, hd⟩ := ih _ hlt r' hr' rfl
      rw [heq] at hΛ hC
      dsimp only at hΛ hC
      have hΛ' : Λ.map toTokens = p1 ++ ([A, B] ++ p2) := by
        simpa [List.append_assoc] using hΛ.symm
      obtain ⟨Γ₁, Λ', rfl, hp1, hΛ''⟩ := List.map_eq_append_iff.mp hΛ'
      obtain ⟨A_L, Λ₂, rfl, hA, hΛ'''⟩ := List.map_eq_cons_iff.mp hΛ''
      obtain ⟨B_L, Γ₂, rfl, hB, hp2⟩ := List.map_eq_cons_iff.mp hΛ'''
      refine ⟨Γ₁ ++ .mul A_L B_L :: Γ₂, C_L, ?_, hC, .leftMul hd⟩
      simp [toTokens, hp1, hp2, hA, hB]
    · -- k = 5: leftOver
      have hlt₁ : seqWeight r₁.1.1 r₁.1.2 < w := by
        rw [heq₁]
        simp only [seqWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil, List.length_append, List.length_singleton] at hw ⊢
        omega
      have hlt₂ : seqWeight r₂.1.1 r₂.1.2 < w := by
        rw [heq₂]
        simp only [seqWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil, List.length_append, List.length_singleton] at hw ⊢
        omega
      obtain ⟨Φ, A_L, hΦ, hA, hd₁⟩ := ih _ hlt₁ r₁ hr₁ rfl
      obtain ⟨Λ, C_L, hΛ, hC, hd₂⟩ := ih _ hlt₂ r₂ hr₂ rfl
      rw [heq₁] at hΦ hA
      rw [heq₂] at hΛ hC
      dsimp only at hΦ hA hΛ hC
      have hΛ' : Λ.map toTokens = p1 ++ (B :: p3) := by simpa [List.append_assoc] using hΛ.symm
      obtain ⟨Γ₁, Λ', rfl, hp1, hΛ''⟩ := List.map_eq_append_iff.mp hΛ'
      obtain ⟨B_L, Γ₂, rfl, hB, hp3⟩ := List.map_eq_cons_iff.mp hΛ''
      refine ⟨Γ₁ ++ .over B_L A_L :: Φ ++ Γ₂, C_L, ?_, hC, .leftOver hd₁ hd₂⟩
      simp [toTokens, hp1, hp3, hΦ, hA, hB, List.append_assoc]
    · -- k = 6: leftUnder
      have hlt₁ : seqWeight r₁.1.1 r₁.1.2 < w := by
        rw [heq₁]
        simp only [seqWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil, List.length_append, List.length_singleton] at hw ⊢
        omega
      have hlt₂ : seqWeight r₂.1.1 r₂.1.2 < w := by
        rw [heq₂]
        simp only [seqWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil, List.length_append, List.length_singleton] at hw ⊢
        omega
      obtain ⟨Φ, A_L, hΦ, hA, hd₁⟩ := ih _ hlt₁ r₁ hr₁ rfl
      obtain ⟨Λ, C_L, hΛ, hC, hd₂⟩ := ih _ hlt₂ r₂ hr₂ rfl
      rw [heq₁] at hΦ hA
      rw [heq₂] at hΛ hC
      dsimp only at hΦ hA hΛ hC
      have hΛ' : Λ.map toTokens = p1 ++ (B :: p3) := by simpa [List.append_assoc] using hΛ.symm
      obtain ⟨Γ₁, Λ', rfl, hp1, hΛ''⟩ := List.map_eq_append_iff.mp hΛ'
      obtain ⟨B_L, Γ₂, rfl, hB, hp3⟩ := List.map_eq_cons_iff.mp hΛ''
      refine ⟨Γ₁ ++ Φ ++ .under A_L B_L :: Γ₂, C_L, ?_, hC, .leftUnder hd₁ hd₂⟩
      simp [toTokens, hp1, hp3, hΦ, hA, hB, List.append_assoc]

private theorem check_sound {i : LambekCalculusDerivabilityInstance} {P : Certificate}
    (h : check i P = true) : WellFormed i ∧ LambekCalculusDerivabilityFeasible i := by
  simp only [check, hasSeq, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hP, r, hr, hri⟩ := h
  obtain ⟨Γ_L, A_L, hΓ, hA, hd⟩ := row_sound hP _ r hr rfl
  rw [hri] at hΓ hA
  refine ⟨⟨?_, ?_⟩, Γ_L, A_L, (mapM_parse_eq_some_iff i.1 Γ_L).mpr hΓ,
    (parse_eq_some_iff i.2 A_L).mpr hA, hd⟩
  · intro t ht
    rw [hΓ] at ht
    obtain ⟨T, -, rfl⟩ := List.mem_map.mp ht
    rw [parse_toTokens]
    rfl
  · rw [hA, parse_toTokens]
    rfl

private def CFProof.rows : {Γ : List LType} → {A : LType} → CFProof Γ A → Certificate
  | _, _, .ax k =>
    [(([toTokens (.prim k)], toTokens (.prim k)), 0, toTokens (.prim k), [], [], [], [])]
  | _, _, @CFProof.rightOver Ψ A B _ d =>
    ((Ψ.map toTokens, toTokens (.over B A)), 1, toTokens A, toTokens B, [], [], []) :: d.rows
  | _, _, @CFProof.rightUnder Ψ A B _ d =>
    ((Ψ.map toTokens, toTokens (.under A B)), 2, toTokens A, toTokens B, [], [], []) :: d.rows
  | _, _, @CFProof.rightMul Γ Δ A B d₁ d₂ =>
    (((Γ ++ Δ).map toTokens, toTokens (.mul A B)), 3, toTokens A, toTokens B,
      Γ.map toTokens, Δ.map toTokens, []) :: (d₁.rows ++ d₂.rows)
  | _, _, @CFProof.leftMul Γ Δ A B C d =>
    (((Γ ++ .mul A B :: Δ).map toTokens, toTokens C), 4, toTokens A, toTokens B,
      Γ.map toTokens, Δ.map toTokens, []) :: d.rows
  | _, _, @CFProof.leftOver Φ Γ Δ A B C d₁ d₂ =>
    (((Γ ++ .over B A :: Φ ++ Δ).map toTokens, toTokens C), 5, toTokens A, toTokens B,
      Γ.map toTokens, Φ.map toTokens, Δ.map toTokens) :: (d₁.rows ++ d₂.rows)
  | _, _, @CFProof.leftUnder Φ Γ Δ A B C d₁ d₂ =>
    (((Γ ++ Φ ++ .under A B :: Δ).map toTokens, toTokens C), 6, toTokens A, toTokens B,
      Γ.map toTokens, Φ.map toTokens, Δ.map toTokens) :: (d₁.rows ++ d₂.rows)

private theorem rows_mem_root {Γ : List LType} {A : LType} (d : CFProof Γ A) :
    ∃ r ∈ d.rows, r.1 = (Γ.map toTokens, toTokens A) := by
  cases d <;> exact ⟨_, List.mem_cons_self .., by simp⟩

private theorem hasSeq_mono {P Q : Certificate} (hsub : ∀ r ∈ P, r ∈ Q) {s : Seq}
    (hs : hasSeq P s = true) : hasSeq Q s = true := by
  simp only [hasSeq, List.any_eq_true, decide_eq_true_eq] at hs ⊢
  obtain ⟨r, hr, hreq⟩ := hs
  exact ⟨r, hsub r hr, hreq⟩

private theorem validRow_mono {P Q : Certificate} (hsub : ∀ r ∈ P, r ∈ Q) {r : Row}
    (hr : validRow P r = true) : validRow Q r = true := by
  rcases r with ⟨⟨Γ, C⟩, k, A, B, p1, p2, p3⟩
  simp only [validRow, Bool.or_eq_true, Bool.and_eq_true] at hr ⊢
  rcases hr with (((((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, h2⟩) |
    ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, hasSeq_mono hsub h2⟩)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, hasSeq_mono hsub h2⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, hasSeq_mono hsub h2⟩, hasSeq_mono hsub h3⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨h1, hasSeq_mono hsub h2⟩))
  · exact Or.inl (Or.inr ⟨⟨h1, hasSeq_mono hsub h2⟩, hasSeq_mono hsub h3⟩)
  · exact Or.inr ⟨⟨h1, hasSeq_mono hsub h2⟩, hasSeq_mono hsub h3⟩

private theorem rows_valid {Γ : List LType} {A : LType} (d : CFProof Γ A) :
    ∀ r ∈ d.rows, validRow d.rows r = true := by
  induction d with
  | ax k =>
    intro r hr
    simp only [CFProof.rows, List.mem_singleton] at hr
    subst hr
    simp [validRow, isPrimTok, toTokens]
  | @rightOver Ψ A B hne d ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · obtain ⟨r', hr', hseq⟩ := rows_mem_root d
      simp only [CFProof.rows, validRow, hasSeq, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true]
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨⟨trivial, ?_⟩, rfl⟩,
        r', List.mem_cons_of_mem _ hr', ?_⟩)))))
      · simp [hne]
      · simpa [List.map_append] using hseq
    · exact validRow_mono (fun _ h => List.mem_cons_of_mem _ h) (ih r hr')
  | @rightUnder Ψ A B hne d ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · obtain ⟨r', hr', hseq⟩ := rows_mem_root d
      simp only [CFProof.rows, validRow, hasSeq, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true]
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨⟨trivial, ?_⟩, rfl⟩,
        r', List.mem_cons_of_mem _ hr', ?_⟩))))
      · simp [hne]
      · simpa using hseq
    · exact validRow_mono (fun _ h => List.mem_cons_of_mem _ h) (ih r hr')
  | @rightMul Γ Δ A B d₁ d₂ ih₁ ih₂ =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · obtain ⟨r₁, hr₁, hseq₁⟩ := rows_mem_root d₁
      obtain ⟨r₂, hr₂, hseq₂⟩ := rows_mem_root d₂
      simp only [CFProof.rows, validRow, hasSeq, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.any_eq_true]
      refine Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨⟨⟨trivial, ?_⟩, rfl⟩,
        r₁, List.mem_cons_of_mem _ (List.mem_append_left _ hr₁), hseq₁⟩,
        r₂, List.mem_cons_of_mem _ (List.mem_append_right _ hr₂), hseq₂⟩)))
      simp [List.map_append]
    · rcases List.mem_append.mp hr' with h1 | h2
      · exact validRow_mono (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
          (ih₁ r h1)
      · exact validRow_mono (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
          (ih₂ r h2)
  | @leftMul Γ Δ A B C d ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · obtain ⟨r', hr', hseq⟩ := rows_mem_root d
      simp only [CFProof.rows, validRow, hasSeq, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.any_eq_true]
      refine Or.inl (Or.inl (Or.inr ⟨⟨trivial, ?_⟩, r', List.mem_cons_of_mem _ hr', ?_⟩))
      · simp [toTokens, List.map_append]
      · simpa [List.map_append, List.append_assoc] using hseq
    · exact validRow_mono (fun _ h => List.mem_cons_of_mem _ h) (ih r hr')
  | @leftOver Φ Γ Δ A B C d₁ d₂ ih₁ ih₂ =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · obtain ⟨r₁, hr₁, hseq₁⟩ := rows_mem_root d₁
      obtain ⟨r₂, hr₂, hseq₂⟩ := rows_mem_root d₂
      simp only [CFProof.rows, validRow, hasSeq, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.any_eq_true]
      refine Or.inl (Or.inr ⟨⟨⟨trivial, ?_⟩,
        r₁, List.mem_cons_of_mem _ (List.mem_append_left _ hr₁), hseq₁⟩,
        r₂, List.mem_cons_of_mem _ (List.mem_append_right _ hr₂), ?_⟩)
      · simp [toTokens, List.map_append, List.append_assoc]
      · simpa [List.map_append, List.append_assoc] using hseq₂
    · rcases List.mem_append.mp hr' with h1 | h2
      · exact validRow_mono (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
          (ih₁ r h1)
      · exact validRow_mono (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
          (ih₂ r h2)
  | @leftUnder Φ Γ Δ A B C d₁ d₂ ih₁ ih₂ =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · obtain ⟨r₁, hr₁, hseq₁⟩ := rows_mem_root d₁
      obtain ⟨r₂, hr₂, hseq₂⟩ := rows_mem_root d₂
      simp only [CFProof.rows, validRow, hasSeq, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.any_eq_true]
      refine Or.inr ⟨⟨⟨trivial, ?_⟩,
        r₁, List.mem_cons_of_mem _ (List.mem_append_left _ hr₁), hseq₁⟩,
        r₂, List.mem_cons_of_mem _ (List.mem_append_right _ hr₂), ?_⟩
      · simp [toTokens, List.map_append, List.append_assoc]
      · simpa [List.map_append, List.append_assoc] using hseq₂
    · rcases List.mem_append.mp hr' with h1 | h2
      · exact validRow_mono (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
          (ih₁ r h1)
      · exact validRow_mono (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
          (ih₂ r h2)

private theorem check_complete {Γ : List LType} {A : LType} (d : CFProof Γ A) :
    check (Γ.map toTokens, toTokens A) d.rows = true := by
  simp only [check, hasSeq, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  exact ⟨rows_valid d, rows_mem_root d⟩

/-! ### Quadratic certificate size bound -/

private def tokBits (t : Tok) : ℕ := (bitEncode t).length

private def seqBits (Γ : List Tok) (C : Tok) : ℕ :=
  (Γ.map tokBits).sum + tokBits C

private theorem bitEncode_append_list {α : Type} [BitstringEncoding α] (u v : List α) :
    bitEncode (u ++ v) = bitEncode u ++ bitEncode v := by
  change (((u ++ v).map bitEncode).map delimit).flatten = _
  simp only [List.map_append, List.flatten_append]
  rfl

private theorem tokBits_append (u v : Tok) : tokBits (u ++ v) = tokBits u + tokBits v := by
  simp [tokBits, bitEncode_append_list]

private theorem bitEncode_ctx_length (Γ : List Tok) :
    (bitEncode Γ).length = 2 * (Γ.map tokBits).sum + Γ.length := by
  induction Γ with
  | nil => rfl
  | cons t ts ih =>
    change (delimit (bitEncode t) ++ bitEncode ts).length = _
    simp only [List.length_append, length_delimit, List.map_cons, List.sum_cons,
      List.length_cons, tokBits] at ih ⊢
    omega

private theorem rows_length_eq_size {Γ : List LType} {A : LType} (d : CFProof Γ A) :
    d.rows.length = d.size := by
  induction d with
  | ax _ => rfl
  | rightOver _ _ ih => simp [CFProof.rows, CFProof.size, ih]
  | rightUnder _ _ ih => simp [CFProof.rows, CFProof.size, ih]
  | rightMul _ _ ih₁ ih₂ => simp [CFProof.rows, CFProof.size, ih₁, ih₂]
  | leftMul _ ih => simp [CFProof.rows, CFProof.size, ih]
  | leftOver _ _ ih₁ ih₂ => simp [CFProof.rows, CFProof.size, ih₁, ih₂]
  | leftUnder _ _ ih₁ ih₂ => simp [CFProof.rows, CFProof.size, ih₁, ih₂]

private theorem cf_size_le_conn {Γ : List LType} {A : LType} (d : CFProof Γ A) :
    d.size ≤ 2 * ((Γ.map connCount).sum + connCount A) + 1 := by
  induction d with
  | ax _ => simp [CFProof.size, connCount]
  | rightOver _ _ ih =>
    simp only [CFProof.size, connCount, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton] at ih ⊢
    omega
  | rightUnder _ _ ih =>
    simp only [CFProof.size, connCount, List.map_cons, List.sum_cons] at ih ⊢
    omega
  | rightMul _ _ ih₁ ih₂ =>
    simp only [CFProof.size, connCount, List.map_append, List.sum_append] at ih₁ ih₂ ⊢
    omega
  | leftMul _ ih =>
    simp only [CFProof.size, connCount, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢
    omega
  | leftOver _ _ ih₁ ih₂ =>
    simp only [CFProof.size, connCount, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih₁ ih₂ ⊢
    omega
  | leftUnder _ _ ih₁ ih₂ =>
    simp only [CFProof.size, connCount, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih₁ ih₂ ⊢
    omega

private theorem sum_typeSize_eq (Γ : List LType) :
    ((Γ.map toTokens).map List.length).sum = 2 * (Γ.map connCount).sum + Γ.length := by
  induction Γ with
  | nil => simp
  | cons T Ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, toTokens_length,
      typeSize_eq_two_mul_connCount] at ih ⊢
    omega

private theorem cf_size_le_weight {Γ : List LType} {A : LType} (d : CFProof Γ A) :
    d.size ≤ seqWeight (Γ.map toTokens) (toTokens A) := by
  have hc := cf_size_le_conn d
  have hne : 1 ≤ Γ.length := List.length_pos_iff.mpr d.nonempty
  have hΓ := sum_typeSize_eq Γ
  have hA : (toTokens A).length = 2 * connCount A + 1 := by
    rw [toTokens_length, typeSize_eq_two_mul_connCount]
  unfold seqWeight
  omega

private theorem row_encode_length_le {Γ : List Tok} {C A B : Tok} {k : ℕ}
    {p1 p2 p3 : List Tok} {M W : ℕ}
    (hk : k ≤ 6) (hΓM : (Γ.map tokBits).sum ≤ M) (hΓW : Γ.length ≤ W)
    (hC : tokBits C ≤ M) (hA : tokBits A ≤ M) (hB : tokBits B ≤ M)
    (hp1M : (p1.map tokBits).sum ≤ M) (hp1W : p1.length ≤ W)
    (hp2M : (p2.map tokBits).sum ≤ M) (hp2W : p2.length ≤ W)
    (hp3M : (p3.map tokBits).sum ≤ M) (hp3W : p3.length ≤ W) :
    (bitEncode (((Γ, C), k, A, B, p1, p2, p3) : Row)).length ≤ 24 * M + 9 * W + 15 := by
  have hks : k.size ≤ 3 := Nat.size_le.mpr (by omega)
  have hlen (u : List Tok) : (bitEncode u).length = 2 * (u.map tokBits).sum + u.length :=
    bitEncode_ctx_length u
  change (delimit (delimit (bitEncode Γ) ++ bitEncode C) ++
    (delimit (bitEncode k) ++ (delimit (bitEncode A) ++ (delimit (bitEncode B) ++
      (delimit (bitEncode p1) ++ (delimit (bitEncode p2) ++ bitEncode p3)))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, hlen]
  change 2 * (2 * (2 * (Γ.map tokBits).sum + Γ.length) + 1 + tokBits C) + 1 +
    (2 * k.size + 1 + (2 * tokBits A + 1 + (2 * tokBits B + 1 +
      (2 * (2 * (p1.map tokBits).sum + p1.length) + 1 +
        (2 * (2 * (p2.map tokBits).sum + p2.length) + 1 +
          (2 * (p3.map tokBits).sum + p3.length)))))) ≤ _
  omega

private theorem rows_encode_length_le {Γ : List LType} {A : LType} (d : CFProof Γ A) :
    ∀ {M W : ℕ}, seqBits (Γ.map toTokens) (toTokens A) ≤ M →
      seqWeight (Γ.map toTokens) (toTokens A) ≤ W →
      ∀ r ∈ d.rows, (bitEncode r).length ≤ 24 * M + 9 * W + 15 := by
  induction d with
  | ax k =>
    intro M W hM hW r hr
    simp only [CFProof.rows, List.mem_singleton] at hr
    subst hr
    simp only [seqBits, seqWeight, List.map_singleton, List.sum_singleton] at hM hW
    have hlen : 1 ≤ (toTokens (.prim k)).length := by simp [toTokens]
    have hnil : tokBits ([] : Tok) = 0 := rfl
    exact row_encode_length_le (by omega)
      (by simp only [List.map_singleton, List.sum_singleton]; omega)
      (by simp; omega) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)
  | @rightOver Ψ A B _ d ih =>
    intro M W hM hW r hr
    have hΨlen : Ψ.length ≤ ((Ψ.map toTokens).map List.length).sum := by
      have := sum_typeSize_eq Ψ; omega
    have hAB_bits : tokBits (toTokens (.over B A)) =
        tokBits (toTokens B) + tokBits (toTokens A) + tokBits [1] := by
      simp only [toTokens, tokBits_append]
    have hAB_len : (toTokens (.over B A)).length =
        (toTokens B).length + (toTokens A).length + 1 := by
      simp only [toTokens, List.length_append, List.length_singleton]
    rcases List.mem_cons.mp hr with rfl | hr'
    · simp only [seqBits, seqWeight] at hM hW
      exact row_encode_length_le (by omega) (by omega) (by simp; omega) (by omega)
        (by omega) (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    · apply ih _ _ r hr'
      · simp only [seqBits, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton] at hM ⊢
        omega
      · simp only [seqWeight, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton] at hW ⊢
        omega
  | @rightUnder Ψ A B _ d ih =>
    intro M W hM hW r hr
    have hΨlen : Ψ.length ≤ ((Ψ.map toTokens).map List.length).sum := by
      have := sum_typeSize_eq Ψ; omega
    have hAB_bits : tokBits (toTokens (.under A B)) =
        tokBits (toTokens A) + tokBits (toTokens B) + tokBits [2] := by
      simp only [toTokens, tokBits_append]
    have hAB_len : (toTokens (.under A B)).length =
        (toTokens A).length + (toTokens B).length + 1 := by
      simp only [toTokens, List.length_append, List.length_singleton]
    rcases List.mem_cons.mp hr with rfl | hr'
    · simp only [seqBits, seqWeight] at hM hW
      exact row_encode_length_le (by omega) (by omega) (by simp; omega) (by omega)
        (by omega) (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    · apply ih _ _ r hr'
      · simp only [seqBits, List.map_cons, List.sum_cons] at hM ⊢
        omega
      · simp only [seqWeight, List.map_cons, List.sum_cons] at hW ⊢
        omega
  | @rightMul Γ Δ A B d₁ d₂ ih₁ ih₂ =>
    intro M W hM hW r hr
    have hΓlen : Γ.length ≤ ((Γ.map toTokens).map List.length).sum := by
      have := sum_typeSize_eq Γ; omega
    have hΔlen : Δ.length ≤ ((Δ.map toTokens).map List.length).sum := by
      have := sum_typeSize_eq Δ; omega
    have hAB_bits : tokBits (toTokens (.mul A B)) =
        tokBits (toTokens A) + tokBits (toTokens B) + tokBits [0] := by
      simp only [toTokens, tokBits_append]
    have hAB_len : (toTokens (.mul A B)).length =
        (toTokens A).length + (toTokens B).length + 1 := by
      simp only [toTokens, List.length_append, List.length_singleton]
    simp only [seqBits, seqWeight, List.map_append, List.sum_append] at hM hW
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact row_encode_length_le (by omega)
        (by simp only [List.map_append, List.sum_append]; omega)
        (by simp; omega) (by omega) (by omega) (by omega) (by omega) (by simp; omega)
        (by omega) (by simp; omega) (by simp) (by simp)
    · rcases List.mem_append.mp hr' with h1 | h2
      · exact ih₁ (by simp only [seqBits]; omega) (by simp only [seqWeight]; omega) r h1
      · exact ih₂ (by simp only [seqBits]; omega) (by simp only [seqWeight]; omega) r h2
  | @leftMul Γ Δ A B C d ih =>
    intro M W hM hW r hr
    have hΓlen : Γ.length ≤ ((Γ.map toTokens).map List.length).sum := by
      have := sum_typeSize_eq Γ; omega
    have hΔlen : Δ.length ≤ ((Δ.map toTokens).map List.length).sum := by
      have := sum_typeSize_eq Δ; omega
    have hAB_bits : tokBits (toTokens (.mul A B)) =
        tokBits (toTokens A) + tokBits (toTokens B) + tokBits [0] := by
      simp only [toTokens, tokBits_append]
    have hAB_len : (toTokens (.mul A B)).length =
        (toTokens A).length + (toTokens B).length + 1 := by
      simp only [toTokens, List.length_append, List.length_singleton]
    simp only [seqBits, seqWeight, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at hM hW
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact row_encode_length_le (by omega)
        (by simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega)
        (by simp; omega) (by omega) (by omega) (by omega) (by omega) (by simp; omega)
        (by omega) (by simp; omega) (by simp) (by simp)
    · exact ih
        (by
          simp only [seqBits, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          omega)
        (by
          simp only [seqWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          omega)
        r hr'
  | @leftOver Φ Γ Δ A B C d₁ d₂ ih₁ ih₂ =>
    intro M W hM hW r hr
    have hΓlen : Γ.length ≤ ((Γ.map toTokens).map List.length).sum := by
      have := sum_typeSize_eq Γ; omega
    have hΦlen : Φ.length ≤ ((Φ.map toTokens).map List.length).sum := by
      have := sum_typeSize_eq Φ; omega
    have hΔlen : Δ.length ≤ ((Δ.map toTokens).map List.length).sum := by
      have := sum_typeSize_eq Δ; omega
    have hAB_bits : tokBits (toTokens (.over B A)) =
        tokBits (toTokens B) + tokBits (toTokens A) + tokBits [1] := by
      simp only [toTokens, tokBits_append]
    have hAB_len : (toTokens (.over B A)).length =
        (toTokens B).length + (toTokens A).length + 1 := by
      simp only [toTokens, List.length_append, List.length_singleton]
    simp only [seqBits, seqWeight, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at hM hW
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact row_encode_length_le (by omega)
        (by simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega)
        (by simp; omega) (by omega) (by omega) (by omega) (by omega) (by simp; omega)
        (by omega) (by simp; omega) (by omega) (by simp; omega)
    · rcases List.mem_append.mp hr' with h1 | h2
      · exact ih₁ (by simp only [seqBits]; omega) (by simp only [seqWeight]; omega) r h1
      · exact ih₂
          (by
            simp only [seqBits, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
            omega)
          (by
            simp only [seqWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
            omega)
          r h2
  | @leftUnder Φ Γ Δ A B C d₁ d₂ ih₁ ih₂ =>
    intro M W hM hW r hr
    have hΓlen : Γ.length ≤ ((Γ.map toTokens).map List.length).sum := by
      have := sum_typeSize_eq Γ; omega
    have hΦlen : Φ.length ≤ ((Φ.map toTokens).map List.length).sum := by
      have := sum_typeSize_eq Φ; omega
    have hΔlen : Δ.length ≤ ((Δ.map toTokens).map List.length).sum := by
      have := sum_typeSize_eq Δ; omega
    have hAB_bits : tokBits (toTokens (.under A B)) =
        tokBits (toTokens A) + tokBits (toTokens B) + tokBits [2] := by
      simp only [toTokens, tokBits_append]
    have hAB_len : (toTokens (.under A B)).length =
        (toTokens A).length + (toTokens B).length + 1 := by
      simp only [toTokens, List.length_append, List.length_singleton]
    simp only [seqBits, seqWeight, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at hM hW
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact row_encode_length_le (by omega)
        (by simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega)
        (by simp; omega) (by omega) (by omega) (by omega) (by omega) (by simp; omega)
        (by omega) (by simp; omega) (by omega) (by simp; omega)
    · rcases List.mem_append.mp hr' with h1 | h2
      · exact ih₁ (by simp only [seqBits]; omega) (by simp only [seqWeight]; omega) r h1
      · exact ih₂
          (by
            simp only [seqBits, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
            omega)
          (by
            simp only [seqWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
            omega)
          r h2

private theorem decoded_ctx_tokBits_le {p : List Bool} {Γ : List Tok}
    (hp : bitDecode p = some Γ) : (Γ.map tokBits).sum ≤ 3 * p.length := by
  obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hp
  have hfa := List.mapM_eq_some_iff_forall₂.mp hmap
  rw [blocks_decode_sound hbs]
  clear hp hbs hmap
  induction hfa with
  | nil => simp
  | cons hb _ ih =>
    have h1 := decoded_list_nat_encode_length_le hb
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
      length_delimit, tokBits] at ih ⊢
    omega

private theorem decoded_instance_bounds {x : List Bool}
    {i : LambekCalculusDerivabilityInstance} (hx : bitDecode x = some i) :
    seqBits i.1 i.2 ≤ 3 * x.length ∧ seqWeight i.1 i.2 ≤ x.length := by
  obtain ⟨p₁, p₂, rfl, hp₁, hp₂⟩ := decoded_pair_parts hx
  have h1 := decoded_ctx_tokBits_le hp₁
  have h2 := decoded_list_nat_encode_length_le hp₂
  have h3 := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hp₁
  have h4 := decoded_list_length_le hp₂
  simp only [seqBits, seqWeight, tokBits, List.length_append, length_delimit]
  omega

private noncomputable def certBound : Polynomial ℕ :=
  Polynomial.C 200 * (Polynomial.X + 1) ^ 2

private theorem certificate_length_le {x : List Bool} {Γ : List LType} {A : LType}
    (hx : bitDecode (α := LambekCalculusDerivabilityInstance) x =
      some (Γ.map toTokens, toTokens A))
    (d : CFProof Γ A) :
    (bitEncode d.rows).length ≤ certBound.eval x.length := by
  obtain ⟨hM, hW⟩ := decoded_instance_bounds hx
  have hlen : d.rows.length ≤ x.length := by
    rw [rows_length_eq_size]
    exact (cf_size_le_weight d).trans hW
  have hrow : ∀ r ∈ d.rows, (bitEncode r).length ≤ 81 * x.length + 15 := fun r hr => by
    have := rows_encode_length_le d hM hW r hr
    omega
  have hflat : (bitEncode d.rows).length ≤ d.rows.length * (162 * x.length + 31) := by
    change ((d.rows.map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten]
    refine (List.sum_le_length_nsmul _ (162 * x.length + 31) ?_).trans ?_
    · intro n hn
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
      have := hrow r hr
      rw [length_delimit]
      omega
    · simp only [List.length_map, smul_eq_mul, le_refl]
  have hmul : d.rows.length * (162 * x.length + 31) ≤ x.length * (162 * x.length + 31) :=
    Nat.mul_le_mul_right _ hlen
  have hfin : x.length * (162 * x.length + 31) ≤ certBound.eval x.length := by
    simp only [certBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    nlinarith
  exact hflat.trans (hmul.trans hfin)

/-! ### Raw bit-string verifier -/

private abbrev Bits := List Bool

private theorem decode_append_list {α : Type} [BitstringEncoding α] {a b : Bits} {u v : List α}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v) :
    bitDecode (a ++ b) = some (u ++ v) := by
  obtain ⟨as, has, hau⟩ := Option.bind_eq_some_iff.mp ha
  rw [blocks_decode_sound has]
  clear ha has
  induction as generalizing u with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at hau
    subst hau
    simpa using hb
  | cons c cs ih =>
    simp only [List.mapM_cons, bind, Option.bind] at hau
    cases hc : bitDecode (α := α) c with
    | none => simp [hc] at hau
    | some x =>
      cases hcs : cs.mapM (bitDecode (α := α)) with
      | none => simp [hc, hcs] at hau
      | some xs =>
        simp only [hc, hcs] at hau
        have hu : x :: xs = u := Option.some.inj hau
        subst hu
        simp only [List.map_cons, List.flatten_cons, List.append_assoc]
        rw [decode_list_delimit, hc, Option.bind_some, ih hcs]
        rfl

private theorem decode_singleton_list {α : Type} [BitstringEncoding α] {a : Bits} {x : α}
    (ha : bitDecode a = some x) : bitDecode (delimit a) = some [x] := by
  rw [← List.append_nil (delimit a), decode_list_delimit, ha]
  rfl

private theorem decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a b : Bits} {u : α} {v : β} (ha : bitDecode a = some u) (hb : bitDecode b = some v) :
    bitDecode (delimit a ++ b) = some (u, v) := by
  unfold bitDecode BitstringEncoding.instProd
  simp [ha, hb]

private theorem decode_cons_list {α : Type} [BitstringEncoding α] {a b : Bits} {x : α}
    {v : List α} (ha : bitDecode a = some x) (hb : bitDecode b = some v) :
    bitDecode (delimit a ++ b) = some (x :: v) := by
  rw [decode_list_delimit, ha, Option.bind_some, hb]
  rfl

private def tokEq (u v : Bits) : Bool :=
  all2 (fun _ x y => decide (decodeNat x = decodeNat y)) [] u v

private def ctxEq (g₁ g₂ : Bits) : Bool :=
  all2 (fun _ u v => tokEq u v) [] g₁ g₂

private def seqEq (s₁ s₂ : Bits) : Bool :=
  ctxEq (firstFrame s₁) (firstFrame s₂) && tokEq (afterFrame s₁) (afterFrame s₂)

private def hasSeqRaw (P s : Bits) : Bool :=
  anyF (fun q r => seqEq (firstFrame r) q) s P

private def isPrimRaw (a : Bits) : Bool :=
  frameCountEq (bitEncode (1 : ℕ)) a &&
    allF (fun _ k => !decide (decodeNat k < 3)) [] a

private def validRowRaw (P r : Bits) : Bool :=
  let s := firstFrame r
  let g := firstFrame s
  let c := afterFrame s
  let r1 := afterFrame r
  let k := firstFrame r1
  let r2 := afterFrame r1
  let a := firstFrame r2
  let r3 := afterFrame r2
  let b := firstFrame r3
  let r4 := afterFrame r3
  let p1 := firstFrame r4
  let r5 := afterFrame r4
  let p2 := firstFrame r5
  let p3 := afterFrame r5
  (decide (decodeNat k = 0) && isPrimRaw a && ctxEq g (delimit a) && tokEq c a) ||
  (decide (decodeNat k = 1) && !ctxEq g [] &&
    tokEq c (b ++ a ++ bitEncode ([1] : Tok)) &&
    hasSeqRaw P (delimit (g ++ delimit a) ++ b)) ||
  (decide (decodeNat k = 2) && !ctxEq g [] &&
    tokEq c (a ++ b ++ bitEncode ([2] : Tok)) &&
    hasSeqRaw P (delimit (delimit a ++ g) ++ b)) ||
  (decide (decodeNat k = 3) && ctxEq g (p1 ++ p2) &&
    tokEq c (a ++ b ++ bitEncode ([0] : Tok)) &&
    hasSeqRaw P (delimit p1 ++ a) && hasSeqRaw P (delimit p2 ++ b)) ||
  (decide (decodeNat k = 4) &&
    ctxEq g (p1 ++ delimit (a ++ b ++ bitEncode ([0] : Tok)) ++ p2) &&
    hasSeqRaw P (delimit (p1 ++ delimit a ++ delimit b ++ p2) ++ c)) ||
  (decide (decodeNat k = 5) &&
    ctxEq g (p1 ++ delimit (b ++ a ++ bitEncode ([1] : Tok)) ++ p2 ++ p3) &&
    hasSeqRaw P (delimit p2 ++ a) &&
    hasSeqRaw P (delimit (p1 ++ delimit b ++ p3) ++ c)) ||
  (decide (decodeNat k = 6) &&
    ctxEq g (p1 ++ p2 ++ delimit (a ++ b ++ bitEncode ([2] : Tok)) ++ p3) &&
    hasSeqRaw P (delimit p2 ++ a) &&
    hasSeqRaw P (delimit (p1 ++ delimit b ++ p3) ++ c))

private def checkRaw (i P : Bits) : Bool :=
  allF validRowRaw P P && hasSeqRaw P i

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := LambekCalculusDerivabilityInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw q.1 q.2

/-! ### Agreement between raw and decoded verifiers -/

private theorem listEq_decode {α : Type} [BitstringEncoding α] [DecidableEq α]
    {eq : Bits → Bits → Bool} {a b : Bits} {u v : List α}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v)
    (heq : ∀ p q (x y : α), bitDecode p = some x → bitDecode q = some y →
      eq p q = decide (x = y)) :
    all2 (fun _ x y => eq x y) [] a b = decide (u = v) := by
  rw [all2_decode (P := fun _ x y => eq x y) (Q := fun x y => decide (x = y)) ha hb
    (fun _ _ _ _ hx hy => heq _ _ _ _ hx hy)]
  clear ha hb heq a b eq
  induction u generalizing v with
  | nil => cases v <;> simp
  | cons x xs ih =>
    cases v with
    | nil => simp
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
        List.cons.injEq]
      by_cases hxy : x = y
      · simp [hxy, ih]
      · simp [hxy]

private theorem tokEq_decode {a b : Bits} {u v : Tok}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v) :
    tokEq a b = decide (u = v) :=
  listEq_decode ha hb fun _ _ _ _ hx hy => by
    simp only [Option.some.inj hx, Option.some.inj hy]

private theorem ctxEq_decode {a b : Bits} {u v : List Tok}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v) :
    ctxEq a b = decide (u = v) :=
  listEq_decode ha hb fun _ _ _ _ hx hy => tokEq_decode hx hy

private theorem seqEq_decode {a b : Bits} {s₁ s₂ : Seq}
    (ha : bitDecode a = some s₁) (hb : bitDecode b = some s₂) :
    seqEq a b = decide (s₁ = s₂) := by
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  simp only [seqEq, ctxEq_decode ha₁ hb₁, tokEq_decode ha₂ hb₂]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
    Prod.ext_iff]

private theorem hasSeqRaw_decode {p s : Bits} {P : Certificate} {S : Seq}
    (hp : bitDecode p = some P) (hs : bitDecode s = some S) :
    hasSeqRaw p s = hasSeq P S := by
  unfold hasSeqRaw hasSeq
  exact anyF_decode hp fun _ _ hr => seqEq_decode (decode_pair_fields hr).1 hs

private theorem isPrimRaw_decode {a : Bits} {A : Tok} (ha : bitDecode a = some A) :
    isPrimRaw a = isPrimTok A := by
  unfold isPrimRaw isPrimTok
  have h1 : decodeNat (bitEncode (1 : ℕ)) = 1 := Option.some.inj (bitDecode_bitEncode (1 : ℕ))
  rw [frameCountEq_decode ha, h1]
  congr 1
  refine allF_decode ha fun kb k hk => ?_
  simp only [Option.some.inj hk]

private theorem validRowRaw_decode {p rb : Bits} {P : Certificate} {r : Row}
    (hp : bitDecode p = some P) (hr : bitDecode rb = some r) :
    validRowRaw p rb = validRow P r := by
  rcases r with ⟨⟨Γ, C⟩, k, A, B, p1, p2, p3⟩
  obtain ⟨hs, hr1⟩ := decode_pair_fields hr
  obtain ⟨hg, hc⟩ := decode_pair_fields hs
  obtain ⟨hk, hr2⟩ := decode_pair_fields hr1
  obtain ⟨ha, hr3⟩ := decode_pair_fields hr2
  obtain ⟨hb, hr4⟩ := decode_pair_fields hr3
  obtain ⟨hp1, hr5⟩ := decode_pair_fields hr4
  obtain ⟨hp2, hp3⟩ := decode_pair_fields hr5
  have hkn : decodeNat (firstFrame (afterFrame rb)) = k := Option.some.inj hk
  have h0 : bitDecode (bitEncode ([0] : Tok)) = some ([0] : Tok) := bitDecode_bitEncode _
  have h1 : bitDecode (bitEncode ([1] : Tok)) = some ([1] : Tok) := bitDecode_bitEncode _
  have h2 : bitDecode (bitEncode ([2] : Tok)) = some ([2] : Tok) := bitDecode_bitEncode _
  have hnil : bitDecode ([] : Bits) = some ([] : List Tok) := rfl
  have hAB0 := decode_append_list (decode_append_list ha hb) h0
  have hBA1 := decode_append_list (decode_append_list hb ha) h1
  have hAB2 := decode_append_list (decode_append_list ha hb) h2
  have h_sA := decode_singleton_list ha
  have h_sB := decode_singleton_list hb
  have h_sAB0 := decode_singleton_list hAB0
  have h_sBA1 := decode_singleton_list hBA1
  have h_sAB2 := decode_singleton_list hAB2
  have h_gA := decode_append_list hg h_sA
  have h_Ag := decode_cons_list ha hg
  have h_p1p2 := decode_append_list hp1 hp2
  have h_lmul_c := decode_append_list (decode_append_list hp1 h_sAB0) hp2
  have h_lmul_p := decode_append_list (decode_append_list (decode_append_list hp1 h_sA) h_sB) hp2
  have h_lov_c := decode_append_list (decode_append_list (decode_append_list hp1 h_sBA1) hp2) hp3
  have h_lun_c := decode_append_list (decode_append_list (decode_append_list hp1 hp2) h_sAB2) hp3
  have h_p1Bp3 := decode_append_list (decode_append_list hp1 h_sB) hp3
  have h_lmul_p_eq : p1 ++ [A] ++ [B] ++ p2 = p1 ++ [A, B] ++ p2 := by simp [List.append_assoc]
  rw [h_lmul_p_eq] at h_lmul_p
  simp only [validRowRaw, validRow, hkn, isPrimRaw_decode ha,
    ctxEq_decode hg h_sA, ctxEq_decode hg hnil, ctxEq_decode hg h_p1p2,
    ctxEq_decode hg h_lmul_c, ctxEq_decode hg h_lov_c, ctxEq_decode hg h_lun_c,
    tokEq_decode hc ha, tokEq_decode hc hBA1, tokEq_decode hc hAB2, tokEq_decode hc hAB0,
    hasSeqRaw_decode hp (decode_pair h_gA hb),
    hasSeqRaw_decode hp (decode_pair h_Ag hb),
    hasSeqRaw_decode hp (decode_pair hp1 ha),
    hasSeqRaw_decode hp (decode_pair hp2 hb),
    hasSeqRaw_decode hp (decode_pair hp2 ha),
    hasSeqRaw_decode hp (decode_pair h_lmul_p hc),
    hasSeqRaw_decode hp (decode_pair h_p1Bp3 hc)]

private theorem verify_decode {x w : Bits} {i : LambekCalculusDerivabilityInstance}
    {P : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some P) :
    verify (x, w) = check i P := by
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, check]
  rw [allF_decode hw (fun _ _ hr => validRowRaw_decode hw hr), hasSeqRaw_decode hw hx]

/-! ### Polynomial time -/

private theorem polyTokEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => tokEq (a s) (b s) := by
  unfold tokEq
  exact polyAll2 (polyNatEq (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)) (polyConst []) ha hb

private theorem polyCtxEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => ctxEq (a s) (b s) := by
  unfold ctxEq
  exact polyAll2 (polyTokEq (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)) (polyConst []) ha hb

private theorem polySeqEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => seqEq (a s) (b s) :=
  combine Bool.and (polyCtxEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (polyTokEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame))

private theorem polyHasSeqRaw {p s : Bits → Bits} (hp : IsPolyTime p) (hs : IsPolyTime s) :
    IsPolyTime fun x => hasSeqRaw (p x) (s x) :=
  polyAnyF (P := fun q r => seqEq (firstFrame r) q)
    (polySeqEq (polyAfterFrame.comp polyFirstFrame) polyFirstFrame) hs hp

private theorem polyIsPrimRaw {a : Bits → Bits} (ha : IsPolyTime a) :
    IsPolyTime fun s => isPrimRaw (a s) := by
  have h1 : IsPolyTime fun s => frameCountEq (bitEncode (1 : ℕ)) (a s) :=
    polyFrameCountEq (polyConst (bitEncode (1 : ℕ))) ha
  have h2 : IsPolyTime fun s =>
      allF (fun _ k => !decide (decodeNat k < 3)) [] (a s) :=
    polyAllF (P := fun _ k => !decide (decodeNat k < 3))
      (polyNotB (polyNatLt polyAfterFrame (polyConst (bitEncode (3 : ℕ))))) (polyConst []) ha
  exact combine Bool.and h1 h2

private theorem polyNatEqConst (n : ℕ) {a : Bits → Bits} (ha : IsPolyTime a) :
    IsPolyTime fun s => decide (decodeNat (a s) = n) := by
  have h := polyNatEq ha (polyConst (bitEncode n))
  convert h using 2 with s
  have hn : decodeNat (bitEncode n) = n := Option.some.inj (bitDecode_bitEncode n)
  rw [hn]

private theorem polyValidRowRaw :
    IsPolyTime fun s => validRowRaw (firstFrame s) (afterFrame s) := by
  have hP := polyFirstFrame
  have hr := polyAfterFrame
  have hs := hr.comp polyFirstFrame
  have hg := hs.comp polyFirstFrame
  have hc := hs.comp polyAfterFrame
  have hr1 := hr.comp polyAfterFrame
  have hk := hr1.comp polyFirstFrame
  have hr2 := hr1.comp polyAfterFrame
  have ha := hr2.comp polyFirstFrame
  have hr3 := hr2.comp polyAfterFrame
  have hb := hr3.comp polyFirstFrame
  have hr4 := hr3.comp polyAfterFrame
  have hp1 := hr4.comp polyFirstFrame
  have hr5 := hr4.comp polyAfterFrame
  have hp2 := hr5.comp polyFirstFrame
  have hp3 := hr5.comp polyAfterFrame
  have h0 := polyConst (bitEncode ([0] : Tok))
  have h1 := polyConst (bitEncode ([1] : Tok))
  have h2 := polyConst (bitEncode ([2] : Tok))
  have hnil := polyConst ([] : Bits)
  have hdA := ha.comp polyDelimit
  have hdB := hb.comp polyDelimit
  have hAB0 := polyAppend (polyAppend ha hb) h0
  have hBA1 := polyAppend (polyAppend hb ha) h1
  have hAB2 := polyAppend (polyAppend ha hb) h2
  have hc0 := combine Bool.and (combine Bool.and (combine Bool.and (polyNatEqConst 0 hk)
    (polyIsPrimRaw ha)) (polyCtxEq hg hdA)) (polyTokEq hc ha)
  have hc1 := combine Bool.and (combine Bool.and (combine Bool.and (polyNatEqConst 1 hk)
    (polyNotB (polyCtxEq hg hnil))) (polyTokEq hc hBA1))
    (polyHasSeqRaw hP (polyPack (polyAppend hg hdA) hb))
  have hc2 := combine Bool.and (combine Bool.and (combine Bool.and (polyNatEqConst 2 hk)
    (polyNotB (polyCtxEq hg hnil))) (polyTokEq hc hAB2))
    (polyHasSeqRaw hP (polyPack (polyPack ha hg) hb))
  have hc3 := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEqConst 3 hk) (polyCtxEq hg (polyAppend hp1 hp2))) (polyTokEq hc hAB0))
    (polyHasSeqRaw hP (polyPack hp1 ha))) (polyHasSeqRaw hP (polyPack hp2 hb))
  have hc4 := combine Bool.and (combine Bool.and (polyNatEqConst 4 hk)
    (polyCtxEq hg (polyAppend (polyAppend hp1 (hAB0.comp polyDelimit)) hp2)))
    (polyHasSeqRaw hP (polyPack (polyAppend (polyAppend (polyAppend hp1 hdA) hdB) hp2) hc))
  have hc5 := combine Bool.and (combine Bool.and (combine Bool.and (polyNatEqConst 5 hk)
    (polyCtxEq hg (polyAppend (polyAppend (polyAppend hp1 (hBA1.comp polyDelimit)) hp2) hp3)))
    (polyHasSeqRaw hP (polyPack hp2 ha)))
    (polyHasSeqRaw hP (polyPack (polyAppend (polyAppend hp1 hdB) hp3) hc))
  have hc6 := combine Bool.and (combine Bool.and (combine Bool.and (polyNatEqConst 6 hk)
    (polyCtxEq hg (polyAppend (polyAppend (polyAppend hp1 hp2) (hAB2.comp polyDelimit)) hp3)))
    (polyHasSeqRaw hP (polyPack hp2 ha)))
    (polyHasSeqRaw hP (polyPack (polyAppend (polyAppend hp1 hdB) hp3) hc))
  exact combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
    (combine Bool.or (combine Bool.or hc0 hc1) hc2) hc3) hc4) hc5) hc6

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have htok : PolyDecodable Tok := polyDecodable_list polyDecodable_nat
  have hctx : PolyDecodable (List Tok) := polyDecodable_list htok
  have hseq : PolyDecodable Seq := polyDecodable_prod hctx htok
  have hrow : PolyDecodable Row :=
    polyDecodable_prod hseq (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod htok (polyDecodable_prod htok
        (polyDecodable_prod hctx (polyDecodable_prod hctx hctx)))))
  have hcert : PolyDecodable Certificate := polyDecodable_list hrow
  have hchk : IsPolyTime fun s => checkRaw (unframeBits (firstFrame s))
      (unframeBits (afterFrame s)) :=
    combine Bool.and (polyAllF polyValidRowRaw hw hw) (polyHasSeqRaw hw hx)
  have h := combine Bool.and (combine Bool.and (hseq _ hx) (hcert _ hw)) hchk
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **LAMBEK CALCULUS DERIVABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem lambekCalculusDerivability_mem_NP :
    lambekCalculusDerivabilityDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨certBound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := LambekCalculusDerivabilityInstance) x with
  | none => simp [lambekCalculusDerivabilityDec, hx, verify]
  | some i =>
    simp only [lambekCalculusDerivabilityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨-, Γ, A, hΓ, hA, hd⟩
      have hΓ' := (mapM_parse_eq_some_iff i.1 Γ).mp hΓ
      have hA' := (parse_eq_some_iff i.2 A).mp hA
      have hi : i = (Γ.map toTokens, toTokens A) := Prod.ext hΓ' hA'
      subst hi
      obtain ⟨d⟩ := derivable_to_cf hd
      refine ⟨bitEncode d.rows, certificate_length_le hx d, ?_⟩
      rw [verify_decode hx (bitDecode_bitEncode d.rows)]
      exact check_complete d
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some P =>
        rw [verify_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability
