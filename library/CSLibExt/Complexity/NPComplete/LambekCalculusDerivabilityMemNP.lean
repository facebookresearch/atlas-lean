/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LambekCalculusDerivabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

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
the sequent token count. For completeness, a cut-free derivation supplies the table. Charge each
sequent the encoded length of its context plus twice that of its conclusion. This cost covers one
node plus the costs of its premises. Both the number of rows and the bit length of each row are
therefore at most linear in the canonical instance length, giving a quadratic bound on the table.

The proof uses `mem_NP_of_polyRaw` to run the table check on decoded values, including for
noncanonical binary `ℕ` payloads, and to reject malformed instance and certificate encodings.

## References

- [M. Pentus, *Lambek calculus is NP-complete*][pentus2006lambek] (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
  (length_bitEncode_prod length_bitEncode_cons length_bitEncode_list_le)

/-! ### Cut-free calculus and cut elimination -/

private def typeSize : LType → ℕ
  | .prim _ => 1
  | .mul A B => typeSize A + typeSize B + 1
  | .over B A => typeSize B + typeSize A + 1
  | .under A B => typeSize A + typeSize B + 1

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

-- Charge the conclusion twice: moving a type to the context adds a delimiter around its
-- encoding, while removing a connective frees at least two bits at this rate.
private def seqCost (Γ : List LType) (A : LType) : ℕ :=
  (bitEncode (Γ.map toTokens)).length + 2 * (bitEncode (toTokens A)).length

private theorem rows_length_le {Γ : List LType} {A : LType} (d : CFProof Γ A) :
    d.rows.length ≤ seqCost Γ A := by
  induction d <;>
    simp only [seqCost, CFProof.rows, toTokens, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.map_append, PolyRaw.encode_append, List.length_append,
      length_bitEncode_cons, PolyRaw.encode_nil] at * <;> omega

private theorem rows_encode_length_le {Γ : List LType} {A : LType} (d : CFProof Γ A) :
    ∀ r ∈ d.rows, (bitEncode r).length ≤ 6 * seqCost Γ A + 14 := by
  induction d <;> intro r hr
  all_goals
    rw [CFProof.rows, List.mem_cons] at hr
    rcases hr with hr | hr
    · have htag : (bitEncode r.2.1).length ≤ 3 := by
        simp only [hr, BinaryNatEncoding.length_bitEncode]
        decide
      subst r
      simp only [seqCost, toTokens, List.map_cons, List.map_nil, List.map_append,
        length_bitEncode_prod, PolyRaw.encode_append, List.length_append, length_bitEncode_cons,
        PolyRaw.encode_nil, List.length_nil] at htag ⊢
      omega
  case ax => simp at hr
  all_goals
    simp only [seqCost, toTokens, List.map_cons, List.map_append, List.map_nil,
      PolyRaw.encode_append, List.length_append, length_bitEncode_cons, PolyRaw.encode_nil,
      List.length_nil] at *
  case rightOver ih | rightUnder ih | leftMul ih => exact (ih r hr).trans (by omega)
  case rightMul ih₁ ih₂ | leftOver ih₁ ih₂ | leftUnder ih₁ ih₂ =>
    rcases List.mem_append.mp hr with h | h
    · exact (ih₁ r h).trans (by omega)
    · exact (ih₂ r h).trans (by omega)

/-! ### Checking the proof table on decoded inputs -/

private theorem checkPoly : PolyRaw fun z : Seq × Certificate => check z.1 z.2 := by
  unfold check validRow isPrimTok hasSeq
  fun_prop

/-- **LAMBEK CALCULUS DERIVABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem lambekCalculusDerivability_mem_NP :
    lambekCalculusDerivabilityDec ∈ Cslib.Complexity.NP := by
  classical
  have htok : PolyDecodable Tok := polyDecodable_list polyDecodable_nat
  have hctx : PolyDecodable (List Tok) := polyDecodable_list htok
  have hseq : PolyDecodable Seq := polyDecodable_prod hctx htok
  have hrow : PolyDecodable Row :=
    polyDecodable_prod hseq (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod htok (polyDecodable_prod htok
        (polyDecodable_prod hctx (polyDecodable_prod hctx hctx)))))
  have ctok : PolyCanonical Tok := polyCanonical_list polyCanonical_nat
  have cctx : PolyCanonical (List Tok) := polyCanonical_list ctok
  have cseq : PolyCanonical Seq := polyCanonical_prod cctx ctok
  have crow : PolyCanonical Row :=
    polyCanonical_prod cseq (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod ctok (polyCanonical_prod ctok
        (polyCanonical_prod cctx (polyCanonical_prod cctx cctx)))))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ LambekCalculusDerivabilityFeasible i)
    cseq hseq (polyCanonical_list crow) (polyDecodable_list hrow) (fun x => ?_) checkPoly
    (fun _ _ h => check_sound h)
    (Polynomial.C 2 * Polynomial.X * (Polynomial.C 24 * Polynomial.X + Polynomial.C 29))
    (fun i hg => ?_)
  · cases hx : bitDecode (α := LambekCalculusDerivabilityInstance) x <;>
      simp [lambekCalculusDerivabilityDec, hx]
  · obtain ⟨-, Γ, A, hΓ, hA, hd⟩ := hg
    have hΓ' := (mapM_parse_eq_some_iff i.1 Γ).mp hΓ
    have hA' := (parse_eq_some_iff i.2 A).mp hA
    have hi : i = (Γ.map toTokens, toTokens A) := Prod.ext hΓ' hA'
    subst hi
    obtain ⟨d⟩ := derivable_to_cf hd
    refine ⟨d.rows, check_complete d, ?_⟩
    have hcost : seqCost Γ A ≤ 2 * (bitEncode (Γ.map toTokens, toTokens A)).length := by
      simp only [length_bitEncode_prod, seqCost]
      omega
    have hrows := length_bitEncode_list_le (rows_encode_length_le d)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
    exact hrows.trans (Nat.mul_le_mul ((rows_length_le d).trans hcost) (by omega))

end MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability
