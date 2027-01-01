/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.FOmega.ErasureSyntax
public import CSLibExt.Languages.LambdaCalculus.FOmega.Typing
public import CSLibExt.Languages.LambdaCalculus.SystemF.Candidates

/-! # Reducibility of erased Fω terms

Use System F syntax as an untyped carrier, not a translation of typing derivations.
Since erasure drops type abstraction and application, a universal type denotes an
intersection of candidates indexed by all semantic values of the bound kind.
-/

namespace Cslib.Languages.LambdaCalculus.FOmega.FullNormalization

open SystemF (Candidate)

-- Each intersection has an index at which we can extract strong normalization.
private def defaultSem (k : Nat) : (κ : Kind) → Kind.Sem (Candidate 0 k) κ
  | .star => Candidate.snSet 0 k
  | .arrow _ ν => fun _ => defaultSem k ν

private def candidates (k : Nat) : KindAlgebra (Candidate 0 k) where
  arr := Candidate.arrow
  all {κ} F := {
    mem := fun t => ∀ x, (F x).mem t
    sn := fun h => (F (defaultSem k κ)).sn (h _)
    step_closed := fun h hs x => (F x).step_closed (h x) hs
    neutral_closed := fun hn h x => (F x).neutral_closed hn (fun u hu => h u hu x) }

variable {Δ : List Kind} {m k : Nat} {Γ : Ctx Δ m} {t : Tm Δ m} {A : Ty Δ .star}

private theorem fundamental (ht : Typing Γ t A) (ρ : KEnv (Candidate 0 k) Δ)
    (σ : Fin m → SystemF.Tm 0 k) (hσ : ∀ i, (Ty.eval (candidates k) ρ (Γ i)).mem (σ i)) :
    (Ty.eval (candidates k) ρ A).mem (t.eraseSyntax.subst σ) := by
  induction ht with
  | var i => exact hσ i
  | lam _ ih =>
    apply Candidate.lam_mem_arrow
    intro u hu
    rw [SystemF.Tm.instantiate_subst_liftSub]
    apply ih ρ (Fin.cases u σ)
    intro i
    cases i using Fin.cases with
    | zero => exact hu
    | succ j => exact hσ j
  | app _ _ ihf iha => exact ihf ρ σ hσ _ (iha ρ σ hσ)
  | tabs _ ih =>
    intro x
    apply ih (ρ.extend x) σ
    intro i
    rw [Ty.eval_rename]
    exact hσ i
  | @tapp _ _ _ _ _ B _ _ ih =>
    rw [Ty.eval_instantiate]
    exact ih ρ σ hσ (Ty.eval (candidates k) ρ B)
  | conv _ hc ih =>
    rw [← hc.sound (candidates k) ρ]
    exact ih ρ σ hσ

/-- For every Fω typing derivation, including in open contexts, the erased term is strongly
normalizing under full System F reduction. -/
public theorem eraseSyntax_sn (ht : Typing Γ t A) : Relation.SN SystemF.FullStep t.eraseSyntax := by
  let ρ : KEnv (Candidate 0 m) Δ := fun {_} _ => defaultSem m _
  have h := fundamental ht ρ SystemF.Tm.var (fun i => Candidate.mem_var _ i)
  rw [SystemF.Tm.subst_var] at h
  exact Candidate.sn _ h

end Cslib.Languages.LambdaCalculus.FOmega.FullNormalization
