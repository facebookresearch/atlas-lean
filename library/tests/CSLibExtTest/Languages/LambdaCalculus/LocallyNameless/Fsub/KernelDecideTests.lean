/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Fsub.KernelDecide
public import CSLibExtTest.Languages.LambdaCalculus.LocallyNameless.Fsub.KernelTests

/-!
# Tests for deciding kernel F-sub subtyping

Statement pins for every declaration of `Fsub.KernelDecide`; Boolean type equality on two
concrete pairs; the weight of a type; the search deciding the kernel subtype of the subtyping
tests `true`, and their rejection and the judgment full F-sub derives but kernel F-sub rejects
`false`; soundness, completeness and the decision theorem applied to the kernel subtype; and
Ghelli's input, on which the full F-sub search diverges, decided `false` with every fuel.
Tests that go through a statement of `Fsub.KernelDecide` are proved by applying that statement;
every other fact is proved directly or by computation. Variables are natural numbers.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.LocallyNameless.Fsub.Kernel

namespace KernelDecideTests

open Cslib.LambdaCalculus.LocallyNameless.Fsub Ty KernelTests

/-! ### Statement pins -/

/-- **Pin: Boolean type equality on `top`.** -/
theorem tyBEq_top_pin {Var : Type*} [DecidableEq Var] : tyBEq (Var := Var) top top = true :=
  rfl

/-- **Pin: Boolean type equality decides equality.** -/
theorem tyBEq_iff_eq_pin {Var : Type*} [DecidableEq Var] :
    ∀ {σ τ : Ty Var}, tyBEq σ τ = true ↔ σ = τ :=
  @tyBEq_iff_eq Var _

/-- **Pin: the weight of a quantifier.** -/
theorem tyWeight_all_pin {Var : Type*} (fw : Var → ℕ) (bw : List ℕ) (σ τ : Ty Var) :
    tyWeight fw bw (all σ τ) =
      tyWeight fw bw σ + tyWeight fw ((tyWeight fw bw σ + 1) :: bw) τ + 1 :=
  rfl

/-- **Pin: the weight of a variable in the empty context.** -/
theorem varWeight_nil_pin {Var : Type*} [DecidableEq Var] (X : Var) :
    varWeight ([] : Env Var) X = 1 :=
  rfl

/-- **Pin: the weight of a type in a context.** -/
theorem weight_pin {Var : Type*} [DecidableEq Var] (Γ : Env Var) (σ : Ty Var) :
    weight Γ σ = tyWeight (varWeight Γ) [] σ :=
  rfl

/-- **Pin: the search without fuel fails.** -/
theorem asubFuel_zero_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] (Γ : Env Var)
    (σ τ : Ty Var) : asubFuel 0 Γ σ τ = false :=
  rfl

/-- **Pin: soundness of the search.** -/
theorem asubFuel_sound_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    ∀ {n : ℕ} {Γ : Env Var} {σ τ : Ty Var}, Γ.Wf → σ.Wf Γ → τ.Wf Γ →
      asubFuel n Γ σ τ = true → ASub Γ σ τ :=
  @asubFuel_sound Var _ _

/-- **Pin: completeness of the search.** -/
theorem asubFuel_complete_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    ∀ {n : ℕ} {Γ : Env Var} {σ τ : Ty Var}, ASub Γ σ τ → weight Γ σ + weight Γ τ < n →
      asubFuel n Γ σ τ = true :=
  @asubFuel_complete Var _ _

/-- **Pin: the search decides kernel subtyping.** -/
theorem asub_iff_asubFuel_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    ∀ {Γ : Env Var} {σ τ : Ty Var}, Γ.Wf → σ.Wf Γ → τ.Wf Γ →
      (asubFuel (weight Γ σ + weight Γ τ + 1) Γ σ τ = true ↔ ASub Γ σ τ) :=
  @asub_iff_asubFuel Var _ _

/-! ### Boolean type equality and weights -/

/-- **Equal types are Boolean equal.** `⊤ → α₀` is Boolean equal to itself, by the decision
theorem. -/
theorem tyBEq_arrow_example : tyBEq (Var := ℕ) (arrow top (fvar 0)) (arrow top (fvar 0)) = true :=
  tyBEq_iff_eq.mpr rfl

/-- **Distinct types are not equal.** `⊤` and the variable `0` differ, as Boolean equality
computes. -/
theorem top_ne_fvar_example : (top : Ty ℕ) ≠ fvar 0 :=
  fun h => absurd (tyBEq_iff_eq.mpr h) (by decide)

/-- **A weight.** `∀X<:⊤. X → X` weighs `7`: `⊤` weighs `1`, and the body weighs `5`, each
occurrence of the bound variable weighing one more than `⊤`. -/
theorem weight_example : weight ([] : Env ℕ) (all top (arrow (bvar 0) (bvar 0))) = 7 := by
  decide

/-! ### The search on the subtyping tests -/

/-- **The kernel subtype is found.** The search decides `∀X<:⊤. X → X <: ∀X<:⊤. X → ⊤`
`true`. -/
theorem kernel_example_decided :
    asubFuel 10 ([] : Env ℕ) (all top (arrow (bvar 0) (bvar 0)))
      (all top (arrow (bvar 0) top)) = true := by
  decide

/-- **The kernel rejection is found.** The search decides `∀X<:⊤. X → X <: ∀X<:⊤. ⊤ → X`
`false`. -/
theorem kernel_rejection_decided :
    asubFuel 10 ([] : Env ℕ) (all top (arrow (bvar 0) (bvar 0)))
      (all top (arrow top (bvar 0))) = false := by
  decide

/-- **Different bounds are rejected.** The search decides `∀X<:⊤. ⊤ <: ∀X<:⊤ → ⊤. ⊤`, which
full F-sub derives, `false`. -/
theorem full_not_kernel_decided :
    asubFuel 10 ([] : Env ℕ) (all top top) (all (arrow top top) top) = false := by
  decide

/-- **The quantifier `∀X<:⊤. X → X` is well formed.** -/
theorem lhs_wf : (all top (arrow (bvar 0) (bvar 0))).Wf ([] : Env ℕ) :=
  .all {} .top (fun _ _ => .arrow (.var (σ := top) (by simp)) (.var (σ := top) (by simp)))

/-- **The quantifier `∀X<:⊤. X → ⊤` is well formed.** -/
theorem rhs_wf : (all top (arrow (bvar 0) top)).Wf ([] : Env ℕ) :=
  .all {} .top (fun _ _ => .arrow (.var (σ := top) (by simp)) .top)

/-- **Soundness on the kernel subtype.** The successful search gives the kernel subtype. -/
theorem kernel_example_sound :
    ASub ([] : Env ℕ) (all top (arrow (bvar 0) (bvar 0))) (all top (arrow (bvar 0) top)) :=
  asubFuel_sound .empty lhs_wf rhs_wf kernel_example_decided

/-- **Completeness on the kernel subtype.** The kernel subtype makes the search succeed with
fuel above the sum of the weights. -/
theorem kernel_example_complete :
    asubFuel 20 ([] : Env ℕ) (all top (arrow (bvar 0) (bvar 0)))
      (all top (arrow (bvar 0) top)) = true :=
  asubFuel_complete kernel_example (by decide)

/-- **The decision theorem on the kernel subtype.** -/
theorem kernel_example_iff :
    asubFuel (weight ([] : Env ℕ) (all top (arrow (bvar 0) (bvar 0))) +
        weight ([] : Env ℕ) (all top (arrow (bvar 0) top)) + 1) ([] : Env ℕ)
      (all top (arrow (bvar 0) (bvar 0))) (all top (arrow (bvar 0) top)) = true :=
  (asub_iff_asubFuel .empty lhs_wf rhs_wf).mpr kernel_example

/-- **The decision procedure decides the kernel subtype `true`.** -/
theorem kernel_example_decideASub :
    @decide (ASub ([] : Env ℕ) (all top (arrow (bvar 0) (bvar 0)))
      (all top (arrow (bvar 0) top))) (decideASub .empty lhs_wf rhs_wf) = true := by
  decide

/-! ### Ghelli's input -/

/-- **Ghelli's input is decided `false` with every fuel.** In the context `α₀<:θ` the search
on `α₀ <: ∀α₁<:α₀. ¬α₁` replaces `α₀` by its bound `θ` and then compares the bounds `⊤` and
`α₀` of the two quantifiers, which differ; the full F-sub search instead regresses forever. -/
theorem ghelli_decided (n : ℕ) : asubFuel n ghelliEnv (fvar 0) ghelliRhs = false := by
  rcases n with _ | _ | n <;> rfl

/-- **Ghelli's bound is well formed.** -/
theorem theta_wf : theta.Wf ([] : Env ℕ) := by
  refine .all {} .top (fun X _ => ?_)
  show Ty.Wf [⟨X, Binding.sub top⟩] (all (all (fvar X) (all (bvar 0) (bvar 0))) (bvar 0))
  refine .all {X} (.all {X} (.var (σ := top) (by simp)) (fun Z hZ => ?_)) (fun Y hY => ?_)
  · have hZ' : Z ≠ X := by simpa using hZ
    show Ty.Wf (⟨Z, Binding.sub (fvar X)⟩ :: [⟨X, Binding.sub top⟩]) (all (fvar Z) (bvar 0))
    refine .all {X, Z} (.var (σ := fvar X) (by simp)) (fun W hW => ?_)
    show Ty.Wf _ (fvar W)
    exact .var (σ := fvar Z) (by simp)
  · show Ty.Wf _ (fvar Y)
    exact .var (σ := all (fvar X) (all (bvar 0) (bvar 0))) (by simp)

/-- **Ghelli's context is well formed.** -/
theorem ghelliEnv_wf : ghelliEnv.Wf := .sub .empty theta_wf (by simp)

/-- **Ghelli's right-hand side is well formed.** -/
theorem ghelliRhs_wf : ghelliRhs.Wf ghelliEnv := by
  refine .all {0} (.var (σ := theta) (by simp [ghelliEnv])) (fun Z hZ => ?_)
  show Ty.Wf (⟨Z, Binding.sub (fvar 0)⟩ :: ghelliEnv) (all (fvar Z) (bvar 0))
  refine .all {0, Z} (.var (σ := fvar 0) (by simp)) (fun W hW => ?_)
  show Ty.Wf _ (fvar W)
  exact .var (σ := fvar Z) (by simp)

/-- **Ghelli's input is rejected through the decision theorem.** -/
theorem ghelli_not_asub_decided : ¬ ASub ghelliEnv (fvar 0) ghelliRhs := fun h => by
  have h' := (asub_iff_asubFuel ghelliEnv_wf (.var (σ := theta) (by simp [ghelliEnv]))
    ghelliRhs_wf).mpr h
  rw [ghelli_decided] at h'
  exact Bool.false_ne_true h'

end KernelDecideTests

end Cslib.LambdaCalculus.LocallyNameless.Fsub.Kernel
