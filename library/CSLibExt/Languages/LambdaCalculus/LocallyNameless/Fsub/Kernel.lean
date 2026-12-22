/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Fsub.Subtype

/-!
# Kernel F-sub subtyping: algorithmic and declarative

Kernel F-sub compares two bounded quantifiers only when their bounds are equal. This module
defines, over the syntax, contexts and well-formedness of CSLib's locally nameless F-sub (with
sum types), the algorithmic kernel subtyping relation `ASub`, whose rules are CSLib's
algorithmic rules with the kernel quantifier rule, and the declarative kernel relation `DSub`,
which states reflexivity and transitivity as rules. Reflexivity, weakening, transitivity and
type substitution are admissible for `ASub`, so the two relations coincide (transitivity
elimination). Kernel subtyping is contained in CSLib's subtyping `Sub` for full F-sub, whose
quantifier rule compares bounds contravariantly.

## References

* B. C. Pierce, *Types and Programming Languages*, MIT Press, 2002, §28.3 (kernel F-sub).
* B. E. Aydemir, A. Bohannon, M. Fairbairn, J. N. Foster, B. C. Pierce, P. Sewell, D. Vytiniotis,
  G. Washburn, S. Weirich and S. Zdancewic, *Mechanized Metatheory for the Masses: The PoplMark
  Challenge*, TPHOLs 2005: Challenge 1A (algorithmic rules), Appendix A (Lemmas A.1-A.3).
* L. Cardelli and P. Wegner, *On Understanding Types, Data Abstraction, and Polymorphism*,
  Computing Surveys 17(4), 1985 (the kernel quantifier rule).
-/

@[expose] public section

namespace Cslib.LambdaCalculus.LocallyNameless.Fsub.Kernel

open Cslib.LambdaCalculus.LocallyNameless.Fsub Ty

variable {Var : Type*} [DecidableEq Var]

/-- **Algorithmic kernel subtyping.** The syntax-directed rules of kernel F-sub: every type is a
subtype of `top`; a variable is a subtype of itself and of every supertype of its bound; arrows
are contravariant in the domain and covariant in the codomain; sums are covariant; and two
quantifiers with the same bound `σ` are related when their bodies are, opened at every fresh
variable bound to `σ`. The `top` and variable rules require a well-formed context and
well-formed types, and the quantifier rule a well-formed bound. -/
inductive ASub : Env Var → Ty Var → Ty Var → Prop
  | top {Γ : Env Var} {σ : Ty Var} : Γ.Wf → σ.Wf Γ → ASub Γ σ top
  | refl_tvar {Γ : Env Var} {X : Var} : Γ.Wf → (fvar X).Wf Γ → ASub Γ (fvar X) (fvar X)
  | trans_tvar {Γ : Env Var} {X : Var} {σ σ' : Ty Var} :
      Binding.sub σ ∈ Γ.dlookup X → ASub Γ σ σ' → ASub Γ (fvar X) σ'
  | arrow {Γ : Env Var} {σ σ' τ τ' : Ty Var} :
      ASub Γ σ σ' → ASub Γ τ' τ → ASub Γ (arrow σ' τ') (arrow σ τ)
  | all {Γ : Env Var} {σ τ τ' : Ty Var} (L : Finset Var) : σ.Wf Γ →
      (∀ X ∉ L, ASub (⟨X, Binding.sub σ⟩ :: Γ) (τ' ^ᵞ fvar X) (τ ^ᵞ fvar X)) →
      ASub Γ (all σ τ') (all σ τ)
  | sum {Γ : Env Var} {σ σ' τ τ' : Ty Var} :
      ASub Γ σ' σ → ASub Γ τ' τ → ASub Γ (sum σ' τ') (sum σ τ)

/-- **Declarative kernel subtyping.** Kernel F-sub subtyping with reflexivity on well-formed
types in a well-formed context and transitivity as rules; every type is a subtype of `top`; a
variable is a subtype of its bound; arrows are contravariant in the domain and covariant in the
codomain; sums are covariant; and two quantifiers with the same well-formed bound `σ` are related
when their bodies are, opened at every fresh variable bound to `σ`. -/
inductive DSub : Env Var → Ty Var → Ty Var → Prop
  | refl {Γ : Env Var} {σ : Ty Var} : Γ.Wf → σ.Wf Γ → DSub Γ σ σ
  | trans {Γ : Env Var} {σ δ τ : Ty Var} : DSub Γ σ δ → DSub Γ δ τ → DSub Γ σ τ
  | top {Γ : Env Var} {σ : Ty Var} : Γ.Wf → σ.Wf Γ → DSub Γ σ top
  | tvar {Γ : Env Var} {X : Var} {σ : Ty Var} :
      Γ.Wf → Binding.sub σ ∈ Γ.dlookup X → DSub Γ (fvar X) σ
  | arrow {Γ : Env Var} {σ σ' τ τ' : Ty Var} :
      DSub Γ σ σ' → DSub Γ τ' τ → DSub Γ (arrow σ' τ') (arrow σ τ)
  | all {Γ : Env Var} {σ τ τ' : Ty Var} (L : Finset Var) : σ.Wf Γ →
      (∀ X ∉ L, DSub (⟨X, Binding.sub σ⟩ :: Γ) (τ' ^ᵞ fvar X) (τ ^ᵞ fvar X)) →
      DSub Γ (all σ τ') (all σ τ)
  | sum {Γ : Env Var} {σ σ' τ τ' : Ty Var} :
      DSub Γ σ' σ → DSub Γ τ' τ → DSub Γ (sum σ' τ') (sum σ τ)

/-- **Bounds in a well-formed context are well formed.** If the context `Γ` is well formed and
binds the type variable `X` with bound `σ`, then `σ` is well formed in `Γ`. -/
theorem wf_of_bind_sub {Γ : Env Var} {X : Var} {σ : Ty Var} (hΓ : Γ.Wf)
    (h : Binding.sub σ ∈ Γ.dlookup X) : σ.Wf Γ := by
  open Context List in
  induction hΓ with
  | empty => simp at h
  | sub hΓ hτ hY ih =>
    have ok := Env.Wf.to_ok (Env.Wf.sub hΓ hτ hY)
    grind [Ty.Wf.weaken_cons]
  | ty hΓ hτ hY ih =>
    have ok := Env.Wf.to_ok (Env.Wf.ty hΓ hτ hY)
    grind [Ty.Wf.weaken_cons]

/-- **Kernel subtypes are well formed.** If `σ` is a kernel subtype of `τ` in `Γ`, then `Γ` is
well formed and `σ` and `τ` are well formed in `Γ`. The type of variables `Var` has a fresh
name for every finite set. -/
theorem ASub.wf [HasFresh Var] {Γ : Env Var} {σ τ : Ty Var} (h : ASub Γ σ τ) :
    Γ.Wf ∧ σ.Wf Γ ∧ τ.Wf Γ := by
  open Context List Ty.Wf Env.Wf Binding in
  induction h with
  | all L hσ _ ih =>
    obtain ⟨X, hX⟩ := HasFresh.fresh_exists (α := Var) L
    have h := (ih X hX).1
    cases h
    grind [Ty.Wf.all (free_union Var), cases Env.Wf, cases LC]
  | _ => grind

/-- **Reflexivity.** Every type `σ` well formed in a well-formed context `Γ` is a kernel subtype
of itself in `Γ`. -/
theorem ASub.refl {Γ : Env Var} {σ : Ty Var} (hΓ : Γ.Wf) (hσ : σ.Wf Γ) : ASub Γ σ σ := by
  open Context List Ty.Wf Env.Wf Binding in
  induction hσ with
  | all => grind [ASub.all (free_union [Context.dom] Var), ASub.top, ASub.refl_tvar,
    ASub.trans_tvar, ASub.arrow, ASub.sum]
  | _ => grind [ASub.top, ASub.refl_tvar, ASub.trans_tvar, ASub.arrow, ASub.sum]

/-- **Weakening.** If `σ` is a kernel subtype of `τ` in `Γ ++ Θ` and the context `Γ ++ Δ ++ Θ`
is well formed, then `σ` is a kernel subtype of `τ` in `Γ ++ Δ ++ Θ`. -/
theorem ASub.weaken {Γ Δ Θ : Env Var} {σ τ : Ty Var} (h : ASub (Γ ++ Θ) σ τ)
    (hwf : (Γ ++ Δ ++ Θ).Wf) : ASub (Γ ++ Δ ++ Θ) σ τ := by
  open Context List Ty.Wf Env.Wf Binding in
  generalize eq : Γ ++ Θ = ΓΘ at h
  induction h generalizing Γ
  case all =>
    subst eq
    apply ASub.all (free_union [Context.dom] Var) <;>
      grind [Ty.Wf.weaken, ASub.top, ASub.refl_tvar, ASub.trans_tvar, ASub.arrow, ASub.sum]
  case trans_tvar hmem _ ih =>
    subst eq
    have hs : Γ ++ Θ <+ Γ ++ Δ ++ Θ := by
      rw [List.append_assoc]
      exact (List.sublist_append_right Δ Θ).append_left Γ
    exact .trans_tvar (List.sublist_dlookup (Env.Wf.to_ok hwf) hs hmem) (ih hwf rfl)
  all_goals
    grind [Ty.Wf.weaken, <= sublist_dlookup, ASub.top, ASub.refl_tvar, ASub.trans_tvar,
      ASub.arrow, ASub.sum]

/-- **Transitivity.** If `σ` is a kernel subtype of `δ` and `δ` of `τ` in `Γ`, then `σ` is a
kernel subtype of `τ` in `Γ`. The type of variables `Var` has a fresh name for every finite
set. -/
theorem ASub.trans [HasFresh Var] {Γ : Env Var} {σ δ τ : Ty Var} (h₁ : ASub Γ σ δ)
    (h₂ : ASub Γ δ τ) : ASub Γ σ τ := by
  open Context List Ty.Wf Env.Wf Binding in
  have δ_lc : δ.LC := (ASub.wf h₁).2.2.lc
  induction δ_lc generalizing Γ σ τ
  case top => cases h₁ <;> cases h₂ <;> grind [ASub.wf, 
      ASub.top, ASub.refl_tvar, ASub.trans_tvar, ASub.arrow, ASub.sum]
  case var X =>
    generalize eq : fvar X = γ at h₁
    induction h₁ <;> grind [cases ASub, ASub.wf, 
      ASub.top, ASub.refl_tvar, ASub.trans_tvar, ASub.arrow, ASub.sum]
  case arrow σ' τ' _ _ _ _ =>
    generalize eq : σ'.arrow τ' = γ at h₁
    induction h₁ <;> cases h₂ <;> grind [ASub.wf, 
      ASub.top, ASub.refl_tvar, ASub.trans_tvar, ASub.arrow, ASub.sum]
  case sum σ' τ' _ _ _ _ =>
    generalize eq : σ'.sum τ' = γ at h₁
    induction h₁ <;> cases h₂ <;> grind [ASub.wf, 
      ASub.top, ASub.refl_tvar, ASub.trans_tvar, ASub.arrow, ASub.sum]
  case all σ' τ' L _ _ _ ihτ =>
    generalize eq : σ'.all τ' = γ at h₁
    induction h₁
    case all L₁ hσ₁ hbody₁ _ =>
      cases eq
      cases h₂ with
      | top hΓ _ => exact .top hΓ (ASub.wf (.all L₁ hσ₁ hbody₁)).2.1
      | all L₂ _ hbody₂ =>
        apply ASub.all (L ∪ L₁ ∪ L₂) hσ₁
        intro X nmem
        exact ihτ X (by grind) (hbody₁ X (by grind)) (hbody₂ X (by grind))
    all_goals grind [ASub.wf, 
      ASub.top, ASub.refl_tvar, ASub.trans_tvar, ASub.arrow, ASub.sum]

/-- **Lookups away from the substituted variable.** In a well-formed context
`Γ ++ ⟨X, sub U⟩ :: Δ` whose tail `Δ` is well formed, a type variable `Y ≠ X` bound to `σ` is bound
to `σ` with `δ` substituted for `X` in `Γ` with `δ` substituted for `X`, followed by `Δ`. -/
private theorem dlookup_map_subst [HasFresh Var] {Γ Δ : Env Var} {X Y : Var} {U δ σ : Ty Var}
    (hwf : (Γ ++ ⟨X, Binding.sub U⟩ :: Δ).Wf) (hΔ : Δ.Wf) (hne : Y ≠ X)
    (h : Binding.sub σ ∈ (Γ ++ ⟨X, Binding.sub U⟩ :: Δ).dlookup Y) :
    Binding.sub (σ[X := δ]) ∈ (Γ.mapVal (·[X := δ]) ++ Δ).dlookup Y := by
  open Context List in
  have ok := Env.Wf.to_ok hwf
  have hperm : Γ ++ ⟨X, Binding.sub U⟩ :: Δ ~ ⟨X, Binding.sub U⟩ :: (Γ ++ Δ) := perm_middle
  have ok' : (⟨X, Binding.sub U⟩ :: (Γ ++ Δ)).NodupKeys := (List.perm_nodupKeys hperm).mp ok
  have h1 : Binding.sub σ ∈ (⟨X, Binding.sub U⟩ :: (Γ ++ Δ)).dlookup Y := by
    rwa [← List.perm_dlookup Y ok hperm]
  have h2 : Binding.sub σ ∈ (Γ ++ Δ).dlookup Y := by
    rwa [List.dlookup_cons_ne (Γ ++ Δ) (⟨X, Binding.sub U⟩ : (_ : Var) × Binding Var) hne] at h1
  have hXΔ : X ∉ Δ.dom := by
    intro hX
    have := List.nodupKeys_cons.mp ok'
    simp_all [Context.dom]
  have h3 := mapVal_mem h2 (·[X := δ])
  rw [Context.mapVal, List.map_append] at h3
  rw [Env.Wf.map_subst_nmem Δ X δ hΔ hXΔ]
  exact h3

/-- **Type substitution.** If `σ` is a kernel subtype of `τ` in `Γ ++ ⟨X, sub U⟩ :: Δ` and `δ`
is a kernel subtype of `U` in `Δ`, then substituting `δ` for `X` gives a kernel subtype in
`Γ` with `δ` substituted for `X`, followed by `Δ`. The type of variables `Var` has a fresh name
for every finite set. -/
theorem ASub.map_subst [HasFresh Var] {Γ Δ : Env Var} {X : Var} {σ τ δ U : Ty Var}
    (h : ASub (Γ ++ ⟨X, Binding.sub U⟩ :: Δ) σ τ) (hδ : ASub Δ δ U) :
    ASub (Γ.mapVal (·[X := δ]) ++ Δ) (σ[X := δ]) (τ[X := δ]) := by
  open Context List Ty.Wf Env.Wf Binding in
  have ⟨hΔ, hδwf, hUwf⟩ := ASub.wf hδ
  generalize eq : Γ ++ ⟨X, Binding.sub U⟩ :: Δ = Θ at h
  induction h generalizing Γ with
  | top hΘ hσ =>
    subst eq
    have hwf := Env.Wf.map_subst hΘ hδwf (τ' := δ)
    exact .top hwf (Ty.Wf.map_subst hσ hδwf (Env.Wf.to_ok hwf))
  | refl_tvar hΘ hX' =>
    subst eq
    have hwf := Env.Wf.map_subst hΘ hδwf (τ' := δ)
    exact ASub.refl hwf (Ty.Wf.map_subst hX' hδwf (Env.Wf.to_ok hwf))
  | trans_tvar hmem hsub ih =>
    rename_i Θ X' σ' σ''
    subst eq
    have hΘ := (ASub.wf hsub).1
    have hwf := Env.Wf.map_subst hΘ hδwf (τ' := δ)
    by_cases hX : X' = X
    · subst hX
      have ok := Env.Wf.to_ok hΘ
      have hperm : Γ ++ ⟨X', Binding.sub U⟩ :: Δ ~ ⟨X', Binding.sub U⟩ :: (Γ ++ Δ) := perm_middle
      have ok' := (List.perm_nodupKeys hperm).mp ok
      have hU : σ' = U := by
        rw [List.perm_dlookup X' ok hperm, List.dlookup_cons_eq] at hmem
        simp only [Option.mem_def, Option.some.injEq, Binding.sub.injEq] at hmem
        exact hmem.symm
      subst hU
      have hXΔ : X' ∉ Δ.dom := by
        intro hX
        have := List.nodupKeys_cons.mp ok'
        simp_all [Context.dom]
      have hfresh : σ'[X' := δ] = σ' := (Ty.subst_fresh (Ty.Wf.nmem_fv hUwf hXΔ) δ).symm
      have h1 : ASub (Γ.mapVal (·[X' := δ]) ++ Δ) δ σ' := ASub.weaken (Γ := []) hδ hwf
      have h2 := ih rfl
      rw [hfresh] at h2
      have hX'δ : (fvar X' : Ty Var)[X' := δ] = δ := by simp [Ty.subst_def.symm, Ty.subst]
      rw [hX'δ]
      exact ASub.trans h1 h2
    · have hl := dlookup_map_subst (δ := δ) hΘ hΔ hX hmem
      have : (fvar X' : Ty Var)[X := δ] = fvar X' := by simp [Ty.subst_def.symm, Ty.subst, hX]
      rw [this]
      exact .trans_tvar hl (ih rfl)
  | arrow _ _ ih₁ ih₂ =>
    subst eq
    exact .arrow (ih₁ rfl) (ih₂ rfl)
  | sum _ _ ih₁ ih₂ =>
    subst eq
    exact .sum (ih₁ rfl) (ih₂ rfl)
  | all L hσ hbody ih =>
    rename_i Θ σ' τ₁ τ₂
    subst eq
    have hΘ := (ASub.wf (ASub.all L hσ hbody)).1
    have hwf := Env.Wf.map_subst hΘ hδwf (τ' := δ)
    refine ASub.all (L ∪ {X}) (Ty.Wf.map_subst hσ hδwf (Env.Wf.to_ok hwf)) (fun Y hY => ?_)
    have hYL : Y ∉ L := fun h => hY (Finset.mem_union_left _ h)
    have hYX : Y ≠ X := fun h => hY (Finset.mem_union_right _ (by simp [h]))
    have h1 := ih Y hYL (Γ := ⟨Y, Binding.sub σ'⟩ :: Γ) rfl
    rw [open_subst_var _ hYX hδwf.lc, open_subst_var _ hYX hδwf.lc] at h1
    exact h1

/-- **Declarative subtypes are well formed.** If `σ` is a declarative kernel subtype of `τ` in
`Γ`, then `Γ` is well formed and `σ` and `τ` are well formed in `Γ`. The type of variables `Var`
has a fresh name for every finite set. -/
theorem DSub.wf [HasFresh Var] {Γ : Env Var} {σ τ : Ty Var} (h : DSub Γ σ τ) :
    Γ.Wf ∧ σ.Wf Γ ∧ τ.Wf Γ := by
  open Context List Ty.Wf Env.Wf Binding in
  induction h with
  | all L hσ _ ih =>
    obtain ⟨X, hX⟩ := HasFresh.fresh_exists (α := Var) L
    have h := (ih X hX).1
    cases h
    grind [Ty.Wf.all (free_union Var), cases Env.Wf, cases Ty.LC]
  | tvar hΓ hmem => exact ⟨hΓ, .var hmem, wf_of_bind_sub hΓ hmem⟩
  | _ => grind

/-- **Transitivity elimination.** `σ` is an algorithmic kernel subtype of `τ` in `Γ` exactly
when it is a declarative kernel subtype. The type of variables `Var` has a fresh name for every
finite set. -/
theorem asub_iff_dsub [HasFresh Var] {Γ : Env Var} {σ τ : Ty Var} :
    ASub Γ σ τ ↔ DSub Γ σ τ := by
  constructor
  · intro h
    induction h with
    | top hΓ hσ => exact .top hΓ hσ
    | refl_tvar hΓ hX => exact .refl hΓ hX
    | trans_tvar hmem _ ih => exact .trans (.tvar (DSub.wf ih).1 hmem) ih
    | arrow _ _ ih₁ ih₂ => exact .arrow ih₁ ih₂
    | all L hσ _ ih => exact .all L hσ ih
    | sum _ _ ih₁ ih₂ => exact .sum ih₁ ih₂
  · intro h
    induction h with
    | refl hΓ hσ => exact ASub.refl hΓ hσ
    | trans _ _ ih₁ ih₂ => exact ASub.trans ih₁ ih₂
    | top hΓ hσ => exact .top hΓ hσ
    | tvar hΓ hmem => exact .trans_tvar hmem (ASub.refl hΓ (wf_of_bind_sub hΓ hmem))
    | arrow _ _ ih₁ ih₂ => exact .arrow ih₁ ih₂
    | all L hσ _ ih => exact .all L hσ ih
    | sum _ _ ih₁ ih₂ => exact .sum ih₁ ih₂

/-- **Kernel subtyping is full subtyping.** If `σ` is a kernel subtype of `τ` in `Γ`, then `σ`
is a subtype of `τ` in `Γ` for CSLib's full F-sub. The type of variables `Var` has a fresh name
for every finite set. -/
theorem ASub.toSub [HasFresh Var] {Γ : Env Var} {σ τ : Ty Var} (h : ASub Γ σ τ) :
    Sub Γ σ τ := by
  induction h with
  | top hΓ hσ => exact .top hΓ hσ
  | refl_tvar hΓ hX => exact .refl_tvar hΓ hX
  | trans_tvar hmem _ ih => exact .trans_tvar hmem ih
  | arrow _ _ ih₁ ih₂ => exact .arrow ih₁ ih₂
  | all L hσ hbody ih =>
    rename_i Γ σ τ τ'
    obtain ⟨X, hX⟩ := HasFresh.fresh_exists (α := Var) L
    have hΓ : Env.Wf Γ := by
      have h := (ASub.wf (hbody X hX)).1
      cases h
      assumption
    exact .all L (Sub.refl hΓ hσ) ih
  | sum _ _ ih₁ ih₂ => exact .sum ih₁ ih₂

end Cslib.LambdaCalculus.LocallyNameless.Fsub.Kernel
