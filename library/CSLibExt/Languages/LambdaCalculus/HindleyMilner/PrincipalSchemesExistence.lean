/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.HindleyMilner.PrincipalSchemes
import CSLibExt.Languages.LambdaCalculus.HindleyMilner.Principality

/-!
# Existence of principal type schemes under an unchanged context

A restorer for Algorithm W's substitution makes its answer typable in the original context,
but an arbitrary restorer can specialize the answer. Instead, send the image of each free
variable of the context back to that variable, and rename all other variables to distinct
indices above the free variables of the context. Every restorer then factors through this
renaming by a substitution fixing the free variables of the context. By completeness, this
factorization covers every competing monotype in the unchanged context; generalizing the
renamed answer therefore yields a principal scheme.

## References

- L. Damas, R. Milner, *Principal type-schemes for functional programs*, POPL 1982, Section 7,
  second corollary. DOI: 10.1145/582153.582176.
-/

public section

set_option autoImplicit false

universe u

namespace Cslib.HindleyMilner

open Cslib.Unification

variable {B : Type u}

/-- If a substitution admits a restorer, it admits one through which every restorer factors
by a substitution fixing the context's free variables. -/
private theorem exists_mostGeneral_restorer {Γ : Ctx B} {s r₀ : Subst B}
    (hr₀ : Restores Γ s r₀) :
    ∃ ρ : Subst B, Restores Γ s ρ ∧ ∀ r : Subst B, Restores Γ s r →
      ∃ q : Subst B, (∀ x ∈ Γ.ftv, q x = Term.var x) ∧ ∀ y, (ρ y).subst q = r y := by
  classical
  let ρ : Subst B := fun y ↦
    if h : ∃ x ∈ Γ.ftv, s x = Term.var y then Term.var h.choose
    else Term.var (y + above Γ.ftv)
  refine ⟨ρ, ?_, ?_⟩
  · intro x hx
    -- Restoration forces `s x` to be a variable. Its preimage in `Γ.ftv` is unique,
    -- since applying `r₀` recovers any such preimage.
    have hx' := hr₀ x hx
    obtain ⟨y, hy⟩ : ∃ y, s x = Term.var y := by
      cases hs : s x with
      | var y => exact ⟨y, rfl⟩
      | const b => rw [hs] at hx'; cases hx'
      | node l r => rw [hs] at hx'; cases hx'
    have h : ∃ z ∈ Γ.ftv, s z = Term.var y := ⟨x, hx, hy⟩
    have hchosen := hr₀ h.choose h.choose_spec.1
    rw [h.choose_spec.2, Term.subst_var] at hchosen
    rw [hy, Term.subst_var] at hx' ⊢
    simpa only [ρ, dite_eq_left h] using hchosen.symm.trans hx'
  · intro r hr
    let q : Subst B := fun x ↦ if x ∈ Γ.ftv then Term.var x else r (x - above Γ.ftv)
    refine ⟨q, fun x hx ↦ ite_eq_left hx, fun y ↦ ?_⟩
    by_cases h : ∃ x ∈ Γ.ftv, s x = Term.var y
    · have hchosen := hr h.choose h.choose_spec.1
      rw [h.choose_spec.2, Term.subst_var] at hchosen
      simpa only [ρ, dite_eq_left h, Term.subst_var, q, ite_eq_left h.choose_spec.1] using
        hchosen.symm
    · have hy : y + above Γ.ftv ∉ Γ.ftv := fun hm ↦
        (Nat.not_lt_of_ge (Nat.le_add_left _ _))
          (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
      simp [ρ, h, q, hy]

/-- A substitution fixing the context's free variables can only specialize a generalized type. -/
private theorem moreGeneral_gen_of_subst {Γ : Ctx B} {τ : Ty B} {q : Subst B}
    (hq : ∀ x ∈ Γ.ftv, q x = Term.var x) :
    (gen Γ τ).MoreGeneral (gen Γ (τ.subst q)) := by
  rw [Scheme.moreGeneral_iff]
  intro ts
  let t : Subst B := fun x ↦ if x ∈ Γ.ftv then Term.var x else ts x
  refine ⟨q.comp t, ?_⟩
  rw [inst_gen, inst_gen, Term.subst_subst q t]
  apply Term.subst_congr
  intro x _
  by_cases hx : x ∈ Γ.ftv
  · simp [hx, hq x hx, t]
  · simp [hx, Subst.comp]

/-- **Existence of principal type schemes.** If an expression $e$ has a type scheme in a typing
context $\Gamma$, then it has a principal type scheme in $\Gamma$: a scheme of $e$ in $\Gamma$ of
which every scheme of $e$ in $\Gamma$ is a generic instance (Damas and Milner, second corollary
of the completeness of Algorithm W). -/
theorem exists_isPrincipalScheme {Γ : Ctx B} {e : Expr}
    (h : ∃ σ, HasScheme Γ e σ) : ∃ σ₀, IsPrincipalScheme Γ e σ₀ := by
  classical
  have hfresh : ∀ x ∈ Γ.ftv, x < above Γ.ftv :=
    fun _ hx ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  obtain ⟨s, τ, n', hW, r₀, hr₀⟩ :=
    (exists_hasType_iff_W_restores hfresh).mp (exists_hasScheme_iff.mp h)
  obtain ⟨ρ, hρ, hfactor⟩ := exists_mostGeneral_restorer hr₀
  have hW' := W_principal hfresh hW
  have hτ := hW'.1.subst ρ
  rw [Ctx.subst_subst] at hτ
  have htyped : HasType Γ e (τ.subst ρ) := by
    refine hτ.mono (Ctx.MoreGeneral.of_lookup_eq fun x ↦ ?_)
    rw [Ctx.lookup_subst_congr (s := s.comp ρ) (t := Term.var) hρ x, Ctx.subst_var]
  refine ⟨gen Γ (τ.subst ρ), ⟨_, htyped, Scheme.MoreGeneral.refl _⟩, ?_⟩
  rintro σ ⟨τ', hτ', hσ⟩
  obtain ⟨r, hr, heq⟩ := hW'.2 Term.var τ' (by rwa [Ctx.subst_var])
  obtain ⟨q, hqΓ, hqρ⟩ := hfactor r (fun x hx ↦ (hr x hx).symm)
  have hτq : (τ.subst ρ).subst q = τ' := by
    rw [Term.subst_subst, heq]
    exact Term.subst_congr fun y _ ↦ hqρ y
  apply Scheme.MoreGeneral.trans _ hσ
  rw [← hτq]
  exact moreGeneral_gen_of_subst hqΓ

end Cslib.HindleyMilner
