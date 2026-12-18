/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.HindleyMilner.Completeness

/-!
# Principal type schemes under an unchanged context

The Damas–Milner judgment `A ⊢ e : σ` assigns type schemes, while the typing relation
`HasType` is syntax-directed and assigns monotypes. This file defines the scheme judgment in
syntax-directed form: `e` has the scheme `σ` in the context `Γ` when some monotype `τ` of `e`
in `Γ`, generalized over the type variables that are not free in `Γ`, is more general than
`σ`. Equivalence with the declarative inference rules of Damas and Milner is not claimed. A
principal type scheme of `e` in `Γ` is a scheme of `e` in `Γ` of which every scheme of `e` in
`Γ` is a generic instance. Principal type schemes are unique only up to mutual generality.

The generic-instance relation is `Scheme.MoreGeneral`: `σ'.MoreGeneral σ` is the relation
`σ' > σ` of Damas and Milner. Its condition on free type variables follows from its condition
on instances (`Scheme.moreGeneral_iff`). `Scheme.inst` instantiates the bound type variables of
a scheme, which is the generic instantiation of Damas and Milner; their instance `Sσ` of a
scheme, obtained by substituting for its free type variables, is `Scheme.substTy`.

A substitution `r` restores a context `Γ` after a substitution `s` when `r (s α) = α` for every
free type variable `α` of `Γ`. The condition concerns only the free type variables of `Γ`; it
does not make `r` an inverse of `s` on other type variables.

Typability in an unchanged context is characterized through Algorithm W
(`exists_hasType_iff_W_restores`): when the free type variables of `Γ` lie below the
fresh-variable counter, `e` has a monotype in `Γ` exactly when W succeeds on `Γ` and `e` with a
substitution `s` that some substitution restores. Some substitution restores `Γ` after `s`
exactly when `s` sends the free type variables of `Γ` injectively to type variables, a decidable
condition; that equivalence is not formalized here. The existence of principal type schemes in
an unchanged context is proved as `exists_isPrincipalScheme` in
`CSLibExt.Languages.LambdaCalculus.HindleyMilner.PrincipalSchemesExistence`.

## Main definitions

- `HasScheme` : the scheme judgment in a context, in syntax-directed form.
- `IsPrincipalScheme` : principal type schemes.
- `Restores` : substitutions that restore a context after another substitution.

## Main results

- `exists_hasScheme_iff` : an expression has a scheme in a context exactly when it has a
  monotype there.
- `Scheme.MoreGeneral.trans` : the generic-instance relation is transitive.
- `Scheme.moreGeneral_iff` : the condition on free type variables in `Scheme.MoreGeneral` is
  implied by the condition on instances.
- `exists_hasType_iff_W_restores` : an expression has a monotype in an unchanged context
  exactly when Algorithm W succeeds with a substitution that some substitution restores.

## References

- L. Damas, R. Milner, *Principal type-schemes for functional programs*, POPL 1982: Section 3
  (instances and generic instances), Section 5 (inference rules and Proposition 2), Section 6
  (Proposition 4, the soundness of Algorithm W) and Section 7 (principal type schemes, the
  completeness theorem of Algorithm W and its first corollary).
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.HindleyMilner

open Cslib.Unification

variable {B : Type u}

/-- **Type schemes of an expression in a context.** Let $\Gamma$ be a typing context, $e$ an
expression and $\sigma$ a type scheme. Then $e$ has the scheme $\sigma$ in $\Gamma$ when there
is a monotype $\tau$ with $\Gamma \vdash e : \tau$ such that the generalization of $\tau$ with
respect to $\Gamma$ is more general than $\sigma$. The context $\Gamma$ is not instantiated: its
free type variables stay fixed. -/
def HasScheme (Γ : Ctx B) (e : Expr) (σ : Scheme B) : Prop :=
  ∃ τ, HasType Γ e τ ∧ (gen Γ τ).MoreGeneral σ

/-- **Principal type schemes.** Let $\Gamma$ be a typing context and $e$ an expression. A type
scheme $\sigma_0$ is a principal type scheme of $e$ in $\Gamma$ when $e$ has the scheme
$\sigma_0$ in $\Gamma$ and $\sigma_0$ is more general than every scheme of $e$ in $\Gamma$, that
is, every scheme of $e$ in $\Gamma$ is a generic instance of $\sigma_0$ (Damas and Milner,
Section 7). -/
def IsPrincipalScheme (Γ : Ctx B) (e : Expr) (σ₀ : Scheme B) : Prop :=
  HasScheme Γ e σ₀ ∧ ∀ σ, HasScheme Γ e σ → σ₀.MoreGeneral σ

/-- **Restoring a context after a substitution.** Let $\Gamma$ be a typing context and $s$, $r$
type substitutions. Then $r$ restores $\Gamma$ after $s$ when $r(s(\alpha)) = \alpha$ for every
free type variable $\alpha$ of $\Gamma$. Nothing is required of $r$ on other type variables. -/
def Restores (Γ : Ctx B) (s r : Subst B) : Prop := ∀ x ∈ Γ.ftv, (s x).subst r = Term.var x

/-- **Schemes and monotypes.** An expression $e$ has some type scheme in a typing context
$\Gamma$ if and only if it has some monotype in $\Gamma$. -/
theorem exists_hasScheme_iff {Γ : Ctx B} {e : Expr} :
    (∃ σ, HasScheme Γ e σ) ↔ ∃ τ, HasType Γ e τ := by
  constructor
  · rintro ⟨_, τ, h, -⟩
    exact ⟨τ, h⟩
  · rintro ⟨τ, h⟩
    exact ⟨gen Γ τ, τ, h, Scheme.MoreGeneral.refl _⟩

/-- **Transitivity of the generic-instance relation.** If a type scheme $\sigma_1$ is more
general than $\sigma_2$ and $\sigma_2$ is more general than $\sigma_3$, then $\sigma_1$ is more
general than $\sigma_3$. -/
theorem Scheme.MoreGeneral.trans {σ₁ σ₂ σ₃ : Scheme B} (h₁ : σ₁.MoreGeneral σ₂)
    (h₂ : σ₂.MoreGeneral σ₃) : σ₁.MoreGeneral σ₃ := by
  refine ⟨fun ts => ?_, h₁.2.trans h₂.2⟩
  obtain ⟨ts₂, e₂⟩ := h₂.1 ts
  obtain ⟨ts₁, e₁⟩ := h₁.1 ts₂
  exact ⟨ts₁, e₁.trans e₂⟩

/-- The free type variables of a scheme occur in each of its instances. -/
private theorem vars_subset_vars_inst (σ : Scheme B) (ts : ℕ → Ty B) :
    σ.vars ⊆ (σ.inst ts).vars := by
  induction σ with
  | var x => exact fun z hz => hz
  | const c => simp [Term.vars]
  | node l r ihl ihr =>
    intro z hz
    simp only [Term.vars, Finset.mem_union] at hz
    simp only [Scheme.inst, Scheme.eval, Term.vars, Finset.mem_union] at ihl ihr ⊢
    rcases hz with hz | hz
    · exact Or.inl (ihl hz)
    · exact Or.inr (ihr hz)

/-- **More general schemes through instances.** A type scheme $\sigma'$ is more general than a
type scheme $\sigma$ if and only if every instance of $\sigma$ is an instance of $\sigma'$: the
condition on free type variables in the definition follows from the condition on instances. -/
theorem Scheme.moreGeneral_iff {σ' σ : Scheme B} :
    σ'.MoreGeneral σ ↔ ∀ ts, ∃ ts', σ'.inst ts' = σ.inst ts := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun z hz => ?_⟩⟩
  obtain ⟨ts', e⟩ := h fun _ => Term.var (z + 1)
  have hz' : z ∈ (σ.inst fun _ => Term.var (z + 1)).vars :=
    e ▸ vars_subset_vars_inst σ' ts' hz
  rcases Scheme.mem_vars_inst hz' with h | ⟨i, -, hi⟩
  · exact h
  · simp [Term.vars] at hi

/-- **Typability under an unchanged context.** Let $\Gamma$ be a typing context and $n$ a
natural number such that every free type variable of $\Gamma$ is less than $n$, and let $e$ be
an expression. Then $e$ has a monotype in $\Gamma$ itself if and only if Algorithm W, run on
$\Gamma$ and $e$ with fresh-variable counter $n$, succeeds with a substitution $s$, a monotype
$\tau$ and a counter $n'$, and some substitution $r$ restores $\Gamma$ after $s$, that is,
$r(s(\alpha)) = \alpha$ for every free type variable $\alpha$ of $\Gamma$. -/
theorem exists_hasType_iff_W_restores [DecidableEq B] {Γ : Ctx B} {e : Expr} {n : ℕ}
    (hΓ : ∀ z ∈ Γ.ftv, z < n) :
    (∃ τ', HasType Γ e τ') ↔
      ∃ s τ n', W Γ e n = some (s, τ, n') ∧ ∃ r, Restores Γ s r := by
  constructor
  · rintro ⟨τ', h⟩
    rw [← Ctx.subst_var Γ] at h
    obtain ⟨s, τ, n', r, hW, hu, -⟩ := W_complete hΓ h
    exact ⟨s, τ, n', hW, r, fun x hx => (hu x (hΓ x hx)).symm⟩
  · rintro ⟨s, τ, n', hW, r, hr⟩
    have h := (hasType_of_W_eq_some hW).subst r
    rw [Ctx.subst_subst] at h
    refine ⟨_, h.mono (Ctx.MoreGeneral.of_lookup_eq fun x => ?_)⟩
    rw [Ctx.lookup_subst_congr (s := s.comp r) (t := Term.var) (fun y hy => hr y hy) x,
      Ctx.subst_var]

end Cslib.HindleyMilner
