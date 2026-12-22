/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.HindleyMilner.Completeness

/-!
# Instance-relative typability and principality for Algorithm W

Let `Γ` be a typing context whose free type variables all lie below the fresh-variable counter
`n`. Algorithm W succeeds on `Γ` and an expression `e` exactly when some substitution instance
`u Γ` of the context types `e`. When W returns a substitution `s` and a monotype `τ`, the
instance `s Γ` types `e` with `τ`, and every typing `u Γ ⊢ e : τ'` of an instance factors
through this answer: there is a substitution `r` with `u x = r (s x)` for every free type
variable `x` of `Γ`, and `τ' = r τ`. The counter `above Γ.ftv` satisfies the freshness
hypothesis for every context.

All of these statements concern instances of the context, not typability under `Γ` itself. A
free type variable of `Γ` is fixed under `Γ`: in the context `{f : α}` the variable `f` has the
type `α` only, so the application `f (λz. z)` has no type there, while W succeeds on it by
instantiating `α` to an arrow type.

## Main results

- `W_isSome_iff` : under the freshness hypothesis, W succeeds exactly when some instance of
  the context types the expression.
- `W_above_isSome_iff` : the same for every context, with the counter `above Γ.ftv`.
- `W_principal` : the answer of W types its own instance, and every typing of an instance
  factors through it on the free type variables of the context.

## References

- L. Damas, R. Milner, *Principal type-schemes for functional programs*, POPL 1982:
  Proposition 4 (soundness of W) and the theorem on the completeness of W, here for monotypes.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.HindleyMilner

open Cslib.Unification

variable {B : Type u} [DecidableEq B]

/-- **Instance-relative typability.** Let $\Gamma$ be a typing context and $n$ a natural number
such that every free type variable of $\Gamma$ is less than $n$, and let $e$ be an expression.
Then Algorithm W, run on $\Gamma$ and $e$ with fresh-variable counter $n$, succeeds if and only
if there are a type substitution $u$ and a monotype $\tau'$ such that $e$ has type $\tau'$ in
the context $u(\Gamma)$ obtained by applying $u$ to every type scheme of $\Gamma$. -/
theorem W_isSome_iff {Γ : Ctx B} {e : Expr} {n : ℕ} (hΓ : ∀ z ∈ Γ.ftv, z < n) :
    (W Γ e n).isSome ↔ ∃ (u : Subst B) (τ' : Ty B), HasType (Γ.subst u) e τ' := by
  constructor
  · intro h
    obtain ⟨⟨s, τ, n'⟩, hW⟩ := Option.isSome_iff_exists.mp h
    exact ⟨s, τ, hasType_of_W_eq_some hW⟩
  · rintro ⟨u, τ', h⟩
    obtain ⟨s, τ, n', r, hW, -, -⟩ := W_complete hΓ h
    simp [hW]

/-- **Instance-relative typability for every context.** Let $\Gamma$ be a typing context, $e$
an expression, and $m$ one more than the largest free type variable of $\Gamma$ ($1$ when
$\Gamma$ has none). Then Algorithm W, run on $\Gamma$ and $e$ with fresh-variable counter $m$,
succeeds if and only if there are a type substitution $u$ and a monotype $\tau'$ such that $e$
has type $\tau'$ in the context $u(\Gamma)$. -/
theorem W_above_isSome_iff {Γ : Ctx B} {e : Expr} :
    (W Γ e (above Γ.ftv)).isSome ↔ ∃ (u : Subst B) (τ' : Ty B), HasType (Γ.subst u) e τ' :=
  W_isSome_iff fun _ hz => Nat.lt_succ_of_le (Finset.le_sup (f := id) hz)

/-- **Instance-relative principality.** Let $\Gamma$ be a typing context and $n$ a natural
number such that every free type variable of $\Gamma$ is less than $n$, and suppose Algorithm W,
run on $\Gamma$ and an expression $e$ with fresh-variable counter $n$, succeeds and returns a
substitution $s$, a monotype $\tau$ and a counter $n'$. Then $e$ has type $\tau$ in the context
$s(\Gamma)$, and for every type substitution $u$ and monotype $\tau'$ such that $e$ has type
$\tau'$ in the context $u(\Gamma)$ there is a type substitution $r$ with $u(x) = r(s(x))$ for
every free type variable $x$ of $\Gamma$ and $\tau' = r(\tau)$. -/
theorem W_principal {Γ : Ctx B} {e : Expr} {n n' : ℕ} {s : Subst B} {τ : Ty B}
    (hΓ : ∀ z ∈ Γ.ftv, z < n) (hW : W Γ e n = some (s, τ, n')) :
    HasType (Γ.subst s) e τ ∧
      ∀ (u : Subst B) (τ' : Ty B), HasType (Γ.subst u) e τ' →
        ∃ r : Subst B, (∀ x ∈ Γ.ftv, u x = (s x).subst r) ∧ τ' = τ.subst r :=
  ⟨hasType_of_W_eq_some hW, fun u τ' h => by
    obtain ⟨s₀, τ₀, n₀, r, hW₀, hu, hτ⟩ := W_complete hΓ h
    rw [hW, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hW₀
    obtain ⟨rfl, rfl, -⟩ := hW₀
    exact ⟨r, fun x hx => hu x (hΓ x hx), hτ⟩⟩

end Cslib.HindleyMilner
