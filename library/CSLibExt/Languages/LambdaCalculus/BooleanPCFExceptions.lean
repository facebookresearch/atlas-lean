/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.BooleanPCF

/-!
# Expressions of Boolean PCF with exceptions

Boolean PCF with exceptions keeps the types of Boolean PCF and gives each type `τ` one fixed
exception constructor `E_τ`. Its expressions (`Expr`) extend those of Boolean PCF with
`raise E_τ(M)` and the handler `try M with E_τ(x) ⇒ N`; its values (`Expr.IsValue`) are those of
Boolean PCF, with abstraction bodies ranging over the extended expressions. Every expression of
Boolean PCF is one of Boolean PCF with exceptions (`Expr.ofBase`), injectively
(`Expr.ofBase_injective`), and it is a value exactly when it is one in Boolean PCF
(`Expr.isValue_ofBase_iff`).

## Implementation notes

* The types are `BooleanPCF.Ty`. The exception constructor `E_τ` is identified with its type `τ`,
  so `raise` and `tryWith` carry a type and there is no other way to name a constructor.
* Lean has no way to add constructors to an existing inductive type, so `Expr` repeats the
  constructors of `BooleanPCF.Expr` with extended subexpressions, and `Expr.ofBase` maps each
  expression of Boolean PCF to the same expression here.
* Variables are de Bruijn indices, as in `BooleanPCF.Expr`: `tryWith M τ N` binds the payload as
  index `0` in `N` and binds nothing in `M`.

## References

* [N. Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*
  (arXiv:2411.06086v2, §2.1, p. 2, and §3.1, p. 4, with footnote 5)][kobayashi2024extensionsv2]
* [N. Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*,
  Proceedings of the ACM on Programming Languages 9(POPL), 2025][kobayashi2025extensions], the
  journal version of the paper (not read; unverified)
* The ATLAS roadmap page *Expressions of Boolean PCF with exceptions*.
-/

public section

namespace Cslib.Languages.LambdaCalculus.BooleanPCFExceptions

open BooleanPCF (Ty)

/-- **Expressions of Boolean PCF with exceptions.** The expressions are
$M ::= \mathbf{fail} \mid V \mid x \mid M_1\,M_2 \mid \mathbf{fix}(f, x, M) \mid
\mathbf{if}\ M_0\ \mathbf{then}\ M_1\ \mathbf{else}\ M_2 \mid \mathbf{raise}\ \mathsf{E}_\tau(M)
\mid \mathbf{try}\ M\ \mathbf{with}\ \mathsf{E}_\tau(x) \Rightarrow N$, where $\tau$ ranges over
the types of Boolean PCF, $\mathsf{E}_\tau$ is the one exception constructor of $\tau$, and
$V ::= () \mid \mathbf{true} \mid \mathbf{false} \mid \lambda x.M$. All subexpressions range over
these expressions. Variables are de Bruijn indices: `lam M` binds index `0` in `M`, `fix M` binds
$x$ as index `0` and $f$ as index `1` in `M`, and `tryWith M τ N` binds the payload $x$ as index
`0` in `N`.

Source: [N. Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*
(arXiv:2411.06086v2, §2.1, p. 2, the base grammar; §3.1, p. 4, with footnote 5, the exception
constructors and the added forms)][kobayashi2024extensionsv2]; the ATLAS roadmap page *Expressions
of Boolean PCF with exceptions*, for the de Bruijn index of the new binder. -/
inductive Expr where
  /-- The error command $\mathbf{fail}$. -/
  | fail
  /-- The unit value $()$. -/
  | unit
  /-- The Boolean value $\mathbf{true}$. -/
  | tt
  /-- The Boolean value $\mathbf{false}$. -/
  | ff
  /-- The abstraction $\lambda x.M$, binding index `0` in its body. -/
  | lam (body : Expr)
  /-- The variable with de Bruijn index `i`. -/
  | var (i : ℕ)
  /-- The application $M_1\,M_2$. -/
  | app (M₁ M₂ : Expr)
  /-- The recursive function $\mathbf{fix}(f, x, M)$, binding $x$ as index `0` and $f$ as index
  `1` in its body. -/
  | fix (body : Expr)
  /-- The conditional $\mathbf{if}\ M_0\ \mathbf{then}\ M_1\ \mathbf{else}\ M_2$. -/
  | ite (M₀ M₁ M₂ : Expr)
  /-- The expression $\mathbf{raise}\ \mathsf{E}_\tau(M)$, raising the exception constructor of
  the type `τ` with the payload `M`. -/
  | raise (τ : Ty) (M : Expr)
  /-- The handler $\mathbf{try}\ M\ \mathbf{with}\ \mathsf{E}_\tau(x) \Rightarrow N$, binding the
  payload $x$ as index `0` in `N`. -/
  | tryWith (M : Expr) (τ : Ty) (N : Expr)
  deriving DecidableEq, Repr

namespace Expr

/-- **Values of Boolean PCF with exceptions.** The values are
$V ::= () \mid \mathbf{true} \mid \mathbf{false} \mid \lambda x.M$, where the body $M$ is an
expression of Boolean PCF with exceptions.

Source: [N. Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*
(arXiv:2411.06086v2, §2.1, p. 2)][kobayashi2024extensionsv2], for the value forms; the ATLAS
roadmap page *Expressions of Boolean PCF with exceptions*, for abstraction bodies ranging over the
extended expressions. -/
inductive IsValue : Expr → Prop where
  | unit : IsValue .unit
  | tt : IsValue .tt
  | ff : IsValue .ff
  | lam (M : Expr) : IsValue (.lam M)

/-- **Expressions of Boolean PCF with exceptions from those of Boolean PCF.** Each expression of
Boolean PCF, read as the same expression of Boolean PCF with exceptions.

Source: [N. Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*
(arXiv:2411.06086v2, §3.1, p. 4)][kobayashi2024extensionsv2], whose grammar of Boolean PCF with
exceptions extends that of Boolean PCF; the map is derived here. -/
def ofBase : BooleanPCF.Expr → Expr
  | .fail => .fail
  | .unit => .unit
  | .tt => .tt
  | .ff => .ff
  | .lam M => .lam (ofBase M)
  | .var i => .var i
  | .app M₁ M₂ => .app (ofBase M₁) (ofBase M₂)
  | .fix M => .fix (ofBase M)
  | .ite M₀ M₁ M₂ => .ite (ofBase M₀) (ofBase M₁) (ofBase M₂)

/-- Distinct expressions of Boolean PCF are distinct expressions of Boolean PCF with exceptions.

Source: derived here. -/
theorem ofBase_injective : Function.Injective ofBase := by
  intro M
  induction M with
  | lam M ih =>
    intro N h
    cases N <;> simp only [ofBase, reduceCtorEq, Expr.lam.injEq, BooleanPCF.Expr.lam.injEq] at h ⊢
    exact ih h
  | app M₁ M₂ ih₁ ih₂ =>
    intro N h
    cases N <;> simp only [ofBase, reduceCtorEq, Expr.app.injEq, BooleanPCF.Expr.app.injEq] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | fix M ih =>
    intro N h
    cases N <;> simp only [ofBase, reduceCtorEq, Expr.fix.injEq, BooleanPCF.Expr.fix.injEq] at h ⊢
    exact ih h
  | ite M₀ M₁ M₂ ih₀ ih₁ ih₂ =>
    intro N h
    cases N <;> simp only [ofBase, reduceCtorEq, Expr.ite.injEq, BooleanPCF.Expr.ite.injEq] at h ⊢
    exact ⟨ih₀ h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | _ => intro N h; cases N <;> simp_all [ofBase]

/-- An expression of Boolean PCF is a value of Boolean PCF with exceptions exactly when it is a
value of Boolean PCF.

Source: derived here. -/
theorem isValue_ofBase_iff {M : BooleanPCF.Expr} : (ofBase M).IsValue ↔ M.IsValue := by
  constructor
  · intro h
    cases M <;> simp only [ofBase] at h <;> first
      | exact .unit | exact .tt | exact .ff | exact .lam _ | (cases h)
  · intro h
    cases h <;> simp only [ofBase] <;> first
      | exact .unit | exact .tt | exact .ff | exact .lam _

end Expr

end Cslib.Languages.LambdaCalculus.BooleanPCFExceptions
