/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.PTS.Confluence
public import CSLibExt.Languages.LambdaCalculus.PTS.Typing

/-!
# Tests for confluence of β-reduction on pseudo-terms of pure type systems

* Signature pin for `church_rosser`.
* T1: the pseudo-term $(\lambda x{:}s.\,x\,x)\,((\lambda y{:}s.\,y)\,c)$ has two different
  one-step reducts; they have the common reduct $c\,c$, are β-convertible, and the Church–Rosser
  part gives a common reduct.
* T2: injectivity of products: products whose domains are distinct sorts are not convertible.
* T3: the sorts $*$ and $\square$ of the λ-cube are not convertible, a sort is not convertible to
  a product, and a redex that reduces to $*$ is not convertible to $\square$.
* T4: two distinct variables are not convertible.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PTS.ConfluenceTests

universe u

open Tm Relation

/-! ### Signature pin -/

example {C : Type u} {n : ℕ} :
    (∀ {t t₁ t₂ : Tm C n}, ReflTransGen Step t t₁ → ReflTransGen Step t t₂ →
      ∃ t₃, ReflTransGen Step t₁ t₃ ∧ ReflTransGen Step t₂ t₃) ∧
    (∀ {t t' : Tm C n}, Conv t t' ↔ ∃ u, ReflTransGen Step t u ∧ ReflTransGen Step t' u) ∧
    (∀ {A A' : Tm C n} {B B' : Tm C (n + 1)}, Conv (.pi A B) (.pi A' B') →
      Conv A A' ∧ Conv B B') ∧
    (∀ {c c' : C}, c ≠ c' → ¬ Conv (.const c : Tm C n) (.const c')) ∧
    (∀ {c : C} {A : Tm C n} {B : Tm C (n + 1)}, ¬ Conv (.const c) (.pi A B)) :=
  church_rosser

/-! ### T1: two reducts of a self-application -/

/-- The identity $\lambda y{:}s.\,y$ applied to the constant $c$. -/
abbrev idApp {C : Type u} {n : ℕ} (s c : C) : Tm C n := app (lam (const s) (var 0)) (const c)

/-- The self-application $\lambda x{:}s.\,x\,x$. -/
abbrev selfApp {C : Type u} {n : ℕ} (s : C) : Tm C n := lam (const s) (app (var 0) (var 0))

/-- **T1: contracting the outer redex** copies the argument:
$(\lambda x{:}s.\,x\,x)\,((\lambda y{:}s.\,y)\,c) \to
((\lambda y{:}s.\,y)\,c)\,((\lambda y{:}s.\,y)\,c)$. -/
theorem step_outer {C : Type u} {n : ℕ} (s c : C) :
    Step (app (selfApp s) (idApp s c) : Tm C n) (app (idApp s c) (idApp s c)) :=
  .beta

/-- **T1: contracting the inner redex:**
$(\lambda x{:}s.\,x\,x)\,((\lambda y{:}s.\,y)\,c) \to (\lambda x{:}s.\,x\,x)\,c$. -/
theorem step_inner {C : Type u} {n : ℕ} (s c : C) :
    Step (app (selfApp s) (idApp s c) : Tm C n) (app (selfApp s) (const c)) :=
  .appR .beta

/-- **T1: the two reducts differ.** -/
theorem reducts_ne {C : Type u} {n : ℕ} (s c : C) :
    (app (idApp s c) (idApp s c) : Tm C n) ≠ app (selfApp s) (const c) := by
  intro h
  cases h

/-- **T1: a common reduct.** Both reducts reduce to $c\,c$. -/
theorem reducts_join {C : Type u} {n : ℕ} (s c : C) :
    ReflTransGen Step (app (idApp s c) (idApp s c) : Tm C n) (app (const c) (const c)) ∧
      ReflTransGen Step (app (selfApp s) (const c) : Tm C n) (app (const c) (const c)) :=
  ⟨(ReflTransGen.single (.appL .beta)).tail (.appR .beta), .single .beta⟩

/-- **T1: the two reducts are β-convertible**, by the common reduct and the Church–Rosser
part. -/
theorem reducts_conv {C : Type u} {n : ℕ} (s c : C) :
    Conv (app (idApp s c) (idApp s c) : Tm C n) (app (selfApp s) (const c)) :=
  church_rosser.2.1.2 ⟨_, reducts_join s c⟩

/-- **T1: the Church–Rosser part on the two one-step reducts.** -/
example {C : Type u} {n : ℕ} (s c : C) :
    ∃ t₃, ReflTransGen Step (app (idApp s c) (idApp s c) : Tm C n) t₃ ∧
      ReflTransGen Step (app (selfApp s) (const c)) t₃ :=
  church_rosser.1 (.single (step_outer s c)) (.single (step_inner s c))

/-! ### T2: injectivity of products -/

/-- **T2: products over distinct sorts are not convertible.** If $s \ne s'$, then
$\Pi x{:}s.\,B$ and $\Pi x{:}s'.\,B'$ are not β-convertible, whatever the codomains. -/
theorem pi_const_not_conv {C : Type u} {n : ℕ} {s s' : C} (h : s ≠ s') (B B' : Tm C (n + 1)) :
    ¬ Conv (pi (const s) B) (pi (const s') B') :=
  fun hc => church_rosser.2.2.2.1 h (church_rosser.2.2.1 hc).1

/-- **T2: an instance with the λ-cube sorts:** $\Pi x{:}*.\,x$ is not β-convertible to
$\Pi x{:}\square.\,x$. -/
example {n : ℕ} :
    ¬ Conv (pi (const CubeSort.star) (var 0) : Tm CubeSort n) (pi (const .box) (var 0)) :=
  pi_const_not_conv (nofun : CubeSort.star ≠ .box) _ _

/-- **T2: the codomains of convertible products are convertible.** -/
example {C : Type u} {n : ℕ} {A A' : Tm C n} {B B' : Tm C (n + 1)}
    (h : Conv (pi A B) (pi A' B')) : Conv B B' :=
  (church_rosser.2.2.1 h).2

/-! ### T3: sorts -/

/-- **T3: the sorts $*$ and $\square$ are not β-convertible.** -/
theorem star_not_conv_box {n : ℕ} : ¬ Conv (const CubeSort.star : Tm CubeSort n) (const .box) :=
  church_rosser.2.2.2.1 nofun

/-- **T3: a sort is not β-convertible to a product.** -/
example {n : ℕ} (A : Tm CubeSort n) (B : Tm CubeSort (n + 1)) :
    ¬ Conv (const CubeSort.star) (pi A B) :=
  church_rosser.2.2.2.2

/-- **T3: the redex $(\lambda x{:}*.\,x)\,*$, which reduces to $*$, is not β-convertible to
$\square$.** -/
example {n : ℕ} :
    ¬ Conv (app (lam (const CubeSort.star) (var 0)) (const .star) : Tm CubeSort n) (const .box) :=
  fun h => star_not_conv_box (.trans _ _ _ (.symm _ _ (.rel _ _ .beta)) h)

/-! ### T4: variables -/

/-- **T4: distinct variables are not β-convertible:** the variables $0$ and $1$ have no common
reduct, as a variable does not reduce. -/
theorem var_zero_not_conv_var_one {C : Type u} {n : ℕ} :
    ¬ Conv (var 0 : Tm C (n + 2)) (var 1) := by
  intro h
  obtain ⟨u, h₀, h₁⟩ := church_rosser.2.1.1 h
  rcases h₀.cases_head with rfl | ⟨_, hs, -⟩
  · rcases h₁.cases_head with h | ⟨_, hs, -⟩
    · exact absurd (Tm.var.inj h) (by simp)
    · cases hs
  · cases hs

end Cslib.Languages.LambdaCalculus.PTS.ConfluenceTests
