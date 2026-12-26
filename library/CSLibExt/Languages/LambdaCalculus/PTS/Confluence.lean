/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.PTS.Syntax
import Cslib.Foundations.Relation.Confluence
import Cslib.Foundations.Relation.Preserves
import Cslib.Foundations.Relation.Termination

/-!
# Confluence of β-reduction on pseudo-terms of pure type systems

One-step β-reduction of the pseudo-terms of pure type systems
(`CSLibExt.Languages.LambdaCalculus.PTS.Syntax`) is confluent, so β-conversion is the existence
of a common reduct; products are injective up to β-conversion; and distinct constants, as well
as a constant and a product, are not β-convertible (`church_rosser`). Reduction is defined on all
pseudo-terms, typable or not.

## Implementation notes

The proof goes through parallel reduction, which contracts any set of the redexes of a
pseudo-term at once, including redexes inside the type annotation of an abstraction and in both
parts of a product. Parallel reduction contains one-step β-reduction and is contained in its
reflexive-transitive closure, so both relations have the same reflexive-transitive closure. It is
stable under renaming, and under substitution when the substituted pseudo-terms are replaced by
parallel reducts. The complete development of a pseudo-term contracts all of its redexes, from
the inside out; by induction on the pseudo-term, every parallel reduct of it reduces in parallel
to its complete development, so parallel reduction has the diamond property, and CSLib's
`Relation.Diamond.to_confluent` gives confluence. One-step β-reduction keeps a product a product
of reducts of its parts and does not apply to a constant, which gives the injectivity of products
and the separation of constants.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PTS

universe u

variable {C : Type u}

open Relation

/-! ### Parallel reduction -/

/-- Parallel β-reduction of pseudo-terms: it contracts any set of the redexes of a pseudo-term
at once, in every position, type annotations included, and relates every pseudo-term to itself.
-/
private inductive Par : {n : ℕ} → Tm C n → Tm C n → Prop where
  | refl {n : ℕ} (t : Tm C n) : Par t t
  | contract {n : ℕ} {A : Tm C n} {b b' : Tm C (n + 1)} {a a' : Tm C n} (hb : Par b b')
      (ha : Par a a') : Par (.app (.lam A b) a) (b'.instantiate a')
  | app {n : ℕ} {f f' a a' : Tm C n} (hf : Par f f') (ha : Par a a') :
      Par (.app f a) (.app f' a')
  | lam {n : ℕ} {A A' : Tm C n} {b b' : Tm C (n + 1)} (hA : Par A A') (hb : Par b b') :
      Par (.lam A b) (.lam A' b')
  | pi {n : ℕ} {A A' : Tm C n} {B B' : Tm C (n + 1)} (hA : Par A A') (hB : Par B B') :
      Par (.pi A B) (.pi A' B')

/-- A one-step β-reduction is a parallel reduction. -/
private theorem Par.of_step {n : ℕ} {t t' : Tm C n} (h : Step t t') : Par t t' := by
  induction h with
  | beta => exact .contract (.refl _) (.refl _)
  | _ => constructor <;> first | assumption | exact .refl _

/-- A constructor of pseudo-terms with two arguments that is compatible with one-step
β-reduction in each argument is compatible with multi-step reduction in both. -/
private theorem reflTransGen_congr {n m k : ℕ} (F : Tm C n → Tm C m → Tm C k)
    (h₁ : ∀ {x x' : Tm C n} {y : Tm C m}, Step x x' → Step (F x y) (F x' y))
    (h₂ : ∀ {x : Tm C n} {y y' : Tm C m}, Step y y' → Step (F x y) (F x y'))
    {x x' : Tm C n} {y y' : Tm C m} (hx : ReflTransGen Step x x')
    (hy : ReflTransGen Step y y') : ReflTransGen Step (F x y) (F x' y') :=
  (ReflTransGen.lift (F · y) (fun _ _ => h₁) _ _ hx).trans
    (ReflTransGen.lift (F x' ·) (fun _ _ => h₂) _ _ hy)

/-- A parallel reduction is a finite sequence of one-step β-reductions. -/
private theorem Par.reflTransGen {n : ℕ} {t t' : Tm C n} (h : Par t t') :
    ReflTransGen Step t t' := by
  induction h with
  | refl => exact .refl
  | app _ _ ihf iha => exact reflTransGen_congr Tm.app .appL .appR ihf iha
  | lam _ _ ihA ihb => exact reflTransGen_congr Tm.lam .lamA .lamB ihA ihb
  | pi _ _ ihA ihB => exact reflTransGen_congr Tm.pi .piA .piB ihA ihB
  | contract _ _ ihb iha =>
    exact (reflTransGen_congr (fun b a => Tm.app (Tm.lam _ b) a) (.appL <| .lamB ·) .appR ihb
      iha).tail .beta

/-- Renaming preserves parallel reduction. -/
private theorem Par.rename {n : ℕ} {t t' : Tm C n} (h : Par t t') :
    ∀ {k : ℕ} (ρ : Fin n → Fin k), Par (t.rename ρ) (t'.rename ρ) := by
  induction h with
  | refl t => exact fun _ => .refl _
  | contract _ _ ihb iha =>
    intro k ρ
    rw [Tm.rename_instantiate]
    exact .contract (ihb _) (iha ρ)
  | _ => intro k ρ; constructor <;> apply_assumption

/-- Lifting two substitutions under a binder keeps them related by parallel reduction at every
index. -/
private theorem Par.liftSub {n k : ℕ} {σ σ' : Fin n → Tm C k} (h : ∀ i, Par (σ i) (σ' i))
    (i : Fin (n + 1)) : Par (Tm.liftSub σ i) (Tm.liftSub σ' i) := by
  induction i using Fin.cases with
  | zero => exact .refl _
  | succ i => exact (h i).rename Fin.succ

/-- Substituting, at every index, a parallel reduct for a pseudo-term gives a parallel reduct. -/
private theorem Par.subst_right {n : ℕ} (t : Tm C n) :
    ∀ {k : ℕ} {σ σ' : Fin n → Tm C k}, (∀ i, Par (σ i) (σ' i)) →
      Par (t.subst σ) (t.subst σ') := by
  induction t with
  | var i => exact fun h => h i
  | const c => exact fun _ => .refl _
  | app _ _ ihf iha => exact fun h => .app (ihf h) (iha h)
  | lam _ _ ihA ihb => exact fun h => .lam (ihA h) (ihb (Par.liftSub h))
  | pi _ _ ihA ihB => exact fun h => .pi (ihA h) (ihB (Par.liftSub h))

/-- Substituting parallel reducts into a parallel reduct gives a parallel reduct. -/
private theorem Par.subst {n : ℕ} {t t' : Tm C n} (h : Par t t') :
    ∀ {k : ℕ} {σ σ' : Fin n → Tm C k}, (∀ i, Par (σ i) (σ' i)) →
      Par (t.subst σ) (t'.subst σ') := by
  induction h with
  | refl t => exact Par.subst_right t
  | contract _ _ ihb iha =>
    intro k σ σ' hσ
    rw [Tm.subst_instantiate]
    exact .contract (ihb (Par.liftSub hσ)) (iha hσ)
  | _ =>
    intro k σ σ' hσ
    constructor <;> apply_assumption <;> first | exact hσ | exact Par.liftSub hσ

/-- Instantiating a parallel reduct of a body with a parallel reduct of the argument gives a
parallel reduct of the instantiation. -/
private theorem Par.instantiate {n : ℕ} {b b' : Tm C (n + 1)} {a a' : Tm C n} (hb : Par b b')
    (ha : Par a a') : Par (b.instantiate a) (b'.instantiate a') :=
  hb.subst fun i => by
    induction i using Fin.cases with
    | zero => exact ha
    | succ i => exact .refl _

/-- Inversion of parallel reduction from an application. -/
private theorem Par.app_inv {n : ℕ} {f a u : Tm C n} (h : Par (.app f a) u) :
    (∃ f' a', u = .app f' a' ∧ Par f f' ∧ Par a a') ∨
      ∃ A b b' a', f = .lam A b ∧ u = b'.instantiate a' ∧ Par b b' ∧ Par a a' := by
  cases h with
  | refl => exact .inl ⟨f, a, rfl, .refl f, .refl a⟩
  | app hf ha => exact .inl ⟨_, _, rfl, hf, ha⟩
  | contract hb ha => exact .inr ⟨_, _, _, _, rfl, rfl, hb, ha⟩

/-- Inversion of parallel reduction from an abstraction. -/
private theorem Par.lam_inv {n : ℕ} {A : Tm C n} {b : Tm C (n + 1)} {u : Tm C n}
    (h : Par (.lam A b) u) : ∃ A' b', u = .lam A' b' ∧ Par A A' ∧ Par b b' := by
  cases h with
  | refl => exact ⟨A, b, rfl, .refl A, .refl b⟩
  | lam hA hb => exact ⟨_, _, rfl, hA, hb⟩

/-- Inversion of parallel reduction from a product. -/
private theorem Par.pi_inv {n : ℕ} {A : Tm C n} {B : Tm C (n + 1)} {u : Tm C n}
    (h : Par (.pi A B) u) : ∃ A' B', u = .pi A' B' ∧ Par A A' ∧ Par B B' := by
  cases h with
  | refl => exact ⟨A, B, rfl, .refl A, .refl B⟩
  | pi hA hB => exact ⟨_, _, rfl, hA, hB⟩

/-! ### Complete development -/

/-- The complete development of a pseudo-term: it contracts every redex of the pseudo-term, from
the inside out, and no redex that these contractions create. -/
private def dev : {n : ℕ} → Tm C n → Tm C n
  | _, .var i => .var i
  | _, .const c => .const c
  | _, .lam A b => .lam (dev A) (dev b)
  | _, .pi A B => .pi (dev A) (dev B)
  | _, .app f a =>
    match f, dev f with
    | .lam _ _, .lam _ b' => b'.instantiate (dev a)
    | _, f' => .app f' (dev a)

/-- If every parallel reduct of an abstraction reduces in parallel to the complete development of
the abstraction, then every parallel reduct of its body reduces in parallel to the complete
development of the body. -/
private theorem Par.dev_body {n : ℕ} {A : Tm C n} {b b' : Tm C (n + 1)}
    (h : ∀ {u}, Par (.lam A b) u → Par u (dev (.lam A b))) (hb : Par b b') : Par b' (dev b) := by
  obtain ⟨_, _, he, -, hb'⟩ := Par.lam_inv (h (.lam (.refl A) hb))
  simp only [dev, Tm.lam.injEq] at he
  obtain ⟨-, rfl⟩ := he
  exact hb'

/-- Every parallel reduct of a pseudo-term reduces in parallel to the complete development of the
pseudo-term. -/
private theorem Par.triangle {n : ℕ} (t : Tm C n) : ∀ {u : Tm C n}, Par t u → Par u (dev t) := by
  induction t with
  | var i => intro u h; cases h; exact .refl _
  | const c => intro u h; cases h; exact .refl _
  | lam A b ihA ihb =>
    intro u h
    obtain ⟨A', b', rfl, hA, hb⟩ := Par.lam_inv h
    exact .lam (ihA hA) (ihb hb)
  | pi A B ihA ihB =>
    intro u h
    obtain ⟨A', B', rfl, hA, hB⟩ := Par.pi_inv h
    exact .pi (ihA hA) (ihB hB)
  | app f a ihf iha =>
    intro u h
    rcases Par.app_inv h with ⟨f', a', rfl, hf, ha⟩ | ⟨A, b, b', a', rfl, rfl, hb, ha⟩
    · cases f
      case lam A b =>
        obtain ⟨A', b', rfl, -, hb⟩ := Par.lam_inv hf
        exact .contract (Par.dev_body ihf hb) (iha ha)
      all_goals exact .app (ihf hf) (iha ha)
    · exact (Par.dev_body ihf hb).instantiate (iha ha)

/-! ### Confluence -/

/-- One-step β-reduction and parallel reduction have the same reflexive-transitive closure. -/
private theorem reflTransGen_step_eq_par {n : ℕ} :
    ReflTransGen (Step (C := C) (n := n)) = ReflTransGen Par :=
  reflTransGen_mono_closed (fun _ _ => Par.of_step) (fun _ _ => Par.reflTransGen)

/-- One-step β-reduction is confluent: two parallel reducts of a pseudo-term reduce in parallel
to its complete development. -/
private theorem step_confluent {n : ℕ} : Confluent (Step (C := C) (n := n)) := by
  change Diamond (ReflTransGen Step)
  rw [reflTransGen_step_eq_par]
  exact Diamond.to_confluent fun {t _ _} h₁ h₂ => ⟨dev t, h₁.triangle t, h₂.triangle t⟩

/-- Every reduct of a product is a product whose domain and codomain are reducts of the domain
and the codomain. -/
private theorem reflTransGen_pi {n : ℕ} {A : Tm C n} {B : Tm C (n + 1)} {u : Tm C n}
    (h : ReflTransGen Step (.pi A B) u) :
    ∃ A' B', u = .pi A' B' ∧ ReflTransGen Step A A' ∧ ReflTransGen Step B B' := by
  have hP : Preserves Step fun v : Tm C n =>
      ∃ A' B', v = .pi A' B' ∧ ReflTransGen Step A A' ∧ ReflTransGen Step B B' := by
    rintro v w hs ⟨A', B', rfl, hA, hB⟩
    cases hs with
    | piA hs => exact ⟨_, B', rfl, hA.tail hs, hB⟩
    | piB hs => exact ⟨A', _, rfl, hA, hB.tail hs⟩
  exact preserves_reflTransGen_iff.mpr hP h ⟨A, B, rfl, .refl, .refl⟩

/-- A constant is a β-normal form: it has no one-step β-reduct. -/
private theorem normal_const {n : ℕ} (c : C) : Normal Step (Tm.const c : Tm C n) :=
  fun ⟨_, hs⟩ => by cases hs

/-- **Beta reduction on pure type system pseudo-terms is confluent.** Let $C$ be a type whose
elements, the constants, serve as the sorts, and let $n$ be a natural number. The pseudo-terms in
scope $n$ are built from the variables $0, \dots, n - 1$ (de Bruijn indices), the constants
$c \in C$, applications $f\,a$, abstractions $\lambda x{:}A.\,b$ and products $\Pi x{:}A.\,B$,
where the body $b$ and the codomain $B$ lie in scope $n + 1$ with the bound variable $x$ as
index $0$; so pseudo-terms that differ only in the names of their bound variables are equal.
One-step β-reduction is the compatible closure of the contraction
$(\lambda x{:}A.\,b)\,a \to b[x := a]$: it contracts one such redex anywhere in a pseudo-term,
inside type annotations and both parts of a product included. Write
$t \twoheadrightarrow_\beta t'$ when $t$ reduces to $t'$ in finitely many, possibly zero, such
steps, and $t =_\beta t'$ when $t$ and $t'$ are related by the equivalence closure of one-step
β-reduction. Then, for pseudo-terms in scope $n$:

1. (Church–Rosser) if $t \twoheadrightarrow_\beta t_1$ and $t \twoheadrightarrow_\beta t_2$,
   then $t_1 \twoheadrightarrow_\beta t_3$ and $t_2 \twoheadrightarrow_\beta t_3$ for some
   $t_3$; and $t =_\beta t'$ holds if and only if $t \twoheadrightarrow_\beta u$ and
   $t' \twoheadrightarrow_\beta u$ for some $u$;
2. (injectivity of $\Pi$) if $\Pi x{:}A.\,B =_\beta \Pi x{:}A'.\,B'$, then $A =_\beta A'$ and
   $B =_\beta B'$, the codomains being compared in scope $n + 1$;
3. distinct constants $c \ne c'$ are not β-convertible, and no constant $c$ is β-convertible to
   a product $\Pi x{:}A.\,B$.

Source: derived here. -/
theorem church_rosser {n : ℕ} :
    (∀ {t t₁ t₂ : Tm C n}, ReflTransGen Step t t₁ → ReflTransGen Step t t₂ →
      ∃ t₃, ReflTransGen Step t₁ t₃ ∧ ReflTransGen Step t₂ t₃) ∧
    (∀ {t t' : Tm C n}, Conv t t' ↔ ∃ u, ReflTransGen Step t u ∧ ReflTransGen Step t' u) ∧
    (∀ {A A' : Tm C n} {B B' : Tm C (n + 1)}, Conv (.pi A B) (.pi A' B') →
      Conv A A' ∧ Conv B B') ∧
    (∀ {c c' : C}, c ≠ c' → ¬ Conv (.const c : Tm C n) (.const c')) ∧
    (∀ {c : C} {A : Tm C n} {B : Tm C (n + 1)}, ¬ Conv (.const c) (.pi A B)) := by
  have hjoin : ∀ {t t' : Tm C n}, Conv t t' ↔
      ∃ u, ReflTransGen Step t u ∧ ReflTransGen Step t' u := fun {_ _} =>
    ⟨fun h => step_confluent.to_churchRosser h, fun h => join_reflTransGen_le_eqvGen _ _ h⟩
  refine ⟨fun h₁ h₂ => step_confluent h₁ h₂, hjoin, ?_, ?_, ?_⟩
  · intro A A' B B' h
    obtain ⟨u, h₁, h₂⟩ := hjoin.1 h
    obtain ⟨A₁, B₁, rfl, hA, hB⟩ := reflTransGen_pi h₁
    obtain ⟨A₂, B₂, he, hA', hB'⟩ := reflTransGen_pi h₂
    cases he
    exact ⟨join_reflTransGen_le_eqvGen _ _ ⟨_, hA, hA'⟩,
      join_reflTransGen_le_eqvGen _ _ ⟨_, hB, hB'⟩⟩
  · intro c c' hne h
    obtain ⟨u, h₁, h₂⟩ := hjoin.1 h
    exact hne (Tm.const.inj
      (((normal_const c).reflTransGen_eq h₁).trans ((normal_const c').reflTransGen_eq h₂).symm))
  · intro c A B h
    obtain ⟨u, h₁, h₂⟩ := hjoin.1 h
    obtain ⟨A', B', rfl, -, -⟩ := reflTransGen_pi h₂
    cases (normal_const c).reflTransGen_eq h₁

end Cslib.Languages.LambdaCalculus.PTS
