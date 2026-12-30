/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/ProgramVerification/CoCStrongNormalization.lean`, with its helper module
`LeanEval/ProgramVerification/CoCSystem.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e): the definition of `SN` and the statement of
`strong_normalization`, problem `coc_strong_normalization`.
Copyright 2026 Lean FRO, LLC.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Kim Morrison (submitter)

Attribution and modification notice (Apache License 2.0, Section 4): the definition and the
statement are unchanged; ATLAS placed them in the namespace below with their own docstrings, and
this file supplies a proof.
lean-eval ships no `NOTICE` file.
-/

module

public import CSLibExt.Languages.LambdaCalculus.CoC.Typing
import CSLibExt.Languages.LambdaCalculus.CoC.SubjectReduction
import Mathlib.Logic.Small.Set
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.SetTheory.ZFC.Basic

/-!
# Strong normalization for the calculus of constructions with universes

Every typed term of the calculus of constructions with universes of
`CSLibExt.Languages.LambdaCalculus.CoC.Typing` is strongly normalizing, in the sense of the
accessibility predicate `SN` (`strong_normalization`).

The proof, derived here, uses reducibility candidates: sets of strongly normalizing terms. A type
may be computed from elements of other types, and a proposition may quantify over all propositions,
so the candidates are not assigned by recursion on the type. Instead, each term `t` has two
interpretations, under an assignment of a skeleton and a value to each variable.

* The *skeleton* `t.sk` is an element of a model of the untyped lambda calculus (section
  *Skeletons*). Convertible terms have the same skeleton, typed or not. The skeleton of a type is a
  code of the type.
* The *value* `t.val` is a set (sections *Shapes of types* and *Values of terms*). The code of a
  type determines its shape, a small set of pairs of a skeleton and a value, and every term of the
  type has its skeleton and its value in the shape (`FullTyping.shape`). The value of a proposition
  is a candidate, and that of a type in a universe is a family of candidates indexed by the shape of
  the type.
* So a type assigns a candidate to each element of its shape. The candidate of a product
  quantifies over the whole shape of the domain; for a product over `Prop`, over all candidates.
  Every term of a type, under a suitable substitution, belongs to the candidate that the type
  assigns to it (`FullTyping.fundamental`).

Values are preserved by reduction only for typed terms (`FullTyping.val_step`), so the conversion
rule uses the Church–Rosser property and subject reduction, from
`CSLibExt.Languages.LambdaCalculus.CoC.SubjectReduction`. The inductions run over `FullTyping`,
whose derivations contain derivations for the types: for an application, the domain and the
codomain of the function have to be interpreted too, and the rule of `Typing` has no premise for
them.
-/

namespace MathlibExt.TheoryOfComputation.CoCStrongNormalizationWanted
namespace ProgramVerification
namespace CoCStrongNormalization

/-!
## Strongly normalizing terms and candidates

The strongly normalizing terms (`SN`), reducibility candidates of raw terms, defined as for System F
in `CSLibExt.Languages.LambdaCalculus.SystemF.Candidates`, their products, and simultaneous
substitution.
-/

/-- **Strongly normalizing terms.** The strongly normalizing terms are defined inductively: a term
$t$ is strongly normalizing when every term to which $t$ reduces in one beta step is strongly
normalizing. Equivalently, classically, there is no infinite chain of one-step beta reductions
starting from $t$. -/
@[expose] public def SN (t : Tm) : Prop := Acc (fun u v => Step v u) t

private theorem SN.intro {t : Tm} (h : ∀ t', Step t t' → SN t') : SN t := Acc.intro t h

private theorem SN.step {t t' : Tm} (h : SN t) (hs : Step t t') : SN t' := Acc.inv h hs

/-- A term is strongly normalizing if its image under a map that preserves steps is. -/
private theorem SN.of_map {f : Tm → Tm} (hf : ∀ t t', Step t t' → Step (f t) (f t')) {t : Tm}
    (h : SN (f t)) : SN t := by
  generalize e : f t = u at h
  induction h generalizing t with
  | intro u _ ih =>
    subst e
    exact .intro fun t' hs => ih _ (hf t t' hs) rfl

private theorem SN.srt (s : Srt) : SN (.srt s) := .intro fun _ h => by cases h

private theorem SN.pi {A B : Tm} (hA : SN A) (hB : SN B) : SN (.pi A B) := by
  induction hA generalizing B with
  | intro A _ ihA =>
    induction hB with
    | intro B hB ihB =>
      refine .intro fun t h => ?_
      cases h with
      | piDom _ h => exact ihA _ h (Acc.intro _ hB)
      | piCod _ h => exact ihB _ h

/-- A term is neutral if it is not an abstraction, so that applying it gives no beta redex. -/
private def Neutral (t : Tm) : Prop := ∀ A b, t ≠ .lam A b

/-- A reducibility candidate is a set of strongly normalizing terms that is closed under
reduction and contains every neutral term all of whose one-step reducts it contains. -/
private structure IsCand (P : Set Tm) : Prop where
  sn : ∀ {t}, t ∈ P → SN t
  step : ∀ {t t'}, t ∈ P → Step t t' → t' ∈ P
  neutral : ∀ {t}, Neutral t → (∀ t', Step t t' → t' ∈ P) → t ∈ P

private theorem IsCand.var_mem {P : Set Tm} (hP : IsCand P) (i : ℕ) : .var i ∈ P :=
  hP.neutral (fun _ _ h => by cases h) fun _ h => by cases h

/-- The strongly normalizing terms form a candidate. -/
private def snSet : Set Tm := {t | SN t}

private theorem isCand_snSet : IsCand snSet where
  sn h := h
  step h hs := SN.step h hs
  neutral _ h := SN.intro h

/-- The terms that map each candidate `P i` into the candidate `Q i` form a candidate, provided that
there is an index. -/
private theorem IsCand.pi {ι : Type*} [Nonempty ι] {P Q : ι → Set Tm} (hP : ∀ i, IsCand (P i))
    (hQ : ∀ i, IsCand (Q i)) : IsCand {t | ∀ i, ∀ u ∈ P i, Tm.app t u ∈ Q i} where
  sn {t} h := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact SN.of_map (f := fun t => .app t (.var 0)) (fun _ _ => .appFun _)
      ((hQ i).sn (h i _ ((hP i).var_mem 0)))
  step h hs i u hu := (hQ i).step (h i u hu) (.appFun _ hs)
  neutral {t} hn h i u hu := by
    have hs := (hP i).sn hu
    induction hs with
    | intro u _ ih =>
      refine (hQ i).neutral (fun _ _ h => by cases h) fun t' ht => ?_
      cases ht with
      | beta A b _ => exact (hn A b rfl).elim
      | appFun _ hs => exact h _ hs i u hu
      | appArg _ hs => exact ih _ hs ((hP i).step hu hs)

/-- A beta redex belongs to a candidate `Q` if the instances of its body by the elements of a
candidate `P` do, its argument belongs to `P` and its type annotation is strongly normalizing. -/
private theorem IsCand.lam_app_mem {P Q : Set Tm} (hP : IsCand P) (hQ : IsCand Q) {A b : Tm}
    (hA : SN A) (hb : ∀ u ∈ P, subst 0 u b ∈ Q) {u : Tm} (hu : u ∈ P) :
    .app (.lam A b) u ∈ Q := by
  have hbs : SN b := SN.of_map (f := subst 0 u) (fun _ _ h => h.subst 0 u) (hQ.sn (hb u hu))
  induction hA generalizing b u with
  | intro A hA ihA =>
    induction hbs generalizing u with
    | intro b hbs ihb =>
      have hus := hP.sn hu
      induction hus with
      | intro u _ ihu =>
        refine hQ.neutral (fun _ _ h => by cases h) fun t' ht => ?_
        cases ht with
        | beta => exact hb u hu
        | appFun _ hs =>
          cases hs with
          | lamTy _ hs => exact ihA _ hs hb hu (Acc.intro _ hbs)
          | lamBody _ hs => exact ihb _ hs (fun v hv => hQ.step (hb v hv) (hs.subst 0 v)) hu
        | appArg _ hs => exact ihu _ hs (hP.step hu hs)

/-! ### Simultaneous substitution -/

/-- The assignment `σ` extended by a value `a` for the variable `0`. -/
private def scons {α : Type*} (a : α) (σ : ℕ → α) : ℕ → α
  | 0 => a
  | i + 1 => σ i

/-- A simultaneous substitution under a binder: it fixes the bound variable `0`. -/
private def upSub (θ : ℕ → Tm) : ℕ → Tm := scons (.var 0) fun i => lift 1 0 (θ i)

/-- Simultaneous substitution of `θ i` for each variable `i`. -/
private def Tm.inst : Tm → (ℕ → Tm) → Tm
  | .var i, θ => θ i
  | .srt s, _ => .srt s
  | .app f a, θ => .app (f.inst θ) (a.inst θ)
  | .lam A b, θ => .lam (A.inst θ) (b.inst (upSub θ))
  | .pi A B, θ => .pi (A.inst θ) (B.inst (upSub θ))

private theorem subst_upSub (k : ℕ) (u : Tm) (θ : ℕ → Tm) :
    (fun i => subst (k + 1) u (upSub θ i)) = upSub fun i => subst k u (θ i) := by
  funext i
  cases i with
  | zero => exact subst_var_lt u (Nat.succ_pos k)
  | succ i => exact (lift_subst_le 1 u (θ i) (Nat.zero_le k)).symm

private theorem Tm.subst_inst (t u : Tm) : ∀ (k : ℕ) (θ : ℕ → Tm),
    subst k u (t.inst θ) = t.inst fun i => subst k u (θ i) := by
  induction t with
  | var i => intro k θ; rfl
  | srt s => intro k θ; rfl
  | app f a ihf iha => intro k θ; simp only [Tm.inst, subst, ihf, iha]
  | lam A b ihA ihb => intro k θ; simp only [Tm.inst, subst, ihA, ihb, subst_upSub]
  | pi A B ihA ihB => intro k θ; simp only [Tm.inst, subst, ihA, ihB, subst_upSub]

/-- Substituting for the bound variable after a simultaneous substitution under the binder. -/
private theorem Tm.subst_inst_upSub (t u : Tm) (θ : ℕ → Tm) :
    subst 0 u (t.inst (upSub θ)) = t.inst (scons u θ) := by
  rw [t.subst_inst]
  congr 1
  funext i
  cases i with
  | zero => simp [upSub, scons, subst_var_eq, lift_zero]
  | succ i =>
    change subst 0 u (lift 1 0 (θ i)) = θ i
    rw [subst_lift 0 u (d := 0) (θ i) (Nat.le_refl 0) (Nat.le_refl 0), lift_zero]

private theorem upSub_var : upSub Tm.var = Tm.var := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [upSub, scons, lift_var]

private theorem Tm.inst_var (t : Tm) : t.inst Tm.var = t := by
  induction t with
  | var i => rfl
  | srt s => rfl
  | app f a ihf iha => simp only [Tm.inst, ihf, iha]
  | lam A b ihA ihb => simp only [Tm.inst, ihA, upSub_var, ihb]
  | pi A B ihA ihB => simp only [Tm.inst, ihA, upSub_var, ihB]

/-!
## Skeletons

The raw terms are interpreted in a model of the untyped lambda calculus whose elements, the
*skeletons*, are sets of tokens. Application and abstraction are those of a graph model (compare
`MathlibExt.Order.ScottContinuity.GraphModel`, over the natural numbers), so every reduction step
preserves skeletons, whether or not the term is typed (`Step.sk_eq`).

A type is interpreted by a code. The codes of the sorts are singletons, and the code of a product
`Π (x : A). B` contains the code of `A` and the function `x ↦ B`, so that both can be read off
(`Sk.domOf_pi`, `Sk.codOf_pi`). It also records whether the product is a proposition: a code is
marked by the token `mark` when it is that of a proposition, and `Sk.pi` marks a product when its
codomain is marked at one particular argument, the canonical inhabitant `Sk.inh` of the domain.
-/

/-- The tokens of the model: a mark for propositions, one token for each sort, the two tags `dom`
and `cod` for the parts of a product, and the step functions `fn l b`, which produce the token `b`
from any argument that contains the tokens of `l`. -/
private inductive Tok where
  | mark : Tok
  | srt : Srt → Tok
  | dom : Tok → Tok
  | cod : Tok → Tok
  | fn : List Tok → Tok → Tok

/-- A skeleton is a set of tokens. -/
private abbrev Sk := Set Tok

/-- The sort that a sort has as its type. -/
private def Srt.succ : Srt → Srt
  | .prop => .type 0
  | .type i => .type (i + 1)

/-! ### Skeletons and codes -/

namespace Sk

/-- Application of a skeleton to a skeleton. -/
private def app (m n : Sk) : Sk := {b | ∃ l, (∀ c ∈ l, c ∈ n) ∧ Tok.fn l b ∈ m}

/-- The skeleton of a function on skeletons, given by its values at finite skeletons. -/
private def lam (f : Sk → Sk) : Sk := {b | ∃ l c, b = Tok.fn l c ∧ c ∈ f {x | x ∈ l}}

/-- A function on skeletons is continuous if its value at `m` is the union of its values at the
finite subsets of `m`. -/
private def Cont (f : Sk → Sk) : Prop :=
  ∀ m b, b ∈ f m ↔ ∃ l : List Tok, (∀ c ∈ l, c ∈ m) ∧ b ∈ f {x | x ∈ l}

/-- Beta reduction for skeletons. -/
private theorem app_lam {f : Sk → Sk} (hf : Cont f) (m : Sk) : app (lam f) m = f m := by
  ext b
  rw [hf m b]
  constructor
  · rintro ⟨l, hl, l', c, h, hc⟩
    cases h
    exact ⟨l, hl, hc⟩
  · rintro ⟨l, hl, hc⟩
    exact ⟨l, hl, l, b, rfl, hc⟩

/-- Membership of a token in the canonical inhabitant of a code, by recursion on the token. -/
private def inhMem : Tok → Sk → Prop
  | .mark, d => .srt .prop ∈ d
  | .srt s, d => .srt s.succ ∈ d
  | .dom _, _ => False
  | .cod _, _ => False
  | .fn l b, d => inhMem b (app {c | .cod c ∈ d} {x | x ∈ l})

/-- The canonical inhabitant of a code: it is marked at the code of `Prop`, it is the code of `s` at
the code of the sort of `s`, and it is computed pointwise at the code of a product
(`mark_mem_inh_prop`, `inh_srt_succ`, `app_inh`). -/
private def inh (d : Sk) : Sk := {b | inhMem b d}

/-- The code of a product with domain code `d` and codomain codes `f`. Besides its two parts, it is
marked as a proposition exactly when the codomain at the canonical inhabitant of `d` is. -/
private def pi (d : Sk) (f : Sk → Sk) : Sk :=
  {b | (∃ c ∈ d, b = .dom c) ∨ (∃ c ∈ lam f, b = .cod c) ∨ (b = .mark ∧ .mark ∈ f (inh d))}

private theorem app_mono {m m' n n' : Sk} (h : m ⊆ m') (h' : n ⊆ n') : app m n ⊆ app m' n' :=
  fun _ ⟨l, hl, hb⟩ => ⟨l, fun c hc => h' (hl c hc), h hb⟩

private theorem inhMem_mono {b : Tok} : ∀ {d d' : Sk}, d ⊆ d' → inhMem b d → inhMem b d' := by
  induction b using Tok.rec (motive_2 := fun _ => True) with
  | mark => intro d d' h hb; exact h hb
  | srt s => intro d d' h hb; exact h hb
  | dom => intro d d' h hb; exact hb
  | cod => intro d d' h hb; exact hb
  | fn l b _ ih =>
    intro d d' h hb
    exact ih (app_mono (fun _ hc => h hc) subset_rfl) hb
  | nil => trivial
  | cons => trivial

private theorem inhMem_finite {b : Tok} : ∀ {d : Sk}, inhMem b d →
    ∃ l : List Tok, (∀ c ∈ l, c ∈ d) ∧ inhMem b {x | x ∈ l} := by
  induction b using Tok.rec (motive_2 := fun _ => True) with
  | mark =>
    intro d hb
    exact ⟨[.srt .prop], fun c hc => by rw [List.mem_singleton.1 hc]; exact hb,
      List.mem_singleton.2 rfl⟩
  | srt s =>
    intro d hb
    exact ⟨[.srt s.succ], fun c hc => by rw [List.mem_singleton.1 hc]; exact hb,
      List.mem_singleton.2 rfl⟩
  | dom => intro d hb; exact hb.elim
  | cod => intro d hb; exact hb.elim
  | fn l b _ ih =>
    intro d hb
    obtain ⟨k, hk, hb'⟩ := ih hb
    choose! g hg using hk
    refine ⟨k.map fun c => .cod (.fn (g c) c), ?_, ?_⟩
    · intro c hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      exact (hg c' hc').2
    · refine inhMem_mono (b := b) (fun c hc => ?_) hb'
      exact ⟨g c, (hg c hc).1, List.mem_map.2 ⟨c, hc, rfl⟩⟩
  | nil => trivial
  | cons => trivial

private theorem inh_mono {d d' : Sk} (h : d ⊆ d') : inh d ⊆ inh d' := fun _ hb => inhMem_mono h hb

private theorem lam_mono {f g : Sk → Sk} (h : ∀ e, f e ⊆ g e) : lam f ⊆ lam g :=
  fun _ ⟨l, c, hb, hc⟩ => ⟨l, c, hb, h _ hc⟩

private theorem pi_mono {d d' : Sk} {f g : Sk → Sk} (hd : d ⊆ d') (h : ∀ e, f e ⊆ g e)
    (hf : Monotone f) : pi d f ⊆ pi d' g := by
  rintro b (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨rfl, hb⟩)
  · exact .inl ⟨c, hd hc, rfl⟩
  · exact .inr (.inl ⟨c, lam_mono h hc, rfl⟩)
  · exact .inr (.inr ⟨rfl, h _ (hf (inh_mono hd) hb)⟩)

end Sk

/-! ### The interpretation of raw terms -/

/-- The skeleton of a raw term under an assignment of skeletons to its variables. -/
private def Tm.sk : Tm → (ℕ → Sk) → Sk
  | .var i, σ => σ i
  | .srt s, _ => {.srt s}
  | .app f a, σ => Sk.app (f.sk σ) (a.sk σ)
  | .lam _ b, σ => Sk.lam fun e => b.sk (scons e σ)
  | .pi A B, σ => Sk.pi (A.sk σ) fun e => B.sk (scons e σ)

private theorem scons_mono {e e' : Sk} {σ τ : ℕ → Sk} (he : e ⊆ e') (h : ∀ i, σ i ⊆ τ i) :
    ∀ i, scons e σ i ⊆ scons e' τ i
  | 0 => he
  | i + 1 => h i

private theorem Tm.sk_mono (t : Tm) : ∀ {σ τ : ℕ → Sk}, (∀ i, σ i ⊆ τ i) → t.sk σ ⊆ t.sk τ := by
  induction t with
  | var i => intro σ τ h; exact h i
  | srt s => intro σ τ h; exact subset_rfl
  | app f a ihf iha => intro σ τ h; exact Sk.app_mono (ihf h) (iha h)
  | lam A b _ ihb => intro σ τ h; exact Sk.lam_mono fun e => ihb (scons_mono subset_rfl h)
  | pi A B ihA ihB =>
    intro σ τ h
    exact Sk.pi_mono (ihA h) (fun e => ihB (scons_mono subset_rfl h))
      fun e e' he => ihB (scons_mono he fun _ => subset_rfl)

/-- A token of an interpretation depends on finitely many tokens of each variable. -/
private theorem Tm.sk_finite (t : Tm) : ∀ {σ : ℕ → Sk} {b : Tok}, b ∈ t.sk σ →
    ∃ τ : ℕ → List Tok, (∀ i, ∀ c ∈ τ i, c ∈ σ i) ∧ b ∈ t.sk fun i => {x | x ∈ τ i} := by
  induction t with
  | var i =>
    intro σ b hb
    refine ⟨fun j => if j = i then [b] else [], fun j c hc => ?_, by simp [Tm.sk]⟩
    by_cases h : j = i
    · subst h
      have hc : c = b := by simpa using hc
      exact hc ▸ hb
    · simp [h] at hc
  | srt s => intro σ b hb; exact ⟨fun _ => [], by simp, hb⟩
  | app f a ihf iha =>
    intro σ b hb
    obtain ⟨l, hl, hb⟩ := hb
    obtain ⟨τ, hτ, hb⟩ := ihf hb
    choose! g hg hg' using fun c hc => iha (hl c hc)
    refine ⟨fun i => τ i ++ l.flatMap fun c => g c i, fun i c hc => ?_, l, fun c hc => ?_, ?_⟩
    · rcases List.mem_append.1 hc with hc | hc
      · exact hτ i c hc
      · obtain ⟨c', hc', h⟩ := List.mem_flatMap.1 hc
        exact hg c' hc' i c h
    · exact a.sk_mono (fun i x hx => List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨c, hc, hx⟩)))
        (hg' c hc)
    · exact f.sk_mono (fun i x hx => List.mem_append.2 (.inl hx)) hb
  | lam A b _ ihb =>
    rintro σ _ ⟨l, c, rfl, hc⟩
    obtain ⟨τ, hτ, hc⟩ := ihb hc
    refine ⟨fun i => τ (i + 1), fun i => hτ (i + 1), l, c, rfl, b.sk_mono (fun i => ?_) hc⟩
    cases i with
    | zero => exact hτ 0
    | succ i => exact subset_rfl
  | pi A B ihA ihB =>
    rintro σ _ (⟨c, hc, rfl⟩ | ⟨_, ⟨l, c, rfl, hc⟩, rfl⟩ | ⟨rfl, hb⟩)
    · obtain ⟨τ, hτ, hc⟩ := ihA hc
      exact ⟨τ, hτ, .inl ⟨c, hc, rfl⟩⟩
    · obtain ⟨τ, hτ, hc⟩ := ihB hc
      refine ⟨fun i => τ (i + 1), fun i => hτ (i + 1),
        .inr (.inl ⟨_, ⟨l, c, rfl, B.sk_mono (fun i => ?_) hc⟩, rfl⟩)⟩
      cases i with
      | zero => exact hτ 0
      | succ i => exact subset_rfl
    · obtain ⟨τ, hτ, hb⟩ := ihB hb
      choose! g hg hg' using fun c (hc : c ∈ τ 0) => Sk.inhMem_finite (hτ 0 c hc)
      choose! k hk hk' using fun c (hc : c ∈ τ 0) => fun x (hx : x ∈ g c) => ihA (hg c hc x hx)
      refine ⟨fun i => τ (i + 1) ++ (τ 0).flatMap fun c => (g c).flatMap fun x => k c x i,
        fun i c hc => ?_, .inr (.inr ⟨rfl, B.sk_mono (fun i => ?_) hb⟩)⟩
      · rcases List.mem_append.1 hc with hc | hc
        · exact hτ (i + 1) c hc
        · obtain ⟨c', hc', h⟩ := List.mem_flatMap.1 hc
          obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
          exact hk c' hc' x hx i c h
      · cases i with
        | zero =>
          intro c hc
          refine Sk.inhMem_mono (fun x hx => ?_) (hg' c hc)
          exact A.sk_mono (fun i y hy => List.mem_append.2 (.inr (List.mem_flatMap.2
            ⟨c, hc, List.mem_flatMap.2 ⟨x, hx, hy⟩⟩))) (hk' c hc x hx)
        | succ i => exact fun x hx => List.mem_append.2 (.inl hx)

/-- The interpretation of a body is continuous in the bound variable. -/
private theorem Tm.sk_cont (t : Tm) (σ : ℕ → Sk) : Sk.Cont fun e => t.sk (scons e σ) := by
  intro m b
  constructor
  · intro hb
    obtain ⟨τ, hτ, hb⟩ := t.sk_finite hb
    refine ⟨τ 0, hτ 0, t.sk_mono (fun i => ?_) hb⟩
    cases i with
    | zero => exact subset_rfl
    | succ i => exact hτ (i + 1)
  · rintro ⟨l, hl, hb⟩
    exact t.sk_mono (scons_mono (fun c hc => hl c hc) fun _ => subset_rfl) hb

/-! ### Shifting, substitution and conversion -/

/-- The assignment read by the variables of `lift d c t`. -/
private def liftEnv {α : Type*} (d c : ℕ) (σ : ℕ → α) : ℕ → α :=
  fun i => if i < c then σ i else σ (i + d)

/-- The assignment read by the variables of `subst k u t`, with `a` the value of `u`. -/
private def substEnv {α : Type*} (k : ℕ) (a : α) (σ : ℕ → α) : ℕ → α :=
  fun i => if i < k then σ i else if i = k then a else σ (i - 1)

private theorem scons_liftEnv {α : Type*} (a : α) (d c : ℕ) (σ : ℕ → α) :
    scons a (liftEnv d c σ) = liftEnv d (c + 1) (scons a σ) := by
  funext i
  cases i with
  | zero => simp [scons, liftEnv]
  | succ i =>
    by_cases h : i < c
    · simp [scons, liftEnv, h]
    · simp [scons, liftEnv, h, Nat.add_right_comm i 1 d]

private theorem scons_substEnv {α : Type*} (b : α) (k : ℕ) (a : α) (σ : ℕ → α) :
    scons b (substEnv k a σ) = substEnv (k + 1) a (scons b σ) := by
  funext i
  cases i with
  | zero => simp [scons, substEnv]
  | succ i =>
    rcases Nat.lt_trichotomy i k with h | rfl | h
    · simp [scons, substEnv, h]
    · simp [scons, substEnv]
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp [scons, substEnv, show ¬i + 1 < k by omega, show i + 1 ≠ k by omega]

private theorem liftEnv_zero {α : Type*} (d : ℕ) (σ : ℕ → α) :
    liftEnv d 0 σ = fun i => σ (i + d) := by
  funext i; simp [liftEnv]

private theorem substEnv_zero {α : Type*} (a : α) (σ : ℕ → α) : substEnv 0 a σ = scons a σ := by
  funext i
  cases i <;> simp [substEnv, scons]

private theorem Tm.sk_lift (t : Tm) (d : ℕ) : ∀ (c : ℕ) (σ : ℕ → Sk),
    (lift d c t).sk σ = t.sk (liftEnv d c σ) := by
  induction t with
  | var i => intro c σ; by_cases h : i < c <;> simp [lift, Tm.sk, liftEnv, h]
  | srt s => intro c σ; rfl
  | app f a ihf iha => intro c σ; simp only [lift, Tm.sk, ihf, iha]
  | lam A b _ ihb => intro c σ; simp only [lift, Tm.sk, ihb, scons_liftEnv]
  | pi A B ihA ihB => intro c σ; simp only [lift, Tm.sk, ihA, ihB, scons_liftEnv]

private theorem Tm.sk_subst (t u : Tm) : ∀ (k : ℕ) (σ : ℕ → Sk),
    (subst k u t).sk σ = t.sk (substEnv k (u.sk fun i => σ (i + k)) σ) := by
  induction t with
  | var i =>
    intro k σ
    rcases Nat.lt_trichotomy i k with h | rfl | h
    · simp [subst, Tm.sk, substEnv, h]
    · simp [subst, Tm.sk, substEnv, Tm.sk_lift, liftEnv_zero]
    · simp [subst, Tm.sk, substEnv, show ¬i < k by omega, show i ≠ k by omega]
  | srt s => intro k σ; rfl
  | app f a ihf iha => intro k σ; simp only [subst, Tm.sk, ihf, iha]
  | lam A b _ ihb => intro k σ; simp only [subst, Tm.sk, ihb, scons_substEnv]; rfl
  | pi A B ihA ihB => intro k σ; simp only [subst, Tm.sk, ihA, ihB, scons_substEnv]; rfl

/-- A step of beta reduction, of a typed term or not, preserves skeletons. -/
private theorem Step.sk_eq {t t' : Tm} (h : Step t t') : ∀ σ : ℕ → Sk, t.sk σ = t'.sk σ := by
  induction h with
  | beta A b a =>
    intro σ
    simp only [Tm.sk, Tm.sk_subst, substEnv_zero, Nat.add_zero]
    exact Sk.app_lam (b.sk_cont σ) _
  | appFun a _ ih => intro σ; simp only [Tm.sk, ih]
  | appArg f _ ih => intro σ; simp only [Tm.sk, ih]
  | lamTy b _ ih => intro σ; rfl
  | lamBody A _ ih => intro σ; simp only [Tm.sk, ih]
  | piDom B _ ih => intro σ; simp only [Tm.sk, ih]
  | piCod A _ ih => intro σ; simp only [Tm.sk, ih]

/-- Convertible terms, typed or not, have the same skeleton. -/
private theorem Conv.sk_eq {t t' : Tm} (h : Conv t t') (σ : ℕ → Sk) : t.sk σ = t'.sk σ := by
  induction h with
  | refl => rfl
  | fwd _ s ih => exact ih.trans (s.sk_eq σ)
  | bwd _ s ih => exact ih.trans (s.sk_eq σ).symm

/-! ### Codes of products -/

namespace Sk

/-- The domain of a product code. -/
private def domOf (d : Sk) : Sk := {c | .dom c ∈ d}

/-- The codomain of a product code at an argument. -/
private def codOf (d e : Sk) : Sk := app {c | .cod c ∈ d} e

/-- A skeleton that consists of the two parts of a product only. -/
private def IsProd (d : Sk) : Prop := ∀ b ∈ d, (∃ c, b = .dom c) ∨ ∃ c, b = .cod c

private theorem domOf_pi (d : Sk) (f : Sk → Sk) : domOf (pi d f) = d := by
  ext b
  simp [domOf, pi]

private theorem codOf_pi (d : Sk) {f : Sk → Sk} (hf : Cont f) (e : Sk) :
    codOf (pi d f) e = f e := by
  have h : {c | .cod c ∈ pi d f} = lam f := by
    ext b
    simp [pi]
  rw [← app_lam hf e, codOf, h]

private theorem mark_mem_pi {d : Sk} {f : Sk → Sk} : .mark ∈ pi d f ↔ .mark ∈ f (inh d) := by
  simp [pi]

private theorem isProd_pi {d : Sk} {f : Sk → Sk} (h : .mark ∉ f (inh d)) : IsProd (pi d f) := by
  rintro b (⟨c, _, rfl⟩ | ⟨c, _, rfl⟩ | ⟨_, h'⟩)
  · exact .inl ⟨c, rfl⟩
  · exact .inr ⟨c, rfl⟩
  · exact (h h').elim

private theorem inh_empty : inh ∅ = ∅ := by
  ext b
  suffices ¬inhMem b ∅ by simpa [inh] using this
  induction b using Tok.rec (motive_2 := fun _ => True) with
  | mark => exact fun h => h
  | srt s => exact fun h => h
  | dom => exact fun h => h
  | cod => exact fun h => h
  | fn l b _ ih =>
    intro h
    refine ih (inhMem_mono (b := b) ?_ h)
    rintro c ⟨_, _, h⟩
    exact h
  | nil => trivial
  | cons => trivial

/-- The canonical inhabitant of a product is computed pointwise. -/
private theorem app_inh (d e : Sk) : app (inh d) e = inh (codOf d e) := by
  ext b
  constructor
  · rintro ⟨l, hl, hb⟩
    exact inhMem_mono (app_mono subset_rfl fun c hc => hl c hc) hb
  · intro hb
    obtain ⟨k, hk, hb⟩ := inhMem_finite hb
    choose! g hg hg' using hk
    refine ⟨k.flatMap g, fun c hc => ?_, inhMem_mono (b := b) (fun c hc => ?_) hb⟩
    · obtain ⟨c', hc', h⟩ := List.mem_flatMap.1 hc
      exact hg c' hc' c h
    · exact ⟨g c, fun x hx => List.mem_flatMap.2 ⟨c, hc, hx⟩, hg' c hc⟩

private theorem codOf_srt (s : Srt) (e : Sk) : codOf {.srt s} e = ∅ := by
  ext b
  simp [codOf, app]

private theorem mark_mem_inh_prop : Tok.mark ∈ inh {.srt .prop} := rfl

private theorem inh_srt_succ (s : Srt) : inh {.srt s.succ} = {.srt s} := by
  ext b
  cases b with
  | mark => cases s <;> simp [inh, inhMem, Srt.succ]
  | srt s' => cases s <;> cases s' <;> simp [inh, inhMem, Srt.succ]
  | dom => simp [inh, inhMem]
  | cod => simp [inh, inhMem]
  | fn l b =>
    have : b ∉ inh (codOf {.srt s.succ} {x | x ∈ l}) := by
      rw [codOf_srt, inh_empty]; exact fun h => h
    exact iff_of_false this (by simp)

end Sk

/-!
## Shapes of types

A term is interpreted by its skeleton and by a value, a set in the sense of `ZFSet`. This section
defines the values that are allowed for the elements of a type: a *shape* is a set of pairs of a
skeleton and a value.

* A proof has the value `∅`, a proposition is a reducibility candidate, and a type of a universe
  is a family of candidates over the shape of its elements.
* `Code` defines inductively which skeletons are codes of types of `Type n`, together with the
  shape of the elements of the type. It depends on the shapes `univ m` of the universes `Type m`
  only for `m < n`, and `univ` is defined by recursion on the level.
* A code determines the shape (`Code.unique`). So the shape of each universe is small
  (`isSmall_univ`): a type of `Type m` is given by its code and a family of candidates over the
  shape of that code. This is why all the universes of the calculus can be interpreted in one
  universe of Lean.
-/

/-! ### Function values -/

/-- The values are the sets of the first universe. -/
private abbrev Val := ZFSet.{0}

namespace Val

private theorem exists_injective (α : Type) : ∃ f : α → Val, Function.Injective f := by
  rcases Function.Embedding.total α Val with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact ⟨f, f.injective⟩
  · have : Small.{0} Val := small_of_injective f.injective
    exact (ZFSet.mem_irrefl (ZFSet.range (equivShrink.{0} Val).symm)
      (ZFSet.mem_range.2 ⟨equivShrink.{0} Val _, Equiv.symm_apply_apply _ _⟩)).elim

/-- An injective coding of the elements of a small type by sets. -/
private noncomputable def code {α : Type} : α → Val := Classical.choose (exists_injective α)

private theorem code_injective {α : Type} : Function.Injective (code (α := α)) :=
  Classical.choose_spec (exists_injective α)

open Classical in
/-- The set whose elements are those of `P`, if `P` is small. -/
private noncomputable def ofClass (P : Set Val) : Val :=
  if _h : Small.{0} P then ZFSet.range fun x : Shrink.{0} P => ((equivShrink.{0} P).symm x : Val)
  else ∅

private theorem mem_ofClass {P : Set Val} [Small.{0} P] {z : Val} : z ∈ ofClass P ↔ z ∈ P := by
  have h : Small.{0} P := inferInstance
  rw [ofClass, dite_eq_left h, ZFSet.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ((equivShrink.{0} P).symm x).2
  · intro hz
    exact ⟨equivShrink.{0} P ⟨z, hz⟩, by simp⟩

/-- Application of a function value to an argument, a skeleton `e` together with a value `x`. A
function is coded by the triples `(e, x, y)` with `y` an element of its value at `(e, x)`, so that
the function with constant value `∅` is `∅`. -/
private noncomputable def app (φ : Val) (e : Sk) (x : Val) : Val :=
  ofClass {y | ZFSet.pair (ZFSet.pair (code e) x) y ∈ φ}

private theorem mem_app {φ x y : Val} {e : Sk} :
    y ∈ app φ e x ↔ ZFSet.pair (ZFSet.pair (code e) x) y ∈ φ := by
  have : Small.{0} {y | ZFSet.pair (ZFSet.pair (code e) x) y ∈ φ} :=
    small_of_injective (β := φ)
      (f := fun y => ⟨ZFSet.pair (ZFSet.pair (code e) x) y, y.2⟩) fun y y' h =>
        Subtype.ext (ZFSet.pair_injective (congrArg Subtype.val h)).2
  rw [app, mem_ofClass, Set.mem_ofPred_eq]

end Val

/-- A shape is a set of pairs of a skeleton and a value: the possible interpretations of the
elements of a type. -/
private abbrev Shape := Sk → Val → Prop

/-- A shape is small if it is as large as some type of the first universe, so that functions on it
are values. -/
private def Shape.IsSmall (S : Shape) : Prop := Small.{0} {p : Sk × Val | S p.1 p.2}

namespace Val

/-- The function value on the shape `S` that sends `(e, x)` to `F e x`. -/
private noncomputable def lam (S : Shape) (F : Sk → Val → Val) : Val :=
  ofClass {z | ∃ e x y, S e x ∧ y ∈ F e x ∧ z = ZFSet.pair (ZFSet.pair (code e) x) y}

private theorem mem_lam {S : Shape} (hS : S.IsSmall) {F : Sk → Val → Val} {z : Val} :
    z ∈ lam S F ↔
      ∃ e x y, S e x ∧ y ∈ F e x ∧ z = ZFSet.pair (ZFSet.pair (code e) x) y := by
  have : Small.{0} {p : Sk × Val | S p.1 p.2} := hS
  have h : {z | ∃ e x y, S e x ∧ y ∈ F e x ∧ z = ZFSet.pair (ZFSet.pair (code e) x) y} ⊆
      ⋃ p : {p : Sk × Val | S p.1 p.2}, Set.range fun y : F p.1.1 p.1.2 =>
        ZFSet.pair (ZFSet.pair (code p.1.1) p.1.2) y := by
    rintro z ⟨e, x, y, h, hy, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨(e, x), h⟩, ⟨y, hy⟩, rfl⟩
  have := small_subset.{0} h
  rw [lam, mem_ofClass, Set.mem_ofPred_eq]

private theorem app_lam {S : Shape} (hS : S.IsSmall) (F : Sk → Val → Val) {e : Sk} {x : Val}
    (h : S e x) : app (lam S F) e x = F e x := by
  ext y
  rw [mem_app, mem_lam hS]
  constructor
  · rintro ⟨e', x', y', _, hy, he⟩
    obtain ⟨he, hy'⟩ := ZFSet.pair_injective he
    obtain ⟨he, hx⟩ := ZFSet.pair_injective he
    rwa [hy', hx, code_injective he]
  · exact fun hy => ⟨e, x, y, h, hy, rfl⟩

private theorem lam_congr {S : Shape} {F G : Sk → Val → Val} (h : ∀ e x, S e x → F e x = G e x) :
    lam S F = lam S G := by
  unfold lam
  congr 1
  ext z
  constructor
  · rintro ⟨e, x, y, hs, hy, rfl⟩
    exact ⟨e, x, y, hs, h e x hs ▸ hy, rfl⟩
  · rintro ⟨e, x, y, hs, hy, rfl⟩
    exact ⟨e, x, y, hs, (h e x hs).symm ▸ hy, rfl⟩

private theorem lam_eta {S : Shape} (hS : S.IsSmall) (F : Sk → Val → Val) :
    lam S (app (lam S F)) = lam S F := lam_congr fun _ _ h => app_lam hS F h

private theorem lam_eq_empty {S : Shape} {F : Sk → Val → Val} (h : ∀ e x, S e x → F e x = ∅) :
    lam S F = ∅ := by
  have h' : {z | ∃ e x y, S e x ∧ y ∈ F e x ∧ z = ZFSet.pair (ZFSet.pair (code e) x) y} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨e, x, y, hs, hy, -⟩
    rw [h e x hs] at hy
    exact ZFSet.notMem_empty y hy
  rw [lam, h']
  ext z
  rw [mem_ofClass]
  simp

private theorem app_empty (e : Sk) (x : Val) : app ∅ e x = ∅ := by
  ext y
  simp [mem_app]

end Val

/-! ### Codes of types -/

/-- The value coding a set of terms. -/
private noncomputable def Val.enc (P : Set Tm) : Val := code P

/-- The set of terms coded by a value. -/
private def Val.dec (x : Val) : Set Tm := {t | ∃ P, Val.enc P = x ∧ t ∈ P}

private theorem Val.dec_enc (P : Set Tm) : Val.dec (Val.enc P) = P := by
  ext t
  constructor
  · rintro ⟨P', h, ht⟩
    exact code_injective h ▸ ht
  · exact fun h => ⟨P, rfl, h⟩

/-- The shape of a proposition: proofs have the value `∅`, and any skeleton. -/
private def proofShape : Shape := fun _ x => x = ∅

/-- The shape of `Prop`: a proposition has a marked code, and its value is a candidate. -/
private def propShape : Shape := fun d X => .mark ∈ d ∧ ∃ P, IsCand P ∧ X = Val.enc P

/-- The shape of a product whose domain has shape `S₁` and whose codomain has shape `S₂ e` at an
argument with skeleton `e`. -/
private def piShape (S₁ : Shape) (S₂ : Sk → Shape) : Shape := fun f φ =>
  (∀ e x, S₁ e x → S₂ e (Sk.app f e) (Val.app φ e x)) ∧ φ = Val.lam S₁ (Val.app φ)

/-- `Code Q n d S`: the skeleton `d` is a code of a type in `Type n` whose elements have shape `S`,
where `Q m` is the shape of `Type m`. The domain of a product is a proposition, whose code is
marked, or a type of some universe. -/
private inductive Code (Q : ℕ → Shape) : ℕ → Sk → Shape → Prop
  | prop : Code Q 0 {.srt .prop} propShape
  | type (m : ℕ) : Code Q (m + 1) {.srt (.type m)} (Q m)
  | piProp {n : ℕ} {d : Sk} {S₂ : Sk → Shape} : d.IsProd → .mark ∈ d.domOf →
      (∀ e, Code Q n (d.codOf e) (S₂ e)) → Code Q n d (piShape proofShape S₂)
  | piType {i j : ℕ} {d : Sk} {S₁ : Shape} {S₂ : Sk → Shape} : d.IsProd →
      Code Q i d.domOf S₁ → (∀ e x, S₁ e x → Code Q j (d.codOf e) (S₂ e)) →
      Code Q (max i j) d (piShape S₁ S₂)

/-- The shape of the universe `Type m`, given the shapes `Q` of the lower ones: a type has a code
in `Type m`, and its value assigns a candidate to each element of the shape of that code. -/
private def univShape (Q : ℕ → Shape) (m : ℕ) : Shape := fun d X =>
  ∃ S, Code Q m d S ∧ X = Val.lam S (Val.app X) ∧
    ∀ e x, S e x → ∃ P, IsCand P ∧ Val.app X e x = Val.enc P

private theorem not_isProd_srt (s : Srt) : ¬Sk.IsProd {.srt s} := by
  intro h
  rcases h _ rfl with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

private theorem piShape_congr {S₁ : Shape} {S₂ S₂' : Sk → Shape}
    (h : ∀ e x, S₁ e x → S₂ e = S₂' e) : piShape S₁ S₂ = piShape S₁ S₂' := by
  funext f φ
  refine propext (and_congr_left' ⟨fun h' e x hx => ?_, fun h' e x hx => ?_⟩)
  · rw [← h e x hx]; exact h' e x hx
  · rw [h e x hx]; exact h' e x hx

namespace Code

private theorem mark_notMem {Q : ℕ → Shape} {n : ℕ} {d : Sk} {S : Shape} (h : Code Q n d S) :
    .mark ∉ d := by
  have hd : ∀ d : Sk, d.IsProd → .mark ∉ d := fun d hd h => by
    rcases hd _ h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  cases h with
  | prop => exact fun h => by cases h
  | type => exact fun h => by cases h
  | piProp h => exact hd _ h
  | piType h => exact hd _ h

/-- A code determines the shape of its elements. -/
private theorem unique {Q : ℕ → Shape} {n n' : ℕ} {d : Sk} {S S' : Shape} (h : Code Q n d S)
    (h' : Code Q n' d S') : S = S' := by
  induction h generalizing n' S' with
  | prop =>
    generalize e : ({.srt .prop} : Sk) = d at h'
    cases h' with
    | prop => rfl
    | type m => cases Set.singleton_injective e
    | piProp h => exact (not_isProd_srt _ (e ▸ h)).elim
    | piType h => exact (not_isProd_srt _ (e ▸ h)).elim
  | type m =>
    generalize e : ({.srt (.type m)} : Sk) = d at h'
    cases h' with
    | prop => cases Set.singleton_injective e
    | type m => cases Set.singleton_injective e; rfl
    | piProp h => exact (not_isProd_srt _ (e ▸ h)).elim
    | piType h => exact (not_isProd_srt _ (e ▸ h)).elim
  | piProp hd hp _ ih =>
    cases h' with
    | prop => exact (not_isProd_srt _ hd).elim
    | type m => exact (not_isProd_srt _ hd).elim
    | piProp _ _ h => exact piShape_congr fun e x _ => ih e (h e)
    | piType _ h => exact (h.mark_notMem hp).elim
  | piType hd h₁ _ ih₁ ih₂ =>
    cases h' with
    | prop => exact (not_isProd_srt _ hd).elim
    | type m => exact (not_isProd_srt _ hd).elim
    | piProp _ hp _ => exact (h₁.mark_notMem hp).elim
    | piType _ h₁' h₂ =>
      cases ih₁ h₁'
      exact piShape_congr fun e x hx => ih₂ e x hx (h₂ e x hx)

private theorem congr {Q Q' : ℕ → Shape} {n : ℕ} {d : Sk} {S : Shape} (h : Code Q n d S)
    (hQ : ∀ m < n, Q m = Q' m) : Code Q' n d S := by
  induction h with
  | prop => exact .prop
  | type m => rw [hQ m (Nat.lt_succ_self m)]; exact .type m
  | piProp hd hp _ ih => exact .piProp hd hp fun e => ih e hQ
  | piType hd _ _ ih₁ ih₂ =>
    exact .piType hd (ih₁ fun m hm => hQ m (by omega)) fun e x hx =>
      ih₂ e x hx fun m hm => hQ m (by omega)

end Code

/-- Finite stages of the shapes of the universes: stage `k` has those of `Type m` for `m < k`. -/
private noncomputable def preUniv : ℕ → ℕ → Shape
  | 0 => fun _ _ _ => False
  | k + 1 => fun m => if m < k then preUniv k m else univShape (preUniv k) m

/-- The shapes of the predicative universes. -/
private noncomputable def univ (m : ℕ) : Shape := preUniv (m + 1) m

private theorem preUniv_eq {k m : ℕ} (h : m < k) : preUniv k m = univ m := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hm : m < k
    · rw [← ih hm]
      exact ite_eq_left hm
    · obtain rfl : m = k := by omega
      rfl

private theorem univ_eq (m : ℕ) : univ m = univShape univ m := by
  have h : univ m = univShape (preUniv m) m := ite_eq_right (Nat.lt_irrefl m)
  rw [h]
  funext d X
  refine propext ⟨fun ⟨S, hS, h⟩ => ⟨S, hS.congr fun k hk => preUniv_eq hk, h⟩,
    fun ⟨S, hS, h⟩ => ⟨S, hS.congr fun k hk => (preUniv_eq hk).symm, h⟩⟩

/-! ### Smallness -/

private theorem isSmall_proofShape : proofShape.IsSmall := by
  have h : {p : Sk × Val | proofShape p.1 p.2} ⊆ Set.range fun e : Sk => (e, (∅ : Val)) := by
    rintro ⟨e, x⟩ h
    exact ⟨e, by rw [show x = ∅ from h]⟩
  exact small_subset h

private theorem isSmall_propShape : propShape.IsSmall := by
  have h : {p : Sk × Val | propShape p.1 p.2} ⊆
      Set.range fun q : Sk × Set Tm => (q.1, Val.enc q.2) := by
    rintro ⟨e, x⟩ ⟨_, P, _, h⟩
    exact ⟨(e, P), by rw [show x = Val.enc P from h]⟩
  exact small_subset h

private theorem isSmall_piShape {S₁ : Shape} {S₂ : Sk → Shape} (h₁ : S₁.IsSmall)
    (h₂ : ∀ e x, S₁ e x → (S₂ e).IsSmall) : (piShape S₁ S₂).IsSmall := by
  let T := {p : Sk × Val | S₁ p.1 p.2}
  have : Small.{0} T := h₁
  have (p : T) : Small.{0} {y | ∃ e, S₂ p.1.1 e y} := by
    have := h₂ p.1.1 p.1.2 p.2
    have h : {y | ∃ e, S₂ p.1.1 e y} = Prod.snd '' {q : Sk × Val | S₂ p.1.1 q.1 q.2} := by
      ext y
      simp
    rw [h]
    unfold Shape.IsSmall at this
    infer_instance
  refine small_of_injective (β := Sk × ∀ p : T, {y | ∃ e, S₂ p.1.1 e y})
    (f := fun q => (q.1.1, fun p => ⟨Val.app q.1.2 p.1.1 p.1.2, _, q.2.1 _ _ p.2⟩)) ?_
  rintro ⟨⟨f, φ⟩, h⟩ ⟨⟨f', φ'⟩, h'⟩ e
  obtain ⟨hf, e⟩ := Prod.mk.inj e
  have hφ : φ = φ' := by
    rw [show φ = _ from h.2, show φ' = _ from h'.2]
    exact Val.lam_congr fun e' x hx => congrArg Subtype.val (congrFun e ⟨(e', x), hx⟩)
  exact Subtype.ext (Prod.ext hf hφ)

private theorem Code.isSmall {Q : ℕ → Shape} {n : ℕ} {d : Sk} {S : Shape} (h : Code Q n d S)
    (hQ : ∀ m < n, (Q m).IsSmall) : S.IsSmall := by
  induction h with
  | prop => exact isSmall_propShape
  | type m => exact hQ m (Nat.lt_succ_self m)
  | piProp _ _ _ ih => exact isSmall_piShape isSmall_proofShape fun e _ _ => ih e hQ
  | piType _ _ _ ih₁ ih₂ =>
    exact isSmall_piShape (ih₁ fun m hm => hQ m (by omega)) fun e x hx =>
      ih₂ e x hx fun m hm => hQ m (by omega)

/-- The shapes of the universes are small, since a code determines the shape of its elements. -/
private theorem isSmall_univ (m : ℕ) : (univ m).IsSmall := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have (d : Sk) : Small.{0} {X | univ m d X} := by
      by_cases h : ∃ S, Code univ m d S
      · obtain ⟨S, hS⟩ := h
        have hs : Small.{0} {p : Sk × Val | S p.1 p.2} := hS.isSmall ih
        have hX : ∀ X, univ m d X → X = Val.lam S (Val.app X) ∧
            ∀ e x, S e x → ∃ P, IsCand P ∧ Val.app X e x = Val.enc P := by
          intro X hX
          rw [univ_eq] at hX
          obtain ⟨S', hS', h⟩ := hX
          rwa [hS.unique hS']
        refine small_of_injective (β := {p : Sk × Val | S p.1 p.2} → Set Tm)
          (f := fun X p => Val.dec (Val.app X.1 p.1.1 p.1.2)) ?_
        rintro ⟨X, h⟩ ⟨X', h'⟩ e
        refine Subtype.ext ?_
        change X = X'
        rw [(hX X h).1, (hX X' h').1]
        refine Val.lam_congr fun e' x hx => ?_
        obtain ⟨P, -, hP⟩ := (hX X h).2 e' x hx
        obtain ⟨P', -, hP'⟩ := (hX X' h').2 e' x hx
        have := congrFun e ⟨(e', x), hx⟩
        simp only [hP, hP', Val.dec_enc] at this
        rw [hP, hP', this]
      · have : {X | univ m d X} = ∅ := by
          ext X
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hX
          rw [univ_eq] at hX
          obtain ⟨S, hS, -⟩ := hX
          exact h ⟨S, hS⟩
        rw [this]
        infer_instance
    have h : {p : Sk × Val | univ m p.1 p.2} ⊆ ⋃ d : Sk, Prod.mk d '' {X | univ m d X} := by
      rintro ⟨d, X⟩ h
      exact Set.mem_iUnion.2 ⟨d, X, h, rfl⟩
    exact small_subset h

private theorem Code.isSmall_of_univ {n : ℕ} {d : Sk} {S : Shape} (h : Code univ n d S) :
    S.IsSmall :=
  h.isSmall fun m _ => isSmall_univ m

/-! ### Inhabitants -/

/-- A family of candidates over the shape of a code is the value of a type with that code. -/
private theorem Code.univ_lam {n : ℕ} {d : Sk} {S : Shape} (h : Code univ n d S)
    {F : Sk → Val → Set Tm} (hF : ∀ e x, S e x → IsCand (F e x)) :
    univ n d (Val.lam S fun e x => Val.enc (F e x)) := by
  rw [univ_eq]
  refine ⟨S, h, (Val.lam_eta h.isSmall_of_univ _).symm, fun e x hx => ⟨F e x, hF e x hx, ?_⟩⟩
  rw [Val.app_lam h.isSmall_of_univ _ hx]

private theorem exists_piShape_inh {d : Sk} {S₁ : Shape} {S₂ : Sk → Shape} (h₁ : S₁.IsSmall)
    (h₂ : ∀ e x, S₁ e x → ∃ y, S₂ e (d.codOf e).inh y) : ∃ φ, piShape S₁ S₂ d.inh φ := by
  choose! y hy using h₂
  refine ⟨Val.lam S₁ y, fun e x hx => ?_, (Val.lam_eta h₁ y).symm⟩
  rw [Val.app_lam h₁ y hx, Sk.app_inh]
  exact hy e x hx

/-- The canonical inhabitant of a code is the skeleton of an element of its shape. -/
private theorem Code.exists_inh {n : ℕ} {d : Sk} {S : Shape} (h : Code univ n d S) :
    ∃ x, S d.inh x := by
  induction h with
  | prop => exact ⟨_, Sk.mark_mem_inh_prop, snSet, isCand_snSet, rfl⟩
  | type m =>
    obtain ⟨s, S, hs, h⟩ : ∃ s S, .type m = Srt.succ s ∧ Code univ m {.srt s} S := by
      cases m with
      | zero => exact ⟨.prop, _, rfl, .prop⟩
      | succ m => exact ⟨.type m, _, rfl, .type m⟩
    rw [hs, Sk.inh_srt_succ]
    exact ⟨_, h.univ_lam (F := fun _ _ => snSet) fun _ _ _ => isCand_snSet⟩
  | piProp _ _ _ ih => exact exists_piShape_inh isSmall_proofShape fun e _ _ => ih e
  | piType _ h₁ _ _ ih₂ => exact exists_piShape_inh h₁.isSmall_of_univ ih₂

/-! ### The shape of a code -/

/-- The shape of a code: that of a proposition if the code is marked, and else the shape that
the code has as the code of a type. -/
private def shapeOf (d : Sk) : Shape :=
  fun e x => (.mark ∈ d ∧ x = ∅) ∨ ∃ n S, Code univ n d S ∧ S e x

private theorem shapeOf_of_mark {d : Sk} (h : .mark ∈ d) : shapeOf d = proofShape := by
  funext e x
  refine propext ⟨?_, fun hx => .inl ⟨h, hx⟩⟩
  rintro (⟨-, hx⟩ | ⟨n, S, hS, -⟩)
  · exact hx
  · exact (hS.mark_notMem h).elim

private theorem Code.shapeOf_eq {n : ℕ} {d : Sk} {S : Shape} (h : Code univ n d S) :
    shapeOf d = S := by
  funext e x
  refine propext ⟨?_, fun hx => .inr ⟨n, S, h, hx⟩⟩
  rintro (⟨hp, -⟩ | ⟨n, S', hS, hx⟩)
  · exact (h.mark_notMem hp).elim
  · rwa [h.unique hS]

private theorem shapeOf_srt_prop : shapeOf {.srt .prop} = propShape := Code.prop.shapeOf_eq

private theorem shapeOf_srt_type (m : ℕ) : shapeOf {.srt (.type m)} = univ m :=
  (Code.type m).shapeOf_eq

/-!
## Values of terms

This section defines the value of a raw term (`Tm.val`) and the candidate that a type assigns to
each of its elements (`realizers`), proves that values commute with shifting and substitution, and
computes the shape and the candidates of a product from those of its domain and codomain.
-/

/-- The skeletons of an assignment. -/
private def skOf (ρ : ℕ → Sk × Val) : ℕ → Sk := fun i => (ρ i).1

open Classical in
/-- The candidate that the type with code `d` and value `X` assigns to its element with skeleton
`e` and value `x`. A proposition assigns the same candidate to all its proofs. -/
private noncomputable def realizers (d : Sk) (X : Val) (e : Sk) (x : Val) : Set Tm :=
  if .mark ∈ d then X.dec else (X.app e x).dec

/-- The candidate of the element with skeleton `f` and value `φ` of the product whose domain has
code `d₁` and value `X`, and whose codomain has code `d₂ e` and value `Y e x` at `(e, x)`: the
terms that send realizers of an argument to realizers of the value at that argument. -/
private def piRealizers (d₁ : Sk) (X : Val) (d₂ : Sk → Sk) (Y : Sk → Val → Val) (f : Sk)
    (φ : Val) : Set Tm :=
  {t | ∀ e x, shapeOf d₁ e x → ∀ u ∈ realizers d₁ X e x,
    Tm.app t u ∈ realizers (d₂ e) (Y e x) (Sk.app f e) (Val.app φ e x)}

open Classical in
/-- The value of a product: one candidate for a proposition, and a family of candidates for a type
of a universe. -/
private noncomputable def piVal (d₁ : Sk) (X : Val) (d₂ : Sk → Sk) (Y : Sk → Val → Val) : Val :=
  if .mark ∈ Sk.pi d₁ d₂ then Val.enc (piRealizers d₁ X d₂ Y ∅ ∅)
  else Val.lam (shapeOf (Sk.pi d₁ d₂)) fun f φ => Val.enc (piRealizers d₁ X d₂ Y f φ)

/-- The value of a raw term under an assignment of skeletons and values to its variables. -/
private noncomputable def Tm.val : Tm → (ℕ → Sk × Val) → Val
  | .var i, ρ => (ρ i).2
  | .srt s, _ => Val.lam (shapeOf {.srt s}) fun _ _ => Val.enc snSet
  | .app f a, ρ => Val.app (f.val ρ) (a.sk (skOf ρ)) (a.val ρ)
  | .lam A b, ρ => Val.lam (shapeOf (A.sk (skOf ρ))) fun e x => b.val (scons (e, x) ρ)
  | .pi A B, ρ => piVal (A.sk (skOf ρ)) (A.val ρ) (fun e => B.sk (scons e (skOf ρ)))
      fun e x => B.val (scons (e, x) ρ)

private theorem skOf_scons (e : Sk) (x : Val) (ρ : ℕ → Sk × Val) :
    skOf (scons (e, x) ρ) = scons e (skOf ρ) := by
  funext i
  cases i <;> rfl

private theorem skOf_liftEnv (d c : ℕ) (ρ : ℕ → Sk × Val) :
    skOf (liftEnv d c ρ) = liftEnv d c (skOf ρ) := by
  funext i
  by_cases h : i < c <;> simp [skOf, liftEnv, h]

private theorem skOf_substEnv (k : ℕ) (a : Sk × Val) (ρ : ℕ → Sk × Val) :
    skOf (substEnv k a ρ) = substEnv k a.1 (skOf ρ) := by
  funext i
  rcases Nat.lt_trichotomy i k with h | rfl | h
  · simp [skOf, substEnv, h]
  · simp [skOf, substEnv]
  · simp [skOf, substEnv, show ¬i < k by omega, show i ≠ k by omega]

private theorem Tm.val_lift (t : Tm) (d : ℕ) : ∀ (c : ℕ) (ρ : ℕ → Sk × Val),
    (lift d c t).val ρ = t.val (liftEnv d c ρ) := by
  induction t with
  | var i => intro c ρ; by_cases h : i < c <;> simp [lift, Tm.val, liftEnv, h]
  | srt s => intro c ρ; rfl
  | app f a ihf iha => intro c ρ; simp only [lift, Tm.val, ihf, iha, Tm.sk_lift, skOf_liftEnv]
  | lam A b _ ihb =>
    intro c ρ; simp only [lift, Tm.val, ihb, Tm.sk_lift, skOf_liftEnv, scons_liftEnv]
  | pi A B ihA ihB =>
    intro c ρ; simp only [lift, Tm.val, ihA, ihB, Tm.sk_lift, skOf_liftEnv, scons_liftEnv]

/-- The skeleton and the value of a raw term. -/
private noncomputable def Tm.both (t : Tm) (ρ : ℕ → Sk × Val) : Sk × Val := (t.sk (skOf ρ), t.val ρ)

private theorem Tm.val_subst (t u : Tm) : ∀ (k : ℕ) (ρ : ℕ → Sk × Val),
    (subst k u t).val ρ = t.val (substEnv k (u.both fun i => ρ (i + k)) ρ) := by
  induction t with
  | var i =>
    intro k ρ
    rcases Nat.lt_trichotomy i k with h | rfl | h
    · simp [subst, Tm.val, substEnv, h]
    · simp [subst, Tm.val, substEnv, Tm.val_lift, liftEnv_zero, Tm.both]
    · simp [subst, Tm.val, substEnv, show ¬i < k by omega, show i ≠ k by omega]
  | srt s => intro k ρ; rfl
  | app f a ihf iha =>
    intro k ρ; simp only [subst, Tm.val, ihf, iha, Tm.sk_subst, skOf_substEnv]; rfl
  | lam A b _ ihb =>
    intro k ρ
    simp only [subst, Tm.val, ihb, Tm.sk_subst, skOf_substEnv, scons_substEnv]; rfl
  | pi A B ihA ihB =>
    intro k ρ
    simp only [subst, Tm.val, ihA, ihB, Tm.sk_subst, skOf_substEnv, scons_substEnv]; rfl

private theorem Tm.val_subst_zero (t u : Tm) (ρ : ℕ → Sk × Val) :
    (subst 0 u t).val ρ = t.val (scons (u.sk (skOf ρ), u.val ρ) ρ) := by
  rw [t.val_subst, substEnv_zero]; rfl

private theorem Tm.sk_subst_zero (t u : Tm) (σ : ℕ → Sk) :
    (subst 0 u t).sk σ = t.sk (scons (u.sk σ) σ) := by
  rw [t.sk_subst, substEnv_zero]; rfl

/-! ### Types -/

private theorem isSmall_shapeOf (d : Sk) : (shapeOf d).IsSmall := by
  by_cases hp : .mark ∈ d
  · rw [shapeOf_of_mark hp]; exact isSmall_proofShape
  · by_cases h : ∃ n S, Code univ n d S
    · obtain ⟨n, S, h⟩ := h
      rw [h.shapeOf_eq]; exact h.isSmall_of_univ
    · have hs : {p : Sk × Val | shapeOf d p.1 p.2} ⊆ (∅ : Set (Sk × Val)) := by
        rintro p (⟨h', -⟩ | ⟨n, S, hS, -⟩)
        · exact (hp h').elim
        · exact (h ⟨n, S, hS⟩).elim
      exact small_subset hs

/-- An element of the shape of a sort `s` is a proposition, given by a candidate, if `s` is `Prop`,
and otherwise a type with a code, given by a family of candidates. -/
private theorem type_cases {s : Srt} {d : Sk} {X : Val} (h : shapeOf {.srt s} d X) :
    (s = .prop ∧ .mark ∈ d ∧ ∃ P, IsCand P ∧ X = Val.enc P) ∨
    ∃ m, s = .type m ∧ Code univ m d (shapeOf d) ∧
      ∀ e x, shapeOf d e x → ∃ P, IsCand P ∧ Val.app X e x = Val.enc P := by
  cases s with
  | prop => rw [shapeOf_srt_prop] at h; exact .inl ⟨rfl, h⟩
  | type m =>
    rw [shapeOf_srt_type, univ_eq] at h
    obtain ⟨S, hS, _, h⟩ := h
    exact .inr ⟨m, rfl, by rwa [hS.shapeOf_eq], by rwa [hS.shapeOf_eq]⟩

private theorem exists_shapeOf_inh {s : Srt} {d : Sk} {X : Val} (h : shapeOf {.srt s} d X) :
    ∃ x, shapeOf d d.inh x := by
  rcases type_cases h with ⟨-, hp, -⟩ | ⟨m, -, hC, -⟩
  · exact ⟨∅, .inl ⟨hp, rfl⟩⟩
  · exact hC.exists_inh

private theorem isCand_realizers {s : Srt} {d : Sk} {X : Val} (h : shapeOf {.srt s} d X)
    {e : Sk} {x : Val} (hx : shapeOf d e x) : IsCand (realizers d X e x) := by
  rcases type_cases h with ⟨-, hp, P, hP, rfl⟩ | ⟨m, -, hC, hX⟩
  · rwa [realizers, ite_eq_left hp, Val.dec_enc]
  · obtain ⟨P, hP, e⟩ := hX e x hx
    rwa [realizers, ite_eq_right hC.mark_notMem, e, Val.dec_enc]

private theorem realizers_srt {s : Srt} {d : Sk} {X : Val} (h : shapeOf {.srt s} d X)
    (ρ : ℕ → Sk × Val) : realizers {.srt s} ((Tm.srt s).val ρ) d X = snSet := by
  rw [realizers, ite_eq_right (by simp), Tm.val, Val.app_lam (isSmall_shapeOf _) _ h, Val.dec_enc]

/-! ### Products -/

section Product

variable {d₁ : Sk} {X : Val} {F : Sk → Sk} {Y : Sk → Val → Val} {s₁ s₂ s₃ : Srt}

/-- A product is marked exactly when its codomain is a proposition. -/
private theorem mark_mem_pi_iff (hA : shapeOf {.srt s₁} d₁ X)
    (hB : ∀ e x, shapeOf d₁ e x → shapeOf {.srt s₂} (F e) (Y e x)) :
    .mark ∈ Sk.pi d₁ F ↔ s₂ = .prop := by
  obtain ⟨x, hx⟩ := exists_shapeOf_inh hA
  rw [Sk.mark_mem_pi]
  rcases type_cases (hB _ x hx) with ⟨rfl, hp, -⟩ | ⟨m, rfl, hC, -⟩
  · exact iff_of_true hp rfl
  · exact iff_of_false hC.mark_notMem fun h => by cases h

/-- The product of types is a type of the universe that the product rule names. -/
private theorem code_pi (hF : Sk.Cont F) (hA : shapeOf {.srt s₁} d₁ X)
    (hB : ∀ e x, shapeOf d₁ e x → shapeOf {.srt s₂} (F e) (Y e x)) (hr : Rl s₁ s₂ s₃)
    (hs : s₂ ≠ .prop) :
    ∃ n, s₃ = .type n ∧
      Code univ n (Sk.pi d₁ F) (piShape (shapeOf d₁) fun e => shapeOf (F e)) := by
  have hp : .mark ∉ Sk.pi d₁ F := fun h => hs ((mark_mem_pi_iff hA hB).1 h)
  have hprod : (Sk.pi d₁ F).IsProd := Sk.isProd_pi fun h => hp (Sk.mark_mem_pi.2 h)
  have hC : ∀ j, s₂ = .type j → ∀ e x, shapeOf d₁ e x →
      Code univ j ((Sk.pi d₁ F).codOf e) (shapeOf (F e)) := by
    rintro j rfl e x hx
    rw [Sk.codOf_pi d₁ hF]
    rcases type_cases (hB e x hx) with ⟨h, -⟩ | ⟨m, h, hC, -⟩
    · cases h
    · cases h; exact hC
  cases hr with
  | prop => exact (hs rfl).elim
  | type i j =>
    refine ⟨_, rfl, .piType hprod ?_ (hC j rfl)⟩
    rw [Sk.domOf_pi]
    rcases type_cases hA with ⟨h, -⟩ | ⟨m, h, hC, -⟩
    · cases h
    · cases h; exact hC
  | propType j =>
    rcases type_cases hA with ⟨-, h, -⟩ | ⟨m, h, -⟩
    · refine ⟨j, rfl, ?_⟩
      rw [shapeOf_of_mark h] at hC ⊢
      exact .piProp hprod (by rwa [Sk.domOf_pi]) fun e => hC j rfl e ∅ rfl
    · cases h

/-- The shape of a product. -/
private theorem shapeOf_pi (hF : Sk.Cont F) (hA : shapeOf {.srt s₁} d₁ X)
    (hB : ∀ e x, shapeOf d₁ e x → shapeOf {.srt s₂} (F e) (Y e x)) (hr : Rl s₁ s₂ s₃) :
    shapeOf (Sk.pi d₁ F) = piShape (shapeOf d₁) fun e => shapeOf (F e) := by
  by_cases hs : s₂ = .prop
  · rw [shapeOf_of_mark ((mark_mem_pi_iff hA hB).2 hs)]
    have hp : ∀ e x, shapeOf d₁ e x → shapeOf (F e) = proofShape := by
      intro e x hx
      rcases type_cases (hB e x hx) with ⟨-, hp, -⟩ | ⟨m, h, -⟩
      · exact shapeOf_of_mark hp
      · rw [hs] at h; cases h
    funext f φ
    refine propext ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
    · obtain rfl : φ = ∅ := h
      refine ⟨fun e x hx => ?_, ?_⟩
      · change shapeOf (F e) _ _
        rw [hp e x hx]
        exact Val.app_empty e x
      · exact (Val.lam_eq_empty fun e x _ => Val.app_empty e x).symm
    · refine h'.trans (Val.lam_eq_empty fun e x hx => ?_)
      have h : shapeOf (F e) _ _ := h e x hx
      rwa [hp e x hx] at h
  · obtain ⟨n, -, h⟩ := code_pi hF hA hB hr hs
    exact h.shapeOf_eq

private theorem isCand_piRealizers (hF : Sk.Cont F) (hA : shapeOf {.srt s₁} d₁ X)
    (hB : ∀ e x, shapeOf d₁ e x → shapeOf {.srt s₂} (F e) (Y e x)) (hr : Rl s₁ s₂ s₃)
    {f : Sk} {φ : Val} (h : shapeOf (Sk.pi d₁ F) f φ) : IsCand (piRealizers d₁ X F Y f φ) := by
  rw [shapeOf_pi hF hA hB hr] at h
  obtain ⟨x, hx⟩ := exists_shapeOf_inh hA
  have : Nonempty {p : Sk × Val // shapeOf d₁ p.1 p.2} := ⟨⟨(_, x), hx⟩⟩
  have hc := IsCand.pi (ι := {p : Sk × Val // shapeOf d₁ p.1 p.2})
    (P := fun p => realizers d₁ X p.1.1 p.1.2)
    (Q := fun p => realizers (F p.1.1) (Y p.1.1 p.1.2) (Sk.app f p.1.1) (Val.app φ p.1.1 p.1.2))
    (fun p => isCand_realizers hA p.2) (fun p => isCand_realizers (hB _ _ p.2) (h.1 _ _ p.2))
  convert hc using 1
  ext t
  exact ⟨fun ht p => ht _ _ p.2, fun ht e x hx => ht ⟨(e, x), hx⟩⟩

/-- A product is an element of the sort that the product rule names. -/
private theorem shapeOf_piVal (hF : Sk.Cont F) (hA : shapeOf {.srt s₁} d₁ X)
    (hB : ∀ e x, shapeOf d₁ e x → shapeOf {.srt s₂} (F e) (Y e x)) (hr : Rl s₁ s₂ s₃) :
    shapeOf {.srt s₃} (Sk.pi d₁ F) (piVal d₁ X F Y) := by
  by_cases hs : s₂ = .prop
  · have hp := (mark_mem_pi_iff hA hB).2 hs
    obtain rfl : s₃ = .prop := by subst hs; cases hr; rfl
    rw [shapeOf_srt_prop, piVal, ite_eq_left hp]
    exact ⟨hp, _, isCand_piRealizers hF hA hB hr (.inl ⟨hp, rfl⟩), rfl⟩
  · obtain ⟨n, rfl, h⟩ := code_pi hF hA hB hr hs
    rw [shapeOf_srt_type, piVal, ite_eq_right h.mark_notMem, h.shapeOf_eq]
    refine h.univ_lam fun f φ hf => isCand_piRealizers hF hA hB hr ?_
    rwa [h.shapeOf_eq]

private theorem realizers_piVal (hA : shapeOf {.srt s₁} d₁ X)
    (hB : ∀ e x, shapeOf d₁ e x → shapeOf {.srt s₂} (F e) (Y e x)) {f : Sk} {φ : Val}
    (h : shapeOf (Sk.pi d₁ F) f φ) :
    realizers (Sk.pi d₁ F) (piVal d₁ X F Y) f φ = piRealizers d₁ X F Y f φ := by
  by_cases hp : .mark ∈ Sk.pi d₁ F
  · rw [realizers, ite_eq_left hp, piVal, ite_eq_left hp, Val.dec_enc]
    have hs := (mark_mem_pi_iff hA hB).1 hp
    ext t
    refine forall₂_congr fun e x => forall_congr' fun hx => ?_
    rcases type_cases (hB e x hx) with ⟨-, hp, -⟩ | ⟨m, h, -⟩
    · simp only [realizers, ite_eq_left hp]
    · rw [hs] at h; cases h
  · rw [realizers, ite_eq_right hp, piVal, ite_eq_right hp, Val.app_lam (isSmall_shapeOf _) _ h,
      Val.dec_enc]

end Product

private theorem piRealizers_congr {d₁ : Sk} {X : Val} {F : Sk → Sk} {Y Y' : Sk → Val → Val}
    (h : ∀ e x, shapeOf d₁ e x → Y e x = Y' e x) (f : Sk) (φ : Val) :
    piRealizers d₁ X F Y f φ = piRealizers d₁ X F Y' f φ := by
  ext t
  refine forall₂_congr fun e x => forall_congr' fun hx => ?_
  rw [h e x hx]

private theorem piVal_congr {d₁ : Sk} {X : Val} {F : Sk → Sk} {Y Y' : Sk → Val → Val}
    (h : ∀ e x, shapeOf d₁ e x → Y e x = Y' e x) : piVal d₁ X F Y = piVal d₁ X F Y' := by
  simp only [piVal, piRealizers_congr h]

/-! ## Typing with derivations of the types -/

/-- Typing with derivations of the types: an abstraction and an application come with derivations
that the domain and the codomain of the product are typed by sorts, and a conversion with
derivations for both types. Contexts are not required to be well formed. -/
private inductive FullTyping : List Tm → Tm → Tm → Prop
  | srt {Γ : List Tm} {s s' : Srt} : Ax s s' → FullTyping Γ (.srt s) (.srt s')
  | var {Γ : List Tm} {i : Nat} {A : Tm} : Γ[i]? = some A →
      FullTyping Γ (.var i) (lift (i + 1) 0 A)
  | pi {Γ : List Tm} {A B : Tm} {s₁ s₂ s₃ : Srt} : FullTyping Γ A (.srt s₁) →
      FullTyping (A :: Γ) B (.srt s₂) → Rl s₁ s₂ s₃ → FullTyping Γ (.pi A B) (.srt s₃)
  | lam {Γ : List Tm} {A B b : Tm} {s₁ s₂ s₃ : Srt} : FullTyping Γ A (.srt s₁) →
      FullTyping (A :: Γ) B (.srt s₂) → Rl s₁ s₂ s₃ → FullTyping (A :: Γ) b B →
      FullTyping Γ (.lam A b) (.pi A B)
  | app {Γ : List Tm} {f a A B : Tm} {s₁ s₂ s₃ : Srt} : FullTyping Γ A (.srt s₁) →
      FullTyping (A :: Γ) B (.srt s₂) → Rl s₁ s₂ s₃ → FullTyping Γ f (.pi A B) → FullTyping Γ a A →
      FullTyping Γ (.app f a) (subst 0 a B)
  | conv {Γ : List Tm} {t A B : Tm} {s s' : Srt} : FullTyping Γ t A → FullTyping Γ A (.srt s) →
      FullTyping Γ B (.srt s') → Conv A B → FullTyping Γ t B

namespace FullTyping

/-- Forgetting the derivations of the types. -/
private theorem typing {Γ : List Tm} {t T : Tm} (h : FullTyping Γ t T) (hΓ : Wf Γ) :
    Typing Γ t T := by
  induction h with
  | srt h => exact .srt hΓ h
  | var h => exact .var hΓ h
  | pi _ _ hr ihA ihB => exact .pi (ihA hΓ) (ihB (.cons hΓ (ihA hΓ))) hr
  | lam _ _ hr _ ihA ihB ihb =>
    have hΓ' := Wf.cons hΓ (ihA hΓ)
    exact .lam (.pi (ihA hΓ) (ihB hΓ') hr) (ihb hΓ')
  | app _ _ _ _ _ _ _ ihf iha => exact .app (ihf hΓ) (iha hΓ)
  | conv _ _ _ hc iht _ ihB => exact .conv (iht hΓ) (ihB hΓ) hc

/-- Weakening at depth `k`, stated through the types of the variables. -/
private theorem weaken_aux {Γ : List Tm} {t T : Tm} (h : FullTyping Γ t T) :
    ∀ {k : Nat} {Γ' : List Tm},
    (∀ i A, Γ[i]? = some A → ∃ A', Γ'[if i < k then i else i + 1]? = some A' ∧
      lift ((if i < k then i else i + 1) + 1) 0 A' = lift 1 k (lift (i + 1) 0 A)) →
    FullTyping Γ' (lift 1 k t) (lift 1 k T) := by
  have hcons : ∀ {Γ Γ' : List Tm} {k : Nat} (B : Tm),
      (∀ i A, Γ[i]? = some A → ∃ A', Γ'[if i < k then i else i + 1]? = some A' ∧
        lift ((if i < k then i else i + 1) + 1) 0 A' = lift 1 k (lift (i + 1) 0 A)) →
      ∀ i A, (B :: Γ)[i]? = some A →
        ∃ A', (lift 1 k B :: Γ')[if i < k + 1 then i else i + 1]? = some A' ∧
        lift ((if i < k + 1 then i else i + 1) + 1) 0 A' = lift 1 (k + 1) (lift (i + 1) 0 A) := by
    intro Γ Γ' k B hI i A hA
    cases i with
    | zero =>
      obtain rfl : B = A := by simpa using hA
      exact ⟨lift 1 k B, by simp, by simpa using lift_lift_comm 1 1 B (Nat.zero_le k)⟩
    | succ i =>
      obtain ⟨A', hA', e⟩ := hI i A (by simpa using hA)
      have hj : (if i + 1 < k + 1 then i + 1 else i + 1 + 1) =
          (if i < k then i else i + 1) + 1 := by
        split <;> split <;> omega
      refine ⟨A', by rw [hj]; simpa using hA', ?_⟩
      rw [hj, ← lift_lift _ 1 A' (Nat.le_refl 0) (Nat.zero_le _), e,
        lift_lift_comm 1 1 _ (Nat.zero_le k),
        lift_lift _ 1 A (Nat.le_refl 0) (Nat.zero_le _)]
  induction h with
  | srt h => intro k Γ' _; exact .srt h
  | @var Γ i A h =>
    intro k Γ' hI
    obtain ⟨A', hA', e⟩ := hI i A h
    rw [← e, lift_var]
    exact .var hA'
  | pi _ _ hr ihA ihB => intro k Γ' hI; exact .pi (ihA hI) (ihB (hcons _ hI)) hr
  | lam _ _ hr _ ihA ihB ihb =>
    intro k Γ' hI
    exact .lam (ihA hI) (ihB (hcons _ hI)) hr (ihb (hcons _ hI))
  | app _ _ hr _ _ ihA ihB ihf iha =>
    intro k Γ' hI
    rw [lift_subst_ge 1 _ _ (Nat.zero_le k), Nat.sub_zero]
    exact .app (ihA hI) (ihB (hcons _ hI)) hr (ihf hI) (iha hI)
  | conv _ _ _ hc iht ihA ihB =>
    intro k Γ' hI
    exact .conv (iht hI) (ihA hI) (ihB hI) (hc.lift 1 k)

/-- Weakening by one variable. -/
private theorem weaken {Γ : List Tm} {t T : Tm} (h : FullTyping Γ t T) (U : Tm) :
    FullTyping (U :: Γ) (lift 1 0 t) (lift 1 0 T) :=
  h.weaken_aux fun i A hA => ⟨A, by simpa using hA, by
    simpa using (lift_lift (i + 1) 1 A (Nat.le_refl 0) (Nat.zero_le _)).symm⟩

/-- Substitution at depth `k`, stated through the types of the variables. -/
private theorem subst_aux {Γ : List Tm} {t T : Tm} (h : FullTyping Γ t T) {u : Tm} :
    ∀ {k : Nat} {Γ' : List Tm}, (∀ i A, Γ[i]? = some A →
      FullTyping Γ' (subst k u (.var i)) (subst k u (lift (i + 1) 0 A))) →
    FullTyping Γ' (subst k u t) (subst k u T) := by
  have hcons : ∀ {Γ Γ' : List Tm} {k : Nat} (B : Tm),
      (∀ i A, Γ[i]? = some A →
        FullTyping Γ' (subst k u (.var i)) (subst k u (lift (i + 1) 0 A))) →
      ∀ i A, (B :: Γ)[i]? = some A → FullTyping (subst k u B :: Γ')
        (subst (k + 1) u (.var i)) (subst (k + 1) u (lift (i + 1) 0 A)) := by
    intro Γ Γ' k B hS i A hA
    cases i with
    | zero =>
      obtain rfl : B = A := by simpa using hA
      rw [subst_var_lt u (Nat.succ_pos k), ← lift_subst_le 1 u B (Nat.zero_le k)]
      exact .var (by simp)
    | succ i =>
      have h := (hS i A (by simpa using hA)).weaken (subst k u B)
      rwa [lift_subst_le 1 u _ (Nat.zero_le k), lift_subst_le 1 u _ (Nat.zero_le k), lift_var,
        ite_eq_right (Nat.not_lt_zero i), lift_lift _ 1 A (Nat.le_refl 0) (Nat.zero_le _)] at h
  induction h with
  | srt h => intro k Γ' _; exact .srt h
  | var h => intro k Γ' hS; exact hS _ _ h
  | pi _ _ hr ihA ihB => intro k Γ' hS; exact .pi (ihA hS) (ihB (hcons _ hS)) hr
  | lam _ _ hr _ ihA ihB ihb =>
    intro k Γ' hS
    exact .lam (ihA hS) (ihB (hcons _ hS)) hr (ihb (hcons _ hS))
  | app _ _ hr _ _ ihA ihB ihf iha =>
    intro k Γ' hS
    rw [subst_subst_zero]
    exact .app (ihA hS) (ihB (hcons _ hS)) hr (ihf hS) (iha hS)
  | conv _ _ _ hc iht ihA ihB =>
    intro k Γ' hS
    exact .conv (iht hS) (ihA hS) (ihB hS) (hc.subst k u)

/-- Substitution for the variable `0`. -/
private theorem substitution {Γ : List Tm} {A a t T : Tm} (h : FullTyping (A :: Γ) t T)
    (ha : FullTyping Γ a A) : FullTyping Γ (subst 0 a t) (subst 0 a T) := by
  refine h.subst_aux fun i B hB => ?_
  cases i with
  | zero =>
    obtain rfl : A = B := by simpa using hB
    rwa [subst_var_eq, lift_zero, subst_lift 0 a (d := 0) A (Nat.le_refl 0) (Nat.le_refl 0),
      lift_zero]
  | succ i =>
    rw [subst_var_gt a (Nat.succ_pos i),
      subst_lift 0 a (d := i + 1) B (Nat.le_refl 0) (Nat.zero_le _)]
    exact .var (by simpa using hB)

/-- Generation for products. -/
private theorem pi_inv {Γ : List Tm} {t T : Tm} (h : FullTyping Γ t T) {A B : Tm}
    (e : t = .pi A B) :
    ∃ s₁ s₂ s₃, FullTyping Γ A (.srt s₁) ∧ FullTyping (A :: Γ) B (.srt s₂) ∧ Rl s₁ s₂ s₃ := by
  induction h with
  | pi hA hB hr => cases e; exact ⟨_, _, _, hA, hB, hr⟩
  | conv _ _ _ _ ih => exact ih e
  | srt => cases e
  | var => cases e
  | lam => cases e
  | app => cases e

private theorem exists_typing_srt (Γ : List Tm) (s : Srt) :
    ∃ s', FullTyping Γ (.srt s) (.srt s') := by
  cases s with
  | prop => exact ⟨_, .srt .prop⟩
  | type i => exact ⟨_, .srt (.type i)⟩

/-- Every type is typed by a sort. -/
private theorem valid {Γ : List Tm} {t T : Tm} (h : FullTyping Γ t T)
    (hΓ : ∀ i A, Γ[i]? = some A → ∃ s, FullTyping Γ (lift (i + 1) 0 A) (.srt s)) :
    ∃ s, FullTyping Γ T (.srt s) := by
  cases h with
  | srt => exact exists_typing_srt _ _
  | var h => exact hΓ _ _ h
  | pi => exact exists_typing_srt _ _
  | lam hA hB hr => exact ⟨_, .pi hA hB hr⟩
  | app _ hB _ _ ha => exact ⟨_, hB.substitution ha⟩
  | conv _ _ hB => exact ⟨_, hB⟩

/-- Every typing derivation can be completed by derivations of the types. -/
private theorem of_typing {Γ : List Tm} {t T : Tm} (h : Typing Γ t T) : FullTyping Γ t T := by
  refine (Typing.rec
    (motive_1 := fun Γ _ => ∀ i A, Γ[i]? = some A → ∃ s, FullTyping Γ (lift (i + 1) 0 A) (.srt s))
    (motive_2 := fun Γ t T _ => FullTyping Γ t T ∧
      ∀ i A, Γ[i]? = some A → ∃ s, FullTyping Γ (lift (i + 1) 0 A) (.srt s))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h).1
  · intro i A h
    simp at h
  · intro Γ A s _ _ hΓ hA i B hB
    cases i with
    | zero =>
      obtain rfl : A = B := by simpa using hB
      exact ⟨s, hA.1.weaken A⟩
    | succ i =>
      obtain ⟨s', h⟩ := hΓ i B (by simpa using hB)
      have h := h.weaken A
      rw [lift_lift _ 1 B (Nat.le_refl 0) (Nat.zero_le _)] at h
      exact ⟨s', h⟩
  · exact fun _ h hΓ => ⟨.srt h, hΓ⟩
  · exact fun _ h hΓ => ⟨.var h, hΓ⟩
  · exact fun _ _ hr hA hB => ⟨.pi hA.1 hB.1 hr, hA.2⟩
  · intro Γ A B b s _ _ hP hb
    obtain ⟨_, _, _, hA, hB, hr⟩ := hP.1.pi_inv rfl
    exact ⟨.lam hA hB hr hb.1, hP.2⟩
  · intro Γ f a A B _ _ hf ha
    obtain ⟨_, hP⟩ := hf.1.valid hf.2
    obtain ⟨_, _, _, hA, hB, hr⟩ := hP.pi_inv rfl
    exact ⟨.app hA hB hr hf.1 ha.1, hf.2⟩
  · intro Γ t A B s _ _ hc ht hB
    obtain ⟨_, hA⟩ := ht.1.valid ht.2
    exact ⟨.conv ht.1 hA hB.1 hc, ht.2⟩

end FullTyping

/-! ## Soundness of the interpretation -/

/-- An assignment is valid for a context if each variable has the shape that its type determines. -/
private def Valid : List Tm → (ℕ → Sk × Val) → Prop
  | [], _ => True
  | A :: Γ, ρ =>
    shapeOf (A.sk (skOf fun i => ρ (i + 1))) (ρ 0).1 (ρ 0).2 ∧ Valid Γ fun i => ρ (i + 1)

private theorem Valid.cons {Γ : List Tm} {ρ : ℕ → Sk × Val} (h : Valid Γ ρ) {A : Tm} {e : Sk}
    {x : Val} (hx : shapeOf (A.sk (skOf ρ)) e x) : Valid (A :: Γ) (scons (e, x) ρ) := ⟨hx, h⟩

private theorem Valid.get {Γ : List Tm} : ∀ {ρ : ℕ → Sk × Val}, Valid Γ ρ → ∀ {i : ℕ} {A : Tm},
    Γ[i]? = some A → shapeOf ((lift (i + 1) 0 A).sk (skOf ρ)) (ρ i).1 (ρ i).2 := by
  induction Γ with
  | nil => intro ρ _ i A h; simp at h
  | cons B Γ ih =>
    intro ρ hρ i A h
    rw [Tm.sk_lift, liftEnv_zero]
    cases i with
    | zero =>
      obtain rfl : B = A := by simpa using h
      exact hρ.1
    | succ i =>
      have h := ih hρ.2 (show Γ[i]? = some A by simpa using h)
      rwa [Tm.sk_lift, liftEnv_zero] at h

/-- Under a valid assignment, a typed term has the shape that its type determines. Conversion is
immediate here, since convertible types have the same code. -/
private theorem FullTyping.shape {Γ : List Tm} {t T : Tm} (h : FullTyping Γ t T) :
    ∀ {ρ : ℕ → Sk × Val}, Valid Γ ρ → shapeOf (T.sk (skOf ρ)) (t.sk (skOf ρ)) (t.val ρ) := by
  induction h with
  | @srt Γ s s' h =>
    intro ρ _
    cases h with
    | prop =>
      change shapeOf {.srt (.type 0)} {.srt .prop} (Val.lam (shapeOf {.srt .prop}) _)
      rw [shapeOf_srt_type, shapeOf_srt_prop]
      exact Code.prop.univ_lam (F := fun _ _ => snSet) fun _ _ _ => isCand_snSet
    | type i =>
      change shapeOf {.srt (.type (i + 1))} {.srt (.type i)} (Val.lam (shapeOf {.srt (.type i)}) _)
      rw [shapeOf_srt_type, shapeOf_srt_type]
      exact (Code.type i).univ_lam (F := fun _ _ => snSet) fun _ _ _ => isCand_snSet
  | var h => intro ρ hρ; exact hρ.get h
  | @pi Γ A B s₁ s₂ s₃ _ _ hr ihA ihB =>
    intro ρ hρ
    exact shapeOf_piVal (B.sk_cont _) (ihA hρ)
      (fun e x hx => by simpa only [skOf_scons, Tm.sk] using ihB (hρ.cons hx)) hr
  | @lam Γ A B b s₁ s₂ s₃ _ _ hr _ ihA ihB ihb =>
    intro ρ hρ
    have hB : ∀ e x, shapeOf (A.sk (skOf ρ)) e x →
        shapeOf {.srt s₂} (B.sk (scons e (skOf ρ))) (B.val (scons (e, x) ρ)) := fun e x hx => by
      simpa only [skOf_scons, Tm.sk] using ihB (hρ.cons hx)
    change shapeOf (Sk.pi _ _) (Sk.lam _) (Val.lam _ _)
    rw [shapeOf_pi (B.sk_cont _) (ihA hρ) hB hr]
    refine ⟨fun e x hx => ?_, (Val.lam_eta (isSmall_shapeOf _) _).symm⟩
    rw [Sk.app_lam (b.sk_cont _), Val.app_lam (isSmall_shapeOf _) _ hx]
    simpa only [skOf_scons] using ihb (hρ.cons hx)
  | @app Γ f a A B s₁ s₂ s₃ _ _ hr _ _ ihA ihB ihf iha =>
    intro ρ hρ
    have hB : ∀ e x, shapeOf (A.sk (skOf ρ)) e x →
        shapeOf {.srt s₂} (B.sk (scons e (skOf ρ))) (B.val (scons (e, x) ρ)) := fun e x hx => by
      simpa only [skOf_scons, Tm.sk] using ihB (hρ.cons hx)
    have hf : shapeOf (Sk.pi _ _) _ _ := ihf hρ
    rw [shapeOf_pi (B.sk_cont _) (ihA hρ) hB hr] at hf
    rw [Tm.sk_subst_zero]
    exact hf.1 _ _ (iha hρ)
  | conv _ _ _ hc iht => intro ρ hρ; rw [← hc.sk_eq]; exact iht hρ

/-- The codomain of a product has the shape that its sort determines, at every argument. -/
private theorem FullTyping.shape_cod {Γ : List Tm} {A B : Tm} {s : Srt}
    (h : FullTyping (A :: Γ) B (.srt s)) {ρ : ℕ → Sk × Val} (hρ : Valid Γ ρ) (e : Sk) (x : Val)
    (hx : shapeOf (A.sk (skOf ρ)) e x) :
    shapeOf {.srt s} (B.sk (scons e (skOf ρ))) (B.val (scons (e, x) ρ)) := by
  simpa only [skOf_scons, Tm.sk] using h.shape (hρ.cons hx)

/-- Generation for abstractions. -/
private theorem FullTyping.lam_inv {Γ : List Tm} {t T : Tm} (h : FullTyping Γ t T) {A b : Tm}
    (e : t = .lam A b) : ∃ B, Conv (.pi A B) T := by
  induction h with
  | lam => cases e; exact ⟨_, .refl _⟩
  | conv _ _ _ hc ih =>
    obtain ⟨B, h⟩ := ih e
    exact ⟨B, h.trans hc⟩
  | srt => cases e
  | var => cases e
  | pi => cases e
  | app => cases e

/-- A reduction step in a typed term preserves its value. The term has to be typed: the argument
of a contracted redex must belong to the domain of the function. -/
private theorem FullTyping.val_step {Γ : List Tm} {t T : Tm} (h : FullTyping Γ t T) :
    ∀ {t' : Tm}, Step t t' → ∀ {ρ : ℕ → Sk × Val}, Valid Γ ρ → t.val ρ = t'.val ρ := by
  induction h with
  | srt => intro t' hs; cases hs
  | var => intro t' hs; cases hs
  | pi _ _ _ ihA ihB =>
    intro t' hs ρ hρ
    cases hs with
    | piDom _ hs => simp only [Tm.val, hs.sk_eq, ihA hs hρ]
    | piCod _ hs =>
      simp only [Tm.val, hs.sk_eq]
      exact piVal_congr fun e x hx => ihB hs (hρ.cons hx)
  | lam _ _ _ _ ihA _ ihb =>
    intro t' hs ρ hρ
    cases hs with
    | lamTy _ hs => simp only [Tm.val, hs.sk_eq]
    | lamBody _ hs => exact Val.lam_congr fun e x hx => ihb hs (hρ.cons hx)
  | @app Γ f a A B s₁ s₂ s₃ _ _ _ hf ha _ _ ihf iha =>
    intro t' hs ρ hρ
    cases hs with
    | beta A₀ b _ =>
      obtain ⟨B₀, hc⟩ := hf.lam_inv rfl
      have hA : A₀.sk (skOf ρ) = A.sk (skOf ρ) := by
        have h := congrArg Sk.domOf (hc.sk_eq (skOf ρ))
        simpa only [Tm.sk, Sk.domOf_pi] using h
      have hx := ha.shape hρ
      rw [← hA] at hx
      rw [Tm.val_subst_zero]
      exact Val.app_lam (isSmall_shapeOf _) _ hx
    | appFun _ hs => simp only [Tm.val, ihf hs hρ]
    | appArg _ hs => simp only [Tm.val, hs.sk_eq, iha hs hρ]
  | conv _ _ _ _ iht => intro t' hs ρ hρ; exact iht hs hρ

/-- Reduction sequences from a typed term preserve its type and its value. -/
private theorem Typing.val_steps {Γ : List Tm} {t t' T : Tm} (h : Typing Γ t T)
    (hs : Relation.ReflTransGen Step t t') {ρ : ℕ → Sk × Val} (hρ : Valid Γ ρ) :
    Typing Γ t' T ∧ t.val ρ = t'.val ρ := by
  induction hs with
  | refl => exact ⟨h, rfl⟩
  | tail _ hs ih =>
    exact ⟨subject_reduction _ _ _ _ ih.1 hs,
      ih.2.trans ((FullTyping.of_typing ih.1).val_step hs hρ)⟩

/-- Convertible typed terms have the same value, by the Church–Rosser property and subject
reduction. -/
private theorem Typing.val_conv {Γ : List Tm} {A B S S' : Tm} (hA : Typing Γ A S)
    (hB : Typing Γ B S') (h : Conv A B) {ρ : ℕ → Sk × Val} (hρ : Valid Γ ρ) :
    A.val ρ = B.val ρ := by
  have hs : ∀ {t u : Tm}, Relation.ReflTransGen Par t u → Relation.ReflTransGen Step t u := by
    intro t u h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.trans h.reflTransGen
  obtain ⟨C, hAC, hBC⟩ := h.join
  exact (hA.val_steps (hs hAC) hρ).2.trans (hB.val_steps (hs hBC) hρ).2.symm

/-- A substitution realizes an assignment if the term for each variable belongs to the candidate
that the type of the variable assigns to it. -/
private def Realizes (Γ : List Tm) (ρ : ℕ → Sk × Val) (θ : ℕ → Tm) : Prop :=
  ∀ i A, Γ[i]? = some A → θ i ∈
    realizers ((lift (i + 1) 0 A).sk (skOf ρ)) ((lift (i + 1) 0 A).val ρ) (ρ i).1 (ρ i).2

private theorem Realizes.cons {Γ : List Tm} {ρ : ℕ → Sk × Val} {θ : ℕ → Tm}
    (h : Realizes Γ ρ θ) {A : Tm} {e : Sk} {x : Val} {u : Tm}
    (hu : u ∈ realizers (A.sk (skOf ρ)) (A.val ρ) e x) :
    Realizes (A :: Γ) (scons (e, x) ρ) (scons u θ) := by
  intro i B hB
  rw [Tm.sk_lift, Tm.val_lift, liftEnv_zero, liftEnv_zero]
  cases i with
  | zero =>
    obtain rfl : A = B := by simpa using hB
    exact hu
  | succ i =>
    have h := h i B (by simpa using hB)
    rwa [Tm.sk_lift, Tm.val_lift, liftEnv_zero, liftEnv_zero] at h

/-- The fundamental theorem: a typed term, under a substitution that realizes a valid assignment,
belongs to the candidate that its type assigns to it. -/
private theorem FullTyping.fundamental {Γ : List Tm} {t T : Tm} (h : FullTyping Γ t T) (hΓ : Wf Γ) :
    ∀ {ρ : ℕ → Sk × Val} {θ : ℕ → Tm}, Valid Γ ρ → Realizes Γ ρ θ →
      t.inst θ ∈ realizers (T.sk (skOf ρ)) (T.val ρ) (t.sk (skOf ρ)) (t.val ρ) := by
  induction h with
  | @srt Γ s s' h =>
    intro ρ θ hρ _
    have := realizers_srt ((FullTyping.srt h).shape hρ) ρ
    change Tm.srt s ∈ realizers {.srt s'} _ _ _
    rw [this]
    exact SN.srt s
  | var h => intro ρ θ _ hθ; exact hθ _ _ h
  | @pi Γ A B s₁ s₂ s₃ hA hB hr ihA ihB =>
    intro ρ θ hρ hθ
    change Tm.pi _ _ ∈ realizers {.srt s₃} _ _ _
    rw [realizers_srt ((FullTyping.pi hA hB hr).shape hρ)]
    have hA' := hA.shape hρ
    obtain ⟨x, hx⟩ := exists_shapeOf_inh hA'
    have h₁ := ihA hΓ hρ hθ
    have h₂ := ihB (.cons hΓ (hA.typing hΓ)) (hρ.cons hx)
      (hθ.cons ((isCand_realizers hA' hx).var_mem 0))
    have hB' := hB.shape (hρ.cons hx)
    change _ ∈ realizers {.srt s₁} _ _ _ at h₁
    change _ ∈ realizers {.srt s₂} _ _ _ at h₂
    rw [realizers_srt hA'] at h₁
    rw [realizers_srt hB', ← Tm.subst_inst_upSub] at h₂
    exact SN.pi h₁ (SN.of_map (f := subst 0 (.var 0)) (fun _ _ h => h.subst 0 _) h₂)
  | @lam Γ A B b s₁ s₂ s₃ hA hB hr hb ihA ihB ihb =>
    intro ρ θ hρ hθ
    have hΓ' := Wf.cons hΓ (hA.typing hΓ)
    have hA' := hA.shape hρ
    have hB' := hB.shape_cod hρ
    change _ ∈ realizers (Sk.pi _ _) (piVal _ _ _ _) _ _
    rw [realizers_piVal hA' hB' ((FullTyping.lam hA hB hr hb).shape hρ)]
    intro e x hx u hu
    have h₁ := ihA hΓ hρ hθ
    change _ ∈ realizers {.srt s₁} _ _ _ at h₁
    rw [realizers_srt hA'] at h₁
    have hb' := hb.shape (hρ.cons hx)
    rw [skOf_scons] at hb'
    change _ ∈ realizers _ _ (Sk.app (Sk.lam _) e) (Val.app (Val.lam _ _) e x)
    rw [Sk.app_lam (b.sk_cont _), Val.app_lam (isSmall_shapeOf _) _ hx]
    refine (isCand_realizers hA' hx).lam_app_mem (isCand_realizers (hB' e x hx) hb') h₁
      (fun v hv => ?_) hu
    rw [Tm.subst_inst_upSub]
    simpa only [skOf_scons] using ihb hΓ' (hρ.cons hx) (hθ.cons hv)
  | @app Γ f a A B s₁ s₂ s₃ hA hB hr hf ha ihA ihB ihf iha =>
    intro ρ θ hρ hθ
    have h := ihf hΓ hρ hθ
    change _ ∈ realizers (Sk.pi _ _) (piVal _ _ _ _) _ _ at h
    rw [realizers_piVal (hA.shape hρ) (hB.shape_cod hρ) (hf.shape hρ)] at h
    rw [Tm.sk_subst_zero, Tm.val_subst_zero]
    exact h _ _ (ha.shape hρ) _ (iha hΓ hρ hθ)
  | conv _ hA hB hc iht =>
    intro ρ θ hρ hθ
    rw [← hc.sk_eq, ← (hA.typing hΓ).val_conv (hB.typing hΓ) hc hρ]
    exact iht hΓ hρ hθ

/-- Every well-formed context has a valid assignment, made of canonical inhabitants. -/
private theorem Wf.exists_valid {Γ : List Tm} (hΓ : Wf Γ) : ∃ ρ, Valid Γ ρ := by
  induction Γ with
  | nil => exact ⟨fun _ => (∅, ∅), trivial⟩
  | cons A Γ ih =>
    cases hΓ with
    | cons hΓ hA =>
      obtain ⟨ρ, hρ⟩ := ih hΓ
      obtain ⟨x, hx⟩ := exists_shapeOf_inh ((FullTyping.of_typing hA).shape hρ)
      exact ⟨_, hρ.cons hx⟩

/--
**Strong normalization of CCω.** Every well-typed term is strongly normalizing: if
$\Gamma \vdash t : A$ for some context $\Gamma$ and some term $A$, then $t$ is strongly
normalizing.

Source: Coquand and Huet, 'The calculus of constructions' (1988); Zhaohui Luo, 'An Extended
Calculus of Constructions' (1990); Bruno Barras, 'Sets in Coq, Coq in Sets' (2010). Via
leanprover/lean-eval@38361be, problem `coc_strong_normalization`.
-/
public theorem strong_normalization (Γ : List Tm) (t A : Tm) :
    Typing Γ t A → SN t := by
  intro h
  have hΓ := h.wf
  obtain ⟨ρ, hρ⟩ := hΓ.exists_valid
  have hvar : Realizes Γ ρ Tm.var := by
    intro i B hB
    obtain ⟨s, hs⟩ := (Typing.var hΓ hB).valid
    exact (isCand_realizers ((FullTyping.of_typing hs).shape hρ) (hρ.get hB)).var_mem i
  have ht := FullTyping.of_typing h
  obtain ⟨s, hs⟩ := h.valid
  have := ht.fundamental hΓ hρ hvar
  rw [Tm.inst_var] at this
  exact (isCand_realizers ((FullTyping.of_typing hs).shape hρ) (ht.shape hρ)).sn this

end CoCStrongNormalization
end ProgramVerification
end MathlibExt.TheoryOfComputation.CoCStrongNormalizationWanted
