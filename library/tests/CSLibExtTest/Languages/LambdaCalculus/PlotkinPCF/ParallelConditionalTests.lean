/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.PlotkinPCF.Operational
import CSLibExt.Languages.LambdaCalculus.PlotkinPCF.Model

/-!
# Tests for PCF with the parallel conditional

Evaluation of small programs; the predecessor of `k_0`, which is stuck, and `Ω`, which diverges,
both without a value; a program with two different reducts that evaluate to the same constant;
parallel and sequential or, operationally and in the standard model; predecessor and zero test in
the standard model; the sequential conditional recovered from the parallel one; contexts with
holes under binders, including two holes under the same two binders whose renamings select the outer
and the inner binder, and contexts that separate terms in the operational preorder; and the
operational equivalence of PCF, which relates only terms of PCF, with the terms `M_n`, of which
`M₀` and `M₁` are Plotkin's: with the parallel conditional, the context `[ ] V` separates `M₀`
from `M₁`, and in the model `M_n` sends parallel or to `n` and sequential or to `⊥`.
-/

namespace Cslib.Languages.LambdaCalculus.PlotkinPCF.Tests

open scoped CslibStlc
open Tm

/-- `(-1) ((+1) k_2)` evaluates to `k_2`. -/
example : EvalPA (app pred (app succ (num 2))) (num 2) :=
  ⟨.head (.predArg (.succNum 2)) (.single (.predNum 2)), .num 2⟩

/-- `Z k_0` evaluates to `tt`, and `Z k_3` to `ff`. -/
example : EvalPA (app isZero (num 0)) tt := ⟨.single .isZeroZero, .tt⟩

example : EvalPA (app isZero (num 3)) ff := ⟨.single (.isZeroSucc 2), .ff⟩

/-- `⊃ tt k_5 Ω` evaluates to `k_5`: the conditional does not evaluate its other branch. -/
example : EvalPA (app (app (app (cond .ι) tt) (num 5)) (omega Ty.ι)) (num 5) :=
  ⟨.single .condTT, .num 5⟩

/-- `(-1) k_0` has no reduct, unlike the predecessor of the single-ground-type PCF. -/
theorem pred_zero_normal (t : Tm [] Ty.ι) : ¬ Step (app pred (num 0)) t := by
  intro h
  cases h with
  | appL h => exact not_step_pred h
  | predArg h => exact not_step_num h

/-- So `(-1) k_0` has no value. -/
example (c : Program .ι) : ¬ EvalPA (app pred (num 0)) c := by
  rintro ⟨h, hc⟩
  rw [← h.eq_of_normal (pred_zero_normal)] at hc
  cases hc

/-- A program with two different reducts, by the rule `:⊃ tt M N → M` and by reduction inside
the second argument. -/
def twoWays : Program .ι := app (app (app (pcond .ι) tt) (app succ (num 0))) (num 1)

example : Step twoWays (app succ (num 0)) := .pcondTT

example : Step twoWays (app (app (app (pcond .ι) tt) (num 1)) (num 1)) :=
  .appL (.pcondLeft (.succNum 0))

example : (app succ (num 0) : Program .ι) ≠ app (app (app (pcond .ι) tt) (num 1)) (num 1) :=
  nofun

/-- The program uses the parallel conditional, so it is no PCF term; PCF reduction is
deterministic. -/
example : ¬ twoWays.IsSequential := fun h => h.1.1.1

example {t₁ t₂ : Program .ι} (h₁ : Step (app pred (app succ (num 2))) t₁)
    (h₂ : Step (app pred (app succ (num 2))) t₂) : t₁ = t₂ :=
  Step.deterministic (t := app pred (app succ (num 2))) ⟨trivial, trivial, trivial⟩ h₁ h₂

/-- Both reducts reach `k_1`, which is the only value of the program. -/
example : EvalPA twoWays (num 1) := ⟨.head .pcondTT (.single (.succNum 0)), .num 1⟩

example : EvalPA twoWays (num 1) :=
  ⟨.head (.appL (.pcondLeft (.succNum 0))) (.single (.pcondConst (.num 1))), .num 1⟩

example (c : Program .ι) (h : EvalPA twoWays c) : c = num 1 :=
  h.unique ⟨.head .pcondTT (.single (.succNum 0)), .num 1⟩

/-- Parallel or returns `tt` when either argument is `tt`, even if the other diverges. -/
example : EvalPA (app (app parallelOr (omega Ty.o)) tt) tt :=
  ⟨.head (.appL .beta) (.head .beta (.single (.pcondConst .tt))), .tt⟩

example : EvalPA (app (app parallelOr tt) (omega Ty.o)) tt :=
  ⟨.head (.appL .beta) (.head .beta (.single .pcondTT)), .tt⟩

example : EvalPA (app (app parallelOr ff) ff) ff :=
  ⟨.head (.appL .beta) (.head .beta (.single .pcondFF)), .ff⟩

/-- In the standard model, parallel or is `tt` on `(tt, ⊥)` and `(⊥, tt)`, `ff` on `(ff, ff)`, and
`⊥` on `(ff, ⊥)` and `(⊥, ff)`. -/
example (η : Env []) : denote parallelOr η (Part.some true) Part.none = Part.some true := by
  rw [denote_parallelOr_eq]; simp

example (η : Env []) : denote parallelOr η Part.none (Part.some true) = Part.some true := by
  rw [denote_parallelOr_eq]; simp

example (η : Env []) : denote parallelOr η (Part.some false) (Part.some false) = Part.some false :=
  by rw [denote_parallelOr_eq]; simp

example (η : Env []) : denote parallelOr η (Part.some false) Part.none = Part.none := by
  rw [denote_parallelOr_eq]; simp

example (η : Env []) : denote parallelOr η Part.none (Part.some false) = Part.none := by
  rw [denote_parallelOr_eq]; simp

/-- The denotation of `Ω` is `⊥`, and the parallel conditional at `⊥` with two different
branches is `⊥`. -/
example (η : Env []) : denote (omega Ty.ι) η = ⊥ := denote_omega η _

example (η : Env []) :
    denote (pcond .ι) η Part.none (Part.some 0) (Part.some 1) = Part.none :=
  pcondFun_none_of_ne (by simp)

example (η : Env []) :
    denote (pcond .ι) η Part.none (Part.some 4) (Part.some 4) = Part.some 4 :=
  pcondFun_none_of_eq _

/-- The sequential conditional, recovered from the parallel one, has its denotation. -/
example (η : Env []) : denote (condOfPcond .o) η = denote (cond .o) η := denote_condOfPcond η _

/-! ### Divergence -/

/-- `Ω` has no value at either ground type. -/
example (c : Program .ι) : ¬ EvalPA (omega Ty.ι) c := not_evalPA_omega c

example (c : Program .o) : ¬ EvalPA (omega Ty.o) c := not_evalPA_omega c

/-- Parallel or with `ff` and `Ω` has no value; with `tt` or `Ω` first and `tt` it returns `tt`. -/
example (c : Program .o) : ¬ EvalPA (app (app parallelOr ff) (omega Ty.o)) c :=
  not_evalPA_parallelOr_ff_omega c

/-- Sequential or with `Ω` and `tt` has no value, while parallel or returns `tt`. -/
example (c : Program .o) : ¬ EvalPA (app (app sequentialOr (omega Ty.o)) tt) c :=
  not_evalPA_sequentialOr_omega_tt c

example : EvalPA (app (app parallelOr (omega Ty.o)) tt) tt := evalPA_parallelOr_omega_tt

/-- Sequential or with `tt` first returns `tt` without evaluating its second argument. -/
example : EvalPA (app (app sequentialOr tt) (omega Ty.o)) tt :=
  ⟨.head (.appL .beta) (.head .beta (.single .condTT)), .tt⟩

/-- In the model, sequential or is `⊥` at `(⊥, tt)` and parallel or is `tt`. -/
example (η : Env []) :
    denote sequentialOr η Part.none (Part.some true) = Part.none ∧
      denote parallelOr η Part.none (Part.some true) = Part.some true :=
  denote_sequentialOr_bot_tt η

/-! ### Contexts and the operational preorder -/

/-- The identity renaming, for a hole directly under the binders of its term's context. -/
def idRen {Γ : List Ty} : Ren Γ Γ := fun x => x

theorem idRen_injective {Γ : List Ty} : RenInjective (idRen : Ren Γ Γ) := fun _ _ h => h

/-- `tt ⋢_PA ff`: the context made of one hole separates them. -/
example : ¬ ApproxPA (tt : Tm [] Ty.o) ff := by
  intro h
  obtain ⟨hs, -⟩ := h .o (.hole idRen idRen_injective) tt ⟨.refl, .tt⟩
  have := hs.eq_of_normal fun _ => not_step_ff
  cases this

/-- The context `(λx. [ ]) ff`, whose binder captures the free variable of the term in the hole,
separates the variable `x` from `tt`. -/
def applyToFF : Ctx [Ty.o] Ty.o [] Ty.o := .app (.lam (.hole idRen idRen_injective)) (.term ff)

example : ¬ ApproxPA (var .zero : Tm [Ty.o] Ty.o) tt := by
  intro h
  obtain ⟨hs, -⟩ := h .o applyToFF ff ⟨.single .beta, .ff⟩
  obtain ⟨d, hd, hd'⟩ := Steps.churchRosser hs (.single .beta)
  have h₁ := hd.eq_of_normal fun _ => not_step_ff
  have h₂ := hd'.eq_of_normal fun _ => not_step_tt
  cases h₁.trans h₂.symm

/-- The variable `x` of a term in the context `[o]`, captured by the outer binder. -/
def outer : Ren [Ty.o] [Ty.o, Ty.o] := fun x => .succ x

/-- The variable `x` of a term in the context `[o]`, captured by the inner binder. -/
def inner : Ren [Ty.o] [Ty.o, Ty.o] := Stlc.Var.lift fun {_} x => by cases x

theorem outer_injective : RenInjective outer := fun _ _ h => by cases h; rfl

theorem inner_injective : RenInjective inner := by
  intro B x y _
  cases x with
  | zero => cases y with
    | zero => rfl
    | succ y => cases y
  | succ x => cases x

/-- A context with two holes under the same two binders, `(λx y. ⊃ [ ]ₓ [ ]ᵧ ff) ff tt`: the first
hole's renaming selects the outer binder `x`, the second's the inner binder `y`. -/
def twoHoles : Ctx [Ty.o] Ty.o [] Ty.o :=
  .app (.app (.lam (.lam (.app (.app (.app (.term (cond .o)) (.hole outer outer_injective))
    (.hole inner inner_injective)) (.term ff)))) (.term ff)) (.term tt)

/-- With the variable in the holes, it is `(λx y. ⊃ x y ff) ff tt`, which evaluates to `ff`. -/
example : twoHoles.plug (var .zero) =
    app (app (lam (lam (app (app (app (cond .o) (var (.succ .zero))) (var .zero)) ff))) ff) tt :=
  rfl

example : EvalPA (twoHoles.plug (var .zero)) ff :=
  ⟨.head (.appL .beta) (.head .beta (.single .condFF)), .ff⟩

/-- With `tt` in the holes, it is `(λx y. ⊃ tt tt ff) ff tt`, which evaluates to `tt`. -/
example : EvalPA (twoHoles.plug tt) tt :=
  ⟨.head (.appL .beta) (.head .beta (.single .condTT)), .tt⟩

example : ApproxPA (tt : Tm [] Ty.o) tt := ApproxPA.refl _

/-! The predecessor and the zero test in the standard model: both strict, and the predecessor is
undefined at `0`. -/

example (η : Env []) : denote pred η (Part.some 0) = Part.none := by
  show predFun (Part.some 0) = Part.none
  simp [predFun]

example (η : Env []) : denote pred η (Part.some 3) = Part.some 2 := by
  show predFun (Part.some 3) = Part.some 2
  simp [predFun]

example (η : Env []) : denote pred η Part.none = Part.none := by
  show predFun Part.none = Part.none
  simp [predFun]

example (η : Env []) : denote isZero η (Part.some 0) = Part.some true := by
  show isZeroFun (Part.some 0) = Part.some true
  simp [isZeroFun]

example (η : Env []) : denote isZero η (Part.some 3) = Part.some false := by
  show isZeroFun (Part.some 3) = Part.some false
  simp [isZeroFun]

example (η : Env []) : denote isZero η Part.none = Part.none := by
  show isZeroFun Part.none = Part.none
  simp [isZeroFun]

/-! ### Operational equivalence of PCF and the terms `M_n` of Plotkin's counterexample -/

/-- `M_n` is a term of PCF, so it is operationally equivalent in PCF to itself. -/
example (n : ℕ) : EquivA (parallelOrTest n) (parallelOrTest n) :=
  EquivA.refl (parallelOrTest_isSequential n)

/-- Parallel or is no term of PCF, so `EquivA` does not relate it even to itself, unlike
`ApproxPA`. -/
example : ¬ EquivA (parallelOr : Tm [] (Ty.o ⇒ Ty.o ⇒ Ty.o)) parallelOr := fun h => h.1.1.1.1

example : ApproxPA (parallelOr : Tm [] (Ty.o ⇒ Ty.o ⇒ Ty.o)) parallelOr := ApproxPA.refl _

/-- The context made of one hole, a context of PCF, separates `tt` from `ff`. -/
example : ¬ EquivA (tt : Tm [] Ty.o) ff := by
  rintro ⟨-, -, h⟩
  obtain ⟨hs, -⟩ := (h .o (.hole idRen idRen_injective) trivial trivial tt).1 ⟨.refl, .tt⟩
  have := hs.eq_of_normal fun _ => not_step_ff
  cases this

/-- With the parallel conditional, `M_n` applied to parallel or evaluates to `k_n`: the three
tests `V tt Ω`, `V Ω tt` and `V ff ff` evaluate to `tt`, `tt` and `ff`. -/
theorem evalPA_parallelOrTest_parallelOr (n : ℕ) :
    EvalPA (app (parallelOrTest n) parallelOr) (num n) := by
  refine ⟨.head .beta ?_, .num n⟩
  refine .head (.appL (.appL (.condTest (.appL .beta)))) ?_
  refine .head (.appL (.appL (.condTest .beta))) ?_
  refine .head (.appL (.appL (.condTest .pcondTT))) ?_
  refine .head .condTT ?_
  refine .head (.appL (.appL (.condTest (.appL .beta)))) ?_
  refine .head (.appL (.appL (.condTest .beta))) ?_
  refine .head (.appL (.appL (.condTest (.pcondConst .tt)))) ?_
  refine .head .condTT ?_
  refine .head (.appL (.appL (.condTest (.appL .beta)))) ?_
  refine .head (.appL (.appL (.condTest .beta))) ?_
  refine .head (.appL (.appL (.condTest .pcondFF))) ?_
  exact .single .condFF

/-- So the context `[ ] V`, which contains the parallel conditional, separates `M₀` from `M₁` in
PCF with the parallel conditional. -/
example : ¬ EquivPA (parallelOrTest 0) (parallelOrTest 1) := by
  rintro ⟨h, -⟩
  have h₀ := h .ι (.app (.hole idRen idRen_injective) (.term parallelOr)) (num 0)
    (evalPA_parallelOrTest_parallelOr 0)
  have h₁ : EvalPA (app (parallelOrTest 1) parallelOr) (num 1) :=
    evalPA_parallelOrTest_parallelOr 1
  cases h₀.unique h₁

/-- In the model, `M_n` applied to the denotation of parallel or is `n`, and applied to that of
sequential or, which is `⊥` at `(⊥, tt)`, it is `⊥`. -/
example (η : Env []) : denote (parallelOrTest 2) η (denote parallelOr η) = Part.some 2 :=
  denote_parallelOrTest_apply η _ (fun _ => by rw [denote_parallelOr_eq]; simp)
    (fun _ => by rw [denote_parallelOr_eq]; simp) (by rw [denote_parallelOr_eq]; simp) 2

example (η : Env []) (n : ℕ) :
    denote (parallelOrTest n) η (denote sequentialOr η) = Part.none := by
  rw [denote_parallelOrTest, denote_sequentialOr, denote_sequentialOr]
  simp only [condFun_tt, condFun_none]

example : denote (parallelOrTest 0) ≠ denote (parallelOrTest 1) :=
  denote_parallelOrTest_zero_ne_one

end Cslib.Languages.LambdaCalculus.PlotkinPCF.Tests
