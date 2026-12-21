/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.PlotkinPCF.Syntax
public import Mathlib.Logic.Relation

/-!
# PCF with the parallel conditional: operational semantics

The immediate reduction relation `→_PA` of `L_PA` on closed terms (Plotkin, *LCF considered as a
programming language*, Sections 2 and 4) is given by the rules of PCF, a call-by-name reduction:

- `⊃ tt M N → M`, `⊃ ff M N → N`, `Y M → M (Y M)`, `(λx. M) N → [N/x] M`;
- `(+1) k_m → k_{m+1}`, `(-1) k_{m+1} → k_m`, `Z k_0 → tt`, `Z k_{m+1} → ff`;
- reduction of the function of an application, of the test of `⊃`, and of the argument of `(+1)`,
  `(-1)` and `Z`;

together with the rules of the parallel conditional:

- `:⊃ L c c → c` for every constant `c` of ground type, `:⊃ tt M N → M`, `:⊃ ff M N → N`;
- reduction inside any of the three arguments of `:⊃`.

The predecessor of `k_0` has no reduct. Programs are the closed terms of ground type, and
`Eval_PA M = c` when `M` reduces in finitely many steps to the constant `c`. The relation is
defined on closed terms: programs are closed, and no rule reduces under an abstraction. On terms
of PCF, without `:⊃`, reduction is deterministic (`Step.deterministic`). With `:⊃` it is not,
but it has the one-step diamond property that Plotkin states (`Step.diamond`), so it is
Church–Rosser (`Steps.churchRosser`) and a program has at most one result (`EvalPA.unique`).
The divergent program `Ω = Y (λx. x)` has no value, and neither has parallel or applied to `ff`
and `Ω`, nor sequential or applied to `Ω` and `tt`, while parallel or applied to `Ω` and `tt`
evaluates to `tt`. The operational preorder `M ⊑_PA N` (`ApproxPA`) holds when every context
making programs of `M` and `N` sends a result of `M` to the same result for `N`; contexts may
contain the hole any number of times, under any binders. For terms of PCF, the operational
equivalence `M ≈_A N` of PCF (`EquivA`) holds when every context making programs of PCF of `M`
and `N` gives both the same result or none; it is an equivalence relation on the terms of PCF
(`EquivA.refl`, `EquivA.symm`, `EquivA.trans`).
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PlotkinPCF

open scoped CslibStlc

namespace Tm

/-- **Immediate reduction of PCF with the parallel conditional.** The relation `→_PA` on closed
terms: the PCF rules `⊃ tt M N → M`, `⊃ ff M N → N`, `Y M → M (Y M)`, `(λx. M) N → [N/x] M`,
`(+1) k_m → k_{m+1}`, `(-1) k_{m+1} → k_m`, `Z k_0 → tt` and `Z k_{m+1} → ff`; reduction of the
function of an application, of the test of `⊃` and of the argument of `(+1)`, `(-1)` and `Z`;
and the rules of the parallel conditional `:⊃ L c c → c` for every constant `c` of ground type,
`:⊃ tt M N → M` and `:⊃ ff M N → N`, with reduction inside each of its three arguments.
(Plotkin, *LCF considered as a programming language*, rules (I1)–(I6), (II1)–(II3) of Section 2
and the rules for `:⊃` in Section 4. Plotkin's immediate reduction relates terms in general; this
relation and the results below about it are restricted to closed terms.) -/
inductive Step : {A : Ty} → Tm [] A → Tm [] A → Prop
  | condTT {σ : Ground} {M N : Tm [] (.base σ)} : Step (app (app (app (cond σ) tt) M) N) M
  | condFF {σ : Ground} {M N : Tm [] (.base σ)} : Step (app (app (app (cond σ) ff) M) N) N
  | fix {A : Ty} {M : Tm [] (A ⇒ A)} : Step (app (fix A) M) (app M (app (fix A) M))
  | beta {A B : Ty} {body : Tm [A] B} {a : Tm [] A} : Step (app (lam body) a) (body.instantiate a)
  | appL {A B : Ty} {f f' : Tm [] (A ⇒ B)} {a : Tm [] A} (h : Step f f') :
      Step (app f a) (app f' a)
  | condTest {σ : Ground} {L L' : Tm [] Ty.o} (h : Step L L') :
      Step (app (cond σ) L) (app (cond σ) L')
  | succNum (m : ℕ) : Step (app succ (num m)) (num (m + 1))
  | predNum (m : ℕ) : Step (app pred (num (m + 1))) (num m)
  | isZeroZero : Step (app isZero (num 0)) tt
  | isZeroSucc (m : ℕ) : Step (app isZero (num (m + 1))) ff
  | succArg {N N' : Tm [] Ty.ι} (h : Step N N') : Step (app succ N) (app succ N')
  | predArg {N N' : Tm [] Ty.ι} (h : Step N N') : Step (app pred N) (app pred N')
  | isZeroArg {N N' : Tm [] Ty.ι} (h : Step N N') : Step (app isZero N) (app isZero N')
  | pcondConst {σ : Ground} {L : Tm [] Ty.o} {c : Tm [] (.base σ)} (hc : IsGroundConst c) :
      Step (app (app (app (pcond σ) L) c) c) c
  | pcondTT {σ : Ground} {M N : Tm [] (.base σ)} : Step (app (app (app (pcond σ) tt) M) N) M
  | pcondFF {σ : Ground} {M N : Tm [] (.base σ)} : Step (app (app (app (pcond σ) ff) M) N) N
  | pcondTest {σ : Ground} {L L' : Tm [] Ty.o} (h : Step L L') :
      Step (app (pcond σ) L) (app (pcond σ) L')
  | pcondLeft {σ : Ground} {L : Tm [] Ty.o} {M M' : Tm [] (.base σ)} (h : Step M M') :
      Step (app (app (pcond σ) L) M) (app (app (pcond σ) L) M')
  | pcondRight {σ : Ground} {L : Tm [] Ty.o} {M N N' : Tm [] (.base σ)} (h : Step N N') :
      Step (app (app (app (pcond σ) L) M) N) (app (app (app (pcond σ) L) M) N')

/-- **Reduction of PCF with the parallel conditional.** The reflexive transitive closure `→*_PA`
of immediate reduction. -/
abbrev Steps {A : Ty} : Tm [] A → Tm [] A → Prop := Relation.ReflTransGen Step

/-- **Programs.** A program is a closed term of ground type. (Plotkin, *LCF considered as a
programming language*, Section 2.) -/
abbrev Program (σ : Ground) := Tm [] (.base σ)

/-- **Evaluation of PCF with the parallel conditional.** `EvalPA M c` holds, that is
`Eval_PA M = c`, when the program `M` reduces in finitely many steps to the constant `c` of
ground type. (Plotkin, *LCF considered as a programming language*, the definition of `Eval` in
Section 2 and of `Eval_PA` in Section 4.) -/
def EvalPA {σ : Ground} (M c : Program σ) : Prop := Steps M c ∧ IsGroundConst c

/-! ### Normal forms -/

theorem not_step_tt {t : Tm [] Ty.o} : ¬ Step tt t := nofun
theorem not_step_ff {t : Tm [] Ty.o} : ¬ Step ff t := nofun
theorem not_step_num {n : ℕ} {t : Tm [] Ty.ι} : ¬ Step (num n) t := nofun
theorem not_step_lam {A B : Ty} {body : Tm [A] B} {t : Tm [] (A ⇒ B)} : ¬ Step (lam body) t :=
  nofun
theorem not_step_cond {σ : Ground} {t} : ¬ Step (cond σ) t := nofun
theorem not_step_pcond {σ : Ground} {t} : ¬ Step (pcond σ) t := nofun
theorem not_step_succ {t} : ¬ Step succ t := nofun
theorem not_step_pred {t} : ¬ Step pred t := nofun
theorem not_step_isZero {t} : ¬ Step isZero t := nofun
theorem not_step_fix {A : Ty} {t} : ¬ Step (fix A) t := nofun

/-- **Constants of ground type are normal forms.** -/
theorem IsGroundConst.not_step {σ : Ground} {c t : Tm [] (.base σ)} (hc : IsGroundConst c) :
    ¬ Step c t := by
  cases hc <;> nofun

theorem not_step_cond_tt {σ : Ground} {t} : ¬ Step (app (cond σ) tt) t := by
  intro h
  cases h with
  | appL h => exact not_step_cond h
  | condTest h => exact not_step_tt h

theorem not_step_cond_ff {σ : Ground} {t} : ¬ Step (app (cond σ) ff) t := by
  intro h
  cases h with
  | appL h => exact not_step_cond h
  | condTest h => exact not_step_ff h

theorem not_step_cond_tt_app {σ : Ground} {M : Tm [] (.base σ)} {t} :
    ¬ Step (app (app (cond σ) tt) M) t := by
  intro h
  cases h with
  | appL h => exact not_step_cond_tt h

theorem not_step_cond_ff_app {σ : Ground} {M : Tm [] (.base σ)} {t} :
    ¬ Step (app (app (cond σ) ff) M) t := by
  intro h
  cases h with
  | appL h => exact not_step_cond_ff h

/-! ### The diamond property and confluence -/

/-- Reductions of `:⊃ L` are reductions of `L`. -/
theorem step_pcond_inv {σ : Ground} {L : Tm [] Ty.o} {t} (h : Step (app (pcond σ) L) t) :
    ∃ L', Step L L' ∧ t = app (pcond σ) L' := by
  cases h with
  | appL h => exact absurd h not_step_pcond
  | pcondTest h => exact ⟨_, h, rfl⟩

/-- Reductions of `:⊃ L M` are reductions of `L` or of `M`. -/
theorem step_pcond₂_inv {σ : Ground} {L : Tm [] Ty.o} {M : Tm [] (.base σ)} {t}
    (h : Step (app (app (pcond σ) L) M) t) :
    (∃ L', Step L L' ∧ t = app (app (pcond σ) L') M) ∨
      (∃ M', Step M M' ∧ t = app (app (pcond σ) L) M') := by
  cases h with
  | appL h =>
    obtain ⟨L', hL, rfl⟩ := step_pcond_inv h
    exact Or.inl ⟨L', hL, rfl⟩
  | pcondLeft h => exact Or.inr ⟨_, h, rfl⟩

/-- Reductions of `⊃ L` are reductions of `L`. -/
theorem step_cond_inv {σ : Ground} {L : Tm [] Ty.o} {t} (h : Step (app (cond σ) L) t) :
    ∃ L', Step L L' ∧ t = app (cond σ) L' := by
  cases h with
  | appL h => exact absurd h not_step_cond
  | condTest h => exact ⟨_, h, rfl⟩

/-- Reductions of `⊃ L M` are reductions of `L`. -/
theorem step_cond₂_inv {σ : Ground} {L : Tm [] Ty.o} {M : Tm [] (.base σ)} {t}
    (h : Step (app (app (cond σ) L) M) t) :
    ∃ L', Step L L' ∧ t = app (app (cond σ) L') M := by
  cases h with
  | appL h =>
    obtain ⟨L', hL, rfl⟩ := step_cond_inv h
    exact ⟨L', hL, rfl⟩

open Relation in
/-- **One-step diamond property.** For closed terms, if `M → M₂` and `M → M₃`, then there is a term
`M₄` such that each of `M₂` and `M₃` either equals `M₄` or reduces to it in one step. (Plotkin, *LCF
considered as a programming language*, Section 4, the remark after the rules for `:⊃`. Plotkin
states this for terms in general; here the terms are closed.) -/
theorem Step.diamond {A : Ty} {t t₁ t₂ : Tm [] A} (h₁ : Step t t₁) (h₂ : Step t t₂) :
    ∃ u, ReflGen Step t₁ u ∧ ReflGen Step t₂ u := by
  induction h₁ with
  | condTT =>
    cases h₂ with
    | condTT => exact ⟨_, .refl, .refl⟩
    | appL h => exact absurd h not_step_cond_tt_app
  | condFF =>
    cases h₂ with
    | condFF => exact ⟨_, .refl, .refl⟩
    | appL h => exact absurd h not_step_cond_ff_app
  | fix =>
    cases h₂ with
    | fix => exact ⟨_, .refl, .refl⟩
    | appL h => exact absurd h not_step_fix
  | beta =>
    cases h₂ with
    | beta => exact ⟨_, .refl, .refl⟩
    | appL h => exact absurd h not_step_lam
  | condTest h ih =>
    obtain ⟨L₂, hL₂, rfl⟩ := step_cond_inv h₂
    obtain ⟨u, hu₁, hu₂⟩ := ih hL₂
    refine ⟨app (cond _) u, ?_, ?_⟩
    · cases hu₁ with
      | refl => exact .refl
      | single h => exact .single (.condTest h)
    · cases hu₂ with
      | refl => exact .refl
      | single h => exact .single (.condTest h)
  | succNum m =>
    cases h₂ with
    | succNum => exact ⟨_, .refl, .refl⟩
    | appL h => exact absurd h not_step_succ
    | succArg h => exact absurd h not_step_num
  | predNum m =>
    cases h₂ with
    | predNum => exact ⟨_, .refl, .refl⟩
    | appL h => exact absurd h not_step_pred
    | predArg h => exact absurd h not_step_num
  | isZeroZero =>
    cases h₂ with
    | isZeroZero => exact ⟨_, .refl, .refl⟩
    | appL h => exact absurd h not_step_isZero
    | isZeroArg h => exact absurd h not_step_num
  | isZeroSucc m =>
    cases h₂ with
    | isZeroSucc => exact ⟨_, .refl, .refl⟩
    | appL h => exact absurd h not_step_isZero
    | isZeroArg h => exact absurd h not_step_num
  | succArg h ih =>
    cases h₂ with
    | succNum => exact absurd h not_step_num
    | appL h' => exact absurd h' not_step_succ
    | succArg h' =>
      obtain ⟨u, hu₁, hu₂⟩ := ih h'
      refine ⟨app succ u, ?_, ?_⟩
      · cases hu₁ with
        | refl => exact .refl
        | single h => exact .single (.succArg h)
      · cases hu₂ with
        | refl => exact .refl
        | single h => exact .single (.succArg h)
  | predArg h ih =>
    cases h₂ with
    | predNum => exact absurd h not_step_num
    | appL h' => exact absurd h' not_step_pred
    | predArg h' =>
      obtain ⟨u, hu₁, hu₂⟩ := ih h'
      refine ⟨app pred u, ?_, ?_⟩
      · cases hu₁ with
        | refl => exact .refl
        | single h => exact .single (.predArg h)
      · cases hu₂ with
        | refl => exact .refl
        | single h => exact .single (.predArg h)
  | isZeroArg h ih =>
    cases h₂ with
    | isZeroZero => exact absurd h not_step_num
    | isZeroSucc => exact absurd h not_step_num
    | appL h' => exact absurd h' not_step_isZero
    | isZeroArg h' =>
      obtain ⟨u, hu₁, hu₂⟩ := ih h'
      refine ⟨app isZero u, ?_, ?_⟩
      · cases hu₁ with
        | refl => exact .refl
        | single h => exact .single (.isZeroArg h)
      · cases hu₂ with
        | refl => exact .refl
        | single h => exact .single (.isZeroArg h)
  | pcondConst hc =>
    cases h₂ with
    | pcondConst => exact ⟨_, .refl, .refl⟩
    | pcondTT => exact ⟨_, .refl, .refl⟩
    | pcondFF => exact ⟨_, .refl, .refl⟩
    | pcondRight h => exact absurd h hc.not_step
    | appL h =>
      rcases step_pcond₂_inv h with ⟨L', -, rfl⟩ | ⟨M', hM, -⟩
      · exact ⟨_, .refl, .single (.pcondConst hc)⟩
      · exact absurd hM hc.not_step
  | pcondTT =>
    cases h₂ with
    | pcondConst => exact ⟨_, .refl, .refl⟩
    | pcondTT => exact ⟨_, .refl, .refl⟩
    | pcondRight h => exact ⟨_, .refl, .single .pcondTT⟩
    | appL h =>
      rcases step_pcond₂_inv h with ⟨L', hL, -⟩ | ⟨M', hM, rfl⟩
      · exact absurd hL not_step_tt
      · exact ⟨M', .single hM, .single .pcondTT⟩
  | pcondFF =>
    cases h₂ with
    | pcondConst => exact ⟨_, .refl, .refl⟩
    | pcondFF => exact ⟨_, .refl, .refl⟩
    | pcondRight h => exact ⟨_, .single h, .single .pcondFF⟩
    | appL h =>
      rcases step_pcond₂_inv h with ⟨L', hL, -⟩ | ⟨M', hM, rfl⟩
      · exact absurd hL not_step_ff
      · exact ⟨_, .refl, .single .pcondFF⟩
  | pcondTest h ih =>
    obtain ⟨L₂, hL₂, rfl⟩ := step_pcond_inv h₂
    obtain ⟨u, hu₁, hu₂⟩ := ih hL₂
    refine ⟨app (pcond _) u, ?_, ?_⟩
    · cases hu₁ with
      | refl => exact .refl
      | single h => exact .single (.pcondTest h)
    · cases hu₂ with
      | refl => exact .refl
      | single h => exact .single (.pcondTest h)
  | @pcondLeft σ L M M₁ h ih =>
    rcases step_pcond₂_inv h₂ with ⟨L', hL, rfl⟩ | ⟨M', hM, rfl⟩
    · exact ⟨_, .single (.appL (.pcondTest hL)), .single (.pcondLeft h)⟩
    · obtain ⟨u, hu₁, hu₂⟩ := ih hM
      refine ⟨app (app (pcond σ) L) u, ?_, ?_⟩
      · cases hu₁ with
        | refl => exact .refl
        | single h => exact .single (.pcondLeft h)
      · cases hu₂ with
        | refl => exact .refl
        | single h => exact .single (.pcondLeft h)
  | @pcondRight σ L M N N₁ h ih =>
    cases h₂ with
    | pcondConst hc => exact absurd h hc.not_step
    | pcondTT => exact ⟨_, .single .pcondTT, .refl⟩
    | pcondFF => exact ⟨_, .single .pcondFF, .single h⟩
    | pcondRight h' =>
      obtain ⟨u, hu₁, hu₂⟩ := ih h'
      refine ⟨app (app (app (pcond σ) L) M) u, ?_, ?_⟩
      · cases hu₁ with
        | refl => exact .refl
        | single h => exact .single (.pcondRight h)
      · cases hu₂ with
        | refl => exact .refl
        | single h => exact .single (.pcondRight h)
    | appL h' =>
      rcases step_pcond₂_inv h' with ⟨L', -, rfl⟩ | ⟨M', -, rfl⟩ <;>
        exact ⟨_, .single (.appL h'), .single (.pcondRight h)⟩
  | @appL A B f f₁ a h ih =>
    cases h₂ with
    | appL h' =>
      obtain ⟨u, hu₁, hu₂⟩ := ih h'
      refine ⟨app u a, ?_, ?_⟩
      · cases hu₁ with
        | refl => exact .refl
        | single h => exact .single (.appL h)
      · cases hu₂ with
        | refl => exact .refl
        | single h => exact .single (.appL h)
    | condTT => exact absurd h not_step_cond_tt_app
    | condFF => exact absurd h not_step_cond_ff_app
    | fix => exact absurd h not_step_fix
    | beta => exact absurd h not_step_lam
    | condTest => exact absurd h not_step_cond
    | succNum => exact absurd h not_step_succ
    | predNum => exact absurd h not_step_pred
    | isZeroZero => exact absurd h not_step_isZero
    | isZeroSucc => exact absurd h not_step_isZero
    | succArg => exact absurd h not_step_succ
    | predArg => exact absurd h not_step_pred
    | isZeroArg => exact absurd h not_step_isZero
    | pcondTest => exact absurd h not_step_pcond
    | pcondConst hc =>
      rcases step_pcond₂_inv h with ⟨L', -, rfl⟩ | ⟨M', hM, -⟩
      · exact ⟨_, .single (.pcondConst hc), .refl⟩
      · exact absurd hM hc.not_step
    | pcondTT =>
      rcases step_pcond₂_inv h with ⟨L', hL, -⟩ | ⟨M', hM, rfl⟩
      · exact absurd hL not_step_tt
      · exact ⟨M', .single .pcondTT, .single hM⟩
    | pcondFF =>
      rcases step_pcond₂_inv h with ⟨L', hL, -⟩ | ⟨M', hM, rfl⟩
      · exact absurd hL not_step_ff
      · exact ⟨_, .single .pcondFF, .refl⟩
    | pcondLeft hM =>
      obtain ⟨L', hL, rfl⟩ := step_pcond_inv h
      exact ⟨_, .single (.pcondLeft hM), .single (.appL (.pcondTest hL))⟩
    | pcondRight hN =>
      rcases step_pcond₂_inv h with ⟨L', -, rfl⟩ | ⟨M', -, rfl⟩ <;>
        exact ⟨_, .single (.pcondRight hN), .single (.appL h)⟩

/-- **Reduction of PCF is deterministic.** On closed terms of Plotkin's PCF, without the parallel
conditional, immediate reduction is a partial function. (Plotkin, *LCF considered as a programming
language*, Section 2. Plotkin states this for terms in general; here the terms are closed.) -/
theorem Step.deterministic {A : Ty} {t t₁ t₂ : Tm [] A} (ht : t.IsSequential) (h₁ : Step t t₁)
    (h₂ : Step t t₂) : t₁ = t₂ := by
  induction h₁ with
  | condTT =>
    cases h₂ with
    | condTT => rfl
    | appL h => exact absurd h not_step_cond_tt_app
  | condFF =>
    cases h₂ with
    | condFF => rfl
    | appL h => exact absurd h not_step_cond_ff_app
  | fix =>
    cases h₂ with
    | fix => rfl
    | appL h => exact absurd h not_step_fix
  | beta =>
    cases h₂ with
    | beta => rfl
    | appL h => exact absurd h not_step_lam
  | condTest h ih =>
    obtain ⟨L₂, hL₂, rfl⟩ := step_cond_inv h₂
    rw [ih ht.2 hL₂]
  | succNum m =>
    cases h₂ with
    | succNum => rfl
    | appL h => exact absurd h not_step_succ
    | succArg h => exact absurd h not_step_num
  | predNum m =>
    cases h₂ with
    | predNum => rfl
    | appL h => exact absurd h not_step_pred
    | predArg h => exact absurd h not_step_num
  | isZeroZero =>
    cases h₂ with
    | isZeroZero => rfl
    | appL h => exact absurd h not_step_isZero
    | isZeroArg h => exact absurd h not_step_num
  | isZeroSucc m =>
    cases h₂ with
    | isZeroSucc => rfl
    | appL h => exact absurd h not_step_isZero
    | isZeroArg h => exact absurd h not_step_num
  | succArg h ih =>
    cases h₂ with
    | succNum => exact absurd h not_step_num
    | appL h' => exact absurd h' not_step_succ
    | succArg h' => rw [ih ht.2 h']
  | predArg h ih =>
    cases h₂ with
    | predNum => exact absurd h not_step_num
    | appL h' => exact absurd h' not_step_pred
    | predArg h' => rw [ih ht.2 h']
  | isZeroArg h ih =>
    cases h₂ with
    | isZeroZero => exact absurd h not_step_num
    | isZeroSucc => exact absurd h not_step_num
    | appL h' => exact absurd h' not_step_isZero
    | isZeroArg h' => rw [ih ht.2 h']
  | pcondConst => exact ht.1.1.1.elim
  | pcondTT => exact ht.1.1.1.elim
  | pcondFF => exact ht.1.1.1.elim
  | pcondTest => exact ht.1.elim
  | pcondLeft => exact ht.1.1.elim
  | pcondRight => exact ht.1.1.1.elim
  | appL h ih =>
    cases h₂ with
    | appL h' => rw [ih ht.1 h']
    | condTT => exact absurd h not_step_cond_tt_app
    | condFF => exact absurd h not_step_cond_ff_app
    | fix => exact absurd h not_step_fix
    | beta => exact absurd h not_step_lam
    | condTest => exact absurd h not_step_cond
    | succNum => exact absurd h not_step_succ
    | predNum => exact absurd h not_step_pred
    | isZeroZero => exact absurd h not_step_isZero
    | isZeroSucc => exact absurd h not_step_isZero
    | succArg => exact absurd h not_step_succ
    | predArg => exact absurd h not_step_pred
    | isZeroArg => exact absurd h not_step_isZero
    | pcondTest => exact absurd h not_step_pcond
    | pcondConst => exact ht.1.1.1.elim
    | pcondTT => exact ht.1.1.1.elim
    | pcondFF => exact ht.1.1.1.elim
    | pcondLeft => exact ht.1.1.elim
    | pcondRight => exact ht.1.1.1.elim

open Relation in
/-- **Reduction is Church–Rosser.** For closed terms, if `M →* M₂` and `M →* M₃`, then `M₂` and
`M₃` reduce to a common term. (Plotkin, *LCF considered as a programming language*, Section 4,
states it for terms in general.) -/
theorem Steps.churchRosser {A : Ty} {t t₁ t₂ : Tm [] A} (h₁ : Steps t t₁) (h₂ : Steps t t₂) :
    Join Steps t₁ t₂ :=
  church_rosser (fun _ _ _ hb hc => (Step.diamond hb hc).imp fun _ h => ⟨h.1, h.2.to_reflTransGen⟩)
    h₁ h₂

/-- A reduction sequence out of a normal form is empty. -/
theorem Steps.eq_of_normal {A : Ty} {t u : Tm [] A} (h : Steps t u) (ht : ∀ v, ¬ Step t v) :
    t = u := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨v, hv, -⟩
  · rfl
  · exact absurd hv (ht v)

/-- **`Eval_PA` is well defined.** A program evaluates to at most one constant. (Plotkin, *LCF
considered as a programming language*, Section 4.) -/
theorem EvalPA.unique {σ : Ground} {M c c' : Program σ} (h : EvalPA M c) (h' : EvalPA M c') :
    c = c' := by
  obtain ⟨d, hd, hd'⟩ := Steps.churchRosser h.1 h'.1
  exact (hd.eq_of_normal fun _ => h.2.not_step).trans (hd'.eq_of_normal fun _ => h'.2.not_step).symm

/-! ### Programs without a value -/

/-- **A criterion for having no value.** If a predicate holds of a program, is preserved by
reduction, and holds of no constant, then the program has no value. -/
theorem not_evalPA_of_invariant {σ : Ground} (P : Program σ → Prop) {M : Program σ} (hM : P M)
    (hstep : ∀ t u, P t → Step t u → P u) (hconst : ∀ t, P t → ¬ IsGroundConst t)
    (c : Program σ) : ¬ EvalPA M c := by
  rintro ⟨hs, hc⟩
  have : P c := by
    clear hc
    induction hs with
    | refl => exact hM
    | tail _ h ih => exact hstep _ _ ih h
  exact hconst c this hc

/-- The terms that `Ω_A` reduces to: `Ω_A` itself and `(λx. x) Ω_A`. -/
def OmegaReduct {A : Ty} (t : Tm [] A) : Prop := t = omega A ∨ t = app (idTm A) (omega A)

theorem OmegaReduct.step {A : Ty} {t u : Tm [] A} (ht : OmegaReduct t) (h : Step t u) :
    OmegaReduct u := by
  rcases ht with rfl | rfl
  · cases h with
    | fix => exact Or.inr rfl
    | appL h => exact absurd h not_step_fix
  · cases h with
    | beta => exact Or.inl rfl
    | appL h => exact absurd h not_step_lam

theorem OmegaReduct.not_isGroundConst {σ : Ground} {t : Tm [] (.base σ)} (ht : OmegaReduct t) :
    ¬ IsGroundConst t := by
  rcases ht with rfl | rfl <;> nofun

/-- **`Ω` diverges.** The program `Ω_σ = Y_σ (λx. x)` of ground type has no value. -/
theorem not_evalPA_omega {σ : Ground} (c : Program σ) : ¬ EvalPA (omega (.base σ)) c :=
  -- Every reduct of `Ω_σ` is `Ω_σ` or `(λx. x) Ω_σ` (`OmegaReduct`), and neither is a constant.
  not_evalPA_of_invariant OmegaReduct (Or.inl rfl) (fun _ _ ht h => ht.step h)
    (fun _ ht => ht.not_isGroundConst) c

/-- The terms that `V ff Ω` reduces to, where `V` is parallel or. -/
private def ParallelOrFFOmegaReduct (t : Tm [] Ty.o) : Prop :=
  t = app (app parallelOr ff) (omega Ty.o) ∨
    t = app (lam (app (app (app (pcond .o) ff) tt) (var .zero))) (omega Ty.o) ∨
    (∃ w, OmegaReduct w ∧ t = app (app (app (pcond .o) ff) tt) w) ∨ OmegaReduct t

/-- **Parallel or with `ff` and a divergent argument diverges.** `V ff Ω` has no value, where `V`
is parallel or. -/
theorem not_evalPA_parallelOr_ff_omega (c : Program .o) :
    ¬ EvalPA (app (app parallelOr ff) (omega Ty.o)) c := by
  -- Every reduct of `V ff Ω` is among `ParallelOrFFOmegaReduct`: it reduces to `:⊃ ff tt Ω`,
  -- whose reducts come from reducing `Ω` or from `:⊃ ff M N → N`, which returns `Ω`.
  refine not_evalPA_of_invariant ParallelOrFFOmegaReduct (Or.inl rfl) ?_ ?_ c
  · rintro t u (rfl | rfl | ⟨w, hw, rfl⟩ | ht) h
    · cases h with
      | appL h =>
        cases h with
        | beta => exact Or.inr (Or.inl rfl)
        | appL h => exact absurd h not_step_lam
    · cases h with
      | beta => exact Or.inr (Or.inr (Or.inl ⟨_, Or.inl rfl, rfl⟩))
      | appL h => exact absurd h not_step_lam
    · cases h with
      | pcondConst hc => exact absurd hc hw.not_isGroundConst
      | pcondFF => exact Or.inr (Or.inr (Or.inr hw))
      | pcondRight h => exact Or.inr (Or.inr (Or.inl ⟨_, hw.step h, rfl⟩))
      | appL h =>
        rcases step_pcond₂_inv h with ⟨L', hL, -⟩ | ⟨M', hM, -⟩
        · exact absurd hL not_step_ff
        · exact absurd hM not_step_tt
    · exact Or.inr (Or.inr (Or.inr (ht.step h)))
  · rintro t (rfl | rfl | ⟨w, -, rfl⟩ | ht)
    · nofun
    · nofun
    · nofun
    · exact ht.not_isGroundConst

/-- The terms that `(λp q. ⊃ p tt q) Ω tt` reduces to. -/
private def SequentialOrOmegaTTReduct (t : Tm [] Ty.o) : Prop :=
  t = app (app sequentialOr (omega Ty.o)) tt ∨
    t = app (lam (app (app (app (cond .o) (omega Ty.o)) tt) (var .zero))) tt ∨
    ∃ w, OmegaReduct w ∧ t = app (app (app (cond .o) w) tt) tt

/-- **Sequential or does not return `tt` on a divergent first argument.** `(λp q. ⊃ p tt q) Ω tt`
has no value, as the conditional first evaluates `Ω`; parallel or returns `tt` on the same
arguments (`evalPA_parallelOr_omega_tt`). -/
theorem not_evalPA_sequentialOr_omega_tt (c : Program .o) :
    ¬ EvalPA (app (app sequentialOr (omega Ty.o)) tt) c := by
  refine not_evalPA_of_invariant SequentialOrOmegaTTReduct (Or.inl rfl) ?_ ?_ c
  · rintro t u (rfl | rfl | ⟨w, hw, rfl⟩) h
    · cases h with
      | appL h =>
        cases h with
        | beta => exact Or.inr (Or.inl rfl)
        | appL h => exact absurd h not_step_lam
    · cases h with
      | beta => exact Or.inr (Or.inr ⟨_, Or.inl rfl, rfl⟩)
      | appL h => exact absurd h not_step_lam
    · cases h with
      | condTT => exact absurd hw (by rintro (h | h) <;> cases h)
      | condFF => exact absurd hw (by rintro (h | h) <;> cases h)
      | appL h =>
        obtain ⟨L', hL, rfl⟩ := step_cond₂_inv h
        exact Or.inr (Or.inr ⟨L', hw.step hL, rfl⟩)
  · rintro t (rfl | rfl | ⟨w, -, rfl⟩) <;> nofun

/-- **Parallel or returns `tt` on a divergent first argument and `tt`.** `V Ω tt` evaluates to
`tt`, by the rule `:⊃ L c c → c`. -/
theorem evalPA_parallelOr_omega_tt : EvalPA (app (app parallelOr (omega Ty.o)) tt) tt :=
  ⟨.head (.appL .beta) (.head .beta (.single (.pcondConst .tt))), .tt⟩

/-! ### The operational preorder -/

/-- **Injective renamings.** A renaming sends distinct variables to distinct variables. -/
def RenInjective {Γ Δ : List Ty} (ρ : Ren Γ Δ) : Prop :=
  ∀ {B : Ty} (x y : Var Γ B), ρ x = ρ y → x = y

/-- **Contexts.** A context `C : Ctx Γ A Δ B` is a term of type `B` in the context `Δ` with any
number of occurrences of a hole for a term of type `A` in the context `Γ`, at any depth and under
any binders. Each occurrence of the hole carries a renaming `ρ` from `Γ` to the context of the
occurrence, which says which variable around the occurrence each variable of the term put into
the hole denotes; the renaming is injective, since Plotkin's variables are names: distinct
input variables are sent to distinct variables in scope. As terms are typed in their context,
every variable of `Γ` is sent to some variable around each occurrence. The other constructors
build terms around the holes: a term without holes, an abstraction, and an application.
(Plotkin, *LCF considered as a programming language*, Section 2, contexts `C[·, …, ·]`.) -/
inductive Ctx (Γ : List Ty) (A : Ty) : List Ty → Ty → Type where
  /-- An occurrence of the hole, in the context `Δ`; `ρ` renames the variables of `Γ` into the
  scope at this occurrence, where they may refer to surrounding binders or remain free in `Δ`. -/
  | hole {Δ : List Ty} (ρ : Ren Γ Δ) (hρ : RenInjective ρ) : Ctx Γ A Δ A
  /-- A term without holes. -/
  | term {Δ : List Ty} {B : Ty} : Tm Δ B → Ctx Γ A Δ B
  /-- An abstraction. -/
  | lam {Δ : List Ty} {B C : Ty} : Ctx Γ A (B :: Δ) C → Ctx Γ A Δ (B ⇒ C)
  /-- An application. -/
  | app {Δ : List Ty} {B C : Ty} : Ctx Γ A Δ (B ⇒ C) → Ctx Γ A Δ B → Ctx Γ A Δ C

/-- **Filling the holes of a context** with a term `M`, written `C[M]`: each occurrence of the hole
becomes `M` with its variables renamed into the scope at that occurrence, as the occurrence says.
They may refer to binders around the occurrence or remain free in the output context; if the output
context is empty, no variable can remain free. -/
def Ctx.plug {Γ : List Ty} {A : Ty} : {Δ : List Ty} → {B : Ty} → Ctx Γ A Δ B → Tm Γ A → Tm Δ B
  | _, _, .hole ρ _, t => t.rename ρ
  | _, _, .term s, _ => s
  | _, _, .lam c, t => .lam (c.plug t)
  | _, _, .app c d, t => .app (c.plug t) (d.plug t)

/-- **The operational preorder of PCF with the parallel conditional.** For terms `M` and `N` of the
same type in the same context, `M ⊑_PA N` when for every context `C` such that `C[M]` and `C[N]`
are programs, `Eval_PA (C[M]) = c` implies `Eval_PA (C[N]) = c`. The contexts are those of `Ctx`:
any number of holes, under any binders, filled simultaneously, with a separately chosen injective
renaming at each occurrence. This is a variant of Plotkin's test (*LCF considered as a programming
language*, Section 4, for the language `L_PA`), which replaces one term by the other in a program
context `C[·]`; no equivalence of the two is proved here. -/
def ApproxPA {Γ : List Ty} {A : Ty} (M N : Tm Γ A) : Prop :=
  ∀ (σ : Ground) (C : Ctx Γ A [] (.base σ)) (c : Program σ),
    EvalPA (C.plug M) c → EvalPA (C.plug N) c

/-- **Operational equivalence of PCF with the parallel conditional.** `M ≃_PA N` when `M ⊑_PA N`
and `N ⊑_PA M`. -/
def EquivPA {Γ : List Ty} {A : Ty} (M N : Tm Γ A) : Prop := ApproxPA M N ∧ ApproxPA N M

theorem ApproxPA.refl {Γ : List Ty} {A : Ty} (M : Tm Γ A) : ApproxPA M M := fun _ _ _ h => h

theorem ApproxPA.trans {Γ : List Ty} {A : Ty} {M N P : Tm Γ A} (h₁ : ApproxPA M N)
    (h₂ : ApproxPA N P) : ApproxPA M P := fun σ C c h => h₂ σ C c (h₁ σ C c h)

/-! ### Operational equivalence of PCF -/

theorem Ctx.isSequential_plug_of_isSequential_plug {Γ : List Ty} {A : Ty} {Δ : List Ty}
    {B : Ty} (C : Ctx Γ A Δ B) {M N : Tm Γ A} (hM : (C.plug M).IsSequential)
    (hN : N.IsSequential) : (C.plug N).IsSequential := by
  induction C with
  | hole ρ _ => exact (isSequential_rename ρ N).2 hN
  | term s => exact hM
  | lam c ih => exact ih hM
  | app c d ihc ihd => exact ⟨ihc hM.1, ihd hM.2⟩

/-- **Operational equivalence of PCF.** Let $M$ and $N$ be terms of the same type in the same
context. Then $M \approx_A N$ when $M$ and $N$ are terms of PCF, that is, they contain no
parallel conditional, and the following holds for every ground type $\sigma$,
every context $C$ such that $C[M]$ and $C[N]$ are programs of PCF of type $\sigma$ (closed terms
of type $\sigma$ without the parallel conditional), and every closed term $c$ of type $\sigma$:
$\mathrm{Eval}(C[M]) = c$ if and only if $\mathrm{Eval}(C[N]) = c$. Here
$\mathrm{Eval}(P) = c$ means that $c$ is a constant ($\mathit{tt}$, $\mathit{ff}$ or a
numeral) to which $P$ reduces in finitely many steps of the immediate reduction of PCF with the
parallel conditional. The contexts are those of the operational preorder of that language: any
number of occurrences of the hole, under any binders, filled simultaneously, with a separately
chosen injective renaming of the variables of the terms' context at each occurrence. Plotkin
puts the same term, with the same names of variables, into every hole of a program context
$C[\,\cdot\,]$; here each occurrence of the hole may rename the variables differently.

Source: G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer
Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>,
Section 4. -/
def EquivA {Γ : List Ty} {A : Ty} (M N : Tm Γ A) : Prop :=
  M.IsSequential ∧ N.IsSequential ∧
    ∀ (σ : Ground) (C : Ctx Γ A [] (.base σ)), (C.plug M).IsSequential →
      (C.plug N).IsSequential → ∀ c : Program σ, EvalPA (C.plug M) c ↔ EvalPA (C.plug N) c

theorem EquivA.refl {Γ : List Ty} {A : Ty} {M : Tm Γ A} (hM : M.IsSequential) : EquivA M M :=
  ⟨hM, hM, fun _ _ _ _ _ => Iff.rfl⟩

theorem EquivA.symm {Γ : List Ty} {A : Ty} {M N : Tm Γ A} (h : EquivA M N) : EquivA N M :=
  ⟨h.2.1, h.1, fun σ C hN hM c => (h.2.2 σ C hM hN c).symm⟩

theorem EquivA.trans {Γ : List Ty} {A : Ty} {M N P : Tm Γ A} (h₁ : EquivA M N)
    (h₂ : EquivA N P) : EquivA M P :=
  ⟨h₁.1, h₂.2.1, fun σ C hM hP c =>
    have hN := C.isSequential_plug_of_isSequential_plug hM h₁.2.1
    (h₁.2.2 σ C hM hN c).trans (h₂.2.2 σ C hN hP c)⟩

end Tm

end Cslib.Languages.LambdaCalculus.PlotkinPCF
