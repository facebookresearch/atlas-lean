/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Safety
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.StrongNorm
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.CallByName
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBetaConfluence
public import Cslib.Foundations.Relation.Termination

/-! # Call-by-value and call-by-name agree on simply typed terms

On closed simply typed locally nameless λ-terms, call-by-value reduction and call-by-name (weak
head) reduction both reach a value, and the two values reduce to the same β-normal form, which is
the unique β-normal form of the term. The two values can differ, so the strategies agree only up
to β-conversion.

Both strategies are sub-relations of full β-reduction. Termination is inherited from strong
normalization of full β-reduction on simply typed terms, and agreement, like uniqueness of the
β-normal form, follows from confluence of full β-reduction. No normalization or confluence
argument is repeated here.

## Main definitions

* `CBV`: left-to-right call-by-value reduction. The function of an application is reduced first,
  when the argument is locally closed, then the argument, and a β-redex fires only when its
  abstraction is locally closed and its argument is a value.

## Main statements

* `CBV.fullBeta`, `cbn_fullBeta`: every step of either strategy is a full β step.
* `cbv_progress`, `cbn_progress`: a closed typed term is a value or takes a step.
* `cbv_terminates`, `cbn_terminates`: from a closed typed term each strategy reaches a value.
* `normalForm_unique`: a term has at most one β-normal form.
* `agreement`: the term and the two values reduce to one β-normal form.

The last four assume that names are inexhaustible (`HasFresh Var`): outside every finite set of
names there is another name. Without it the cofinite premise of the abstraction rule can be
vacuous; for `Var = Empty` the self-application `(λx. x x) (λx. x x)` is typable and neither
strategy reaches a value from it.

## Representation

Values are the locally closed abstractions (`Term.Value`). For a closed typed term these are
exactly the weak head normal forms that call-by-name reduction reaches.

## References

* G. D. Plotkin, *Call-by-name, call-by-value and the λ-calculus*, Theoretical Computer Science
  1(2):125-159, 1975, Section 1 (the two calling mechanisms).
* J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*, Cambridge University Press, 1989,
  Section 4.1 (the Church-Rosser property and unique normal forms) and Section 4.4 (strong
  normalization). The agreement statement is derived from these two results.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc.StrategyAgreement

universe u v

open Untyped Untyped.Term

variable {Var : Type u} {Base : Type v}

/-- **Call-by-value reduction.** One left-to-right call-by-value step on locally nameless terms.
A β-redex `(λ. M) N` fires only when the abstraction `λ. M` is locally closed and the argument
`N` is a value. Otherwise a step of the function of an application lifts to the application when
the argument is locally closed, and a step of the argument lifts once the function is a value.
Nothing reduces under an abstraction. -/
inductive CBV : Term Var → Term Var → Prop
  /-- A β-redex whose abstraction is locally closed and whose argument is a value. -/
  | beta {M N : Term Var} : LC (abs M) → Value N → CBV (app (abs M) N) (M ^ N)
  /-- Reduce the function of an application whose argument is locally closed. -/
  | appFun {M M' N : Term Var} : LC N → CBV M M' → CBV (app M N) (app M' N)
  /-- Reduce the argument of an application whose function is a value. -/
  | appArg {V N N' : Term Var} : Value V → CBV N N' → CBV (app V N) (app V N')

private theorem value_lc {t : Term Var} (h : Value t) : LC t := by
  cases h
  assumption

/-- **Call-by-value steps are full β steps.** If a λ-term $a$ takes one call-by-value step to
$b$, then $a$ takes one full β-reduction step to $b$. -/
theorem CBV.fullBeta {a b : Term Var} (h : CBV a b) : FullBeta a b := by
  induction h with
  | beta hM hN => exact Xi.base (Beta.beta hM (value_lc hN))
  | appFun hN _ ih => exact Xi.appR hN ih
  | appArg hV _ ih => exact Xi.appL (value_lc hV) ih

/-- **Call-by-name steps are full β steps.** If a λ-term $a$ takes one call-by-name (weak head)
step to $b$, then $a$ takes one full β-reduction step to $b$. -/
theorem cbn_fullBeta {a b : Term Var} (h : CBN a b) : FullBeta a b := by
  induction h with
  | base h => exact Xi.base h
  | app hZ _ ih => exact Xi.appR hZ ih

/-- **Call-by-value progress.** A closed simply typed λ-term is an abstraction (a value) or takes
a call-by-value step. -/
theorem cbv_progress {t : Term Var} {τ : Ty Base} (ht : Typing [] t τ) :
    t.Value ∨ ∃ t', CBV t t' := by
  generalize eq : ([] : Context Var (Ty Base)) = Γ at ht
  induction ht with
  | var hwf hmem => subst eq; simp at hmem
  | abs L h _ => exact Or.inl (Value.abs _ (LC.abs L _ fun x hx => (h x hx).lc))
  | app h₁ h₂ ih₁ ih₂ =>
    right
    rcases ih₁ eq with hv | ⟨M', hM'⟩
    · rcases ih₂ eq with hv₂ | ⟨N', hN'⟩
      · cases hv with
        | abs M hlc => exact ⟨_, CBV.beta hlc hv₂⟩
      · exact ⟨_, CBV.appArg hv hN'⟩
    · exact ⟨_, CBV.appFun h₂.lc hM'⟩

/-- **Call-by-name progress.** A closed simply typed λ-term is an abstraction (a value) or takes a
call-by-name step. -/
theorem cbn_progress {t : Term Var} {τ : Ty Base} (ht : Typing [] t τ) :
    t.Value ∨ ∃ t', CBN t t' := by
  generalize eq : ([] : Context Var (Ty Base)) = Γ at ht
  induction ht with
  | var hwf hmem => subst eq; simp at hmem
  | abs L h _ => exact Or.inl (Value.abs _ (LC.abs L _ fun x hx => (h x hx).lc))
  | app h₁ h₂ ih₁ _ =>
    right
    rcases ih₁ eq with hv | ⟨M', hM'⟩
    · cases hv with
      | abs M hlc => exact ⟨_, CBN.base (Beta.beta hlc h₂.lc)⟩
    · exact ⟨_, CBN.app h₂.lc hM'⟩

private theorem typing_of_steps [HasFresh Var] {R : Term Var → Term Var → Prop}
    (hR : ∀ {a b}, R a b → FullBeta a b) {Γ : Context Var (Ty Base)} {t t' : Term Var}
    {τ : Ty Base} (ht : Typing Γ t τ) (h : Relation.ReflTransGen R t t') : Typing Γ t' τ := by
  classical
  induction h with
  | refl => exact ht
  | tail _ hs ih => exact FullBeta.preservation (hR hs) ih

private theorem steps_fullBeta {R : Term Var → Term Var → Prop}
    (hR : ∀ {a b}, R a b → FullBeta a b) {a b : Term Var} (h : Relation.ReflTransGen R a b) :
    Relation.ReflTransGen FullBeta a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hR hs)

/-- A sub-relation `R` of full β-reduction with progress on closed simply typed terms reaches a
value from every closed simply typed term, assuming names are inexhaustible (`HasFresh Var`). -/
private theorem terminates_of_progress [HasFresh Var] {R : Term Var → Term Var → Prop}
    (hR : ∀ {a b}, R a b → FullBeta a b)
    (hprog : ∀ {t : Term Var} {τ : Ty Base}, Typing [] t τ → t.Value ∨ ∃ t', R t t')
    {t : Term Var} {τ : Ty Base} (ht : Typing [] t τ) :
    ∃ v, Relation.ReflTransGen R t v ∧ v.Value := by
  classical
  obtain ⟨n, hn, hnorm⟩ := ((strong_norm ht).of_le fun _ _ h => hR h).normalizable
  exact ⟨n, hn, (hprog (typing_of_steps hR ht hn)).resolve_right hnorm⟩

/-- **Call-by-value terminates on simply typed terms.** Assume that outside every finite set of
names there is another name. From every closed simply typed λ-term $t$, call-by-value reduction
reaches a value: some abstraction $v$ with $t \to_v^* v$. -/
theorem cbv_terminates [HasFresh Var] {t : Term Var} {τ : Ty Base} (ht : Typing [] t τ) :
    ∃ v, Relation.ReflTransGen CBV t v ∧ v.Value :=
  terminates_of_progress CBV.fullBeta cbv_progress ht

/-- **Call-by-name terminates on simply typed terms.** Assume that outside every finite set of
names there is another name. From every closed simply typed λ-term $t$, call-by-name reduction
reaches a weak head normal form: some abstraction $w$ with $t \to_n^* w$. -/
theorem cbn_terminates [HasFresh Var] {t : Term Var} {τ : Ty Base} (ht : Typing [] t τ) :
    ∃ w, Relation.ReflTransGen CBN t w ∧ w.Value :=
  terminates_of_progress cbn_fullBeta cbn_progress ht

/-- **β-normal forms are unique.** Assume that outside every finite set of names there is another
name. If a λ-term $t$ reduces by full β-reduction to terms $n$ and $n'$, neither of which takes a
full β-reduction step, then $n = n'$. -/
theorem normalForm_unique [HasFresh Var] {t n n' : Term Var}
    (hn : Relation.ReflTransGen FullBeta t n) (hnorm : Relation.Normal FullBeta n)
    (hn' : Relation.ReflTransGen FullBeta t n') (hnorm' : Relation.Normal FullBeta n') :
    n = n' := by
  classical
  obtain ⟨d, hnd, hn'd⟩ := confluent_fullBeta hn hn'
  rw [hnorm.reflTransGen_eq hnd, hnorm'.reflTransGen_eq hn'd]

/-- **Call-by-value and call-by-name agree up to β.** Assume that outside every finite set of
names there is another name, and let $t$ be a closed simply typed λ-term. Call-by-value reduction
takes $t$ to a value $v$, call-by-name reduction takes $t$ to a value $w$, and $t$, $v$ and $w$
all reduce by full β-reduction to one β-normal form $n$. In particular $v =_\beta w$. -/
theorem agreement [HasFresh Var] {t : Term Var} {τ : Ty Base} (ht : Typing [] t τ) :
    ∃ v w n, Relation.ReflTransGen CBV t v ∧ v.Value ∧ Relation.ReflTransGen CBN t w ∧
      w.Value ∧ Relation.ReflTransGen FullBeta t n ∧ Relation.Normal FullBeta n ∧
      Relation.ReflTransGen FullBeta v n ∧ Relation.ReflTransGen FullBeta w n := by
  classical
  obtain ⟨v, hv, hvv⟩ := cbv_terminates ht
  obtain ⟨w, hw, hwv⟩ := cbn_terminates ht
  obtain ⟨n, hn, hnorm⟩ := (strong_norm ht).normalizable
  have toN : ∀ {u}, Relation.ReflTransGen FullBeta t u → Relation.ReflTransGen FullBeta u n := by
    intro u hu
    obtain ⟨d, hud, hnd⟩ := confluent_fullBeta hu hn
    have e := hnorm.reflTransGen_eq hnd
    subst e
    exact hud
  exact ⟨v, w, n, hv, hvv, hw, hwv, hn, hnorm, toN (steps_fullBeta CBV.fullBeta hv),
    toN (steps_fullBeta cbn_fullBeta hw)⟩

end Cslib.LambdaCalculus.LocallyNameless.Stlc.StrategyAgreement
