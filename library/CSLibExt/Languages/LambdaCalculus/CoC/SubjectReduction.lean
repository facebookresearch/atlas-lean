/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/ProgramVerification/CoCStrongNormalization.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e): the statement of `subject_reduction`, problem
`coc_strong_normalization`.
Copyright 2026 Lean FRO, LLC.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Kim Morrison (submitter)

Attribution and modification notice (Apache License 2.0, Section 4): the statement is unchanged;
ATLAS placed it in the namespace below with its own docstring, and this file supplies a proof.
lean-eval ships no `NOTICE` file.
-/

module

public import CSLibExt.Languages.LambdaCalculus.CoC.Typing
public import Mathlib.Logic.Relation

/-!
# Subject reduction for the calculus of constructions with universes

For the calculus of constructions with universes of
`CSLibExt.Languages.LambdaCalculus.CoC.Typing`, typing is preserved by one-step beta reduction:
if `Γ ⊢ t : A` and `t` reduces to `t'` in one step, then `Γ ⊢ t' : A` (`subject_reduction`).

The proof is by induction on the typing derivation, with a case analysis of the reduction step.
It uses, in this order:

* the algebra of shifting (`lift`) and substitution (`subst`) of de Bruijn indices, and the
  closure of reduction and conversion under both;
* the Church–Rosser property of beta reduction, through parallel reduction and complete
  developments, and from it the injectivity of products up to conversion;
* generation for products and abstractions, weakening, substitution, validity (every type is
  typed by a sort, since every sort of this system has a type) and conversion of the most recent
  context entry.

Luo proves subject reduction for his extended calculus of constructions, which has cumulative
universes and $\Sigma$-types, along the same route. Here conversion of a context entry is derived
from weakening and substitution rather than proved by its own induction.

## References

* [Z. Luo, *An Extended Calculus of Constructions*
  (Theorem 3.1.1; Lemmas 3.2.4 and 3.2.5; Theorems 3.2.6 to 3.2.8)][luo1990ecc]
-/

namespace MathlibExt.TheoryOfComputation.CoCStrongNormalizationWanted
namespace ProgramVerification
namespace CoCStrongNormalization

/-! ### Shifting and substitution -/

/-- **Shifting a variable.** Shifting the variable $\#i$ by $d$ above the cutoff $c$ gives $\#i$ if
$i < c$ and $\#(i + d)$ otherwise. -/
public theorem lift_var (d c i : Nat) :
    lift d c (.var i) = .var (if i < c then i else i + d) := by
  by_cases h : i < c <;> simp [lift, h]

/-- **Shifting by zero.** Shifting a term by $0$, above any cutoff, does not change it. -/
public theorem lift_zero (c : Nat) (t : Tm) : lift 0 c t = t := by
  induction t generalizing c with
  | var i => simp [lift_var]
  | srt s => rfl
  | app f a ihf iha => simp only [lift, ihf, iha]
  | lam A b ihA ihb => simp only [lift, ihA, ihb]
  | pi A B ihA ihB => simp only [lift, ihA, ihB]

/-- **Two shifts in a row.** Let $c \le c' \le c + d$. Shifting a term by $d$ above the cutoff $c$
and then by $d'$ above the cutoff $c'$ shifts it by $d + d'$ above the cutoff $c$. -/
public theorem lift_lift (d d' : Nat) {c c' : Nat} (t : Tm) (h₁ : c ≤ c') (h₂ : c' ≤ c + d) :
    lift d' c' (lift d c t) = lift (d + d') c t := by
  induction t generalizing c c' with
  | var i =>
    by_cases h : i < c <;>
      simp (disch := omega) only [lift_var, ite_eq_left, ite_eq_right, Nat.add_assoc]
  | srt s => rfl
  | app f a ihf iha => simp only [lift, ihf h₁ h₂, iha h₁ h₂]
  | lam A b ihA ihb =>
    simp only [lift, ihA h₁ h₂, ihb (c := c + 1) (c' := c' + 1) (by omega) (by omega)]
  | pi A B ihA ihB =>
    simp only [lift, ihA h₁ h₂, ihB (c := c + 1) (c' := c' + 1) (by omega) (by omega)]

/-- **Shifts commute.** Let $c \le c'$. Shifting a term by $d'$ above the cutoff $c'$ and then by
$d$ above the cutoff $c$ is the same as shifting it by $d$ above the cutoff $c$ and then by $d'$
above the cutoff $c' + d$. -/
public theorem lift_lift_comm (d d' : Nat) {c c' : Nat} (t : Tm) (h : c ≤ c') :
    lift d c (lift d' c' t) = lift d' (c' + d) (lift d c t) := by
  induction t generalizing c c' with
  | var i =>
    by_cases h₁ : i < c <;> by_cases h₂ : i < c' <;>
      simp (disch := omega) only [lift_var, ite_eq_left, ite_eq_right, Nat.add_right_comm]
  | srt s => rfl
  | app f a ihf iha => simp only [lift, ihf h, iha h]
  | lam A b ihA ihb =>
    simp only [lift, ihA h, ihb (c := c + 1) (c' := c' + 1) (by omega), Nat.add_right_comm]
  | pi A B ihA ihB =>
    simp only [lift, ihA h, ihB (c := c + 1) (c' := c' + 1) (by omega), Nat.add_right_comm]

/-- **Substitution in a smaller variable.** If $i < k$, then substituting a term $u$ for the
variable $\#k$ leaves $\#i$ unchanged: $(\#i)[k := u] = \#i$. -/
public theorem subst_var_lt {k i : Nat} (u : Tm) (h : i < k) : subst k u (.var i) = .var i := by
  simp [subst, h]

/-- **Substitution in the variable itself.** Substituting a term $u$ for the variable $\#k$ in $\#k$
gives $u$ with every free variable raised by $k$. -/
public theorem subst_var_eq (k : Nat) (u : Tm) : subst k u (.var k) = lift k 0 u := by
  simp [subst]

/-- **Substitution in a larger variable.** If $k < i$, then substituting a term $u$ for the variable
$\#k$ lowers $\#i$ by one: $(\#i)[k := u] = \#(i - 1)$. -/
public theorem subst_var_gt {k i : Nat} (u : Tm) (h : k < i) :
    subst k u (.var i) = .var (i - 1) := by
  simp [subst, Nat.not_lt.2 (Nat.le_of_lt h), Nat.ne_of_gt h]

/-- **Substitution for a variable that a shift skips.** Let $c \le k \le c + d$. Shifting a term by
$d + 1$ above the cutoff $c$ and then substituting any term $u$ for the variable $\#k$ is the same
as shifting it by $d$ above the cutoff $c$. -/
public theorem subst_lift (k : Nat) (u : Tm) {d c : Nat} (t : Tm) (h₁ : c ≤ k) (h₂ : k ≤ c + d) :
    subst k u (lift (d + 1) c t) = lift d c t := by
  induction t generalizing c k with
  | var i =>
    rw [lift_var, lift_var]
    by_cases h : i < c
    · rw [ite_eq_left h, ite_eq_left h, subst_var_lt u (by omega)]
    · rw [ite_eq_right h, ite_eq_right h, subst_var_gt u (by omega), ← Nat.add_assoc,
        Nat.add_sub_cancel]
  | srt s => rfl
  | app f a ihf iha => simp only [lift, subst, ihf k h₁ h₂, iha k h₁ h₂]
  | lam A b ihA ihb =>
    simp only [lift, subst, ihA k h₁ h₂, ihb (k + 1) (c := c + 1) (by omega) (by omega)]
  | pi A B ihA ihB =>
    simp only [lift, subst, ihA k h₁ h₂, ihB (k + 1) (c := c + 1) (by omega) (by omega)]

/-- **Shifting after a substitution, with a low cutoff.** Write $t[k := u]$ for $t$ with $u$
substituted for the variable $\#k$, and let $c \le k$. Shifting $t[k := u]$ by $d$ above the cutoff
$c$ gives $t'[k + d := u]$, where $t'$ is $t$ shifted by $d$ above the cutoff $c$. -/
public theorem lift_subst_le (d : Nat) {c k : Nat} (u t : Tm) (h : c ≤ k) :
    lift d c (subst k u t) = subst (k + d) u (lift d c t) := by
  induction t generalizing c k with
  | var i =>
    rcases Nat.lt_trichotomy i k with hi | rfl | hi
    · rw [subst_var_lt u hi, lift_var]
      by_cases h' : i < c
      · rw [ite_eq_left h', subst_var_lt u (by omega)]
      · rw [ite_eq_right h', subst_var_lt u (by omega)]
    · rw [subst_var_eq, lift_var, ite_eq_right (by omega : ¬i < c), subst_var_eq,
        lift_lift i d u (Nat.zero_le c) (by omega)]
    · rw [subst_var_gt u hi, lift_var, lift_var, ite_eq_right (by omega : ¬i - 1 < c),
        ite_eq_right (by omega : ¬i < c), subst_var_gt u (by omega)]
      congr 1; omega
  | srt s => rfl
  | app f a ihf iha => simp only [lift, subst, ihf h, iha h]
  | lam A b ihA ihb =>
    simp only [lift, subst, ihA h, ihb (c := c + 1) (k := k + 1) (by omega), Nat.add_right_comm]
  | pi A B ihA ihB =>
    simp only [lift, subst, ihA h, ihB (c := c + 1) (k := k + 1) (by omega), Nat.add_right_comm]

/-- **Shifting after a substitution, with a high cutoff.** Write $t[k := u]$ for $t$ with $u$
substituted for the variable $\#k$, and let $k \le c$. Shifting $t[k := u]$ by $d$ above the cutoff
$c$ gives $t'[k := u']$, where $t'$ is $t$ shifted by $d$ above the cutoff $c + 1$ and $u'$ is $u$
shifted by $d$ above the cutoff $c - k$. -/
public theorem lift_subst_ge (d : Nat) {c k : Nat} (u t : Tm) (h : k ≤ c) :
    lift d c (subst k u t) = subst k (lift d (c - k) u) (lift d (c + 1) t) := by
  induction t generalizing c k with
  | var i =>
    rcases Nat.lt_trichotomy i k with hi | rfl | hi
    · rw [subst_var_lt u hi, lift_var, lift_var, ite_eq_left (by omega : i < c),
        ite_eq_left (by omega : i < c + 1), subst_var_lt _ hi]
    · rw [subst_var_eq, lift_var, ite_eq_left (by omega : i < c + 1), subst_var_eq,
        lift_lift_comm i d u (Nat.zero_le (c - i)), Nat.sub_add_cancel h]
    · rw [subst_var_gt u hi, lift_var, lift_var]
      by_cases h' : i < c + 1
      · rw [ite_eq_left (by omega : i - 1 < c), ite_eq_left h', subst_var_gt _ hi]
      · rw [ite_eq_right (by omega : ¬i - 1 < c), ite_eq_right h', subst_var_gt _ (by omega)]
        congr 1; omega
  | srt s => rfl
  | app f a ihf iha => simp only [lift, subst, ihf h, iha h]
  | lam A b ihA ihb =>
    simp only [lift, subst, ihA h, ihb (c := c + 1) (k := k + 1) (by omega),
      Nat.add_sub_add_right]
  | pi A B ihA ihB =>
    simp only [lift, subst, ihA h, ihB (c := c + 1) (k := k + 1) (by omega),
      Nat.add_sub_add_right]

private theorem subst_subst (j k : Nat) (v a b : Tm) :
    subst (j + k) v (subst j a b) = subst j (subst k v a) (subst (j + k + 1) v b) := by
  induction b generalizing j with
  | var i =>
    rcases Nat.lt_trichotomy i j with hi | rfl | hi
    · rw [subst_var_lt a hi, subst_var_lt v (by omega), subst_var_lt v (by omega),
        subst_var_lt _ hi]
    · rw [subst_var_eq, subst_var_lt v (by omega), subst_var_eq,
        lift_subst_le i v a (Nat.zero_le k), Nat.add_comm k i]
    · rw [subst_var_gt a hi]
      rcases Nat.lt_trichotomy i (j + k + 1) with hi' | rfl | hi'
      · rw [subst_var_lt v (by omega), subst_var_lt v hi', subst_var_gt _ hi]
      · rw [Nat.add_sub_cancel, subst_var_eq, subst_var_eq,
          subst_lift j _ (d := j + k) (c := 0) v (Nat.zero_le j) (by omega)]
      · rw [subst_var_gt v (by omega), subst_var_gt v hi', subst_var_gt _ (by omega)]
  | srt s => rfl
  | app f a' ihf iha => simp only [subst, ihf, iha]
  | lam A b ihA ihb => simp only [subst, ihA, Nat.add_right_comm j k 1, ihb (j + 1)]
  | pi A B ihA ihB => simp only [subst, ihA, Nat.add_right_comm j k 1, ihB (j + 1)]

/-- **Substitution lemma.** Write $t[k := u]$ for $t$ with $u$ substituted for the variable $\#k$.
For all terms $a$, $b$ and $v$ and every natural number $k$,
$b[0 := a][k := v] = b[k + 1 := v][0 := a[k := v]]$. -/
public theorem subst_subst_zero (k : Nat) (v a b : Tm) :
    subst k v (subst 0 a b) = subst 0 (subst k v a) (subst (k + 1) v b) := by
  simpa using subst_subst 0 k v a b

private theorem subst_var_zero_lift (k : Nat) (t : Tm) :
    subst k (.var 0) (lift 1 (k + 1) t) = t := by
  induction t generalizing k with
  | var i =>
    rcases Nat.lt_trichotomy i k with hi | rfl | hi
    · rw [lift_var, ite_eq_left (by omega : i < k + 1), subst_var_lt _ hi]
    · rw [lift_var, ite_eq_left (by omega : i < i + 1), subst_var_eq, lift_var,
        ite_eq_right (by omega : ¬0 < 0), Nat.zero_add]
    · rw [lift_var, ite_eq_right (by omega : ¬i < k + 1), subst_var_gt _ (by omega),
        Nat.add_sub_cancel]
  | srt s => rfl
  | app f a ihf iha => simp only [lift, subst, ihf, iha]
  | lam A b ihA ihb => simp only [lift, subst, ihA, ihb]
  | pi A B ihA ihB => simp only [lift, subst, ihA, ihB]

/-! ### Reduction and conversion -/

private theorem Step.lift {t t' : Tm} (h : Step t t') (d c : Nat) :
    Step (lift d c t) (lift d c t') := by
  induction h generalizing c with
  | beta A b a =>
    rw [lift_subst_ge d a b (Nat.zero_le c), Nat.sub_zero]
    exact .beta _ _ _
  | appFun a _ ih => exact .appFun _ (ih c)
  | appArg f _ ih => exact .appArg _ (ih c)
  | lamTy b _ ih => exact .lamTy _ (ih c)
  | lamBody A _ ih => exact .lamBody _ (ih (c + 1))
  | piDom B _ ih => exact .piDom _ (ih c)
  | piCod A _ ih => exact .piCod _ (ih (c + 1))

/-- **Beta steps are stable under substitution.** If $t$ reduces to $t'$ in one step, then $t$ with
a term $u$ substituted for the variable $\#k$ reduces in one step to $t'$ with $u$ substituted for
$\#k$. -/
public theorem Step.subst {t t' : Tm} (h : Step t t') (k : Nat) (u : Tm) :
    Step (subst k u t) (subst k u t') := by
  induction h generalizing k with
  | beta A b a =>
    rw [subst_subst_zero]
    exact .beta _ _ _
  | appFun a _ ih => exact .appFun _ (ih k)
  | appArg f _ ih => exact .appArg _ (ih k)
  | lamTy b _ ih => exact .lamTy _ (ih k)
  | lamBody A _ ih => exact .lamBody _ (ih (k + 1))
  | piDom B _ ih => exact .piDom _ (ih k)
  | piCod A _ ih => exact .piCod _ (ih (k + 1))

/-- **Beta conversion is transitive.** If $t$ is convertible to $u$ and $u$ is convertible to $v$,
then $t$ is convertible to $v$. -/
public theorem Conv.trans {t u v : Tm} (h₁ : Conv t u) (h₂ : Conv u v) : Conv t v := by
  induction h₂ with
  | refl => exact h₁
  | fwd _ s ih => exact .fwd ih s
  | bwd _ s ih => exact .bwd ih s

private theorem Conv.symm {t u : Tm} (h : Conv t u) : Conv u t := by
  induction h with
  | refl => exact .refl _
  | fwd _ s ih => exact (Conv.bwd (.refl _) s).trans ih
  | bwd _ s ih => exact (Conv.fwd (.refl _) s).trans ih

private theorem Conv.of_step {t u : Tm} (h : Step t u) : Conv t u := .fwd (.refl t) h

/-- **Beta conversion is stable under shifting.** If $t$ is convertible to $u$, then $t$ shifted by
$d$ above the cutoff $c$ is convertible to $u$ shifted by $d$ above the cutoff $c$. -/
public theorem Conv.lift {t u : Tm} (h : Conv t u) (d c : Nat) :
    Conv (lift d c t) (lift d c u) := by
  induction h with
  | refl => exact .refl _
  | fwd _ s ih => exact .fwd ih (s.lift d c)
  | bwd _ s ih => exact .bwd ih (s.lift d c)

/-- **Beta conversion is stable under substitution.** If $t$ is convertible to $u$, then $t$ with a
term $w$ substituted for the variable $\#k$ is convertible to $u$ with $w$ substituted for $\#k$. -/
public theorem Conv.subst {t u : Tm} (h : Conv t u) (k : Nat) (w : Tm) :
    Conv (subst k w t) (subst k w u) := by
  induction h with
  | refl => exact .refl _
  | fwd _ s ih => exact .fwd ih (s.subst k w)
  | bwd _ s ih => exact .bwd ih (s.subst k w)

private theorem Conv.of_reflTransGen {t u : Tm} (h : Relation.ReflTransGen Step t u) :
    Conv t u := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact .fwd ih s

/-! ### Confluence -/

/-- **Parallel beta reduction.** Any set of the beta redexes of a term, possibly none, is contracted
at once: variables and sorts reduce to themselves, an application, an abstraction and a product
reduce in both of their parts, and a redex $(\lambda (x : A).\, b)\, a$ also reduces to $b'[a'/x]$
if $b$ reduces to $b'$ and $a$ to $a'$. -/
public inductive Par : Tm → Tm → Prop where
  | var (i : Nat) : Par (.var i) (.var i)
  | srt (s : Srt) : Par (.srt s) (.srt s)
  | app {f f' a a' : Tm} : Par f f' → Par a a' → Par (.app f a) (.app f' a')
  | lam {A A' b b' : Tm} : Par A A' → Par b b' → Par (.lam A b) (.lam A' b')
  | pi {A A' B B' : Tm} : Par A A' → Par B B' → Par (.pi A B) (.pi A' B')
  | beta {A b b' a a' : Tm} : Par b b' → Par a a' → Par (.app (.lam A b) a) (subst 0 a' b')

private theorem Par.refl (t : Tm) : Par t t := by
  induction t with
  | var i => exact .var i
  | srt s => exact .srt s
  | app f a ihf iha => exact .app ihf iha
  | lam A b ihA ihb => exact .lam ihA ihb
  | pi A B ihA ihB => exact .pi ihA ihB

private theorem Par.of_step {t u : Tm} (h : Step t u) : Par t u := by
  induction h with
  | beta A b a => exact .beta (.refl b) (.refl a)
  | appFun a _ ih => exact .app ih (.refl a)
  | appArg f _ ih => exact .app (.refl f) ih
  | lamTy b _ ih => exact .lam ih (.refl b)
  | lamBody A _ ih => exact .lam (.refl A) ih
  | piDom B _ ih => exact .pi ih (.refl B)
  | piCod A _ ih => exact .pi (.refl A) ih

private theorem Par.lift {t u : Tm} (h : Par t u) (d c : Nat) :
    Par (lift d c t) (lift d c u) := by
  induction h generalizing c with
  | var i => exact .refl _
  | srt s => exact .srt s
  | app _ _ ihf iha => exact .app (ihf c) (iha c)
  | lam _ _ ihA ihb => exact .lam (ihA c) (ihb (c + 1))
  | pi _ _ ihA ihB => exact .pi (ihA c) (ihB (c + 1))
  | @beta A b b' a a' _ _ ihb iha =>
    rw [lift_subst_ge d a' b' (Nat.zero_le c), Nat.sub_zero]
    exact .beta (ihb (c + 1)) (iha c)

private theorem Par.subst {u u' : Tm} (hu : Par u u') {t t' : Tm} (h : Par t t') (k : Nat) :
    Par (subst k u t) (subst k u' t') := by
  induction h generalizing k with
  | var i =>
    rcases Nat.lt_trichotomy i k with hi | rfl | hi
    · rw [subst_var_lt u hi, subst_var_lt u' hi]; exact .var i
    · rw [subst_var_eq, subst_var_eq]; exact hu.lift i 0
    · rw [subst_var_gt u hi, subst_var_gt u' hi]; exact .var _
  | srt s => exact .srt s
  | app _ _ ihf iha => exact .app (ihf k) (iha k)
  | lam _ _ ihA ihb => exact .lam (ihA k) (ihb (k + 1))
  | pi _ _ ihA ihB => exact .pi (ihA k) (ihB (k + 1))
  | beta _ _ ihb iha =>
    rw [subst_subst_zero]
    exact .beta (ihb (k + 1)) (iha k)

/-- The complete development of a term: every beta redex of the term is contracted at once,
while the redexes that these contractions create are not. -/
private def develop : Tm → Tm
  | .var i => .var i
  | .srt s => .srt s
  | .app (.lam _ b) a => subst 0 (develop a) (develop b)
  | .app f a => .app (develop f) (develop a)
  | .lam A b => .lam (develop A) (develop b)
  | .pi A B => .pi (develop A) (develop B)

private theorem Par.to_develop {t u : Tm} (h : Par t u) : Par u (develop t) := by
  induction h with
  | var i => exact .var i
  | srt s => exact .srt s
  | @app f f' a a' hf _ ihf iha =>
    cases f with
    | lam A b =>
      cases hf with
      | lam _ hb =>
        simp only [develop] at ihf ⊢
        cases ihf with
        | lam _ ihb => exact .beta ihb iha
    | var _ => exact .app ihf iha
    | srt _ => exact .app ihf iha
    | app _ _ => exact .app ihf iha
    | pi _ _ => exact .app ihf iha
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | beta _ _ ihb iha => exact iha.subst ihb 0

/-- **A parallel step is a sequence of beta steps.** If $t$ reduces to $u$ in one step of parallel
beta reduction, then $t$ reduces to $u$ in finitely many steps of beta reduction, possibly none. -/
public theorem Par.reflTransGen {t u : Tm} (h : Par t u) : Relation.ReflTransGen Step t u := by
  induction h with
  | var i => exact .refl
  | srt s => exact .refl
  | @app f f' a a' _ _ ihf iha =>
    exact (Relation.ReflTransGen.lift (fun x => Tm.app x a) (fun _ _ => .appFun a) _ _ ihf).trans
      (Relation.ReflTransGen.lift (Tm.app f') (fun _ _ => .appArg f') _ _ iha)
  | @lam A A' b b' _ _ ihA ihb =>
    exact (Relation.ReflTransGen.lift (fun x => Tm.lam x b) (fun _ _ => .lamTy b) _ _ ihA).trans
      (Relation.ReflTransGen.lift (Tm.lam A') (fun _ _ => .lamBody A') _ _ ihb)
  | @pi A A' B B' _ _ ihA ihB =>
    exact (Relation.ReflTransGen.lift (fun x => Tm.pi x B) (fun _ _ => .piDom B) _ _ ihA).trans
      (Relation.ReflTransGen.lift (Tm.pi A') (fun _ _ => .piCod A') _ _ ihB)
  | @beta A b b' a a' _ _ ihb iha =>
    exact ((Relation.ReflTransGen.lift (fun x => Tm.app (.lam A x) a)
      (fun _ _ h => .appFun a (.lamBody A h)) _ _ ihb).trans
      (Relation.ReflTransGen.lift (Tm.app (.lam A b')) (fun _ _ => .appArg _) _ _ iha)).tail
      (.beta _ _ _)

/-- **Church–Rosser property.** Convertible terms have a common reduct: if $t$ is convertible to
$u$, then there is a term to which both reduce in finitely many steps of parallel beta reduction,
possibly none. -/
public theorem Conv.join {t u : Tm} (h : Conv t u) :
    Relation.Join (Relation.ReflTransGen Par) t u := by
  have hd : ∀ a b c, Par a b → Par a c →
      ∃ d, Relation.ReflGen Par b d ∧ Relation.ReflTransGen Par c d :=
    fun a _ _ hb hc => ⟨develop a, .single hb.to_develop, .single hc.to_develop⟩
  induction h with
  | refl => exact ⟨_, .refl, .refl⟩
  | fwd _ s ih =>
    obtain ⟨w, htw, huw⟩ := ih
    obtain ⟨z, hwz, hvz⟩ := Relation.church_rosser hd huw (.single (.of_step s))
    exact ⟨z, htw.trans hwz, hvz⟩
  | bwd _ s ih =>
    obtain ⟨w, htw, huw⟩ := ih
    exact ⟨w, htw, .head (.of_step s) huw⟩

private theorem Conv.of_reflTransGen_par {t u : Tm} (h : Relation.ReflTransGen Par t u) :
    Conv t u := by
  induction h with
  | refl => exact .refl _
  | tail _ p ih => exact ih.trans (.of_reflTransGen p.reflTransGen)

private theorem reflTransGen_par_pi {A B c : Tm} (h : Relation.ReflTransGen Par (.pi A B) c) :
    ∃ A' B', c = .pi A' B' ∧ Relation.ReflTransGen Par A A' ∧
      Relation.ReflTransGen Par B B' := by
  induction h with
  | refl => exact ⟨A, B, rfl, .refl, .refl⟩
  | tail _ p ih =>
    obtain ⟨A', B', rfl, hA, hB⟩ := ih
    cases p with
    | pi pA pB => exact ⟨_, _, rfl, hA.tail pA, hB.tail pB⟩

private theorem Conv.pi_inj {A B A' B' : Tm} (h : Conv (.pi A B) (.pi A' B')) :
    Conv A A' ∧ Conv B B' := by
  obtain ⟨w, h₁, h₂⟩ := h.join
  obtain ⟨A₁, B₁, rfl, hA₁, hB₁⟩ := reflTransGen_par_pi h₁
  obtain ⟨A₂, B₂, he, hA₂, hB₂⟩ := reflTransGen_par_pi h₂
  obtain ⟨rfl, rfl⟩ := Tm.pi.inj he
  exact ⟨(Conv.of_reflTransGen_par hA₁).trans (Conv.of_reflTransGen_par hA₂).symm,
    (Conv.of_reflTransGen_par hB₁).trans (Conv.of_reflTransGen_par hB₂).symm⟩

/-! ### Typing -/

/-- Induction on typing derivations alone, with the trivial motive for context formation. -/
private theorem Typing.induction {motive : (Γ : List Tm) → (t T : Tm) → Typing Γ t T → Prop}
    (srt : ∀ {Γ : List Tm} {s s' : Srt} (hΓ : Wf Γ) (h : Ax s s'),
      motive Γ (.srt s) (.srt s') (.srt hΓ h))
    (var : ∀ {Γ : List Tm} {i : Nat} {A : Tm} (hΓ : Wf Γ) (h : Γ[i]? = some A),
      motive Γ (.var i) (lift (i + 1) 0 A) (.var hΓ h))
    (pi : ∀ {Γ : List Tm} {A B : Tm} {s₁ s₂ s₃ : Srt} (hA : Typing Γ A (.srt s₁))
      (hB : Typing (A :: Γ) B (.srt s₂)) (h : Rl s₁ s₂ s₃),
      motive Γ A (.srt s₁) hA → motive (A :: Γ) B (.srt s₂) hB →
      motive Γ (.pi A B) (.srt s₃) (.pi hA hB h))
    (lam : ∀ {Γ : List Tm} {A B b : Tm} {s : Srt} (hP : Typing Γ (.pi A B) (.srt s))
      (hb : Typing (A :: Γ) b B),
      motive Γ (.pi A B) (.srt s) hP → motive (A :: Γ) b B hb →
      motive Γ (.lam A b) (.pi A B) (.lam hP hb))
    (app : ∀ {Γ : List Tm} {f a A B : Tm} (hf : Typing Γ f (.pi A B)) (ha : Typing Γ a A),
      motive Γ f (.pi A B) hf → motive Γ a A ha →
      motive Γ (.app f a) (subst 0 a B) (.app hf ha))
    (conv : ∀ {Γ : List Tm} {t A B : Tm} {s : Srt} (ht : Typing Γ t A)
      (hB : Typing Γ B (.srt s)) (h : Conv A B),
      motive Γ t A ht → motive Γ B (.srt s) hB → motive Γ t B (.conv ht hB h))
    {Γ : List Tm} {t T : Tm} (h : Typing Γ t T) : motive Γ t T h :=
  Typing.rec (motive_1 := fun _ _ => True) (motive_2 := motive) trivial
    (fun _ _ _ _ => trivial) (fun hΓ h _ => srt hΓ h) (fun hΓ h _ => var hΓ h)
    (fun hA hB h => pi hA hB h) (fun hP hb => lam hP hb) (fun hf ha => app hf ha)
    (fun ht hB h => conv ht hB h) h

/-- **The context of a typing judgement is well formed.** If $\Gamma \vdash t : T$, then $\Gamma$ is
well formed. -/
public theorem Typing.wf {Γ : List Tm} {t T : Tm} (h : Typing Γ t T) : Wf Γ := by
  induction h using Typing.induction with
  | srt hΓ => exact hΓ
  | var hΓ => exact hΓ
  | pi _ _ _ ih => exact ih
  | lam _ _ ih => exact ih
  | app _ _ ih => exact ih
  | conv _ _ _ ih => exact ih

private theorem Wf.of_cons {Γ : List Tm} {A : Tm} (h : Wf (A :: Γ)) :
    Wf Γ ∧ ∃ s, Typing Γ A (.srt s) := by
  cases h with
  | cons hΓ hA => exact ⟨hΓ, _, hA⟩

private theorem Wf.exists_typing_drop {Γ : List Tm} (h : Wf Γ) {i : Nat} {A : Tm}
    (hi : Γ[i]? = some A) : ∃ s, Typing (Γ.drop (i + 1)) A (.srt s) := by
  induction Γ generalizing i with
  | nil => simp at hi
  | cons B Γ ih =>
    obtain ⟨hΓ, s, hB⟩ := h.of_cons
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨s, by simpa using hB⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      simpa using ih hΓ hi

private theorem Wf.exists_typing_srt {Γ : List Tm} (hΓ : Wf Γ) (s : Srt) :
    ∃ s', Typing Γ (.srt s) (.srt s') := by
  cases s with
  | prop => exact ⟨_, .srt hΓ .prop⟩
  | type i => exact ⟨_, .srt hΓ (.type i)⟩

/-- Generation for products. -/
private theorem Typing.pi_inv {Γ : List Tm} {t T : Tm} (h : Typing Γ t T) {A B : Tm}
    (e : t = .pi A B) : ∃ s₁ s₂ s₃, Typing Γ A (.srt s₁) ∧ Typing (A :: Γ) B (.srt s₂) ∧
      Rl s₁ s₂ s₃ ∧ Conv (.srt s₃) T := by
  induction h using Typing.induction generalizing A B with
  | pi hA hB hr => cases e; exact ⟨_, _, _, hA, hB, hr, .refl _⟩
  | conv _ _ hc ih =>
    obtain ⟨s₁, s₂, s₃, hA, hB, hr, h⟩ := ih e
    exact ⟨s₁, s₂, s₃, hA, hB, hr, h.trans hc⟩
  | srt => cases e
  | var => cases e
  | lam => cases e
  | app => cases e

/-- Generation for abstractions. -/
private theorem Typing.lam_inv {Γ : List Tm} {t T : Tm} (h : Typing Γ t T) {A b : Tm}
    (e : t = .lam A b) : ∃ B s, Typing Γ (.pi A B) (.srt s) ∧ Typing (A :: Γ) b B ∧
      Conv (.pi A B) T := by
  induction h using Typing.induction generalizing A b with
  | lam hP hb => cases e; exact ⟨_, _, hP, hb, .refl _⟩
  | conv _ _ hc ih =>
    obtain ⟨B, s, hP, hb, h⟩ := ih e
    exact ⟨B, s, hP, hb, h.trans hc⟩
  | srt => cases e
  | var => cases e
  | pi => cases e
  | app => cases e

/-- `CtxIns k U Γ Γ'`: the context `Γ'` is `Γ` with `U` inserted at depth `k`, and the
entries above it shifted accordingly. -/
private inductive CtxIns : Nat → Tm → List Tm → List Tm → Prop where
  | here (U : Tm) (Γ : List Tm) : CtxIns 0 U Γ (U :: Γ)
  | there {k : Nat} {U : Tm} {Γ Γ' : List Tm} (A : Tm) :
      CtxIns k U Γ Γ' → CtxIns (k + 1) U (A :: Γ) (lift 1 k A :: Γ')

private theorem CtxIns.getElem?_of_lt {k : Nat} {U : Tm} {Γ Γ' : List Tm} (h : CtxIns k U Γ Γ')
    {i : Nat} {A : Tm} (hi : i < k) (hA : Γ[i]? = some A) :
    Γ'[i]? = some (lift 1 (k - i - 1) A) := by
  induction h generalizing i with
  | here => omega
  | there B h ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at hA
      subst hA
      simp
    | succ i =>
      simp only [List.getElem?_cons_succ] at hA ⊢
      rw [ih (by omega) hA]
      congr 3
      omega

private theorem CtxIns.getElem?_succ_of_le {k : Nat} {U : Tm} {Γ Γ' : List Tm} (h : CtxIns k U Γ Γ')
    {i : Nat} {A : Tm} (hi : k ≤ i) (hA : Γ[i]? = some A) : Γ'[i + 1]? = some A := by
  induction h generalizing i with
  | here => simpa using hA
  | there B h ih =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hA ⊢
      exact ih (by omega) hA

/-- Weakening. -/
private theorem Typing.weaken {Γ : List Tm} {t T : Tm} (h : Typing Γ t T) {k : Nat} {U : Tm}
    {Γ' : List Tm} (hI : CtxIns k U Γ Γ') (hΓ' : Wf Γ') :
    Typing Γ' (lift 1 k t) (lift 1 k T) := by
  induction h using Typing.induction generalizing k Γ' with
  | srt _ hs => exact .srt hΓ' hs
  | @var Γ i A _ hi =>
    rcases Nat.lt_or_ge i k with hik | hik
    · have e : lift 1 k (lift (i + 1) 0 A) = lift (i + 1) 0 (lift 1 (k - i - 1) A) := by
        rw [lift_lift_comm (i + 1) 1 A (Nat.zero_le _)]
        congr 1; omega
      rw [lift_var, ite_eq_left hik, e]
      exact .var hΓ' (hI.getElem?_of_lt hik hi)
    · rw [lift_var, ite_eq_right (by omega), lift_lift (i + 1) 1 A (Nat.zero_le k) (by omega)]
      exact .var hΓ' (hI.getElem?_succ_of_le hik hi)
  | pi _ _ hr ihA ihB =>
    have hA' := ihA hI hΓ'
    exact .pi hA' (ihB (.there _ hI) (.cons hΓ' hA')) hr
  | lam _ _ ihP ihb =>
    have hP' := ihP hI hΓ'
    obtain ⟨_, _, _, hA', -⟩ := hP'.pi_inv rfl
    exact .lam hP' (ihb (.there _ hI) (.cons hΓ' hA'))
  | app _ _ ihf iha =>
    rw [lift_subst_ge 1 _ _ (Nat.zero_le k), Nat.sub_zero]
    exact .app (ihf hI hΓ') (iha hI hΓ')
  | conv _ _ hc iht ihB => exact .conv (iht hI hΓ') (ihB hI hΓ') (hc.lift 1 k)

/-- Weakening by a whole context prefix. -/
private theorem Typing.weaken_append {Γ : List Tm} {t T : Tm} (h : Typing Γ t T) :
    ∀ (Δ : List Tm), Wf (Δ ++ Γ) → Typing (Δ ++ Γ) (lift Δ.length 0 t) (lift Δ.length 0 T)
  | [], _ => by simpa only [List.nil_append, List.length_nil, lift_zero] using h
  | B :: Δ, hw => by
    rw [List.cons_append] at hw ⊢
    rw [List.length_cons]
    have h' := (h.weaken_append Δ hw.of_cons.1).weaken (.here B (Δ ++ Γ)) hw
    rwa [lift_lift _ 1 t (Nat.le_refl 0) (Nat.zero_le _),
      lift_lift _ 1 T (Nat.le_refl 0) (Nat.zero_le _)] at h'

/-- `CtxSub k u Γ Γ'`: the context `Γ'` is `Γ` with the entry at depth `k`, of which `u` is an
inhabitant, removed, and `u` substituted for it in the entries above it. -/
private inductive CtxSub : Nat → Tm → List Tm → List Tm → Prop where
  | here {u U : Tm} {Γ : List Tm} : Typing Γ u U → CtxSub 0 u (U :: Γ) Γ
  | there {k : Nat} {u : Tm} {Γ Γ' : List Tm} (A : Tm) :
      CtxSub k u Γ Γ' → CtxSub (k + 1) u (A :: Γ) (subst k u A :: Γ')

private theorem CtxSub.getElem?_of_lt {k : Nat} {u : Tm} {Γ Γ' : List Tm} (h : CtxSub k u Γ Γ')
    {i : Nat} {A : Tm} (hi : i < k) (hA : Γ[i]? = some A) :
    Γ'[i]? = some (subst (k - i - 1) u A) := by
  induction h generalizing i with
  | here => omega
  | there B h ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at hA
      subst hA
      simp
    | succ i =>
      simp only [List.getElem?_cons_succ] at hA ⊢
      rw [ih (by omega) hA]
      congr 3
      omega

private theorem CtxSub.exists_append {k : Nat} {u : Tm} {Γ Γ' : List Tm} (h : CtxSub k u Γ Γ')
    {A : Tm} (hA : Γ[k]? = some A) : ∃ Δ Γ₀, Γ' = Δ ++ Γ₀ ∧ Δ.length = k ∧ Typing Γ₀ u A := by
  induction h with
  | here hu =>
    rw [List.getElem?_cons_zero, Option.some.injEq] at hA
    subst hA
    exact ⟨[], _, rfl, rfl, hu⟩
  | there B h ih =>
    rw [List.getElem?_cons_succ] at hA
    obtain ⟨Δ, Γ₀, rfl, hl, hu⟩ := ih hA
    exact ⟨_ :: Δ, Γ₀, (List.cons_append ..).symm, by simp [hl], hu⟩

private theorem CtxSub.getElem?_pred_of_lt {k : Nat} {u : Tm} {Γ Γ' : List Tm} (h : CtxSub k u Γ Γ')
    {i : Nat} {A : Tm} (hi : k < i) (hA : Γ[i]? = some A) : Γ'[i - 1]? = some A := by
  induction h generalizing i with
  | here =>
    cases i with
    | zero => omega
    | succ i => simpa using hA
  | there B h ih =>
    rcases i with _ | _ | i
    · omega
    · omega
    · rw [List.getElem?_cons_succ] at hA
      simpa using ih (by omega) hA

/-- Substitution. -/
private theorem Typing.substitution {Γ : List Tm} {t T : Tm} (h : Typing Γ t T) {k : Nat}
    {u : Tm} {Γ' : List Tm} (hS : CtxSub k u Γ Γ') (hΓ' : Wf Γ') :
    Typing Γ' (subst k u t) (subst k u T) := by
  induction h using Typing.induction generalizing k Γ' with
  | srt _ hs => exact .srt hΓ' hs
  | @var Γ i A _ hi =>
    rcases Nat.lt_trichotomy i k with hik | rfl | hik
    · have e : subst k u (lift (i + 1) 0 A) = lift (i + 1) 0 (subst (k - i - 1) u A) := by
        rw [lift_subst_le (i + 1) u A (Nat.zero_le _)]
        congr 1; omega
      rw [subst_var_lt u hik, e]
      exact .var hΓ' (hS.getElem?_of_lt hik hi)
    · obtain ⟨Δ, Γ₀, rfl, hl, hu⟩ := hS.exists_append hi
      rw [subst_var_eq, subst_lift i u (d := i) (c := 0) A (Nat.zero_le i) (by omega)]
      have h' := hu.weaken_append Δ hΓ'
      rwa [hl] at h'
    · rw [subst_var_gt u hik, subst_lift k u (d := i) (c := 0) A (Nat.zero_le k) (by omega)]
      have h' := Typing.var hΓ' (hS.getElem?_pred_of_lt hik hi)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h'
  | pi _ _ hr ihA ihB =>
    have hA' := ihA hS hΓ'
    exact .pi hA' (ihB (.there _ hS) (.cons hΓ' hA')) hr
  | lam _ _ ihP ihb =>
    have hP' := ihP hS hΓ'
    obtain ⟨_, _, _, hA', -⟩ := hP'.pi_inv rfl
    exact .lam hP' (ihb (.there _ hS) (.cons hΓ' hA'))
  | app _ _ ihf iha =>
    rw [subst_subst_zero]
    exact .app (ihf hS hΓ') (iha hS hΓ')
  | conv _ _ hc iht ihB => exact .conv (iht hS hΓ') (ihB hS hΓ') (hc.subst k u)

private theorem Typing.substitution_zero {Γ : List Tm} {A b B a : Tm}
    (hb : Typing (A :: Γ) b B) (ha : Typing Γ a A) : Typing Γ (subst 0 a b) (subst 0 a B) :=
  hb.substitution (.here ha) ha.wf

/-- **Validity.** The type of a typed term is typed by a sort: if $\Gamma \vdash t : T$, then there
is a sort $s$ with $\Gamma \vdash T : s$. -/
public theorem Typing.valid {Γ : List Tm} {t T : Tm} (h : Typing Γ t T) :
    ∃ s, Typing Γ T (.srt s) := by
  induction h using Typing.induction with
  | srt hΓ _ => exact hΓ.exists_typing_srt _
  | @var Γ i A hΓ hi =>
    obtain ⟨s, hA⟩ := hΓ.exists_typing_drop hi
    have hl : (Γ.take (i + 1)).length = i + 1 := by
      have := (List.getElem?_eq_some_iff.1 hi).1
      simp only [List.length_take]; omega
    have h' := hA.weaken_append (Γ.take (i + 1)) (by rwa [List.take_append_drop])
    rw [List.take_append_drop, hl] at h'
    exact ⟨s, h'⟩
  | pi hA _ _ _ _ => exact hA.wf.exists_typing_srt _
  | lam hP _ _ _ => exact ⟨_, hP⟩
  | app _ ha ihf _ =>
    obtain ⟨_, hP⟩ := ihf
    obtain ⟨_, s₂, _, _, hB, _, _⟩ := hP.pi_inv rfl
    exact ⟨s₂, hB.substitution_zero ha⟩
  | conv _ hB _ _ _ => exact ⟨_, hB⟩

/-- Conversion of the most recent context entry, derived from weakening and substitution. -/
private theorem Typing.conv_head {Γ : List Tm} {A A' t T : Tm} {s : Srt}
    (h : Typing (A :: Γ) t T) (hA' : Typing Γ A' (.srt s)) (hc : Conv A A') :
    Typing (A' :: Γ) t T := by
  obtain ⟨_, sA, hA⟩ := h.wf.of_cons
  have hw : Wf (A' :: Γ) := .cons hA'.wf hA'
  have hAw : Typing (A' :: Γ) (lift 1 0 A) (.srt sA) := hA.weaken (.here A' Γ) hw
  have hv : Typing (A' :: Γ) (.var 0) (lift 1 0 A) :=
    .conv (.var hw List.getElem?_cons_zero) hAw (hc.symm.lift 1 0)
  have h' := (h.weaken (.there A (.here A' Γ)) (.cons hw hAw)).substitution (.here hv) hw
  rwa [subst_var_zero_lift, subst_var_zero_lift] at h'

/-! ### Subject reduction -/

/--
**Subject reduction.** Let $\Gamma$ be a context and $t$, $t'$, $A$ terms of the calculus
of constructions with universes. If $t$ has type $A$ in $\Gamma$, that is
$\Gamma \vdash t : A$, and $t$ reduces to $t'$ in one step of beta reduction (anywhere
inside $t$), then $\Gamma \vdash t' : A$ (derived here: Luo proves it for his extended
calculus, which has cumulative universes and $\Sigma$-types).

Source: Coquand and Huet, 'The calculus of constructions' (1988); Zhaohui Luo, 'An Extended
Calculus of Constructions' (1990); Bruno Barras, 'Sets in Coq, Coq in Sets' (2010). Via
leanprover/lean-eval@38361be, problem `coc_strong_normalization`.
-/
public theorem subject_reduction (Γ : List Tm) (t t' A : Tm) :
    Typing Γ t A → Step t t' → Typing Γ t' A := by
  intro h hs
  induction h using Typing.induction generalizing t' with
  | srt => cases hs
  | var => cases hs
  | pi hA hB hr ihA ihB =>
    cases hs with
    | piDom _ hs =>
      have hA' := ihA _ hs
      exact .pi hA' (hB.conv_head hA' (.of_step hs)) hr
    | piCod _ hs => exact .pi hA (ihB _ hs) hr
  | lam hP hb ihP ihb =>
    cases hs with
    | lamTy _ hs =>
      have hP' := ihP _ (.piDom _ hs)
      obtain ⟨_, _, _, hA', -⟩ := hP'.pi_inv rfl
      exact .conv (.lam hP' (hb.conv_head hA' (.of_step hs))) hP (.bwd (.refl _) (.piDom _ hs))
    | lamBody _ hs => exact .lam hP (ihb _ hs)
  | app hf ha ihf iha =>
    obtain ⟨_, hP⟩ := hf.valid
    obtain ⟨_, _, _, _, hB, _, _⟩ := hP.pi_inv rfl
    have hBa := hB.substitution_zero ha
    cases hs with
    | beta A₀ b₀ _ =>
      obtain ⟨B₀, _, hP₀, hb₀, hc⟩ := hf.lam_inv rfl
      obtain ⟨hcA, hcB⟩ := hc.pi_inj
      obtain ⟨_, _, _, hA₀, _, _, _⟩ := hP₀.pi_inv rfl
      exact .conv (hb₀.substitution_zero (.conv ha hA₀ hcA.symm)) hBa (hcB.subst 0 _)
    | appFun _ hs => exact .app (ihf _ hs) ha
    | appArg _ hs =>
      exact .conv (.app hf (iha _ hs)) hBa
        (Conv.of_reflTransGen ((Par.of_step hs).subst (.refl _) 0).reflTransGen).symm
  | conv _ hB hc iht _ => exact .conv (iht _ hs) hB hc

end CoCStrongNormalization
end ProgramVerification
end MathlibExt.TheoryOfComputation.CoCStrongNormalizationWanted
