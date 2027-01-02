/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.Term
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Arithmetic terms

Closed terms (`Tm k`, used through `Tm.app`) for Boolean connectives on numbers (`0` is false,
everything else true), equality and order tests, multiplication, division and remainder,
powers, the binary ceiling logarithm and finite tables, each with its value (`eval_*`) and a
sufficient condition for its evaluation to stay below a bound (`bounded_*`).

## Main definitions

* `Cslib.Complexity.LogReg.Tm.notT`, `Tm.andT`, `Tm.orT`, `Tm.eqT`: tests with values `0` and
  `1`.
* `Tm.mulT`, `Tm.divT`, `Tm.modT`, `Tm.powT`, `Tm.clogT`.
* `Tm.mul`, `Tm.div`, `Tm.mod`: products, quotients and remainders of two terms.
* `Tm.table f N`: the value `f r` for an argument `r < N`, by `N` nested branches.
* `Tm.andAt`, `Tm.orAt`, `Tm.eqAt`, `Tm.notAt`: the tests applied to terms.

## Main results

* `Tm.eval_app1`, `Tm.eval_app2`, `Tm.bounded_app1`, `Tm.bounded_app2`: applications to one and
  two arguments.
* The `eval_*` and `bounded_*` lemmas of the terms above.
-/

@[expose] public section

namespace Cslib.Complexity.LogReg

namespace Tm

variable {B : ℕ} {x : List Bool}

/-! ### Applications to one and two arguments -/

/-- **Values of unary applications.** The value of `app t ![a]` is the value of `t` at
`![a]` for the value `a` of the argument. -/
theorem eval_app1 {n : ℕ} (t : Tm 1) (a : Tm n) (env : Fin n → ℕ) :
    eval (app t ![a]) x env = eval t x ![eval a x env] := by
  rw [eval_app]
  congr 1
  funext j
  fin_cases j
  rfl

/-- **Values of binary applications.** The value of `app t ![a, c]` is the value of `t` at
`![a, c]` for the values `a` and `c` of the arguments. -/
theorem eval_app2 {n : ℕ} (t : Tm 2) (a c : Tm n) (env : Fin n → ℕ) :
    eval (app t ![a, c]) x env = eval t x ![eval a x env, eval c x env] := by
  rw [eval_app]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- **Bounds of unary applications.** If `a` is bounded and `t` is bounded at its value, then
`app t ![a]` is bounded. -/
theorem bounded_app1 {n : ℕ} {t : Tm 1} {a : Tm n} {env : Fin n → ℕ}
    (ha : Bounded B x a env) (ht : Bounded B x t ![eval a x env]) :
    Bounded B x (app t ![a]) env := by
  have e : (fun j => eval (![a] j) x env) = ![eval a x env] := by
    funext j; fin_cases j; rfl
  rw [bounded_app, e]
  refine ⟨Nat.zero_lt_of_lt (eval_lt ha), fun j => ?_, ht⟩
  fin_cases j
  exact ha

/-- **Bounds of binary applications.** If `a` and `c` are bounded and `t` is bounded at their
values, then `app t ![a, c]` is bounded. -/
theorem bounded_app2 {n : ℕ} {t : Tm 2} {a c : Tm n} {env : Fin n → ℕ}
    (ha : Bounded B x a env) (hc : Bounded B x c env)
    (ht : Bounded B x t ![eval a x env, eval c x env]) : Bounded B x (app t ![a, c]) env := by
  have e : (fun j => eval (![a, c] j) x env) = ![eval a x env, eval c x env] := by
    funext j; fin_cases j <;> rfl
  rw [bounded_app, e]
  refine ⟨Nat.zero_lt_of_lt (eval_lt ha), fun j => ?_, ht⟩
  fin_cases j
  · exact ha
  · exact hc

/-! ### Tests -/

/-- **Negation.** `1` if the variable is `0`, else `0`. -/
def notT : Tm 1 := ite (v 0) (const 0) (const 1)

@[simp] theorem eval_notT (env : Fin 1 → ℕ) :
    eval notT x env = if env 0 = 0 then 1 else 0 := by
  simp only [notT, eval_ite, eval_const]
  rfl

theorem bounded_notT {env : Fin 1 → ℕ} (h1 : 1 < B) (h0 : env 0 < B) :
    Bounded B x notT env := by
  by_cases h : env 0 = 0 <;> simp [notT, h, h1, h0, show 0 < B by omega]

/-- **Conjunction.** `1` if both variables are nonzero, else `0`. -/
def andT : Tm 2 := ite (v 0) (ite (v 1) (const 1) (const 0)) (const 0)

@[simp] theorem eval_andT (env : Fin 2 → ℕ) :
    eval andT x env = if env 0 ≠ 0 ∧ env 1 ≠ 0 then 1 else 0 := by
  simp only [andT, eval_ite, eval_const]
  by_cases h0 : env 0 = 0 <;> by_cases h1 : env 1 = 0 <;> simp [h0, h1]

theorem bounded_andT {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B) (hb : env 1 < B) :
    Bounded B x andT env := by
  by_cases h : env 0 = 0 <;> by_cases h' : env 1 = 0 <;>
    simp [andT, h, h', h1, ha, hb, show 0 < B by omega]

/-- **Disjunction.** `0` if both variables are `0`, else `1`. -/
def orT : Tm 2 := ite (v 0) (const 1) (ite (v 1) (const 1) (const 0))

@[simp] theorem eval_orT (env : Fin 2 → ℕ) :
    eval orT x env = if env 0 = 0 ∧ env 1 = 0 then 0 else 1 := by
  simp only [orT, eval_ite, eval_const]
  by_cases h0 : env 0 = 0 <;> by_cases h1 : env 1 = 0 <;> simp [h0, h1]

theorem bounded_orT {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B) (hb : env 1 < B) :
    Bounded B x orT env := by
  by_cases h : env 0 = 0 <;> by_cases h' : env 1 = 0 <;>
    simp [orT, h, h', h1, ha, hb, show 0 < B by omega]

/-- **Equality test.** `1` if the two variables are equal, else `0`. -/
def eqT : Tm 2 := ite (ltb (v 0) (v 1)) (const 0) (ite (ltb (v 1) (v 0)) (const 0) (const 1))

@[simp] theorem eval_eqT (env : Fin 2 → ℕ) :
    eval eqT x env = if env 0 = env 1 then 1 else 0 := by
  simp only [eqT, eval_ite, eval_ltb, eval_const]
  by_cases h : env 0 < env 1
  · simp [h, Nat.ne_of_lt h]
  · by_cases h' : env 1 < env 0
    · simp [h, h', Nat.ne_of_gt h']
    · simp [show env 0 = env 1 by omega]

theorem bounded_eqT {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B) (hb : env 1 < B) :
    Bounded B x eqT env := by
  have h0 : 0 < B := by omega
  by_cases h : env 0 < env 1 <;> by_cases h' : env 1 < env 0 <;>
    simp [eqT, h, h', ha, hb, h1, h0]

/-! ### Connectives of terms -/

/-- **Conjunctions as Booleans.** On values `p.toNat` and `q.toNat`, the value of `andT` is
`(p && q).toNat`. -/
theorem toNat_and (p q : Bool) :
    (if p.toNat ≠ 0 ∧ q.toNat ≠ 0 then 1 else 0) = (p && q).toNat := by
  cases p <;> cases q <;> rfl

/-- **Disjunctions as Booleans.** On values `p.toNat` and `q.toNat`, the value of `orT` is
`(p || q).toNat`. -/
theorem toNat_or (p q : Bool) :
    (if p.toNat = 0 ∧ q.toNat = 0 then 0 else 1) = (p || q).toNat := by
  cases p <;> cases q <;> rfl

/-- **Conjunction of terms.** `andAt a b = app andT ![a, b]`: `1` if both values are nonzero,
else `0`. -/
def andAt {n : ℕ} (a b : Tm n) : Tm n := app andT ![a, b]

/-- **Values of conjunctions.** If `a` and `b` have the values `p.toNat` and `q.toNat`, then
`andAt a b` has the value `(p && q).toNat`. -/
theorem eval_andAt {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} {p q : Bool}
    (ha : eval a x env = p.toNat) (hb : eval b x env = q.toNat) :
    eval (andAt a b) x env = (p && q).toNat := by
  simp only [andAt, eval_app, eval_andT]
  change (if eval a x env ≠ 0 ∧ eval b x env ≠ 0 then 1 else 0) = _
  rw [ha, hb]; cases p <;> cases q <;> simp

/-- **Bounds of conjunctions.** If `a` and `b` are bounded and `1 < B`, then `andAt a b` is
bounded. -/
theorem bounded_andAt {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (hb : Bounded B x b env) (h1 : 1 < B) : Bounded B x (andAt a b) env := by
  rw [andAt, bounded_app]
  refine ⟨by omega, fun j => ?_, bounded_andT h1 (eval_lt ha) (eval_lt hb)⟩
  fin_cases j
  · exact ha
  · exact hb

/-- **Disjunction of terms.** `orAt a b = app orT ![a, b]`: `0` if both values are `0`, else
`1`. -/
def orAt {n : ℕ} (a b : Tm n) : Tm n := app orT ![a, b]

/-- **Values of disjunctions.** If `a` and `b` have the values `p.toNat` and `q.toNat`, then
`orAt a b` has the value `(p || q).toNat`. -/
theorem eval_orAt {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} {p q : Bool}
    (ha : eval a x env = p.toNat) (hb : eval b x env = q.toNat) :
    eval (orAt a b) x env = (p || q).toNat := by
  simp only [orAt, eval_app, eval_orT]
  change (if eval a x env = 0 ∧ eval b x env = 0 then 0 else 1) = _
  rw [ha, hb]; cases p <;> cases q <;> simp

/-- **Bounds of disjunctions.** If `a` and `b` are bounded and `1 < B`, then `orAt a b` is
bounded. -/
theorem bounded_orAt {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (hb : Bounded B x b env) (h1 : 1 < B) : Bounded B x (orAt a b) env := by
  rw [orAt, bounded_app]
  refine ⟨by omega, fun j => ?_, bounded_orT h1 (eval_lt ha) (eval_lt hb)⟩
  fin_cases j
  · exact ha
  · exact hb

/-- **Equality test of terms.** `eqAt a b = app eqT ![a, b]`: `1` if the two values are equal,
else `0`. -/
def eqAt {n : ℕ} (a b : Tm n) : Tm n := app eqT ![a, b]

/-- **Values of equality tests.** The value of `eqAt a b` is `(decide (a = b)).toNat` for the
values `a` and `b` of the two terms. -/
@[simp] theorem eval_eqAt {n : ℕ} (a b : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (eqAt a b) x env = (decide (eval a x env = eval b x env)).toNat := by
  simp only [eqAt, eval_app, eval_eqT]
  change (if eval a x env = eval b x env then 1 else 0) = _
  by_cases h : eval a x env = eval b x env <;> simp [h]

/-- **Bounds of equality tests.** If `a` and `b` are bounded and `1 < B`, then `eqAt a b` is
bounded. -/
theorem bounded_eqAt {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (hb : Bounded B x b env) (h1 : 1 < B) : Bounded B x (eqAt a b) env := by
  rw [eqAt, bounded_app]
  refine ⟨by omega, fun j => ?_, bounded_eqT h1 (eval_lt ha) (eval_lt hb)⟩
  fin_cases j
  · exact ha
  · exact hb

/-- **Negation of a term.** `notAt a = app notT ![a]`: `1` if the value is `0`, else `0`. -/
def notAt {n : ℕ} (a : Tm n) : Tm n := app notT ![a]

/-- **Values of negations.** If `a` has the value `p.toNat`, then `notAt a` has the value
`(!p).toNat`. -/
theorem eval_notAt {n : ℕ} {a : Tm n} {env : Fin n → ℕ} {p : Bool}
    (ha : eval a x env = p.toNat) : eval (notAt a) x env = (!p).toNat := by
  simp only [notAt, eval_app, eval_notT]
  change (if eval a x env = 0 then 1 else 0) = _
  rw [ha]; cases p <;> simp

/-- **Bounds of negations.** If `a` is bounded and `1 < B`, then `notAt a` is bounded. -/
theorem bounded_notAt {n : ℕ} {a : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (h1 : 1 < B) : Bounded B x (notAt a) env := by
  rw [notAt, bounded_app]
  refine ⟨by omega, fun j => ?_, bounded_notT h1 (eval_lt ha)⟩
  fin_cases j
  exact ha

/-! ### Multiplication -/

/-- **The update of `mulT`.** The accumulator `v 2` plus the first variable `v 0`. -/
def mulStep : Fin 1 → Tm (2 + 1) := fun _ => add (v 2) (v 0)

/-- **Multiplication.** `a b`: `b` rounds adding `a` to an accumulator started at `0`. -/
def mulT : Tm 2 := iter 1 (v 1) (fun _ => const 0) mulStep (v 2)

theorem orbit_mulT (env : Fin 2 → ℕ) (s : ℕ) :
    orbit (fun _ => const 0) mulStep x env s = fun _ => s * env 0 := by
  induction s with
  | zero => funext j; simp [orbit_zero]
  | succ s ih =>
    rw [orbit_succ, ih]
    funext j
    simp only [mulStep, eval_add, eval_v_append]
    simp
    ring

@[simp] theorem eval_mulT (env : Fin 2 → ℕ) : eval mulT x env = env 0 * env 1 := by
  simp only [mulT, eval_iter, eval_v_append, orbit_mulT]
  simp [Fin.mk_one, mul_comm]

theorem bounded_mulT {env : Fin 2 → ℕ} (ha : env 0 < B) (hb : env 1 < B)
    (hab : env 0 * env 1 < B) : Bounded B x mulT env := by
  have hB : 0 < B := Nat.zero_lt_of_lt ha
  simp only [mulT, bounded_iter, bounded_v_append, bounded_const, orbit_mulT]
  refine ⟨by simpa using hb, fun _ => hB, fun s hs j => ?_, ?_⟩
  · have h1 : (s + 1) * env 0 ≤ env 1 * env 0 := Nat.mul_le_mul_right _ (by simp at hs; omega)
    have h2 : s * env 0 ≤ env 1 * env 0 := Nat.mul_le_mul_right _ (by simp at hs; omega)
    rw [mul_comm] at hab
    rw [add_mul, one_mul] at h1
    simp only [mulStep, bounded_add, bounded_v_append, eval_v_append]
    simp
    omega
  · simp only [lt_self_iff_false, ↓reduceDIte, eval_v, Fin.mk_one, Fin.isValue]
    rw [mul_comm]; exact hab

/-! ### Division and remainder -/

/-- **The carry test of the division loop.** `1` if the remainder `v 3` plus one equals the
divisor `v 1`, else `0`: the next count carries into the quotient. -/
def dmWrap : Tm (2 + 2) := app eqT ![add (v 3) (const 1), v 1]

/-- **The update of the division loop.** On the quotient `v 2` and the remainder `v 3` of a
counter: count up, carrying into the quotient when the remainder reaches the divisor `v 1`
(`dmWrap`). -/
def dmStep : Fin 2 → Tm (2 + 2) :=
  ![ite dmWrap (add (v 2) (const 1)) (v 2), ite dmWrap (const 0) (add (v 3) (const 1))]

/-- **Division.** `⌊a / b⌋` (`0` for `b = 0`): the quotient by `b` of a counter run up to `a`. -/
def divT : Tm 2 := iter 2 (v 0) (fun _ => const 0) dmStep (v 2)

/-- **Remainder.** `a % b` (`a` for `b = 0`): the remainder by `b` of a counter run up to
`a`. -/
def modT : Tm 2 := iter 2 (v 0) (fun _ => const 0) dmStep (v 3)

/-- **Quotient and remainder of a successor.** `(s + 1) / b` and `(s + 1) % b` are
`s / b + 1` and `0` if `s % b + 1 = b`, and `s / b` and `s % b + 1` otherwise. -/
private theorem succ_div_mod (b s : ℕ) :
    ((s + 1) / b, (s + 1) % b) =
      if s % b + 1 = b then (s / b + 1, 0) else (s / b, s % b + 1) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have hs := Nat.mod_add_div s b
  have hlt := Nat.mod_lt s hb
  split
  · rename_i h
    have := (Nat.div_mod_unique (a := s + 1) (d := s / b + 1) (c := 0) hb).2
      ⟨by rw [Nat.mul_succ]; omega, hb⟩
    rw [this.1, this.2]
  · rename_i h
    have := (Nat.div_mod_unique (a := s + 1) (d := s / b) (c := s % b + 1) hb).2
      ⟨by omega, by omega⟩
    rw [this.1, this.2]

theorem orbit_dm (env : Fin 2 → ℕ) (s : ℕ) :
    orbit (fun _ => const 0) dmStep x env s = ![s / env 1, s % env 1] := by
  induction s with
  | zero => funext j; fin_cases j <;> simp [orbit_zero]
  | succ s ih =>
    rw [orbit_succ, ih]
    have key := succ_div_mod (env 1) s
    funext j
    fin_cases j
    · simp [dmStep, dmWrap]
      split <;> simp_all
    · simp [dmStep, dmWrap]
      split <;> simp_all

@[simp] theorem eval_divT (env : Fin 2 → ℕ) : eval divT x env = env 0 / env 1 := by
  simp only [divT, eval_iter, eval_v_append, orbit_dm]
  simp

@[simp] theorem eval_modT (env : Fin 2 → ℕ) : eval modT x env = env 0 % env 1 := by
  simp only [modT, eval_iter, eval_v_append, orbit_dm]
  simp

theorem bounded_dm {body : Tm (2 + 2)} {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B)
    (hb : env 1 < B)
    (hbody : Bounded B x body (Fin.append env ![env 0 / env 1, env 0 % env 1])) :
    Bounded B x (iter 2 (v 0) (fun _ => const 0) dmStep body) env := by
  have h0 : 0 < B := by omega
  simp only [bounded_iter, bounded_const, orbit_dm]
  refine ⟨by simpa using ha, fun _ => h0, fun s hs j => ?_, by simpa using hbody⟩
  have hs' : s < env 0 := by simpa using hs
  have hq : s / env 1 ≤ s := Nat.div_le_self _ _
  have hr : s % env 1 ≤ s := Nat.mod_le _ _
  fin_cases j
  · simp only [Nat.reduceAdd, dmStep, dmWrap, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Nat.succ_eq_add_one, bounded_ite, bounded_app, Fin.forall_fin_two, bounded_add,
        bounded_v_append, Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, bounded_const, eval_v_append, eval_const, Nat.one_lt_ofNat,
        eval_app, eval_eqT, eval_add, ite_eq_right_iff, one_ne_zero, imp_false, lt_self_iff_false,
        tsub_self, ite_not]
    refine ⟨⟨h0, ⟨⟨by omega, h1, by omega⟩, by simpa using hb⟩, bounded_eqT h1 ?_ ?_⟩, ?_⟩
    · simp; omega
    · simpa using hb
    · split <;> omega
  · simp only [Nat.reduceAdd, dmStep, dmWrap, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.succ_eq_add_one, bounded_ite, bounded_app, Fin.forall_fin_two,
        Matrix.cons_val_zero, bounded_add, bounded_v_append, Nat.reduceLT, ↓reduceDIte,
        Nat.reduceSub, bounded_const, eval_v_append, eval_const, Nat.one_lt_ofNat, eval_app,
        eval_eqT, eval_add, ite_eq_right_iff, one_ne_zero, imp_false, ite_not]
    refine ⟨⟨h0, ⟨⟨by omega, h1, by omega⟩, by simpa using hb⟩, bounded_eqT h1 ?_ ?_⟩, ?_⟩
    · simp; omega
    · simpa using hb
    · split <;> omega

theorem bounded_divT {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B) (hb : env 1 < B) :
    Bounded B x divT env := by
  refine bounded_dm h1 ha hb ?_
  simp only [Nat.reduceAdd, Fin.isValue, bounded_v_append, lt_self_iff_false, ↓reduceDIte,
    tsub_self, Fin.zero_eta, Matrix.cons_val_zero]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) ha

theorem bounded_modT {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B) (hb : env 1 < B) :
    Bounded B x modT env := by
  refine bounded_dm h1 ha hb ?_
  simp only [Nat.reduceAdd, Fin.isValue, bounded_v_append, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact lt_of_le_of_lt (Nat.mod_le _ _) ha

/-! ### Powers -/

/-- **The update of `powT`.** The accumulator `v 2` times the first variable `v 0`. -/
def powStep : Fin 1 → Tm (2 + 1) := fun _ => app mulT ![v 2, v 0]

/-- **Powers.** `a ^ b`: `b` rounds multiplying an accumulator started at `1` by `a`. -/
def powT : Tm 2 := iter 1 (v 1) (fun _ => const 1) powStep (v 2)

theorem orbit_powT (env : Fin 2 → ℕ) (s : ℕ) :
    orbit (fun _ => const 1) powStep x env s = fun _ => env 0 ^ s := by
  induction s with
  | zero => funext j; simp [orbit_zero]
  | succ s ih =>
    rw [orbit_succ, ih]
    funext j
    simp [powStep, pow_succ]

@[simp] theorem eval_powT (env : Fin 2 → ℕ) : eval powT x env = env 0 ^ env 1 := by
  simp only [powT, eval_iter, eval_v_append, orbit_powT]
  simp [Fin.mk_one]

theorem bounded_powT {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B) (hb : env 1 < B)
    (hab : env 0 ^ env 1 < B) : Bounded B x powT env := by
  have h0 : 0 < B := by omega
  have hle : ∀ s ≤ env 1, env 0 ^ s < B := by
    intro s hs
    rcases Nat.eq_zero_or_pos (env 0) with h | h
    · rw [h]; rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simpa using h1
      · rw [zero_pow hs0.ne']; exact h0
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right h hs) hab
  simp only [powT, bounded_iter, bounded_v_append, bounded_const, orbit_powT]
  refine ⟨by simpa using hb, fun _ => h1, fun s hs j => ?_, ?_⟩
  · have hs' : s < env 1 := by simpa using hs
    simp only [powStep, bounded_app]
    refine ⟨h0, fun j => ?_, bounded_mulT ?_ ?_ ?_⟩
    · fin_cases j <;> simp [hle s hs'.le, ha]
    · simpa using hle s hs'.le
    · simpa using ha
    · simpa [← pow_succ] using hle (s + 1) hs'
  · simpa using hab

/-! ### Binary ceiling logarithm -/

/-- **The update of `clogT`.** On an exponent `v 1` and the power `v 2 = 2 ^ v 1`: double
while the power is below the argument `v 0`. -/
def clogStep : Fin 2 → Tm (1 + 2) :=
  ![ite (ltb (v 2) (v 0)) (add (v 1) (const 1)) (v 1),
    ite (ltb (v 2) (v 0)) (add (v 2) (v 2)) (v 2)]

/-- **Binary ceiling logarithm.** `⌈log₂ N⌉` (`Nat.clog 2 N`): the least `e` with `N ≤ 2 ^ e`,
found by doubling a power `N` times. -/
def clogT : Tm 1 := iter 2 (v 0) ![const 0, const 1] clogStep (v 1)

/-- **Binary ceiling logarithms are at most the argument.** `Nat.clog 2 N ≤ N`. -/
private theorem clog_le_self (N : ℕ) : Nat.clog 2 N ≤ N :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem orbit_clogT (env : Fin 1 → ℕ) (s : ℕ) :
    orbit ![const 0, const 1] clogStep x env s =
      ![min s (Nat.clog 2 (env 0)), 2 ^ min s (Nat.clog 2 (env 0))] := by
  induction s with
  | zero => funext j; fin_cases j <;> simp [orbit_zero]
  | succ s ih =>
    rw [orbit_succ, ih]
    have key : 2 ^ min s (Nat.clog 2 (env 0)) < env 0 ↔
        min s (Nat.clog 2 (env 0)) < Nat.clog 2 (env 0) := by
      rw [← not_le, ← not_le, Nat.clog_le_iff_le_pow (by norm_num)]
    funext j
    fin_cases j
    · simp [clogStep]
      split_ifs with h'
      · have := mt key.2 (by omega); omega
      · have := key.1 (by omega); omega
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, clogStep, Fin.mk_one, Fin.isValue,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, eval_ite, eval_ltb, eval_v_append,
          Nat.not_ofNat_lt_one, ↓reduceDIte, Nat.add_one_sub_one, zero_lt_one, Fin.zero_eta,
          ite_eq_right_iff, one_ne_zero, imp_false, not_lt, eval_add]
      split_ifs with h'
      · have := mt key.2 (by omega); congr 1; omega
      · have := key.1 (by omega)
        rw [show min (s + 1) (Nat.clog 2 (env 0)) = min s (Nat.clog 2 (env 0)) + 1 by omega,
          pow_succ]
        ring

@[simp] theorem eval_clogT (env : Fin 1 → ℕ) : eval clogT x env = Nat.clog 2 (env 0) := by
  simp only [clogT, eval_iter, eval_v_append, orbit_clogT]
  simp [clog_le_self]

theorem bounded_clogT {env : Fin 1 → ℕ} (h1 : 1 < B) (hN : 2 * env 0 < B) :
    Bounded B x clogT env := by
  have h0 : 0 < B := by omega
  have hc : Nat.clog 2 (env 0) ≤ env 0 := clog_le_self _
  have hpow : ∀ m ≤ Nat.clog 2 (env 0), 2 ^ m < B := by
    intro m hm
    rcases Nat.lt_or_ge (env 0) 2 with h | h
    · have : Nat.clog 2 (env 0) = 0 := Nat.clog_of_right_le_one (by omega) _
      have : m = 0 := by omega
      subst this; simpa using h1
    · have h4 : 2 ^ (Nat.clog 2 (env 0)).pred < env 0 :=
        Nat.pow_pred_clog_lt_self 2 (by omega : 1 < env 0)
      have h2 : 2 ^ m ≤ 2 ^ Nat.clog 2 (env 0) := Nat.pow_le_pow_right (by norm_num) hm
      have h3 : 2 ^ Nat.clog 2 (env 0) ≤ 2 * 2 ^ (Nat.clog 2 (env 0)).pred := by
        rcases Nat.eq_zero_or_pos (Nat.clog 2 (env 0)) with hc0 | hc0
        · rw [hc0]; simp
        · have e : (Nat.clog 2 (env 0)).pred + 1 = Nat.clog 2 (env 0) :=
            Nat.succ_pred_eq_of_pos hc0
          exact le_of_eq (by rw [← pow_succ', e])
      omega
  have key : ∀ m, 2 ^ min m (Nat.clog 2 (env 0)) < env 0 →
      min m (Nat.clog 2 (env 0)) < Nat.clog 2 (env 0) := fun m h => by
    by_contra h'
    have e : min m (Nat.clog 2 (env 0)) = Nat.clog 2 (env 0) := by omega
    rw [e] at h
    have := Nat.le_pow_clog (b := 2) (by norm_num) (env 0)
    omega
  simp only [clogT, bounded_iter, bounded_v_append, orbit_clogT]
  refine ⟨by simpa using (show env 0 < B by omega), fun j => ?_, fun s hs j => ?_, ?_⟩
  · fin_cases j <;> simp [h0, h1]
  · have hs' : s < env 0 := by simpa using hs
    have hp := hpow _ (min_le_right s (Nat.clog 2 (env 0)))
    fin_cases j
    · simp only [Nat.reduceAdd, clogStep, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          Nat.succ_eq_add_one, bounded_ite, bounded_ltb, bounded_v_append, Nat.not_ofNat_lt_one,
          ↓reduceDIte, Nat.add_one_sub_one, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, zero_lt_one, eval_ltb, eval_v_append, ite_eq_right_iff,
          one_ne_zero, imp_false, not_lt, lt_self_iff_false, tsub_self, min_lt_iff, bounded_add,
          bounded_const, eval_const]
      refine ⟨⟨hp, by omega, h1⟩, ?_⟩
      split
      · omega
      · have := key s (by omega); omega
    · simp only [Nat.reduceAdd, clogStep, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Nat.succ_eq_add_one, bounded_ite, bounded_ltb, bounded_v_append,
          Nat.not_ofNat_lt_one, ↓reduceDIte, Nat.add_one_sub_one, zero_lt_one, Fin.zero_eta,
          eval_ltb, eval_v_append, ite_eq_right_iff, one_ne_zero, imp_false, not_lt, bounded_add,
          and_self_left]
      refine ⟨⟨hp, by omega, h1⟩, ?_⟩
      split
      · exact hp
      · omega
  · simp; omega

/-! ### Tables -/

/-- **Tables.** For `f : ℕ → ℕ` and `N`, the term whose value at `r` is `f r` for `r < N` and
`0` otherwise, by `N` nested branches testing `r = N - 1, …, 0`. -/
def table (f : ℕ → ℕ) : ℕ → Tm 1
  | 0 => const 0
  | N + 1 => ite (app eqT ![v 0, const N]) (const (f N)) (table f N)

@[simp] theorem eval_table (f : ℕ → ℕ) (N : ℕ) (env : Fin 1 → ℕ) :
    eval (table f N) x env = if env 0 < N then f (env 0) else 0 := by
  induction N with
  | zero => simp [table]
  | succ N ih =>
    simp only [table, eval_ite, eval_app, eval_eqT, ih]
    simp
    by_cases h : env 0 = N
    · simp [h]
    · have h3 : env 0 < N + 1 ↔ env 0 < N := by omega
      simp [h, h3]

theorem bounded_table (f : ℕ → ℕ) {N : ℕ} {env : Fin 1 → ℕ} (h1 : 1 < B) (h0 : env 0 < B)
    (hN : N ≤ B) (hf : env 0 < N → f (env 0) < B) : Bounded B x (table f N) env := by
  induction N with
  | zero => simp [table]; omega
  | succ N ih =>
    simp only [table, bounded_ite, bounded_app, eval_app, eval_eqT, bounded_const]
    refine ⟨⟨by omega, fun j => ?_, bounded_eqT h1 ?_ ?_⟩, ?_⟩
    · fin_cases j <;> simp [h0]
      omega
    · simpa using h0
    · simp; omega
    · by_cases h : env 0 = N
      · simp only [Fin.isValue, Matrix.cons_val_zero, eval_v, Fin.zero_eta, h, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, eval_const, ↓reduceIte, one_ne_zero]; exact h ▸ hf (by omega)
      · simp only [Fin.isValue, Matrix.cons_val_zero, eval_v, Fin.zero_eta, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, eval_const, h, ↓reduceIte]
        exact ih (by omega) fun hN' => hf (by omega)

/-! ### Products, quotients and remainders of terms -/

/-- **Products of terms.** `mul a b = app mulT ![a, b]`, with value `a * b`; irreducible, so
that unification does not unfold it. -/
@[irreducible] def mul {n : ℕ} (a b : Tm n) : Tm n := app mulT ![a, b]

/-- **Quotients of terms.** `div a b = app divT ![a, b]`, with value `a / b`; irreducible, so
that unification does not unfold it. -/
@[irreducible] def div {n : ℕ} (a b : Tm n) : Tm n := app divT ![a, b]

/-- **Remainders of terms.** `mod a b = app modT ![a, b]`, with value `a % b`; irreducible, so
that unification does not unfold it. -/
@[irreducible] def mod {n : ℕ} (a b : Tm n) : Tm n := app modT ![a, b]

@[simp] theorem eval_mul {n : ℕ} (a b : Tm n) (env : Fin n → ℕ) :
    eval (mul a b) x env = eval a x env * eval b x env := by
  simp [mul]

@[simp] theorem eval_div {n : ℕ} (a b : Tm n) (env : Fin n → ℕ) :
    eval (div a b) x env = eval a x env / eval b x env := by
  simp [div]

@[simp] theorem eval_mod {n : ℕ} (a b : Tm n) (env : Fin n → ℕ) :
    eval (mod a b) x env = eval a x env % eval b x env := by
  simp [mod]

/-- **Bounds of products.** `mul a b` is bounded iff `a` and `b` are and `a * b < B`. -/
@[simp] theorem bounded_mul {n : ℕ} (a b : Tm n) (env : Fin n → ℕ) :
    Bounded B x (mul a b) env ↔
      Bounded B x a env ∧ Bounded B x b env ∧ eval a x env * eval b x env < B := by
  refine ⟨fun h => ?_, fun ⟨ha, hb, h⟩ => ?_⟩
  · have := eval_lt h
    rw [eval_mul] at this
    unfold mul at h
    rw [bounded_app] at h
    exact ⟨h.2.1 0, h.2.1 1, this⟩
  · unfold mul
    exact bounded_app2 ha hb (bounded_mulT (by simpa using eval_lt ha)
      (by simpa using eval_lt hb) (by simpa using h))

/-- **Bounds of quotients.** If `a` and `b` are bounded and `1 < B`, then `div a b` is
bounded. -/
theorem bounded_div {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (hb : Bounded B x b env) (h1 : 1 < B) : Bounded B x (div a b) env := by
  unfold div
  exact bounded_app2 ha hb (bounded_divT h1 (by simpa using eval_lt ha)
    (by simpa using eval_lt hb))

/-- **Bounds of remainders.** If `a` and `b` are bounded and `1 < B`, then `mod a b` is
bounded. -/
theorem bounded_mod {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (hb : Bounded B x b env) (h1 : 1 < B) : Bounded B x (mod a b) env := by
  unfold mod
  exact bounded_app2 ha hb (bounded_modT h1 (by simpa using eval_lt ha)
    (by simpa using eval_lt hb))

end Tm

end Cslib.Complexity.LogReg
