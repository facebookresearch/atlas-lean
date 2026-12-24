/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.StateTransition
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Function.Iterate

/-!
# Fractran programs

Fractran programs are finite lists of positive rational numbers. Started at a natural number, such a
program repeatedly multiplies the current value by the first of its fractions for which the product
is a natural number, and it halts when no fraction gives one.

## Main definitions

* `Fractran.IsProgram`: a finite list of rationals is a Fractran program when all its entries are
  positive.
* `Fractran.step`: the one-step function $f_P$ of a finite list $P = q_1, \dots, q_k$ of
  rationals, where $f_P(n) = n q_i$ for the least $i$ with $n q_i \in \mathbb{N}$, and $f_P(n)$ is
  undefined (`none`) if there is no such $i$.
* `Fractran.Halts`: $P$ halts on $n$ when some iterate $f_P^i(n)$ is undefined.
* `Fractran.uniformHaltingProblem`: the Fractran programs that halt on every positive starting
  value.

## Main statements

* `Fractran.step_nil_and_halts_nil`: the empty program halts at once on every input.
* `Fractran.not_halts_of_intCast_mem`: a Fractran program one of whose fractions is an integer
  halts on no input.

## Implementation notes

The partial function $f_P$ takes values in `Option ℕ`, with `none` for undefined. A product
$x = n q$ is a natural number exactly when $x$ equals the natural number given by its reduced
numerator, `x.num.toNat`; the one-step function uses this test and that value. The one-step
function and halting are defined for every finite list of rationals, as their formulas need no
sign condition; only the uniform halting problem and the integer-fraction statement restrict to
Fractran programs. For a list with a negative integer entry, such as $-1$, the integer-fraction
statement fails: $n \cdot (-1) \notin \mathbb{N}$ for $n > 0$, so the list halts on every positive
$n$. `Fractran.halts_iff_eval_dom` shows that halting is termination of Mathlib's state transition
system `StateTransition.eval (Fractran.step P)`.

## References

* [J. Endrullis, C. Grabmayer and D. Hendriks,
  *Complexity of Fractran and Productivity*][endrullis2009fractran]
-/

@[expose] public section

namespace Fractran

/-- **Fractran program.** A finite list $P = q_1, \dots, q_k$ of rational numbers is a Fractran
program if every $q_i$ is positive. Its entries $q_1, \dots, q_k$, in this order, are the
fractions of $P$; the empty list ($k = 0$) is the empty program.

Source: introduced here, for the Fractran programs of [J. Endrullis, C. Grabmayer and
D. Hendriks, *Complexity of Fractran and Productivity* (§1, p. 2)][endrullis2009fractran],
which are finite lists of fractions there. -/
def IsProgram (P : List ℚ) : Prop := ∀ q ∈ P, 0 < q

instance instDecidablePredIsProgram : DecidablePred IsProgram := fun P ↦
  inferInstanceAs (Decidable (∀ q ∈ P, 0 < q))

/-- **One-step function of a Fractran program.** For a finite list $P = q_1, \dots, q_k$ of
rational numbers and $n \in \mathbb{N}$, the value $f_P(n)$ is $n q_i$ for the least index $i$
such that $n q_i \in \mathbb{N}$, and $f_P(n)$ is undefined if there is no such $i$. This defines
a partial function $f_P \colon \mathbb{N} \rightharpoonup \mathbb{N}$.

Source: [J. Endrullis, C. Grabmayer and D. Hendriks, *Complexity of Fractran and Productivity*
(Definition 2.1, p. 5)][endrullis2009fractran], where $P$ is a Fractran program, a finite list
of fractions. -/
def step (P : List ℚ) (n : ℕ) : Option ℕ :=
  (P.find? fun q ↦ ((n * q : ℚ).num.toNat : ℚ) = n * q).map fun q ↦ (n * q : ℚ).num.toNat

/-- **Halting of a Fractran program.** Let $P = q_1, \dots, q_k$ be a finite list of rational
numbers and $f_P$ its one-step function: $f_P(m) = m q_i$ for the least $i$ with
$m q_i \in \mathbb{N}$, and $f_P(m)$ is undefined if there is no such $i$. Its iterates are
$f_P^0(n) = n$ and $f_P^{j+1}(n) = f_P(f_P^j(n))$ when $f_P^j(n)$ is defined; $f_P^{j+1}(n)$ is
undefined otherwise. The list $P$ halts on $n \in \mathbb{N}$ if $f_P^i(n)$ is undefined for some
$i \in \mathbb{N}$.

Source: [J. Endrullis, C. Grabmayer and D. Hendriks, *Complexity of Fractran and Productivity*
(Definition 2.1, p. 5)][endrullis2009fractran], where $P$ is a Fractran program, a finite list
of fractions. -/
def Halts (P : List ℚ) (n : ℕ) : Prop :=
  ∃ i : ℕ, (fun o : Option ℕ ↦ o.bind (step P))^[i] (some n) = none

/-- **Uniform halting problem for Fractran programs.** The set of Fractran programs, the finite
lists $P = q_1, \dots, q_k$ of positive rational numbers, that halt on every starting value
$n_0 \in \mathbb{N}$ with $n_0 > 0$. Here $P$ halts on $n$ if $f_P^i(n)$ is undefined for some
$i \in \mathbb{N}$, where $f_P(m) = m q_j$ for the least $j$ with $m q_j \in \mathbb{N}$ and is
undefined if there is no such $j$, $f_P^0(n) = n$, and $f_P^{i+1}(n) = f_P(f_P^i(n))$ when
$f_P^i(n)$ is defined, undefined otherwise. The uniform halting problem asks, given a Fractran
program, whether it belongs to this set.

Source: introduced here, for the uniform halting problem of [J. Endrullis, C. Grabmayer and
D. Hendriks, *Complexity of Fractran and Productivity* (Theorem 2.2, p. 5)][endrullis2009fractran],
which is stated there for Fractran programs, finite lists of fractions (§1, p. 2). -/
def uniformHaltingProblem : Set (List ℚ) :=
  {P | IsProgram P ∧ ∀ n₀ : ℕ, 0 < n₀ → Halts P n₀}

@[simp]
theorem mem_uniformHaltingProblem {P : List ℚ} :
    P ∈ uniformHaltingProblem ↔ IsProgram P ∧ ∀ n₀ : ℕ, 0 < n₀ → Halts P n₀ :=
  Iff.rfl

/-! ### The one-step function -/

-- A rational number equals the natural number given by its reduced numerator exactly when it is
-- the cast of some natural number.
private theorem natCast_num_toNat_eq_iff {x : ℚ} :
    ((x.num.toNat : ℕ) : ℚ) = x ↔ ∃ m : ℕ, (m : ℚ) = x := by
  refine ⟨fun h ↦ ⟨_, h⟩, ?_⟩
  rintro ⟨m, rfl⟩
  simp

theorem step_eq_none_iff {P : List ℚ} {n : ℕ} :
    step P n = none ↔ ∀ q ∈ P, ∀ m : ℕ, (m : ℚ) ≠ n * q := by
  simp only [step, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq,
    natCast_num_toNat_eq_iff, not_exists]

theorem step_eq_some_iff {P : List ℚ} {n m : ℕ} :
    step P n = some m ↔ ∃ l₁ q l₂, P = l₁ ++ q :: l₂ ∧ (m : ℚ) = n * q ∧
      ∀ q' ∈ l₁, ∀ m' : ℕ, (m' : ℚ) ≠ n * q' := by
  simp only [step, Option.map_eq_some_iff, List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨q, ⟨hq, l₁, l₂, rfl, hl₁⟩, rfl⟩
    refine ⟨l₁, q, l₂, rfl, of_decide_eq_true hq, fun q' hq' m' hm' ↦ ?_⟩
    have h := hl₁ q' hq'
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (natCast_num_toNat_eq_iff.mpr ⟨m', hm'⟩)
  · rintro ⟨l₁, q, l₂, rfl, hm, hl₁⟩
    have hnum : ((n : ℚ) * q).num.toNat = m := by
      rw [← hm, Rat.num_natCast, Int.toNat_natCast]
    refine ⟨q, ⟨decide_eq_true ?_, l₁, l₂, rfl, fun q' hq' ↦ ?_⟩, hnum⟩
    · rw [hnum]
      exact hm
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not, natCast_num_toNat_eq_iff, not_exists]
      exact hl₁ q' hq'

@[simp]
theorem step_nil (n : ℕ) : step [] n = none := rfl

/-! ### Halting -/

theorem halts_of_step_eq_none {P : List ℚ} {n : ℕ} (h : step P n = none) : Halts P n :=
  ⟨1, by simpa using h⟩

theorem halts_iff_of_step_eq_some {P : List ℚ} {n m : ℕ} (h : step P n = some m) :
    Halts P n ↔ Halts P m := by
  constructor
  · rintro ⟨_ | i, hi⟩
    · simp at hi
    · exact ⟨i, by rwa [Function.iterate_succ_apply, Option.bind_some, h] at hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i + 1, by rwa [Function.iterate_succ_apply, Option.bind_some, h]⟩

theorem not_halts_of_forall_step_ne_none {P : List ℚ} (h : ∀ m, step P m ≠ none) (n : ℕ) :
    ¬ Halts P n := by
  rintro ⟨k, hk⟩
  suffices ∀ i : ℕ, ∃ m, (fun o : Option ℕ ↦ o.bind (step P))^[i] (some n) = some m by
    obtain ⟨m, hm⟩ := this k
    simp [hm] at hk
  intro i
  induction i with
  | zero => exact ⟨n, rfl⟩
  | succ i ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.mp (h m)
    exact ⟨m', by rw [Function.iterate_succ_apply', hm, Option.bind_some, hm']⟩

/-- **The empty Fractran program halts at once.** Let $P$ be the empty list, which has no
fractions, and let $f_P$ be its one-step function, which sends $m \in \mathbb{N}$ to $m q$ for the
first fraction $q$ of $P$ with $m q \in \mathbb{N}$ and is undefined at $m$ if there is none. For
every $n \in \mathbb{N}$, the value $f_P(n)$ is undefined, and $P$ halts on $n$, that is, some
iterate $f_P^i(n)$ with $i \in \mathbb{N}$ is undefined.

Source: derived here. -/
theorem step_nil_and_halts_nil (n : ℕ) : step [] n = none ∧ Halts [] n :=
  ⟨step_nil n, halts_of_step_eq_none (step_nil n)⟩

theorem step_ne_none_of_natCast_mem {P : List ℚ} {m : ℕ} (hm : (m : ℚ) ∈ P) (n : ℕ) :
    step P n ≠ none := by
  intro h
  exact step_eq_none_iff.mp h _ hm (n * m) (Rat.natCast_mul n m)

/-- **A Fractran program with an integer fraction never halts.** Let $P = q_1, \dots, q_k$ be a
Fractran program, that is, every $q_i$ is a positive rational number, and suppose that some $q_j$
is an integer. Then $P$ halts on no $n \in \mathbb{N}$: for every $n \in \mathbb{N}$, every
iterate $f_P^i(n)$ with $i \in \mathbb{N}$ of its one-step function $f_P$ is defined. Here
$f_P(m) = m q_l$ for the least $l$ with $m q_l \in \mathbb{N}$, and $f_P(m)$ is undefined if
there is no such $l$.

Source: derived here; [J. Endrullis, C. Grabmayer and D. Hendriks, *Complexity of Fractran and
Productivity* (§2, p. 5)][endrullis2009fractran] makes this observation for Conway's
prime-generating program, which contains the fraction $55/1$. -/
theorem not_halts_of_intCast_mem {P : List ℚ} (hP : IsProgram P) {z : ℤ} (hz : (z : ℚ) ∈ P)
    (n : ℕ) : ¬ Halts P n := by
  have hpos : 0 < z := by exact_mod_cast hP _ hz
  have hcast : ((z.toNat : ℕ) : ℚ) = z := by
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg hpos.le]
  exact not_halts_of_forall_step_ne_none (step_ne_none_of_natCast_mem (hcast ▸ hz)) n

/-! ### Halting as termination of a state transition system -/

theorem halts_iff_eval_dom {P : List ℚ} {n : ℕ} :
    Halts P n ↔ (StateTransition.eval (step P) n).Dom := by
  constructor
  · rintro ⟨i, hi⟩
    induction i generalizing n with
    | zero => simp at hi
    | succ i ih =>
      rw [Function.iterate_succ_apply, Option.bind_some] at hi
      rcases h : step P n with _ | m
      · exact Part.dom_iff_mem.mpr ⟨n, StateTransition.mem_eval.mpr ⟨.refl, h⟩⟩
      · rw [h] at hi
        rw [StateTransition.reaches_eval (Relation.ReflTransGen.single h)]
        exact ih hi
  · intro h
    obtain ⟨hr, hb⟩ := StateTransition.mem_eval.mp (Part.get_mem h)
    generalize (StateTransition.eval (step P) n).get h = b at hr hb
    suffices ∃ i, (fun o : Option ℕ ↦ o.bind (step P))^[i] (some n) = some b by
      obtain ⟨i, hi⟩ := this
      exact ⟨i + 1, by rw [Function.iterate_succ_apply', hi, Option.bind_some, hb]⟩
    clear hb
    induction hr with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨i, hi⟩ := ih
      exact ⟨i + 1, by rw [Function.iterate_succ_apply', hi, Option.bind_some]; exact hbc⟩

end Fractran
