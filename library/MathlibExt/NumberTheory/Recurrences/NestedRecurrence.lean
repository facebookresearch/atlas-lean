/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Control.Monad.Free
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finmap
public import MathlibExt.NumberTheory.ConwayHofstadterLikeSequence
public import MathlibExt.NumberTheory.Recurrences.ThreeTermHofstadter

/-!
# Calculability of a nested recurrence

A right-hand side at index $n$ supplies a query tree. It can choose a case using $n$,
then use the answers to earlier queries to compute the arguments of later ones.
For example, to evaluate $R(R(0))$ one first asks for $R(0)$ and then asks for the
entry at the returned integer. Each execution follows a finite path through its tree.
The model imposes no uniform bound on the number of queries across indices.
-/

@[expose] public section

namespace MetaMathlibExt.NestedRecurrence

open Cslib

/-- A query for a term of the sequence. Its argument has already been evaluated.
The response to a successful query is a signed integer. -/
inductive Query : Type → Type where
  /-- Invoke the sequence at the integer index $j$. -/
  | call (j : ℤ) : Query ℤ

/-- At step $n$, an invocation at an integer $j$ returns the stored value at $j$ precisely
for $0 \le j < n$. Every other argument fails. The value may have either sign or be zero.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012. The abstract defines calculability,
Section 1 defines a nested recurrence, and Section 5 gives a parity-dependent example and
explicitly allows negative stored values after equation (5) (not read; unverified). -/
def answer {n : ℕ} (past : Fin n → ℤ) : {α : Type} → Query α → Option α
  | _, .call j =>
    if h : 0 ≤ j ∧ j < n then some (past ⟨j.toNat, by omega⟩) else none

variable (I : Finmap (fun _ : ℕ => ℤ)) (body : ℕ → FreeM Query ℤ)

/-- Evaluate term $n$ given exactly the first $n$ terms. The finite partial map $I$
takes precedence. Otherwise the supplied plan at $n$ chooses the right-hand side.
Each invocation passes its result to the continuation for that result alone.
A failed invocation stops the evaluation.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012. The abstract defines calculability,
Section 1 defines a nested recurrence, and Section 5 gives a parity-dependent example and
explicitly allows negative stored values after equation (5) (not read; unverified). -/
def eval (n : ℕ) (past : Fin n → ℤ) : Option ℤ :=
  match I.lookup n with
  | some v => some v
  | none => (body n).liftM (answer past)

/-- Shifting a signed argument by one identifies zero-based calls with the one-based
unpadded lookup of the three-term Hofstadter recurrence on the same stored terms. -/
theorem answer_call_eq_threeTermHofstadterLookup {n : ℕ} (past : Fin n → ℤ) (j : ℤ) :
    answer past (.call j) = threeTermHofstadterLookup false (Array.ofFn past) (j + 1) := by
  by_cases hj : 0 ≤ j
  · rw [threeTermHofstadterLookup_of_pos _ _ (by omega), add_sub_cancel_right,
      Array.getElem?_ofFn, answer]
    split <;> split <;> first | rfl | omega
  · simp [answer, hj, threeTermHofstadterLookup, show j + 1 ≤ 0 by omega]

/-- Prescribing a value at $n$ bypasses the entire right-hand side at $n$. -/
theorem eval_of_prescribed {n : ℕ} (past : Fin n → ℤ) {v : ℤ} (h : I.lookup n = some v) :
    eval I body n past = some v := by
  rw [eval, h]

/-- At an unprescribed index $n$, a plan starting with a call at $j$ proceeds only
with the continuation selected by the stored answer when $0 \le j < n$.
A negative, current or future argument fails before any continuation runs. -/
theorem eval_call {n : ℕ} (past : Fin n → ℤ) (j : ℤ) (k : ℤ → FreeM Query ℤ)
    (hn : I.lookup n = none) (h : body n = FreeM.lift (.call j) >>= k) :
    eval I body n past =
      if hj : 0 ≤ j ∧ j < n then
        (k (past ⟨j.toNat, by omega⟩)).liftM (answer past)
      else none := by
  simp only [eval, hn, h, FreeM.liftM_lift_bind, answer]
  split <;> rfl

/-- Compute the first $m$ terms in increasing order, starting with the empty tuple.
Failure at any step leaves the entire prefix undefined.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012. The abstract defines calculability,
Section 1 defines a nested recurrence, and Section 5 gives a parity-dependent example and
explicitly allows negative stored values after equation (5) (not read; unverified). -/
def prefixValues : (m : ℕ) → Option (Fin m → ℤ)
  | 0 => some Fin.elim0
  | m + 1 => (prefixValues m).bind fun past =>
    (eval I body m past).map fun v => Fin.snoc past v

/-- **Calculability of a nested recurrence.** Given a finite partial map of prescribed
integer values and a plan for each index, evaluation succeeds at every finite length.
At each unprescribed index $n$, every call reached in the chosen case must have an
integer argument in $[0,n)$. Thus no call is allowed at an unprescribed zero, and
even a prescribed future value is unavailable. Negative stored values are allowed.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012. The abstract defines calculability,
Section 1 defines a nested recurrence, and Section 5 gives a parity-dependent example and
explicitly allows negative stored values after equation (5) (not read; unverified). -/
def Calculable : Prop :=
  ∀ m, ∃ past, prefixValues I body m = some past

private theorem prefixValues_eq {f : ℕ → ℤ}
    (hf : ∀ n, eval I body n (fun i => f i.val) = some (f n)) (m : ℕ) :
    prefixValues I body m = some (fun i => f i.val) := by
  induction m with
  | zero => exact congrArg some (Subsingleton.elim _ _)
  | succ m ih =>
    rw [prefixValues, ih, Option.bind_some, hf, Option.map_some]
    exact congrArg some (Fin.snoc_init_self (fun i : Fin (m + 1) => f i.val))

/-- Calculability is equivalent to the existence of a unique integer sequence whose
value at every index is the result of checked evaluation with its strictly earlier values. -/
theorem calculable_iff_existsUnique :
    Calculable I body ↔ ∃! f : ℕ → ℤ, ∀ n, eval I body n (fun i => f i.val) = some (f n) := by
  constructor
  · intro h
    let p (n : ℕ) := Classical.choose (h n)
    have hp (n : ℕ) : prefixValues I body n = some (p n) := Classical.choose_spec (h n)
    let f (n : ℕ) := p (n + 1) (Fin.last n)
    have step (n : ℕ) :
        eval I body n (p n) = some (f n) ∧ Fin.snoc (p n) (f n) = p (n + 1) := by
      have he := hp (n + 1)
      rw [prefixValues, hp, Option.bind_some] at he
      obtain ⟨v, hv, hsnoc⟩ := Option.map_eq_some_iff.mp he
      have hlast : f n = v := by
        unfold f
        rw [← hsnoc, Fin.snoc_last]
      rw [hlast]
      exact ⟨hv, hsnoc⟩
    have agree (n : ℕ) : (fun i : Fin n => f i.val) = p n := by
      induction n with
      | zero => exact Subsingleton.elim _ _
      | succ n ih =>
        rw [← (step n).2, ← ih]
        exact (Fin.snoc_init_self (fun i : Fin (n + 1) => f i.val)).symm
    refine ⟨f, fun n => ?_, fun g hg => ?_⟩
    · rw [agree]
      exact (step n).1
    · funext n
      have he := Option.some.inj ((prefixValues_eq I body hg (n + 1)).symm.trans (hp _))
      exact congrFun he (Fin.last n)
  · rintro ⟨f, hf, _⟩ m
    exact ⟨_, prefixValues_eq I body hf m⟩

/-- The Conway–Hofstadter plan of order $k$ returns $1$ at indices up to two.
For $n \ge 3$ it first reads $b$ at $n-1$, then takes the one-based residue $i$ of
$k |b|$ modulo $n-1$ and adds the entries at $i$ and $n-i$.
The absolute value agrees with $b$ on natural-valued histories. -/
def conwayHofstadterPlan (k n : ℕ) : FreeM Query ℤ :=
  if n ≤ 2 then pure 1 else do
    let b ← FreeM.lift (.call ((n : ℤ) - 1))
    let i := conwayHofstadterResidue (k * b.natAbs) (n - 1)
    let x ← FreeM.lift (.call i)
    let y ← FreeM.lift (.call ((n : ℤ) - i))
    pure (x + y)

/-- A natural sequence $c$ is Conway–Hofstadter-like of order $k$ exactly when the
checked evaluation of the Conway–Hofstadter plan on its earlier terms returns $c(n)$
at every $n$, with $c(0)$ prescribed so that it remains arbitrary. -/
theorem isConwayHofstadterLikeSequence_iff (k : ℕ) (c : ℕ → ℕ) :
    IsConwayHofstadterLikeSequence k c ↔
      ∀ n, eval (Finmap.singleton 0 (c 0 : ℤ)) (conwayHofstadterPlan k) n
        (fun i => (c i.val : ℤ)) = some (c n : ℤ) := by
  let init : Finmap (fun _ : ℕ => ℤ) := Finmap.singleton 0 (c 0 : ℤ)
  have other (n : ℕ) (hn : 0 < n) : init.lookup n = none :=
    Finmap.lookup_eq_none.mpr (by simp [init, hn.ne'])
  have first (n : ℕ) (hn : 0 < n) (hle : n ≤ 2) :
      eval init (conwayHofstadterPlan k) n (fun j => (c j.val : ℤ)) = some (c n : ℤ) ↔
        c n = 1 := by
    simp [eval, other n hn, conwayHofstadterPlan, hle, eq_comm]
  have tail (n : ℕ) (hn : 3 ≤ n) :
      eval init (conwayHofstadterPlan k) n (fun j => (c j.val : ℤ)) = some (c n : ℤ) ↔
        let i := conwayHofstadterResidue (k * c (n - 1)) (n - 1)
        c n = c i + c (n - i) := by
    let i := conwayHofstadterResidue (k * c (n - 1)) (n - 1)
    have hi : 0 < i ∧ i < n := by
      have := Nat.mod_lt (k * c (n - 1)) (show 0 < n - 1 by omega)
      unfold i conwayHofstadterResidue
      split <;> omega
    have read (j : ℕ) (hj : j < n) :
        answer (fun t : Fin n => (c t.val : ℤ)) (.call j) = some (c j : ℤ) := by
      simp [answer, hj]
    have sub : (n : ℤ) - 1 = ↑(n - 1) := by omega
    simp only [eval, other n (by omega), conwayHofstadterPlan, ite_eq_right (show ¬ n ≤ 2 by omega),
      FreeM.liftM_lift_bind, sub, read (n - 1) (by omega), Option.bind_eq_bind, Option.bind_some,
      Int.natAbs_natCast, ← show i = conwayHofstadterResidue (k * c (n - 1)) (n - 1) from rfl,
      read i hi.2, ← Int.natCast_sub hi.2.le, read (n - i) (by omega), FreeM.liftM_pure]
    change some ((c i : ℤ) + c (n - i)) = some (c n : ℤ) ↔ c n = c i + c (n - i)
    rw [Option.some.injEq, ← Int.natCast_add, Int.natCast_inj, eq_comm]
  constructor
  · rintro ⟨h₁, h₂, hrec⟩ n
    match n with
    | 0 => exact eval_of_prescribed _ _ _ Finmap.lookup_singleton_eq
    | 1 => exact (first 1 (by decide) (by decide)).mpr h₁
    | 2 => exact (first 2 (by decide) (by decide)).mpr h₂
    | n + 3 => exact (tail _ (by omega)).mpr (hrec _ (by omega))
  · intro h
    exact ⟨(first 1 (by decide) (by decide)).mp (h 1),
      (first 2 (by decide) (by decide)).mp (h 2), fun n hn => (tail n hn).mp (h n)⟩

end MetaMathlibExt.NestedRecurrence
