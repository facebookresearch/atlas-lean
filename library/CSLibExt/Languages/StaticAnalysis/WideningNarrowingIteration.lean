/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.OmegaCompletePartialOrder.ContinuousHom

/-!
# Guarded widening and narrowing iterations

On a pointed ω-complete partial order, guarded widening starts at `⊥` and widens the current
value with its image under a continuous transfer function only if the image is not already
below it. This reaches a prefixed point above the least fixed point. Narrowing starts at any
prefixed point and decreases the current value without losing either bound.

The operators in this file are parameters. In each convergence theorem the chain hypothesis
relates an input sequence `x` to the cumulative sequence `y` obtained by applying the operator to
the preceding `y` and the next `x`. The hypothesis requires a non-strict step of `y` when `x` has
the appropriate monotonicity; it does not require eventual constancy of `y` for arbitrary inputs.

## Main results

- `guardedWidenIterate_stabilizes`: the guarded widening sequence becomes constant at a value
  `a` with `F a ≤ a` and `F.lfp ≤ a`.
- `narrowIterate_stabilizes`: the narrowing sequence is decreasing and eventually constant,
  with `F.lfp ≤ F (v n) ≤ v n` for every iterate `v n`.

## References

- P. Cousot and R. Cousot, *Comparing the Galois Connection and Widening/Narrowing Approaches
  to Abstract Interpretation*, PLILP 1992, §4 and Appendix, Propositions 33 and 34.
-/

@[expose] public section

namespace Cslib.StaticAnalysis

open OmegaCompletePartialOrder

/-- A deterministic recurrence is constant from its first unchanged step onward. -/
private theorem constant_of_succ_eq {L : Type*} {step : L → L} {u : ℕ → L}
    (hsucc : ∀ n, u (n + 1) = step (u n)) {n : ℕ} (hn : u (n + 1) = u n) :
    ∀ m, n ≤ m → u m = u n := by
  intro m hnm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, hsucc, ih, ← hsucc n, hn]

section Widening

variable {L : Type*} [PartialOrder L] [OrderBot L] (F : L → L) (widen : L → L → L)
variable [DecidablePred (fun a => F a ≤ a)]

/-- **Guarded widening iteration.** Start at $u_0 = \bot$. If $F(u_n) \le u_n$ then keep
$u_{n+1} = u_n$; otherwise set $u_{n+1} = u_n \nabla F(u_n)$ using `widen` as $\nabla$. The
comparison is the only decidability needed for this recurrence. -/
def guardedWidenIterate : ℕ → L
  | 0 => ⊥
  | n + 1 =>
    let a := guardedWidenIterate n
    if F a ≤ a then a else widen a (F a)

@[simp] theorem guardedWidenIterate_zero : guardedWidenIterate F widen 0 = ⊥ := rfl

theorem guardedWidenIterate_succ (n : ℕ) :
    guardedWidenIterate F widen (n + 1) =
      if F (guardedWidenIterate F widen n) ≤ guardedWidenIterate F widen n then
        guardedWidenIterate F widen n
      else widen (guardedWidenIterate F widen n) (F (guardedWidenIterate F widen n)) := rfl

/-- The guarded sequence is increasing when widening bounds its first argument above. -/
theorem guardedWidenIterate_monotone (hleft : ∀ a b, a ≤ widen a b) :
    Monotone (guardedWidenIterate F widen) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [guardedWidenIterate_succ]
  split
  · exact le_rfl
  · exact hleft _ _

/-- An unchanged guarded step is exactly a successful guard if widening bounds its second
argument above. -/
theorem guardedWidenIterate_succ_eq_iff (hright : ∀ a b, b ≤ widen a b) (n : ℕ) :
    guardedWidenIterate F widen (n + 1) = guardedWidenIterate F widen n ↔
      F (guardedWidenIterate F widen n) ≤ guardedWidenIterate F widen n := by
  rw [guardedWidenIterate_succ]
  split
  · exact ⟨fun _ => by assumption, fun _ => rfl⟩
  · rename_i h
    constructor
    · intro heq
      exact (hright _ _).trans_eq heq
    · exact fun hle => (h hle).elim

end Widening

section Convergence

variable {L : Type*} [OmegaCompletePartialOrder L] [OrderBot L] (F : L →𝒄 L)

/-- **Guarded widening iteration reaches a sound bound.** On a pointed ω-complete partial order,
let $F$ preserve suprema of increasing ω-chains and let `widen` bound both its arguments above.
For each increasing input chain $x$, suppose the sequence $y_0 = x_0$,
$y_{n+1} = y_n \nabla x_{n+1}$ has a non-strict step. The guarded iteration from $\bot$ then
becomes constant at a value $a$ with $F(a) \le a$ and $\operatorname{lfp} F \le a$. It need not
reach a fixed point of $F$.

Source: P. Cousot and R. Cousot, *Comparing the Galois Connection and Widening/Narrowing
Approaches to Abstract Interpretation*, PLILP 1992, §4, (6)–(9), and Appendix, Proposition 33
(with bottom as the starting point). -/
theorem guardedWidenIterate_stabilizes [DecidablePred (fun a => F a ≤ a)]
    (widen : L → L → L) (hbound : ∀ a b, a ≤ widen a b ∧ b ≤ widen a b)
    (hchain : ∀ x y : ℕ → L, Monotone x → y 0 = x 0 →
      (∀ n, y (n + 1) = widen (y n) (x (n + 1))) → ∃ n, ¬ y n < y (n + 1)) :
    let u := guardedWidenIterate F widen
    ∃ n, F (u n) ≤ u n ∧ F.lfp ≤ u n ∧ ∀ m, n ≤ m → u m = u n := by
  let u := guardedWidenIterate F widen
  have hmono : Monotone u := guardedWidenIterate_monotone F widen fun a b => (hbound a b).1
  have hstop : ∃ n, F (u n) ≤ u n := by
    by_contra h
    have hfail := not_exists.mp h
    let x : ℕ → L
      | 0 => ⊥
      | n + 1 => F (u n)
    have hx : Monotone x := monotone_nat_of_le_succ fun n => by
      cases n with
      | zero => exact bot_le
      | succ n => exact F.monotone (hmono (Nat.le_succ n))
    have hy (n : ℕ) : u (n + 1) = widen (u n) (x (n + 1)) := by
      change guardedWidenIterate F widen (n + 1) = widen (u n) (F (u n))
      rw [guardedWidenIterate_succ, ite_eq_right (hfail n)]
    obtain ⟨n, hn⟩ := hchain x u hx rfl hy
    have heq : u (n + 1) = u n := by
      by_contra hne
      exact hn (lt_of_le_of_ne (hmono (Nat.le_succ n)) (Ne.symm hne))
    exact hfail n ((guardedWidenIterate_succ_eq_iff F widen (fun a b => (hbound a b).2) n).1 heq)
  obtain ⟨n, hn⟩ := hstop
  have heq := (guardedWidenIterate_succ_eq_iff F widen (fun a b => (hbound a b).2) n).2 hn
  refine ⟨n, hn, F.lfp_le hn, ?_⟩
  exact constant_of_succ_eq (step := fun a => if F a ≤ a then a else widen a (F a))
    (guardedWidenIterate_succ F widen) heq

end Convergence

/-- **Narrowing iteration.** Start at $v_0 = a$ and set $v_{n+1} = v_n \Delta F(v_n)$, with
`narrow` as $\Delta$. Unlike guarded widening, this recurrence has no comparison. -/
def narrowIterate {L : Type*} (F : L → L) (narrow : L → L → L) (a : L) : ℕ → L
  | 0 => a
  | n + 1 => narrow (narrowIterate F narrow a n) (F (narrowIterate F narrow a n))

@[simp] theorem narrowIterate_zero {L : Type*} (F : L → L) (narrow : L → L → L) (a : L) :
    narrowIterate F narrow a 0 = a := rfl

theorem narrowIterate_succ {L : Type*} (F : L → L) (narrow : L → L → L) (a : L) (n : ℕ) :
    narrowIterate F narrow a (n + 1) =
      narrow (narrowIterate F narrow a n) (F (narrowIterate F narrow a n)) := rfl

/-- **Narrowing improves a bound while retaining inductiveness.** On a pointed ω-complete
partial order let $F$ preserve suprema of increasing ω-chains, and let $b \le a \Delta b \le a$
whenever $b \le a$. For each decreasing input chain $x$, suppose the sequence $y_0 = x_0$,
$y_{n+1} = y_n \Delta x_{n+1}$ has a non-strict step. From any $a$ with
$\operatorname{lfp} F \le a$ and $F(a) \le a$, the narrowed iterates decrease, become constant,
and satisfy $\operatorname{lfp} F \le F(v_n) \le v_n$ at every step. The stopping test is equality
of adjacent narrowed iterates, not $F(v_n) = v_n$.

Source: P. Cousot and R. Cousot, *Comparing the Galois Connection and Widening/Narrowing
Approaches to Abstract Interpretation*, PLILP 1992, §4, (10)–(12), and Appendix, Proposition 34. -/
theorem narrowIterate_stabilizes {L : Type*} [OmegaCompletePartialOrder L] [OrderBot L]
    (F : L →𝒄 L) (narrow : L → L → L)
    (hbound : ∀ a b, b ≤ a → b ≤ narrow a b ∧ narrow a b ≤ a)
    (hchain : ∀ x y : ℕ → L, Antitone x → y 0 = x 0 →
      (∀ n, y (n + 1) = narrow (y n) (x (n + 1))) → ∃ n, ¬ y (n + 1) < y n)
    {a : L} (hlfp : F.lfp ≤ a) (ha : F a ≤ a) :
    let v := narrowIterate F narrow a
    Antitone v ∧ (∀ n, F.lfp ≤ F (v n) ∧ F (v n) ≤ v n) ∧
      ∃ n, ∀ m, n ≤ m → v m = v n := by
  let v := narrowIterate F narrow a
  have hsound : ∀ n, F.lfp ≤ F (v n) ∧ F (v n) ≤ v n := by
    intro n
    induction n with
    | zero => exact ⟨(F.lfp_eq).symm.le.trans (F.monotone hlfp), ha⟩
    | succ n ih =>
      obtain ⟨hlower, hupper⟩ := hbound _ _ ih.2
      have hlow : F (v n) ≤ v (n + 1) := hlower
      have hupp : v (n + 1) ≤ v n := hupper
      exact ⟨(F.lfp_eq).symm.le.trans (F.monotone (ih.1.trans hlow)),
        (F.monotone hupp).trans hlow⟩
  have hv : Antitone v := antitone_nat_of_succ_le fun n => (hbound _ _ (hsound n).2).2
  let x : ℕ → L
    | 0 => a
    | n + 1 => F (v n)
  have hx : Antitone x := antitone_nat_of_succ_le fun n => by
    cases n with
    | zero => exact ha
    | succ n => exact F.monotone (hv (Nat.le_succ n))
  obtain ⟨n, hn⟩ := hchain x v hx rfl (fun _ => rfl)
  have heq : v (n + 1) = v n := by
    by_contra hne
    exact hn (lt_of_le_of_ne (hv (Nat.le_succ n)) hne)
  exact ⟨hv, hsound, n,
    constant_of_succ_eq (step := fun b => narrow b (F b)) (narrowIterate_succ F narrow a) heq⟩

end Cslib.StaticAnalysis
