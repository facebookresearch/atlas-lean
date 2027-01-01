/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Enumeration

/-!
# Checking finite trees of partial factorizations

A consistent state always has a consistent child. A node with no
children therefore rules out every completion. The exponent splitting
heuristic only decides between exhaustive alternatives. If the upper
estimate is still large and there is no split, the state is repeated
so a bounded check cannot claim success there.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- A list of known terms and a lower bound on unlisted visible primes. -/
abbrev Position := List Term × ℕ

/-- Test a short one-place interval before splitting another exponent. -/
def short (w : Bounds) (r lo : ℕ) : Bool :=
  w.u < w.b && r == 1 && w.stop 1 ≤ max lo w.start + 8

/-- Prefer an exponent split for a nondeficient upper estimate or when
the next power is small compared with the inverse abundance gap. -/
def preferSplit (w : Bounds) (r cost : ℕ) : Bool :=
  w.b ≤ w.u ||
    if r == 1 || r == 2 then cost * (w.b - w.u) ^ 2 < 10 * w.b ^ 2
    else 3 ≤ r && cost * (w.b - w.u) < 10 * w.b

/-- Extend by the least unlisted prime in all the ways retained by the
interval and divisibility tests. -/
def extensions (o : Bool) (ts : List Term) (lo L : ℕ) : List Position :=
  (enumerate o ts lo L).map fun q => (addBase ts q, q + 1)

/-- Choose between an exhaustive exponent split and the prime interval.
Repeat the input when neither option is available. -/
def branch (o : Bool) (ts : List Term) (lo : ℕ) : List Position :=
  let w := interval o ts
  let r := capacity o - ts.length
  let s := locked o ts
  let t := choice s ts
  if short w r lo then extensions o ts lo 0
  else if !t.fixed && preferSplit w r (scale s t) then
    let k := pivot s t
    [(update ts t.p k true, lo), (update ts t.p (k + 1) false, lo)]
  else if w.b ≤ w.u then [(ts, lo)]
  else extensions o ts lo (required o ts)

/-- Prune by the abundance estimates, promote missing divisors, and
check residuals and full support before branching. -/
def children (o : Bool) (x : Position) : List Position :=
  let ts := x.1
  let lo := x.2
  let r := capacity o - ts.length
  if capacity o < ts.length || !viable (interval o ts) lo r then []
  else
    match forced ts with
    | some p => if p < lo || r == 0 then [] else [(addBase ts p, lo)]
    | none =>
      if (needs o ts).all (fun a => ts.length < capacity o && lo ≤ a) &&
          (r != 0 || supply o (bases ts)) then branch o ts lo else []

/-- The bounded check succeeds only if every branch closes before
the fuel runs out. -/
def closed (o : Bool) : ℕ → Position → Bool
  | 0, _ => false
  | fuel + 1, x => (children o x).all (closed o fuel)

variable {N E lo : ℕ} {o : Bool} {ts : List Term} {x : Position}

private theorem Fits.extension (h : Fits N E o ts lo)
    (hu : (interval o ts).u < (interval o ts).b) {L : ℕ} (he : L = 0 ∨ L = required o ts) :
    ∃ y ∈ extensions o ts lo L, Fits N E o y.1 y.2 := by
  obtain ⟨q, hq, hv⟩ := h.enumerate_mem hu he
  exact ⟨(addBase ts q, q + 1), List.mem_map.mpr ⟨q, hq, rfl⟩, hv⟩

private theorem Fits.branch_mem (h : Fits N E o ts lo) :
    ∃ y ∈ branch o ts lo, Fits N E o y.1 y.2 := by
  unfold branch
  dsimp only
  split
  · rename_i hs
    simp only [short, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact h.extension hs.1.1 (Or.inl rfl)
  split
  · rename_i hs
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
    rcases h.fork (choice_mem hs.1) hs.1 with he | he
    · exact ⟨_, List.mem_cons_self, he⟩
    exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, he⟩
  split
  · exact ⟨_, List.mem_cons_self, h⟩
  rename_i hn
  exact h.extension (lt_of_not_ge hn) (Or.inr rfl)

/-- A consistent partial factorization has a child consistent with the
same candidate. This covers both possible values of the omission flag. -/
theorem Fits.child (h : Fits N E o x.1 x.2) :
    ∃ y ∈ children o x, Fits N E o y.1 y.2 := by
  unfold children
  dsimp only
  have hl := h.length
  simp only [not_lt.mpr hl, decide_false, h.viable, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i p he
    have hp := h.forced_mem he
    have hs := h.unlisted _ hp
    have hw := Finset.card_pos.mpr (show (rest N E o x.1).Nonempty from ⟨p, hp⟩)
    have hz := h.slots
    split
    · rename_i ha
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
      omega
    exact ⟨_, List.mem_cons_self, h.add_forced he⟩
  have hc : capacity o - x.1.length ≠ 0 ∨ supply o (bases x.1) = true := by
    by_cases ha : capacity o - x.1.length = 0
    · have hz := h.slots
      exact Or.inr (h.full_test (Finset.card_eq_zero.mp (by omega)))
    exact Or.inl ha
  have he : ((capacity o - x.1.length != 0) || supply o (bases x.1)) = true := by
    simpa only [Bool.or_eq_true, bne_iff_ne] using hc
  rw [h.needs_pass, he]
  exact h.branch_mem

/-- A successful kernel check excludes any candidate at this position. -/
theorem closed_sound {fuel : ℕ} (hc : closed o fuel x = true) :
    ¬Fits N E o x.1 x.2 := by
  induction fuel generalizing x with
  | zero => simp [closed] at hc
  | succ fuel ih =>
    intro h
    obtain ⟨y, hy, he⟩ := h.child
    rw [closed] at hc
    exact ih (List.all_eq_true.mp hc y hy) he

end MetaMathlibExt.OddPerfectSupport
