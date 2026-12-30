/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.PartialProducts
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Forced
import Mathlib.Tactic.Linarith

/-!
# Enumeration of the least remaining prime

When the partial upper bound is below one, a further prime must occur.
The abundance bounds give both endpoints for it. A large Euler prime
forced by the exponent of seventeen can use one of the remaining places
at a much smaller abundance than the current upper estimate allows.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- Lower bound read from a listed power of seventeen, using parity. -/
def exponent17 (ts : List Term) :=
  match ts.find? (fun t => t.p == 17) with
  | none => 0
  | some t => t.k + t.k % 2

/-- The additional lower bound on a required prime. Apply only when the
Euler prime has not been omitted. -/
def required (o : Bool) (ts : List Term) :=
  if o then 0 else reserve (bases ts) (capacity o - ts.length) (exponent17 ts)

/-- Use one place for a prime of size at least `L`, retaining only an upper
estimate and resetting the lower bound to zero. -/
def reserveUpper (w : Bounds) (L : ℕ) : Bounds :=
  ⟨0, 1, w.u * L, w.b * (L - 1)⟩

/-- Lower endpoint when `r` places remain and a prime of size at least `L`
is required if `L` is positive. -/
def firstBase (w : Bounds) (r lo L : ℕ) :=
  max (max lo w.start) (if r == 1 then L else 0)

/-- Upper endpoint, tightened when reserving one place still leaves
the upper estimate below one. -/
def lastBase (w : Bounds) (r L : ℕ) :=
  let z := reserveUpper w L
  if 1 < r && 1 < L && z.u < z.b then min (w.stop r) (z.stop (r - 1)) else w.stop r

/-- Remove listed primes, obvious composites, and failed one- and two-place
tests. In short last intervals the gcd with thirty alone suffices as a sieve. -/
def keep (o s : Bool) (ps obligations : List ℕ) (w : Bounds) (r a b q : ℕ) : Bool :=
  (if r == 1 && b < a + 1000 then Nat.gcd q 30 == 1 else sieve 1740 q) &&
    !(ps.contains q) &&
    (if r == 1 then (obligations.all fun d => q ∣ d) && supply o (q :: ps)
     else if r == 2 then pairTest o s ps w q else true)

/-- Candidate list, with optional tightening by the exceptional prime estimate. -/
def enumerate (o : Bool) (ts : List Term) (lo L : ℕ) : List ℕ :=
  let r := capacity o - ts.length
  let w := interval o ts
  let a := firstBase w r lo L
  let b := lastBase w r L
  (List.range' a (b + 1 - a)).filter
    (keep o (locked o ts) (bases ts) (needs o ts) w r a b)

variable {N E lo L q : ℕ} {o : Bool} {ts : List Term}

namespace Fits

variable (h : Fits N E o ts lo)
include h

/-- In a consistent state a positive requirement locates the Euler prime
in the remaining support and bounds it from below. -/
theorem requirement (hl : 0 < required o ts) :
    E ∈ rest N E o ts ∧ required o ts ≤ E := by
  cases o
  case true => simp [required] at hl
  have hk : exponent17 ts ≤ N.factorization 17 := by
    unfold exponent17
    split
    · omega
    rename_i t he
    have hp := List.find?_some he
    have hv := h.valid _ (List.mem_of_find?_eq_some he)
    have hm := visible_sub _ _ _ hv.mem
    have hu := hv.lower
    rw [beq_iff_eq] at hp
    rw [hp] at hm hu
    exact even_lower (h.cand.even_of_mod hm (by decide)) hu
  apply h.cand.reserve_le _ h.slots hk hl
  rw [h.cover]
  exact Finset.Subset.refl _

private theorem reserve_completion (hl : 1 < L) (he : E ∈ rest N E o ts) (hE : L ≤ E) :
    Completion o (locked o ts) (E :: bases ts) (reserveUpper (interval o ts) L)
      ((rest N E o ts).erase E) (abundance N) := by
  have hc := h.completion
  have hi := hc.advance he
  refine ⟨hi.five, hi.valid, Nat.one_pos, by simp [reserveUpper], ?_⟩
  have hu := hc.upper
  rw [← Finset.mul_prod_erase _ _ he] at hu
  have hb := (le_div_iff₀ (by exact_mod_cast
    (show 0 < L - 1 by omega) : (0 : ℚ) < ↑(L - 1 : ℕ))).mp (ratio_bound N hl hE)
  have hp : 0 ≤ ∏ p ∈ (rest N E o ts).erase E, abundance N p :=
    Finset.prod_nonneg fun p e => zero_le_one.trans (hi.valid p e).one
  simp only [reserveUpper, Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (L - 1)),
    mul_le_mul_of_nonneg_right hb (mul_nonneg (Nat.cast_nonneg (interval o ts).u) hp)]

private theorem bounds (hu : (interval o ts).u < (interval o ts).b)
    (he : L = 0 ∨ L = required o ts)
    (hq : q ∈ rest N E o ts) (hm : ∀ p ∈ rest N E o ts, q ≤ p) :
    firstBase (interval o ts) (capacity o - ts.length) lo L ≤ q ∧
      q ≤ lastBase (interval o ts) (capacity o - ts.length) L := by
  have hc := h.completion
  constructor
  · refine max_le (max_le (h.unlisted _ hq) (hc.start_le hq).2) ?_
    split
    · rename_i hr
      rw [beq_iff_eq] at hr
      rcases he with rfl | rfl
      · omega
      by_cases hl : 0 < required o ts
      · obtain ⟨hE, hL⟩ := h.requirement hl
        exact hL.trans_eq (Finset.card_le_one_iff.mp (h.slots.trans hr.le) hE hq)
      omega
    omega
  have hs := hc.le_stop h.slots hu hm
  unfold lastBase
  dsimp only
  split
  · rename_i ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    have hl := ht.1.2
    have he' : L = required o ts := he.resolve_left (by omega)
    subst L
    obtain ⟨hE, hL⟩ := h.requirement (by omega)
    refine le_min hs ((h.reserve_completion hl hE hL).le_stop ?_ ht.2 ?_)
    · rw [Finset.card_erase_of_mem hE]
      exact Nat.sub_le_sub_right h.slots 1
    exact fun p hp => hm p (Finset.mem_of_mem_erase hp)
  exact hs

private theorem survives (hq : q ∈ rest N E o ts) (hm : ∀ p ∈ rest N E o ts, q ≤ p)
    (a b : ℕ) :
    keep o (locked o ts) (bases ts) (needs o ts) (interval o ts)
      (capacity o - ts.length) a b q = true := by
  have hc := h.completion
  have hv := hc.valid q hq
  unfold keep
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · split
    · exact beq_iff_eq.mpr hv.gcd
    exact sieve_prime hv.prime _
  · simpa using (Finset.mem_sdiff.mp hq).2
  split
  · rename_i hr
    rw [beq_iff_eq] at hr
    have he : rest N E o ts = {q} := by
      ext p
      rw [Finset.mem_singleton]
      exact ⟨fun hp => Finset.card_le_one_iff.mp (h.slots.trans hr.le) hp hq, fun e => e ▸ hq⟩
    have hs := hc.five
    rw [he] at hs
    rw [Bool.and_eq_true]
    exact ⟨h.divides_all hq hr, supply_eq (by simpa [Finset.union_comm] using hs)⟩
  split
  · rename_i hr
    exact hc.pair (h.slots.trans (beq_iff_eq.mp hr).le) hq hm
  rfl

/-- A consistent state with upper estimate below one admits an enumerated
extension, either with the reservation or without tightening. -/
theorem enumerate_mem (hu : (interval o ts).u < (interval o ts).b)
    (he : L = 0 ∨ L = required o ts) :
    ∃ q ∈ enumerate o ts lo L, Fits N E o (addBase ts q) (q + 1) := by
  let R := rest N E o ts
  have hn := h.completion.nonempty hu
  have hq := R.min'_mem hn
  have hm := fun p (hp : p ∈ R) => R.min'_le p hp
  obtain ⟨ha, hb⟩ := h.bounds hu he hq hm
  refine ⟨R.min' hn, List.mem_filter.mpr ⟨?_, h.survives hq hm _ _⟩, h.add_min hq hm⟩
  apply List.mem_range'_1.mpr
  exact ⟨ha, by omega⟩

end Fits

end MetaMathlibExt.OddPerfectSupport
