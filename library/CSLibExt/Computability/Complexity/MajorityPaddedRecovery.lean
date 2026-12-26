/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Threshold padding for a majority-counting oracle -/

@[expose] public section
namespace MajorityRecovery

/-- **Oracle interface for inclusive majority on an extra selector bit.**
The width-$n$ witnesses are identified with integers below $2 ^ n$. On selector zero use
the input predicate; on selector one accept the first $2 ^ n-t$ indices, all others failing.
For a threshold beyond the witness universe, answer false without querying. The oracle
sees both selector cases over the same input width.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 9 exercises, Exercise 1, p. 185,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the exercise's
majority-oracle test by padding rather than by lexicographic cuts. -/
def query (N : Nat) (oracle : (Bool → Nat → Bool) → Bool) (p : Nat → Bool) (t : Nat) : Bool :=
  decide (t ≤ N) && oracle (fun tag i => if tag then decide (i < N-t) else p i)

/-- **Recover a count by testing its bits in descending order.**
Starting at a lower bound $a$, a call with $d$ tests can resolve an inclusive interval of
$2^d$ possible values. Test the midpoint; if it passes, add that bit to the result. After
$d$ decisions return the accumulated lower bound. The threshold function is supplied, so
the recursion does not evaluate the input predicate itself.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 9 exercises, Exercise 1, p. 185,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The bitwise reconstruction schedule
supplies the finite oracle reduction here. -/
def search (test : Nat → Bool) : Nat → Nat → Nat
  | 0,a => a
  | d+1,a => let mid := a+2^d; search test d (if test mid then mid else a)

private theorem window (v a d : Nat) (test : Nat → Bool) (ok : ∀ t, test t = true ↔ t ≤ v)
    (lo : a ≤ v) (hi : v < a + 2 ^ d) : search test d a = v := by
  induction d generalizing a with
  | zero => simp [search]; omega
  | succ d ih =>
    rw [search]
    change search test d (if test (a + 2 ^ d) then a + 2 ^ d else a) = v
    by_cases h : a + 2 ^ d ≤ v
    · rw [ite_eq_left ((ok _).2 h)]; apply ih _ h; rw [pow_succ] at hi; omega
    · rw [ite_eq_right (mt (ok _).1 h)]; exact ih _ lo (by omega)

private theorem padCount (N k : Nat) (h : k ≤ N) :
    ((List.range N).filter (fun i => decide (i<k))).length = k := by
  induction N with
  | zero => have := Nat.eq_zero_of_le_zero h; subst k; rfl
  | succ N ih => by_cases lt : k ≤ N
                 · simp [List.range_succ,List.filter_append,ih lt,show ¬N<k by omega]
                 · have eq : k=N+1 := by omega
                   subst k
                   have es : (List.range (N+1)).filter (fun i => decide (i < N+1)) =
                       List.range (N+1) := List.filter_eq_self.mpr fun _ hi =>
                         decide_eq_true (List.mem_range.mp hi)
                   rw [es,List.length_range]

/-- **A truthful inclusive-majority oracle suffices for exact finite counting.**
Suppose the oracle returns true exactly when at least half the assignments to the tagged
predicate pass. Then for every width-$n$ predicate the padded query recognizes each count
threshold exactly. Starting from zero, $n+1$ threshold decisions recover the entire count,
including zero and $2 ^ n$. The extra selector doubles the query universe; no strict-majority
tie convention or machine-level circuit compilation is implicit.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 9 exercises, Exercise 1, p. 185,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks for counting through
a PP oracle. This verifies the finite predicate construction and its number of threshold
decisions. -/
theorem recovery (n : Nat) (p : Nat → Bool) (oracle : (Bool → Nat → Bool) → Bool)
    (truth : ∀ f, oracle f = true ↔ 2 ^ n ≤ ((List.range (2 ^ n)).filter (f false)).length +
      ((List.range (2 ^ n)).filter (f true)).length) :
    let v := ((List.range (2 ^ n)).filter p).length
    (∀ t, query (2 ^ n) oracle p t = true ↔ t ≤ v) ∧
      search (query (2 ^ n) oracle p) (n+1) 0 = v := by
  intro v
  have upper : v ≤ 2 ^ n := by simpa [v] using List.length_filter_le p (List.range (2 ^ n))
  have ok (t) : query (2 ^ n) oracle p t = true ↔ t ≤ v := by
    simp only [query,Bool.and_eq_true,decide_eq_true_eq,truth,Bool.false_eq_true,ite_false,ite_true]
    rw [padCount _ _ (by omega)]; change (_ ∧ _ ≤ v + _) ↔ _; omega
  have pos : 0 < 2 ^ n := by positivity
  have hi : v < 0+2^(n+1) := by rw [pow_succ]; omega
  exact ⟨ok,window v 0 (n+1) _ ok (Nat.zero_le _) hi⟩

end MajorityRecovery
