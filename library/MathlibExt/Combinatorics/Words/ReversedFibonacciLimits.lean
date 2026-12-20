/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.BalancedPrefixPositions
public import MathlibExt.Combinatorics.Words.FibonacciIccanobiF
import Mathlib.Data.List.GetD
import Mathlib.Data.Stream.Init

/-! # The two limits of the reversed Fibonacci substitution -/

namespace MetaMathlibExt

private abbrev fibStream : Stream' Bool := fun i ↦ !fibInf i

-- The conjugacy identifies an iterate followed by a short suffix with a finite
-- Fibonacci prefix. At any position inside the iterate the suffix is irrelevant.
private lemma read_conjugate {pre u tail : List Bool} {k i : ℕ}
    (eqn : pre ++ (fibWord k).map (!·) = u ++ tail) (hi : i < u.length) :
    u.getD i false = (pre ++ₛ fibStream).get i := by
  have hlen := congrArg List.length eqn
  simp only [List.length_append, List.length_map] at hlen
  have h := congrArg (fun l : List Bool ↦ l.getD i false) eqn
  rw [List.getD_append _ _ _ _ hi] at h
  rw [← h]
  by_cases hp : i < pre.length
  · rw [List.getD_append _ _ _ _ hp, List.getD_eq_getElem _ _ hp, Stream'.get_append_left _ _ _ hp]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hp)
    have hj : j < (fibWord k).length := by omega
    rw [Stream'.get_append_right, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hj]
    have hf := fibInf_agrees k j hj
    rw [List.getD_eq_getElem _ _ hj] at hf
    exact congrArg Bool.not hf

/-- **The iccanobiF iterates approximate $abf$ and $baf$.** Let $f = abaab\cdots$ be the
Fibonacci word, the infinite Fibonacci word with each $0$ written as $a$ and each $1$ as $b$,
and let $\varrho_F'$ be the iccanobiF substitution $a \mapsto ba$, $b \mapsto a$, extended to
finite words by concatenation. For every $n \ge 0$, the word $(\varrho_F')^{2n}(a)$ is a prefix
of the infinite word $abf$ and $(\varrho_F')^{2n}(b)$ is a prefix of $baf$, and for every $N$
there is an $n$ such that $(\varrho_F')^{2n}(a)$ and $(\varrho_F')^{2n}(b)$ both have length at
least $N$. Moreover, the relative position functions of $abf$ and $baf$ satisfy
$r_{abf}(1) = 1$, $r_{baf}(1) = -1$ and $r_{abf}(n) = r_{baf}(n) = n - 1$ for every $n \ge 2$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, [Theorem 53, p. 25](https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf#page=25). -/
public theorem iccanobiF_fixed_points :
    let f := (fun i => !fibInf i)
    let it := fun (n : ℕ) (x : Bool) => (fun u : List Bool => u.flatMap fun x => if x then [false,
        true] else [true])^[2 * n] [x]
    (∀ n i, i < (it n true).length → (it n true).getD i false = ([true, false] ++ₛ f) i) ∧
      (∀ n i, i < (it n false).length → (it n false).getD i false = ([false, true] ++ₛ f) i) ∧
      (∀ N, ∃ n, N ≤ (it n true).length ∧ N ≤ (it n false).length) ∧
      relativePosition ([true, false] ++ₛ f) 1 = 1 ∧
      relativePosition ([false, true] ++ₛ f) 1 = -1 ∧
      ∀ n, 2 ≤ n → relativePosition ([true, false] ++ₛ f) n = n - 1 ∧
        relativePosition ([false, true] ++ₛ f) n = n - 1 := by
  dsimp only
  have ab := relativePosition_prepend_equilibrious_fibonacci [true, false] (j := 1) rfl (by decide)
  have ba := relativePosition_prepend_equilibrious_fibonacci [false, true] (j := 1) rfl (by decide)
  refine ⟨?_, ?_, ?_, ab.2 rfl 1 le_rfl le_rfl, ?_,
    fun n hn ↦ ⟨ab.1 n (by omega), ba.1 n (by omega)⟩⟩
  · intro n i hi; cases n with
    | zero =>
      obtain rfl : i = 0 := by simpa using hi
      rfl
    | succ n => exact read_conjugate (fibonacci_iccanobiF_conjugate_a (n + 1) (by omega)).1 hi
  · intro n i hi; cases n with
    | zero =>
      obtain rfl : i = 0 := by simpa using hi
      rfl
    | succ n => exact read_conjugate (fibonacci_iccanobiF_conjugate_b (n + 1) (by omega)).2 hi
  · intro N
    obtain ⟨ha, _⟩ := fibonacci_iccanobiF_conjugate_a (N + 1) (by omega)
    obtain ⟨_, hb⟩ := fibonacci_iccanobiF_conjugate_b (N + 1) (by omega)
    have la := congrArg List.length ha; have lb := congrArg List.length hb
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at la lb
    have h₁ := fibWord_length (2 * (N + 1)); have h₂ := fibWord_length (2 * (N + 1) - 1)
    refine ⟨N + 1, ?_, ?_⟩ <;> omega
  · have h := relativePosition_succ_eq_sub_of_count (w := ([false, true] ++ₛ fibStream).get)
        (i := 1) (j := 0) (k := 0) rfl rfl (by decide) rfl
    exact h

end MetaMathlibExt
