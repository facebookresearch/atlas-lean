/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Information required for local repair of systematic coordinates

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §19.6, Exercise 19.6, p. 388.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.Coding.SystematicRepair

open Finset

/-- **A systematic symbol needs a check coordinate for repair.** Let $C$ be any set of words
over an alphabet with at least two symbols.
Assume every assignment on the information positions $S$ occurs as a restriction of a word
of $C$. Let $i$ belong to $S$. If agreement on a repair set $R$ not containing $i$ forces
agreement at $i$ for every pair of codewords, then $R$ contains some coordinate outside $S$.
Neither linearity nor uniqueness of an extension from $S$ is required.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §19.6, Exercise 19.6, p. 388. It asks for an outside coordinate in
each single-symbol repair set of the systematic code from Exercise 19.5. Here the obstruction
is proved using only surjectivity of the information projection. -/
theorem outside_information {I A : Type*} [Nontrivial A] (C : Set (I → A))
    (S R : Set I) (hs : ∀ z : S → A, ∃ w ∈ C, ∀ j : S, w j = z j) {i : I}
    (hi : i ∈ S) (hr : i ∉ R)
    (hrec : ∀ x ∈ C, ∀ y ∈ C, (∀ j ∈ R, x j = y j) → x i = y i) : ∃ j ∈ R, j ∉ S := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  by_contra! h
  obtain ⟨x, hx, hxa⟩ := hs (fun _ ↦ a)
  obtain ⟨y, hy, hyb⟩ := hs (fun j ↦ if j.val = i then b else a)
  have hxy := hrec x hx y hy (fun j hj ↦ (hxa ⟨j, h j hj⟩).trans (by
    simpa [show j ≠ i from fun e ↦ hr (e ▸ hj)] using (hyb ⟨j, h j hj⟩).symm))
  exact hab ((hxa ⟨i, hi⟩).symm.trans (hxy.trans (by simpa using hyb ⟨i, hi⟩)))

/-- **Count of successful simultaneous repairs.** Split a systematic message over a finite
alphabet of $q$ symbols into $t$ erased symbols and arbitrary retained data. Suppose an encoder
provides check symbols indexed by $P$, with no linearity assumption. Give the decoder the
retained data and the check values on a fixed set $B\subseteq P$. For each fixed retained
message, at most $q^{|B|}$ of the $q^t$ erased tuples can be reconstructed exactly by this
decoder. The alphabet and the erased-coordinate index set have decidable equality.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §19.6, Exercise 19.6, p. 388 (single-symbol obstruction;
multi-symbol counting bound proved here). -/
theorem correct_count {A H Y P : Type*} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
    (check : (H → A) → Y → P → A) (B : Finset P) (recover : Y → (B → A) → H → A) (y : Y) :
    (univ.filter fun x : H → A ↦ recover y (fun j : B ↦ check x y j) = x).card ≤
      Fintype.card A ^ B.card := by
  classical
  let f (x : H → A) (j : B) := check x y j
  have h := card_le_card_of_injOn (s := univ.filter fun x ↦ recover y (f x) = x)
    (t := (univ : Finset (B → A))) f (fun _ _ ↦ mem_univ _) (by
      intro x hx x' hx' he
      exact (mem_filter.mp hx).2.symm.trans ((congrArg (recover y) he).trans (mem_filter.mp hx').2))
  simpa [f] using h

/-- **One check symbol per erased systematic symbol.** Let the alphabet be finite with $q\ge2$
letters. Split systematic messages into $t$ erased symbols and a
nonempty space of retained messages. If one decoder always recovers the erased tuple from the
retained message and checks on a fixed set $B$, then $t\le |B|$. Here the erased-coordinate
index set is finite, and each check is an arbitrary alphabet-valued
function of the entire message.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §19.6, Exercise 19.6, p. 388 (one erasure; simultaneous version
proved here). -/
theorem hidden_le_checks {A H Y P : Type*} [Fintype A] [Fintype H]
    [Nonempty Y] (hq : 2 ≤ Fintype.card A) (check : (H → A) → Y → P → A) (B : Finset P)
    (recover : Y → (B → A) → H → A)
    (hrec : ∀ x y, recover y (fun j : B ↦ check x y j) = x) : Fintype.card H ≤ B.card := by
  classical
  obtain ⟨y⟩ := ‹Nonempty Y›
  have h := correct_count check B recover y
  have h' : Fintype.card A ^ Fintype.card H ≤ Fintype.card A ^ B.card := by
    simpa [hrec] using h
  by_contra! hlt
  exact (Nat.pow_lt_pow_right hq hlt).not_ge h'

end MathlibExt.Combinatorics.Coding.SystematicRepair
