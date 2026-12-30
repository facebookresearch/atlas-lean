/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.DropRight

/-! # Binary recoding of a shift marker -/

@[expose] public section

namespace ShiftMarker

variable {m : ℕ}

/-- **Binary block for a letter or the shift marker.** The marker `none` gives $m+1$ zeros.
For `some i` the letter number is $j=i+1$ in one-based indexing. Its block consists of
$j$ ones, $m-j$ zeros and a final one, even when $j=m$. A one is `true` and a zero is `false`.

Source: [J. Endrullis, J. Shallit and T. Smith,
*Undecidability and Finite Automata* (arXiv:1702.01394v2,
Section 4, proof of Theorem 6, p. 7)][endrullis2017undecidability] (not read; unverified). -/
def block : Option (Fin m) → List Bool
  | none => List.replicate (m + 1) false
  | some i => List.replicate (i.val + 1) true ++ List.replicate (m - (i.val + 1)) false ++ [true]

/-- **Binary recoding.** Concatenate the blocks in word order, sending the empty word to itself.

Source: [J. Endrullis, J. Shallit and T. Smith,
*Undecidability and Finite Automata* (arXiv:1702.01394v2,
Section 4, proof of Theorem 6, p. 7)][endrullis2017undecidability] (not read; unverified). -/
def recode (x : List (Option (Fin m))) : List Bool := x.flatMap block

/-- **Letter blocks start and end with one.** The block for any of the $m$ ordinary
letters consists of a one, a possibly empty middle word and another one.

Source: [J. Endrullis, J. Shallit and T. Smith,
*Undecidability and Finite Automata* (arXiv:1702.01394v2,
Section 4, proof of Theorem 6, p. 7)][endrullis2017undecidability] (not read; unverified). -/
lemma block_some (i : Fin m) : ∃ w : List Bool, block (some i) = true :: (w ++ [true]) := by
  refine ⟨List.replicate i.val true ++ List.replicate (m - (i.val + 1)) false, ?_⟩
  simp [block, List.replicate_succ]

private lemma recode_letters (x : List (Fin m)) (hx : x ≠ []) :
    ∃ w : List Bool, recode (x.map some) = true :: (w ++ [true]) := by
  induction x with
  | nil => contradiction
  | cons i t ih =>
    obtain ⟨a, ha⟩ := block_some i
    by_cases ht : t = []
    · subst t
      exact ⟨a, by simpa [recode] using ha⟩
    obtain ⟨b, hb⟩ := ih ht
    refine ⟨a ++ [true] ++ true :: b, ?_⟩
    change block (some i) ++ recode (t.map some) = _
    rw [ha, hb]
    simp

/-- **Longest zero runs at the shift marker.** For a nonempty word $x$ on $m$ letters and
any natural $n$, the recoding of $xc^n$ has longest zero suffix $0^{(m+1)n}$, where $c$
is the marker. The recoding of $c^n x$ has the same longest zero prefix. Both runs are empty
for $n=0$. Nonemptiness of $x$ implies $m\ge 1$.

Source: [J. Endrullis, J. Shallit and T. Smith,
*Undecidability and Finite Automata* (arXiv:1702.01394v2,
Section 4, proof of Theorem 6, p. 7)][endrullis2017undecidability] (not read; unverified). -/
lemma zero_runs (x : List (Fin m)) (hx : x ≠ []) (n : ℕ) :
    let u := x.map some
    let c := List.replicate n (none : Option (Fin m))
    let zeros := List.replicate ((m + 1) * n) false
    (recode (u ++ c)).rtakeWhile (!·) = zeros ∧ (recode (c ++ u)).takeWhile (!·) = zeros := by
  obtain ⟨w, hw⟩ := recode_letters x hx
  have markers : recode (List.replicate n (none : Option (Fin m))) =
      List.replicate ((m + 1) * n) false := by
    rw [recode, List.flatMap_replicate, block, List.flatten_replicate_replicate, Nat.mul_comm]
  have append (a b : List (Option (Fin m))) : recode (a ++ b) = recode a ++ recode b :=
    List.flatMap_append
  dsimp only
  rw [append, append, hw, markers]
  simp [List.rtakeWhile]

end ShiftMarker
