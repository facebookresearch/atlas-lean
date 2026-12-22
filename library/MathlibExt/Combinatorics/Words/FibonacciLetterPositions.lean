/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Letter positions in the Fibonacci word

For every `n ≥ 1`, the gaps following the `n`-th `a` and the `n`-th `b` are respectively `2` and
`3` if the `n`-th letter of the Fibonacci word is `a`, and `1` and `2` if it is `b`. The position
of the `n`-th `b` minus that of the `n`-th `a` is `n`.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 38, pp. 18–19.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf
  We use the level-one and level-two blocks from the proof, whose codings correct the printed
  statement.
-/

namespace MetaMathlibExt

namespace FibonacciLetterPositions

-- In the raw encoding of `fibInf`, one application marks `false` and two mark `true`.
private def image (b : Bool) (u : List Bool) : List Bool :=
  if b then fibMorph (fibMorph u) else fibMorph u

private def inputPrefix (n : ℕ) : List Bool := List.ofFn (fun i : Fin n => fibInf i)

private def start (b : Bool) (n : ℕ) : ℕ := (image b (inputPrefix n)).length

private lemma image_append (b : Bool) (u v : List Bool) :
    image b (u ++ v) = image b u ++ image b v := by
  cases b <;> simp [image, fibMorph_append]

private lemma inputPrefix_succ (n : ℕ) : inputPrefix (n + 1) = inputPrefix n ++ [fibInf n] := by
  rw [inputPrefix, List.ofFn_succ']
  simp [inputPrefix]

private lemma start_succ (b : Bool) (n : ℕ) :
    start b (n + 1) = start b n + (image b [fibInf n]).length := by
  simp only [start, inputPrefix_succ, image_append, List.length_append]

private lemma block_length (b x : Bool) :
    (image b [x]).length = b.toNat + (if x then 1 else 2) := by
  cases b <;> cases x <;> rfl

private lemma offset_lt_block_length (b x : Bool) : b.toNat < (image b [x]).length := by
  rw [block_length]
  cases x <;> simp

-- Inside each block there is exactly one copy of the marked letter.
private lemma block_letter (b x : Bool) {i : ℕ} (hi : i < (image b [x]).length) :
    (image b [x]).getD i false = b ↔ i = b.toNat := by
  have hb : i < 3 := by
    rw [block_length] at hi
    cases b <;> cases x <;> simp [Bool.toNat] at hi <;> omega
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals cases b <;> cases x <;> first | decide | simp [block_length, Bool.toNat] at hi

private lemma fibInf_at_block (b : Bool) (n i : ℕ) (hi : i < (image b [fibInf n]).length) :
    fibInf (start b n + i) = (image b [fibInf n]).getD i false := by
  have hp : inputPrefix (n + 1) <+: fibWord n := by
    rw [List.prefix_iff_getElem]
    refine ⟨by simpa [inputPrefix] using fibWord_length n, fun j hj => ?_⟩
    have hj' : j < (fibWord n).length := by
      have := fibWord_length n
      simp only [inputPrefix, List.length_ofFn] at hj
      omega
    simp only [inputPrefix, List.getElem_ofFn]
    simpa [hj'] using (fibInf_agrees n j hj').symm
  obtain ⟨t, ht⟩ := hp
  have himage : fibWord (n + 1 + b.toNat) = image b (inputPrefix (n + 1)) ++ image b t := by
    rw [← image_append, ht]
    cases b <;> rfl
  have hlen : start b n + i < (image b (inputPrefix (n + 1))).length := by
    change start b n + i < start b (n + 1)
    rw [start_succ]
    exact Nat.add_lt_add_left hi _
  rw [← fibInf_agrees (n + 1 + b.toNat) _ (by rw [himage, List.length_append]; omega),
    himage, List.getD_append _ _ _ _ hlen, inputPrefix_succ, image_append,
    List.getD_append_right _ _ _ _ (by simp [start])]
  change (image b [fibInf n]).getD (start b n + i - start b n) false = _
  rw [Nat.add_sub_cancel_left]

private lemma count_block (b : Bool) (n k : ℕ) (hk : k ≤ (image b [fibInf n]).length) :
    Nat.count (fun i => fibInf (start b n + i) = b) k = if b.toNat < k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < (image b [fibInf n]).length := hk
    rw [Nat.count_succ, ih (Nat.le_of_lt hlt), fibInf_at_block b n k hlt]
    simp only [block_letter b _ hlt]
    split_ifs <;> omega

private lemma count_at_start (b : Bool) (n : ℕ) :
    Nat.count (fun i => fibInf i = b) (start b n) = n := by
  induction n with
  | zero => cases b <;> exact Nat.count_zero _
  | succ n ih =>
    rw [start_succ, Nat.count_add, ih, count_block b n _ le_rfl]
    simp [offset_lt_block_length]

private lemma position (b : Bool) (n : ℕ) :
    letterPosition (fun i => !fibInf i) (!b) (n + 1) = start b n + b.toNat := by
  have hlt := offset_lt_block_length b (fibInf n)
  have hletter : fibInf (start b n + b.toNat) = b := by
    rw [fibInf_at_block b n _ hlt, block_letter b _ hlt]
  have hcount : Nat.count (fun i => fibInf i = b) (start b n + b.toNat) = n := by
    rw [Nat.count_add, count_at_start, count_block b n _ hlt.le]
    simp
  simpa only [letterPosition, Nat.add_sub_cancel, Bool.not_inj_iff, hcount] using
    Nat.nth_count (p := fun i => fibInf i = b) hletter

private lemma start_true (n : ℕ) : start true n = start false n + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [start_succ, ih, block_length, Bool.toNat_false, Bool.toNat_true]
    omega

end FibonacciLetterPositions

/-- **Position differences in the Fibonacci word.** Let $f = \ell_0 \ell_1 \ell_2 \cdots =
abaab\cdots$ be the Fibonacci word, the infinite Fibonacci word with each $0$ written as $a$
and each $1$ as $b$. Let $p_a(n)$ and $p_b(n)$ be the positions (counted from $0$) of the
$n$-th $a$ and the $n$-th $b$ in $f$, and let $r(n) = p_b(n) - p_a(n)$. Then for every $n \ge 1$:
$p_a(n+1) - p_a(n)$ is $2$ if $\ell_{n-1} = a$ and $1$ if $\ell_{n-1} = b$;
$p_b(n+1) - p_b(n)$ is $3$ if $\ell_{n-1} = a$ and $2$ if $\ell_{n-1} = b$; and $r(n) = n$.

The printed statement gives the codings $(1, 2)$ and $(2, 3)$ instead, which are false:
$p_a$ takes the values $0, 2, 3, 5, \ldots$, so $p_a(2) - p_a(1) = 2$ while $f$ starts with
$a$. The codings above are the ones derived in the paper's proof.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 38
(`jis-2025-25.1.5-thm-38`). -/
public theorem fibonacciWord_letterPosition_diff :
    let f := (fun i => !fibInf i)
    (∀ n, 1 ≤ n → letterPosition f true (n + 1) - letterPosition f true n =
        if f (n - 1) then 2 else 1) ∧
      (∀ n, 1 ≤ n → letterPosition f false (n + 1) - letterPosition f false n =
        if f (n - 1) then 3 else 2) ∧
      ∀ n, 1 ≤ n → relativePosition f n = n := by
  open FibonacciLetterPositions in
  have gap (b : Bool) (n : ℕ) :
      letterPosition (fun i => !fibInf i) (!b) (n + 1 + 1) -
        letterPosition (fun i => !fibInf i) (!b) (n + 1) =
          b.toNat + (if fibInf n then 1 else 2) := by
    rw [position, position, start_succ, block_length]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | n) hn
    · omega
    · cases h : fibInf n <;> simpa [h] using gap false n
  · rintro (_ | n) hn
    · omega
    · cases h : fibInf n <;> simpa [h] using gap true n
  · rintro (_ | n) hn
    · omega
    · rw [relativePosition]
      change (↑(letterPosition (fun i => !fibInf i) (!true) (n + 1)) : ℤ) -
        ↑(letterPosition (fun i => !fibInf i) (!false) (n + 1)) = _
      rw [position, position, start_true]
      change (↑(start false n + n + 1) : ℤ) - ↑(start false n + 0) = ↑(n + 1)
      omega

/-- **Both letters occur infinitely often in the Fibonacci word.** -/
public theorem bothLettersInfinite_fibonacciWord : BothLettersInfinite (fun i => !fibInf i) := by
  obtain ⟨ha, hb, _⟩ := fibonacciWord_letterPosition_diff
  refine bothLettersInfinite_iff.mpr fun b => ?_
  by_contra! h
  have hf : (Set.ofPred fun i => (!fibInf i) = b).Finite := h
  let n := hf.toFinset.card + 1
  have hzero : letterPosition (fun i => !fibInf i) b (n + 1) = 0 := by
    rw [letterPosition_succ, Nat.nth_of_card_le hf (by dsimp [n]; omega)]
  have hn : 1 ≤ n := by dsimp [n]; omega
  cases b
  · have hh := hb n hn
    change letterPosition (fun i => !fibInf i) false (n + 1) - _ = _ at hh
    rw [hzero] at hh
    split at hh <;> omega
  · have hh := ha n hn
    change letterPosition (fun i => !fibInf i) true (n + 1) - _ = _ at hh
    rw [hzero] at hh
    split at hh <;> omega

end MetaMathlibExt
