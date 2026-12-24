/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import MathlibExt.Combinatorics.Enumerative.AntiFibonacci
import Mathlib.Data.List.Infix

/-!
# Zaslavsky's formulas for the anti-Fibonacci numbers

In each block of five positive integers, four are summands and one is a sum.
The period-doubling substitution tracks whether the sum comes third or fourth.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Iterates of the period-doubling substitution.** Write the period-doubling substitution
$a \mapsto ab$, $b \mapsto aa$ over the letters $a = 1$ and $b = 0$, so that it sends $1$ to $10$
and $0$ to $11$. The $n$-th period-doubling iterate is the word obtained by applying this
substitution $n$ times to the one-letter word $1$; the iterates begin $1$, $10$, $1011$,
$10111010$, and their limit is the period-doubling word (Walnut's PD).

The source's prose takes $a = 0$ and $b = 1$, but its Walnut definition `antifib`
(`PD[k]=@1` gives $9 + 10k$) and its displayed anti-Fibonacci numbers $0, 3, 9, 13, \ldots$ need
the first letter of PD to be $1$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public def periodDoublingWord : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => (periodDoublingWord n).flatMap fun c => if c = 1 then [1, 0] else [1, 1]

/-- **The period-doubling word.** For a natural number $k$, the letter at index $k$ (indices start
at $0$) of the period-doubling word is the letter at index $k$ of the word obtained by applying
the period-doubling substitution $1 \mapsto 10$, $0 \mapsto 11$ to the one-letter word $1$ a total
of $\lfloor \log_2 k \rfloor + 1$ times, where $\lfloor \log_2 0 \rfloor$ is taken to be $0$.
That word has length $2^{\lfloor \log_2 k \rfloor + 1} \le 2k + 2$, so it contains index $k$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public def periodDoubling (k : ℕ) : ℕ := (periodDoublingWord (Nat.log 2 k + 1)).getD k 0

/-- **Length of the period-doubling iterates.** For every natural number $n$, the word obtained by
applying the period-doubling substitution $1 \mapsto 10$, $0 \mapsto 11$ to the one-letter word
$1$ a total of $n$ times has length $2^n$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public theorem length_periodDoublingWord (n : ℕ) : (periodDoublingWord n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∀ L : List ℕ, (L.flatMap fun c => if c = 1 then [1, 0] else [1, 1]).length =
        2 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons c L ihL =>
        rw [List.flatMap_cons, List.length_append, ihL, List.length_cons, Nat.mul_add_one,
          Nat.add_comm]
        congr 1
        split <;> rfl
    rw [periodDoublingWord, h, ih, Nat.pow_succ, Nat.mul_comm]

public theorem periodDoublingWord_prefix_succ (n : ℕ) :
    periodDoublingWord n <+: periodDoublingWord (n + 1) := by
  induction n with
  | zero => exact ⟨[0], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t.flatMap fun c => if c = 1 then [1, 0] else [1, 1], ?_⟩
    change (periodDoublingWord n).flatMap (fun c => if c = 1 then [1, 0] else [1, 1]) ++ _ =
      (periodDoublingWord (n + 1)).flatMap (fun c => if c = 1 then [1, 0] else [1, 1])
    rw [← ht, List.flatMap_append]

public theorem periodDoublingWord_prefix {n m : ℕ} (h : n ≤ m) :
    periodDoublingWord n <+: periodDoublingWord m := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (periodDoublingWord_prefix_succ _)

/-- **Letters of the period-doubling iterates.** Let $w_m$ be the word obtained by applying the
period-doubling substitution $1 \mapsto 10$, $0 \mapsto 11$ to the one-letter word $1$ a total of
$m$ times. For all natural numbers $m$ and $k$ with $k < 2^m$, the letter of $w_m$ at index $k$
(indices start at $0$) equals the letter of the period-doubling word at index $k$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public theorem periodDoublingWord_getD {m k : ℕ} (hk : k < 2 ^ m) :
    (periodDoublingWord m).getD k 0 = periodDoubling k := by
  have hk' : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
  unfold periodDoubling
  have key : ∀ {a b : ℕ}, a ≤ b → k < 2 ^ a →
      (periodDoublingWord a).getD k 0 = (periodDoublingWord b).getD k 0 := by
    intro a b hab hka
    have hp := periodDoublingWord_prefix hab
    have hla : k < (periodDoublingWord a).length := by
      rw [length_periodDoublingWord]; exact hka
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hla,
      List.getElem?_eq_getElem (lt_of_lt_of_le hla hp.length_le), Option.getD_some]
    exact hp.getElem hla
  rcases le_total m (Nat.log 2 k + 1) with h | h
  · exact key h hk
  · exact (key h hk').symm

/-- **First letters of the period-doubling word.** The letters at indices $0, 1, \ldots, 7$ of the
period-doubling word (the fixed point of $1 \mapsto 10$, $0 \mapsto 11$ that starts with $1$) are
$1, 0, 1, 1, 1, 0, 1, 0$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public theorem periodDoubling_small :
    (List.range 8).map periodDoubling = [1, 0, 1, 1, 1, 0, 1, 0] := by
  set_option maxRecDepth 100000 in
  decide

/-- **First anti-Fibonacci and non-anti-Fibonacci numbers.** In the anti-Fibonacci construction
with triples $(A_n, B_n, C_n)$, the first four anti-Fibonacci numbers are $C_1 = 3$, $C_2 = 9$,
$C_3 = 13$ and $C_4 = 18$, and $(A_1, B_1) = (1, 2)$, $(A_2, B_2) = (4, 5)$,
$(A_3, B_3) = (6, 7)$ and $(A_4, B_4) = (8, 10)$.

Since $A_1, B_1, A_2, B_2, \dots$ are the non-anti-Fibonacci numbers, the first eight
non-anti-Fibonacci numbers are $1, 2, 4, 5, 6, 7, 8, 10$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public theorem antiFibonacci_small :
    (List.range 4).map (fun n => antiFibonacciC (n + 1)) = [3, 9, 13, 18] ∧
      (List.range 4).map (fun n => (antiFibonacciA (n + 1), antiFibonacciB (n + 1))) =
        [(1, 2), (4, 5), (6, 7), (8, 10)] := by
  set_option maxRecDepth 100000 in
  decide

namespace AntiFibonacci

-- Read both letters of a substitution block in a long enough finite iterate.
private theorem periodDoubling_pair (k : ℕ) :
    periodDoubling (2 * k) = 1 ∧
      periodDoubling (2 * k + 1) = if periodDoubling k = 1 then 0 else 1 := by
  have pair (l : List ℕ) (i : ℕ) (hi : i < l.length) :
      let w := l.flatMap fun c => if c = 1 then [1, 0] else [1, 1]
      w.getD (2 * i) 0 = 1 ∧ w.getD (2 * i + 1) 0 = if l.getD i 0 = 1 then 0 else 1 := by
    induction l generalizing i with
    | nil => simp at hi
    | cons c l ih =>
      cases i with
      | zero => by_cases h : c = 1 <;> simp [h, List.getD_eq_getElem?_getD]
      | succ i =>
        have h := ih i (by simpa using hi)
        rw [Nat.mul_succ, List.flatMap_cons]
        split <;> exact h
  let m := Nat.log 2 k + 1
  have hk : k < 2 ^ m := Nat.lt_pow_succ_log_self (by decide) k
  have hk' : 2 * k + 1 < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
  rw [← periodDoublingWord_getD (show 2 * k < 2 ^ (m + 1) by omega),
    ← periodDoublingWord_getD hk', ← periodDoublingWord_getD hk, periodDoublingWord.eq_2]
  exact pair _ _ (by rwa [length_periodDoublingWord])

private theorem periodDoubling_le_one (k : ℕ) : periodDoubling k ≤ 1 := by
  obtain ⟨he, ho⟩ := periodDoubling_pair (k / 2)
  rcases show k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 by omega with h | h
  · rw [h, he]
  · rw [h, ho]; split <;> decide

-- The proposed sum in block i of five is the one place skipped by the summands.
private def sumAt (i : ℕ) := 5 * i + 4 - periodDoubling i

private theorem sumAt_bounds (i : ℕ) : 5 * i + 3 ≤ sumAt i ∧ sumAt i ≤ 5 * i + 4 := by
  have := periodDoubling_le_one i
  unfold sumAt
  omega

-- After t + 1 triples, the used numbers are an initial segment through the last
-- summand m, together with the sums already produced (some of which lie beyond m).
private def Filled (t m : ℕ) : Prop :=
  ∀ x, 0 < x → (x ∈ (antiFibonacciState t).2 ↔ x ≤ m ∨ ∃ i < t + 1, x = sumAt i)

-- It suffices to find the two missing numbers up to b and check their sum.
private theorem step {t m a b : ℕ} (hs : Filled t m) (ha : m < a) (hb : a < b)
    (hmiss : ∀ x, 0 < x → x ≤ b → (x ∉ (antiFibonacciState t).2 ↔ x = a ∨ x = b))
    (hsum : a + b = sumAt (t + 1)) :
    (antiFibonacciState (t + 1)).1 = (a, b, a + b) ∧ Filled (t + 1) b := by
  let s := (antiFibonacciState t).2
  have hm : antiTribonacciMex s = a := by
    have hle := antiTribonacciMex_le_of_notMem s (show 0 < a by omega)
      ((hmiss a (by omega) hb.le).mpr (.inl rfl))
    exact ((hmiss _ (antiTribonacciMex_pos s) (hle.trans hb.le)).mp
      (antiTribonacciMex_notMem s)).resolve_right (by omega)
  have hn : antiTribonacciMex (insert a s) = b := by
    have hnot : b ∉ insert a s := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hb.ne', (hmiss b (by omega) le_rfl).mpr (.inr rfl)⟩
    have hle := antiTribonacciMex_le_of_notMem _ (by omega) hnot
    have hn := antiTribonacciMex_notMem (insert a s)
    rw [Finset.mem_insert, not_or] at hn
    exact ((hmiss _ (antiTribonacciMex_pos _) hle).mp hn.2).resolve_left hn.1
  change antiTribonacciMex (antiFibonacciState t).2 = a at hm
  change antiTribonacciMex (insert a (antiFibonacciState t).2) = b at hn
  simp only [Filled, antiFibonacciState, hm, hn, true_and]
  intro x hx
  simp only [Finset.mem_insert, hsum]
  rw [Nat.exists_lt_succ_right]
  by_cases h : x ≤ b
  · have := hmiss x hx h
    tauto
  · rw [hs x hx, or_iff_right (show ¬ x ≤ m by omega)]
    simp [h, show x ≠ b by omega, show x ≠ a by omega, or_comm]

private theorem even_triple (k : ℕ) (hs : Filled (2 * k) (5 * k + 2)) :
    (antiFibonacciState (2 * k + 1)).1 =
      (5 * k + 3 + periodDoubling k, 5 * (k + 1), 8 + 10 * k + periodDoubling k) ∧
    Filled (2 * k + 1) (5 * (k + 1)) := by
  have hp := periodDoubling_le_one k
  rw [show 8 + 10 * k + periodDoubling k = 5 * k + 3 + periodDoubling k + 5 * (k + 1) by omega]
  apply step hs (by omega) (by omega)
  · intro x hx hu
    rw [hs x hx]
    by_cases hl : x ≤ 5 * k + 2
    · simp [hl, show x ≠ 5 * k + 3 + periodDoubling k by omega, show x ≠ 5 * (k + 1) by omega]
    -- Only the sum from block k can occupy a remaining position in this block.
    have h : (∃ i < 2 * k + 1, x = sumAt i) ↔ x = sumAt k := by
      constructor
      · rintro ⟨i, _, hi⟩
        have := sumAt_bounds i
        rwa [show k = i by omega]
      · exact fun he => ⟨k, by omega, he⟩
    rw [h, sumAt]
    omega
  · rw [sumAt, (periodDoubling_pair k).2]
    split <;> omega

private theorem odd_triple (k : ℕ) :
    (antiFibonacciState (2 * k)).1 = (5 * k + 1, 5 * k + 2, 3 + 10 * k) ∧
    Filled (2 * k) (5 * k + 2) := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro x hx
    simp [antiFibonacciState, sumAt, show periodDoubling 0 = 1 by rfl]
    omega
  | succ k ih =>
    have hs := (even_triple k ih.2).2
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      show 3 + 10 * (k + 1) = 5 * (k + 1) + 1 + (5 * (k + 1) + 2) by omega]
    apply step hs (by omega) (by omega)
    · intro x hx hu
      rw [hs x hx]
      have h : (∃ i < 2 * k + 1 + 1, x = sumAt i) → x ≤ 5 * (k + 1) := by
        rintro ⟨i, _, hi⟩
        have := sumAt_bounds i
        omega
      rw [or_iff_left_of_imp h]
      omega
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, sumAt, (periodDoubling_pair _).1]
      omega

end AntiFibonacci

/-- **Zaslavsky's formulas for the anti-Fibonacci numbers.** Let $A_1 = 1$, $B_1 = 2$,
$C_1 = 3$, and for $n \ge 1$ let $A_{n+1} < B_{n+1}$ be the two smallest positive integers not
among $A_1, B_1, C_1, \ldots, A_n, B_n, C_n$ and $C_{n+1} = A_{n+1} + B_{n+1}$. Let
$\mathrm{PD}[0], \mathrm{PD}[1], \ldots$ be the letters of the period-doubling word, the fixed
point of $1 \mapsto 10$, $0 \mapsto 11$ starting with $1$. Then for every $k \ge 0$,
$C_{2k+1} = 10k + 3$, $C_{2k+2} = 10k + 8 + \mathrm{PD}[k]$, $A_{2k+1} = 5k + 1$,
$B_{2k+1} = 5k + 2$, $A_{2k+2} = 5k + 3 + \mathrm{PD}[k]$, and $B_{2k+2} = 5(k + 1)$.

In the source's notation the anti-Fibonacci numbers are $X_n = C_n$ and the
non-anti-Fibonacci numbers are $Y_{2n-1} = A_n$ and $Y_{2n} = B_n$, so the formulas read
$X_{2k+1} = 10k + 3$, $X_{2k+2} = 10k + 8 + \mathrm{PD}[k]$, $Y_{4k+1} = 5k + 1$,
$Y_{4k+2} = 5k + 2$, $Y_{4k+3} = 5k + 3 + \mathrm{PD}[k]$ and $Y_{4k+4} = 5(k + 1)$ (the
source's $Y_{4k} = 5k$ for $k \ge 1$). The source's prose writes the period-doubling word
over letters $a, b$ with $a = 0$, but its Walnut code and its values $X_2 = 9$ and $Y_3 = 4$
need $\mathrm{PD}[0] = 1$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Theorem 11 (`jis-2025-25.3.8-thm-11`), due to Zaslavsky. -/
public theorem zaslavsky_antiFibonacci (k : ℕ) :
    antiFibonacciC (2 * k + 1) = 3 + 10 * k ∧
      antiFibonacciC (2 * k + 2) = 8 + 10 * k + periodDoubling k ∧
      antiFibonacciA (2 * k + 1) = 5 * k + 1 ∧ antiFibonacciB (2 * k + 1) = 5 * k + 2 ∧
      antiFibonacciA (2 * k + 2) = 5 * k + 3 + periodDoubling k ∧
      antiFibonacciB (2 * k + 2) = 5 * (k + 1) := by
  obtain ⟨ho, hs⟩ := AntiFibonacci.odd_triple k
  have he := (AntiFibonacci.even_triple k hs).1
  simp only [antiFibonacciA, antiFibonacciB, antiFibonacciC, Nat.add_one_sub_one,
    show 2 * k + 2 - 1 = 2 * k + 1 by omega, ho, he, and_self]

end

end MetaMathlibExt
