/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.NumberTheory.RepetendTable.InversePairs

/-!
# The last digit of a repetend

For coprime `b, n ≥ 2`, the final digit of the base-`b` repetend of `1/n` is nonzero.
Consequently, for `L ≤ 2` and a nonempty table whose rows are the bases `1 ≤ b < n` coprime to
`n` of order `L` modulo `n`, no two distinct columns indexed below `L` match as multisets.
The same conclusion holds if the table has exactly one or three rows: for `L > 2` the bases
are paired with their inverses, so the number of rows is even.

## References

* R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
  Article A26, Lemma 3 (p. 4) and Lemmas 25–27 (p. 36).
  https://math.colgate.edu/~integers/z26/z26.pdf
-/

namespace MetaMathlibExt

/-- **The last repetend digit is nonzero.** Let $n \ge 2$ and let $b \ge 2$ be prime to $n$,
with multiplicative order $L$ modulo $n$ (the repetend length of $1/n$ in base $b$). Then the
digit $\lfloor b^{(L-1)+1}/n \rfloor \bmod b$ of $1/n$ at position $L - 1$ is not $0$.

This holds for every such base, not only for the small bases $b < n$ that form the rows of the
paper's table.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 25 (`integers-2025-A26-lem-25`). -/
public theorem repetend_last_digit_ne_zero (n b : ℕ) (hn : 2 ≤ n) (hb : 2 ≤ b)
    (hcop : Nat.Coprime b n) :
    b ^ (orderOf (b : ZMod n) - 1 + 1) / n % b ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime b n).mpr hcop
  have horder : 0 < orderOf (b : ZMod n) := by
    rw [← hu, orderOf_units]
    exact orderOf_pos u
  rw [Nat.sub_add_cancel horder]
  have hpow : ((b ^ orderOf (b : ZMod n) : ℕ) : ZMod n) = 1 := by
    rw [Nat.cast_pow, pow_orderOf_eq_one]
  have hrem : b ^ orderOf (b : ZMod n) % n = 1 := by
    have : Fact (1 < n) := ⟨hn⟩
    simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val hpow
  intro hzero
  have hmul : b ∣ n * (b ^ orderOf (b : ZMod n) / n) :=
    dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hzero) n
  have hdvd : b ∣ b ^ orderOf (b : ZMod n) := dvd_pow_self b horder.ne'
  rw [← Nat.mod_add_div (b ^ orderOf (b : ZMod n)) n, hrem] at hdvd
  have hone : b ∣ 1 := (Nat.dvd_add_iff_left hmul).mpr hdvd
  exact (by omega : b ≠ 1) (Nat.dvd_one.mp hone)

/-- **Repetend tables of length at most $2$ have no matched columns.** Let $n$ and $L \le 2$ be
natural numbers, let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and
multiplicative order $L$ modulo $n$, and let column $j$ be the multiset of the digits
$\lfloor b^{j+1}/n \rfloor \bmod b$ over these rows. If there is at least one row, then for all
distinct $i, j < L$ columns $i$ and $j$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 26 (`integers-2025-A26-lem-26`). -/
public theorem repetend_columns_ne_of_le_two (n L : ℕ) (hL : L ≤ 2) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L
    B.Nonempty → ∀ i < L, ∀ j < L, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro B hB i hi j hj hij
  have htwo : L = 2 := by omega
  have h01 : (B.val.map fun b => b ^ (0 + 1) / n % b) ≠
      B.val.map fun b => b ^ (1 + 1) / n % b := by
    obtain ⟨b, hb⟩ := hB
    obtain ⟨hmem, hcop, hord⟩ := Finset.mem_filter.mp hb
    obtain ⟨hb1, hbn⟩ := Finset.mem_Ico.mp hmem
    have hb2 : 2 ≤ b := by
      have hbne : b ≠ 1 := by
        rintro rfl
        simp [htwo] at hord
      omega
    have hlast : b ^ (1 + 1) / n % b ≠ 0 := by
      simpa only [hord, htwo] using repetend_last_digit_ne_zero n b (by omega) hb2 hcop
    intro heq
    have hd : b ^ (1 + 1) / n % b ∈ B.val.map (fun b => b ^ (0 + 1) / n % b) := by
      rw [heq]
      exact Multiset.mem_map.mpr ⟨b, Finset.mem_val.mpr hb, rfl⟩
    obtain ⟨c, hc, hcd⟩ := Multiset.mem_map.mp hd
    have hcn := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_val.mp hc)).1).2
    exact hlast (by simpa only [Nat.zero_add, pow_one, Nat.div_eq_of_lt hcn, Nat.zero_mod]
      using hcd.symm)
  have hij' : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01
  · exact h01.symm

/-- **Repetend tables with one or three rows have no matched columns.** For natural numbers $n$
and $L$, let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative
order $L$ modulo $n$, and let column $j$ be the multiset of the digits
$\lfloor b^{j+1}/n \rfloor \bmod b$ over these rows. If there are exactly one or exactly three
rows, then for all distinct $i, j < L$ columns $i$ and $j$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 27 (`integers-2025-A26-lem-27`). -/
public theorem repetend_columns_ne_of_card_eq_one_or_three (n L : ℕ) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L
    (B.card = 1 ∨ B.card = 3) → ∀ i < L, ∀ j < L, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  intro B hcard
  have hL : L ≤ 2 := by
    by_contra! h
    have heven : Even B.card := even_card_small_bases_orderOf n L h
    obtain ⟨k, hk⟩ := heven
    omega
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  exact repetend_columns_ne_of_le_two n L hL hB

end MetaMathlibExt
