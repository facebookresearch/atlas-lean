/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfOdometer
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# New-information zones of the Zeckendorf odometer

This file defines the prefix values `v_k` of digit sequences (`zeckAdicPrefixValue`), the sets
`CST_k` (`zeckCST`) and the new-information zones `NIZ_k = CST_k \ CST_{k-1}` (`zeckNIZ`) of the
algorithm of Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf
Representation: An Algorithm to Compute the Distribution and Mixing Properties*, Journal of
Integer Sequences 27 (2024), Article 24.3.2 (definitions read from arXiv:2309.14285v2). It also
defines the truncated variations `Δ_k^{(r)}` (`zeckAdicTruncVariation`) and the variation
`Δ^{(r)}` (`zeckAdicVariation`) of the Zeckendorf sum of digits on digit sequences.

For `r ≥ 1` and `k ≥ 2`, every Zeckendorf-adic integer in `NIZ_k` has leading digits
`x_{k+1} = x_k = 0` (`zeckNIZ_leading_zeros`, Lemma 5.3 in arXiv:2309.14285v2).

If the cylinder `C_{00 n_{k-1} ⋯ n_2}` lies in `NIZ_k`, then the cylinder `C_{0010 n_{k-1} ⋯ n_2}`
lies in `NIZ_{k+2}` (`zeckNIZ_cylinder_shift`, Lemma 5.4 in arXiv:2309.14285v2).

For `ℓ ≥ 3` and the shift `r = F_ℓ`, among the `v < F_{ℓ+3}` whose digit sequence `i(v)` lies in
`NIZ_{ℓ+1}`, exactly `F_{ℓ-1}` have `Δ^{(F_ℓ)}(i(v)) = 0` and exactly `F_{ℓ-2}` have
`Δ^{(F_ℓ)}(i(v)) = 1` (`zeckNIZ_fib_variation_order_succ`, Proposition 6.3 in arXiv:2309.14285v2).

For `zeckNIZ_leading_zeros`, write `v_k = v_{k-1} + x_{k+1} F_{k+1}` and
`v_{k-1} = v_{k-2} + x_k F_k`, where `v_{k-2} < F_k` and `v_{k-1} < F_{k+1}` because no two
consecutive digits are `1`. If `x_{k+1} = 1`, then `x_k = 0` and `v_{k-1} < F_k`, and membership
in `CST_k` forces `v_{k-1} + r < F_k`. If `x_{k+1} = 0` and `x_k = 1`, then
`F_k ≤ v_k = v_{k-1} < F_{k+1}`, and membership in `CST_k` forces `v_{k-1} + r < F_{k+1}`. Either
way `x` lies in `CST_{k-1}`, so it is not in `NIZ_k`.

The proof of `zeckNIZ_cylinder_shift` works directly with the prefix values. Let `w` be the value
of the common digits `n_{k-1} ⋯ n_2`; it is less than `F_k` because no two consecutive digits are
`1`. Every point of the first cylinder has prefix value `w` at the orders `k - 1` and `k`, so the
hypothesis gives `F_k ≤ w + r < F_{k+1}`. Every point of the second cylinder has prefix value
`w + F_{k+1}` at the orders `k + 1` and `k + 2`, and these bounds place it in `CST_{k+2}` but not
in `CST_{k+1}`.

For `zeckNIZ_fib_variation_order_succ`, let `s(n)` be the number of terms of the Zeckendorf
representation of `n`. The odometer adds `r` to the digit sequences of natural numbers, so
`Δ^{(r)}(i(v)) = s(v + r) - s(v)`, and the prefix values of `i(v)` show that for `v < F_{ℓ+3}` the
point `i(v)` lies in `NIZ_{ℓ+1}` exactly when `F_{ℓ-1} ≤ v < F_{ℓ+1}`. For `w < F_k` the
Zeckendorf representation of `F_{k+1} + w` is that of `w` with the index `k + 1` put in front, so
`s(F_{k+1} + w) = s(w) + 1`. Write `D_m(u) = s(u + F_m) - s(u)`. For `m ≥ 2`, `D_m(u) = 1` for
`u < F_{m-1}`, `D_m(u) = 0` for `F_{m-1} ≤ u < F_m`, and `D_m(F_m + u) = D_{m-2}(u)` for
`u < F_{m-1}`, because `2 F_m = F_{m+1} + F_{m-2}`. By induction on `m`, exactly `F_m` of the
`u < F_{m+1}` have `D_m(u) = 1` and the others have `D_m(u) = 0`. On `[F_{ℓ-1}, F_{ℓ+1})` the
variation is therefore `0` below `F_ℓ`, which gives `F_{ℓ-2}` zeros. From `F_ℓ` onward it takes
the values of `D_{ℓ-2}` on `[0, F_{ℓ-1})`, which gives `F_{ℓ-3}` more zeros and `F_{ℓ-2}` ones.

For `ℓ ≥ 3` and `r = F_ℓ`, the variation is zero at every Zeckendorf-adic point of `NIZ_{ℓ+2}`
(`zeckNIZ_fib_variation_order_add_two`, Proposition 42). The two leading zeros stop the carry
(Lemma 10). The lower prefix represents `F_{ℓ+1} + w` with `w < F_ℓ`; the addition replaces
`F_{ℓ+1}` by `F_{ℓ+2}` and leaves the representation of `w` and all higher digits unchanged.

For $\ell \ge 2$ and $F_\ell \le r < F_{\ell+1}$, `zeckNIZ_levels` describes all orders
$k \ge 2$ on Zeckendorf-adic points. The two leading zeros make the two adjacent prefix
values equal, so membership is the condition that the shift crosses the lower tower cutoff
but stays below the upper cutoff. The Fibonacci recurrence compares these cutoffs with $r$.

At order $\ell \ge 3$ for the shift $r = F_\ell$, the levels in the new-information zone
have zeros at $\ell-1$, $\ell$ and $\ell+1$. Only digit $\ell$ is set by the addition,
so the digit-sum variation is $1$ (`zeckNIZ_fib_variation_order`, Lemma 40, pp. 39–40).

For $\ell \ge 2$, $F_\ell \le r < F_{\ell+1}$ and $k \ge \ell + 4$, the variation values
on order $k+2$ cylinders of $\mathrm{NIZ}_{k+2}$ are those on order $k$ cylinders of
$\mathrm{NIZ}_k$ shifted by $-1$, with the same multiplicities (`zeckNIZ_values_shift`).
Translation by $F_{k+1}$ matches the two windows of natural-number representatives. It adds
one summand to the input and preserves the number of summands in the output after adding $r$.

## References

* Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
  An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
  (2024), Article 24.3.2, pp. 1–48, Sections 3.1, 4 and 5.1, Lemmas 10 and 32–33,
  Proposition 29 (p. 30), Corollary 36 (p. 32; proof on p. 33), Lemma 40 (pp. 39–40), and
  Propositions 41–42.
* The stopped-carry step uses `zeckOdometer_iterate_eq_of_two_zeros` from
  `MathlibExt.NumberTheory.ZeckendorfOdometer`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Prefix value of a digit sequence.** For $k \in \mathbb{N}$ and a binary sequence
$x = (x_i)_{i \in \mathbb{N}}$, the prefix value of order $k$ is the natural number
$v_k(x) = \sum_{i=2}^{k+1} x_i F_i$, where $F_i$ is the $i$-th Fibonacci number
($F_1 = F_2 = 1$). It is the value of the block $x_{k+1} \cdots x_2$ of the $k$ rightmost digits
of $x$, the name of the cylinder of order $k$ that contains $x$.

In the paper the levels of the two Rokhlin towers of order $k$ are level sets of $v_k$: the
large tower has levels $\{v_k = j - 1\}$ for $1 \le j \le F_{k+1}$, and the small tower has
levels $\{v_k = F_{k+1} + j - 1\}$ for $1 \le j \le F_k$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 3.1 (cylinders of order `k` and the two towers). -/
public def zeckAdicPrefixValue (k : ℕ) (x : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.Icc 2 (k + 1), if x i = true then Nat.fib i else 0

/-- **The sets $\mathrm{CST}_k$.** Fix $r, k \in \mathbb{N}$. For a digit sequence
$x = (x_i)_{i \in \mathbb{N}}$ in $\{0, 1\}$ let $v_k(x) = \sum_{i=2}^{k+1} x_i F_i$, where $F_i$
is the $i$-th Fibonacci number ($F_1 = F_2 = 1$). The set $\mathrm{CST}_k$ (for the shift $r$)
consists of the digit sequences $x$ such that either $v_k(x) + r < F_{k+1}$, or both
$F_{k+1} \le v_k(x)$ and $v_k(x) + r < F_{k+2}$.

In terms of the Rokhlin towers of order $k$, this is the union of the levels of the large and the
small tower except the $r$ highest levels of each tower.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 5.1 (definition of `CST_k`). -/
public def zeckCST (r k : ℕ) : Set (ℕ → Bool) :=
  {x | zeckAdicPrefixValue k x + r < Nat.fib (k + 1) ∨
    (Nat.fib (k + 1) ≤ zeckAdicPrefixValue k x ∧ zeckAdicPrefixValue k x + r < Nat.fib (k + 2))}

/-- **New-information zone.** Let $F_1 = F_2 = 1, F_3 = 2, \dots$ be the Fibonacci numbers, and
for a digit sequence $x = (x_i)_{i \ge 0}$ with $x_i \in \{0, 1\}$ and $j \in \mathbb{N}$ let
$v_j(x) = \sum_{i=2}^{j+1} x_i F_i$. For $r \in \mathbb{N}$ let $\mathrm{CST}_j$ be the
set of digit sequences $x$ with $v_j(x) + r < F_{j+1}$, or with $F_{j+1} \le v_j(x)$ and
$v_j(x) + r < F_{j+2}$. For $k \in \mathbb{N}$, the new-information zone of order $k$
for $r$ is $\mathrm{NIZ}_k = \mathrm{CST}_k \setminus \mathrm{CST}_{k-1}$, where $k - 1$ is read
as $0$ when $k = 0$ (so $\mathrm{NIZ}_0 = \emptyset$).

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 5.1 (definition of `NIZ_k`). -/
public def zeckNIZ (r k : ℕ) : Set (ℕ → Bool) := zeckCST r k \ zeckCST r (k - 1)

end

/-- **Membership in a new-information zone.** A digit sequence belongs to the zone of order
$k$ for shift $r$ exactly when adding $r$ stays in its tower at order $k$ but not at order $k-1$,
with the previous order read as zero when $k=0$. -/
public theorem mem_zeckNIZ_iff_prefix_values {r k : ℕ} {x : ℕ → Bool} :
    x ∈ zeckNIZ r k ↔
      (zeckAdicPrefixValue k x + r < Nat.fib (k + 1) ∨
        (Nat.fib (k + 1) ≤ zeckAdicPrefixValue k x ∧
          zeckAdicPrefixValue k x + r < Nat.fib (k + 2))) ∧
      ¬(zeckAdicPrefixValue (k - 1) x + r < Nat.fib (k - 1 + 1) ∨
        (Nat.fib (k - 1 + 1) ≤ zeckAdicPrefixValue (k - 1) x ∧
          zeckAdicPrefixValue (k - 1) x + r < Nat.fib (k - 1 + 2))) :=
  Iff.rfl

/-- **Prefix value of order zero.** The empty prefix has value zero for every digit sequence. -/
public theorem zeckAdicPrefixValue_zero (x : ℕ → Bool) : zeckAdicPrefixValue 0 x = 0 := by
  simp [zeckAdicPrefixValue]

/-- **Prefix value at the next order.** Adding the digit $x_{m+2}$ to the prefix of order $m$
adds $F_{m+2}$ if that digit is $1$, and adds zero otherwise. -/
public theorem zeckAdicPrefixValue_succ (m : ℕ) (x : ℕ → Bool) :
    zeckAdicPrefixValue (m + 1) x =
      zeckAdicPrefixValue m x + if x (m + 2) = true then Nat.fib (m + 2) else 0 :=
  Finset.sum_Icc_succ_top (by omega) _

namespace zeckNIZ_cylinder_shift

/-- **Agreement of prefix values.** Binary sequences agreeing in digits $2$ through $m+1$
have the same prefix value of order $m$. -/
public theorem prefixValue_congr {m : ℕ} {x x' : ℕ → Bool}
    (h : ∀ i, 2 ≤ i → i ≤ m + 1 → x i = x' i) :
    zeckAdicPrefixValue m x = zeckAdicPrefixValue m x' :=
  Finset.sum_congr rfl fun i hi => by
    rw [Finset.mem_Icc] at hi
    rw [h i hi.1 hi.2]

/-- A Zeckendorf word $x_{m+1} \cdots x_2$ has value less than $F_{m+2}$. -/
private theorem prefixValue_lt {x : ℕ → Bool} (hx : x ∈ zeckAdic) :
    ∀ m, zeckAdicPrefixValue m x < Nat.fib (m + 2)
  | 0 => by rw [zeckAdicPrefixValue_zero]; decide
  | 1 => by
    have e : zeckAdicPrefixValue 1 x = zeckAdicPrefixValue 0 x +
        if x 2 = true then Nat.fib 2 else 0 := zeckAdicPrefixValue_succ 0 x
    have e0 := zeckAdicPrefixValue_zero x
    have hf2 : Nat.fib 2 = 1 := rfl
    have hf3 : Nat.fib (1 + 2) = 2 := rfl
    rw [e, e0, hf2, hf3]
    split <;> omega
  | m + 2 => by
    -- Peel off the top two digits `x (m + 3)` and `x (m + 2)`.
    have e1 : zeckAdicPrefixValue (m + 2) x = zeckAdicPrefixValue (m + 1) x +
        if x (m + 3) = true then Nat.fib (m + 3) else 0 := zeckAdicPrefixValue_succ (m + 1) x
    have e0 : zeckAdicPrefixValue (m + 1) x = zeckAdicPrefixValue m x +
        if x (m + 2) = true then Nat.fib (m + 2) else 0 := zeckAdicPrefixValue_succ m x
    have h1 : zeckAdicPrefixValue (m + 1) x < Nat.fib (m + 3) := prefixValue_lt hx (m + 1)
    have h0 : zeckAdicPrefixValue m x < Nat.fib (m + 2) := prefixValue_lt hx m
    have hf : Nat.fib (m + 2 + 2) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    cases h3 : x (m + 3)
    · -- The top digit is `0`: the value is the one of order `m + 1`.
      simp only [h3, Bool.false_eq_true, ite_false, add_zero] at e1
      rw [e1, hf]
      omega
    · -- The top digit is `1`, so the digit below it is `0`.
      have h2 : x (m + 2) = false := (hx.2.2 (m + 2)).resolve_right (by simp [h3])
      simp only [h3, ite_true] at e1
      simp only [h2, Bool.false_eq_true, ite_false, add_zero] at e0
      rw [e1, e0, hf]
      omega

end zeckNIZ_cylinder_shift

open zeckNIZ_cylinder_shift in
/-- **Points of $\mathrm{NIZ}_k$ have leading digits $00$.** Let $r \ge 1$ and $k \ge 2$, and
let $\mathrm{NIZ}_k$ be the new-information zone of order $k$ for $r$. Every Zeckendorf-adic
integer $x = (x_i)_{i \ge 2}$ in $\mathrm{NIZ}_k$ has $x_{k+1} = x_k = 0$, that is, the name
$x_{k+1} \cdots x_2$ of its cylinder of order $k$ starts with $00$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Lemma 32 (`jis-2024-24.3.2-lem-32`). -/
public theorem zeckNIZ_leading_zeros {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    {x : ℕ → Bool} (hx : x ∈ zeckAdic) (h : x ∈ zeckNIZ r k) :
    x (k + 1) = false ∧ x k = false := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  change x (j + 3) = false ∧ x (j + 2) = false
  -- Unfold `x ∈ NIZ_{j+2} = CST_{j+2} \ CST_{j+1}`.
  have hN : (zeckAdicPrefixValue (j + 2) x + r < Nat.fib (j + 3) ∨
        (Nat.fib (j + 3) ≤ zeckAdicPrefixValue (j + 2) x ∧
          zeckAdicPrefixValue (j + 2) x + r < Nat.fib (j + 4))) ∧
      ¬(zeckAdicPrefixValue (j + 1) x + r < Nat.fib (j + 2) ∨
        (Nat.fib (j + 2) ≤ zeckAdicPrefixValue (j + 1) x ∧
          zeckAdicPrefixValue (j + 1) x + r < Nat.fib (j + 3))) :=
    h
  -- Peel off the digits `x (j + 3)` and `x (j + 2)` from the prefix values.
  have e2 : zeckAdicPrefixValue (j + 2) x = zeckAdicPrefixValue (j + 1) x +
      if x (j + 3) = true then Nat.fib (j + 3) else 0 := zeckAdicPrefixValue_succ (j + 1) x
  have e1 : zeckAdicPrefixValue (j + 1) x = zeckAdicPrefixValue j x +
      if x (j + 2) = true then Nat.fib (j + 2) else 0 := zeckAdicPrefixValue_succ j x
  -- Zeckendorf words are bounded by the next Fibonacci number.
  have h0 : zeckAdicPrefixValue j x < Nat.fib (j + 2) := prefixValue_lt hx j
  have h1 : zeckAdicPrefixValue (j + 1) x < Nat.fib (j + 3) := prefixValue_lt hx (j + 1)
  have g4 : Nat.fib (j + 4) = Nat.fib (j + 2) + Nat.fib (j + 3) := Nat.fib_add_two
  cases h3 : x (j + 3)
  · cases h2 : x (j + 2)
    · exact ⟨rfl, rfl⟩
    · -- `x_{k+1} = 0` and `x_k = 1`: then `F_k ≤ v_k = v_{k-1} < F_{k+1}`, so `x ∈ CST_{k-1}`.
      simp only [h3, h2, Bool.false_eq_true, ite_true, ite_false, add_zero] at e1 e2
      omega
  · -- `x_{k+1} = 1` forces `x_k = 0`, and then `v_{k-1} + r < F_k`, so `x ∈ CST_{k-1}`.
    have h2 : x (j + 2) = false := (hx.2.2 (j + 2)).resolve_right (by simp [h3])
    simp only [h3, h2, Bool.false_eq_true, ite_true, ite_false, add_zero] at e1 e2
    omega

open zeckNIZ_cylinder_shift in
set_option linter.unusedVariables false in
/-- **Shifting a new-information cylinder by two orders.** Let $\mathbb{X}$ be the set of
Zeckendorf-adic integers: the digit sequences $x = (x_i)_{i \in \mathbb{N}}$ in $\{0, 1\}$ with
$x_0 = x_1 = 0$ and no two consecutive digits equal to $1$. Let $r \ge 1$, $k \ge 2$ and
$y \in \mathbb{X}$. Suppose that every $x \in \mathbb{X}$ with $x_{k+1} = x_k = 0$ and $x_i = y_i$
for $2 \le i \le k - 1$ lies in the new-information zone $\mathrm{NIZ}_k$ (for the shift $r$).
Then every $x \in \mathbb{X}$ with $x_{k+3} = x_{k+2} = 0$, $x_{k+1} = 1$, $x_k = 0$ and
$x_i = y_i$ for $2 \le i \le k - 1$ lies in $\mathrm{NIZ}_{k+2}$.

In the paper's cylinder notation, where $C_w$ is the set of points of $\mathbb{X}$ whose digits
ending at $x_2$ read $w$, and with $n_i = y_i$: $C_{00 n_{k-1} \cdots n_2} \subseteq \mathrm{NIZ}_k$
implies $C_{0010 n_{k-1} \cdots n_2} \subseteq \mathrm{NIZ}_{k+2}$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Lemma 33 (`jis-2024-24.3.2-lem-33`). -/
public theorem zeckNIZ_cylinder_shift {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    {y : ℕ → Bool} (hy : y ∈ zeckAdic)
    (h : zeckAdic ∩ {x | x (k + 1) = false ∧ x k = false ∧
      ∀ i, 2 ≤ i → i ≤ k - 1 → x i = y i} ⊆ zeckNIZ r k) :
    zeckAdic ∩ {x | x (k + 3) = false ∧ x (k + 2) = false ∧ x (k + 1) = true ∧ x k = false ∧
      ∀ i, 2 ≤ i → i ≤ k - 1 → x i = y i} ⊆ zeckNIZ r (k + 2) := by
  rintro x ⟨hx, hx3, hx2, hx1, hx0, hxy⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  -- The truncation `x'` of `y` below index `j + 2` is a point of the first cylinder.
  let x' : ℕ → Bool := fun i => if i < j + 2 then y i else false
  have hx' : x' ∈ zeckAdic := by
    obtain ⟨h0, h1, hc⟩ := hy
    refine ⟨by simp [x', h0], by simp [x', h1], fun i => ?_⟩
    by_cases hi : i + 1 < j + 2
    · simpa [x', hi, show i < j + 2 by omega] using hc i
    · exact Or.inr (by simp [x', hi])
  have hmem : x' ∈ zeckAdic ∩ {x | x (j + 2 + 1) = false ∧ x (j + 2) = false ∧
      ∀ i, 2 ≤ i → i ≤ j + 2 - 1 → x i = y i} :=
    ⟨hx', by simp [x'], by simp [x'], fun i _ hi => by simp [x', show i < j + 2 by omega]⟩
  -- Unfold `x' ∈ NIZ_{j+2} = CST_{j+2} \ CST_{j+1}`.
  have hN : (zeckAdicPrefixValue (j + 2) x' + r < Nat.fib (j + 3) ∨
        (Nat.fib (j + 3) ≤ zeckAdicPrefixValue (j + 2) x' ∧
          zeckAdicPrefixValue (j + 2) x' + r < Nat.fib (j + 4))) ∧
      ¬(zeckAdicPrefixValue (j + 1) x' + r < Nat.fib (j + 2) ∨
        (Nat.fib (j + 2) ≤ zeckAdicPrefixValue (j + 1) x' ∧
          zeckAdicPrefixValue (j + 1) x' + r < Nat.fib (j + 3))) :=
    h hmem
  -- Unfold the goal `x ∈ NIZ_{j+4} = CST_{j+4} \ CST_{j+3}`.
  change (zeckAdicPrefixValue (j + 4) x + r < Nat.fib (j + 5) ∨
        (Nat.fib (j + 5) ≤ zeckAdicPrefixValue (j + 4) x ∧
          zeckAdicPrefixValue (j + 4) x + r < Nat.fib (j + 6))) ∧
      ¬(zeckAdicPrefixValue (j + 3) x + r < Nat.fib (j + 4) ∨
        (Nat.fib (j + 4) ≤ zeckAdicPrefixValue (j + 3) x ∧
          zeckAdicPrefixValue (j + 3) x + r < Nat.fib (j + 5)))
  -- Both points have the prefix value `w` at order `j`.
  set w := zeckAdicPrefixValue j x with hw
  have hwlt : w < Nat.fib (j + 2) := prefixValue_lt hx j
  have hx'w : zeckAdicPrefixValue j x' = w :=
    prefixValue_congr fun i hi hi' => by
      simp only [x', show i < j + 2 by omega, ite_true]
      exact (hxy i hi (by omega)).symm
  -- Prefix values of `x'` at the orders `j + 1` and `j + 2`.
  have e1 : zeckAdicPrefixValue (j + 1) x' = w := by
    rw [zeckAdicPrefixValue_succ, hx'w]
    simp [x']
  have e2 : zeckAdicPrefixValue (j + 2) x' = w := by
    rw [zeckAdicPrefixValue_succ, e1]
    simp [x']
  -- Prefix values of `x` at the orders `j + 1`, ..., `j + 4`.
  have f1 : zeckAdicPrefixValue (j + 1) x = w := by
    rw [zeckAdicPrefixValue_succ, ← hw]
    simp [hx0]
  have f2 : zeckAdicPrefixValue (j + 2) x = w + Nat.fib (j + 3) := by
    rw [zeckAdicPrefixValue_succ, f1]
    simp [hx1]
  have f3 : zeckAdicPrefixValue (j + 3) x = w + Nat.fib (j + 3) := by
    rw [zeckAdicPrefixValue_succ, f2]
    simp [hx2]
  have f4 : zeckAdicPrefixValue (j + 4) x = w + Nat.fib (j + 3) := by
    rw [zeckAdicPrefixValue_succ, f3]
    simp [hx3]
  -- The Fibonacci relations used in the final comparison.
  have g4 : Nat.fib (j + 4) = Nat.fib (j + 2) + Nat.fib (j + 3) := Nat.fib_add_two
  have g5 : Nat.fib (j + 5) = Nat.fib (j + 3) + Nat.fib (j + 4) := Nat.fib_add_two
  have g23 : Nat.fib (j + 2) ≤ Nat.fib (j + 3) := Nat.fib_mono (by omega)
  rw [e1, e2] at hN
  rw [f3, f4]
  omega

open Nat (fib) in
open zeckNIZ_cylinder_shift (prefixValue_lt) in
/-- **New-information zone as a prefix interval.** For $r ≥ 1$, $k ≥ 2$ and a
Zeckendorf-adic integer $x$, membership in the new-information zone of order $k$ is equivalent
to $v_k(x) < F_k ≤ v_k(x) + r < F_{k+1}$, where $v_k$ is the prefix value. -/
public theorem mem_zeckNIZ_iff_interval {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    {x : ℕ → Bool} (hx : x ∈ zeckAdic) :
    x ∈ zeckNIZ r k ↔ zeckAdicPrefixValue k x < fib k ∧
      fib k ≤ zeckAdicPrefixValue k x + r ∧ zeckAdicPrefixValue k x + r < fib (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hlow := prefixValue_lt hx j
  have hmono : fib (j + 2) ≤ fib (j + 3) := Nat.fib_mono (by omega)
  have e₁ := zeckAdicPrefixValue_succ j x
  have e₂ := zeckAdicPrefixValue_succ (j + 1) x
  constructor
  · intro h
    obtain ⟨h₃, h₂⟩ := zeckNIZ_leading_zeros hr (by omega : 2 ≤ j + 2) hx h
    rw [mem_zeckNIZ_iff_prefix_values, show j + 2 - 1 = j + 1 by omega] at h
    simp only [Nat.add_assoc, Nat.reduceAdd, h₂, h₃, Bool.false_eq_true, ite_false, add_zero]
      at e₁ e₂ h ⊢
    omega
  · intro h
    rw [mem_zeckNIZ_iff_prefix_values, show j + 2 - 1 = j + 1 by omega]
    simp only [Nat.add_assoc, Nat.reduceAdd] at e₁ e₂ h ⊢
    cases h₃ : x (j + 3) <;> cases h₂ : x (j + 2) <;>
      simp only [h₂, h₃, Bool.false_eq_true, ite_false, ite_true, add_zero] at e₁ e₂ <;> omega

open Nat (fib) in
/-- **The new-information zones as tower levels.** Let $\ell \ge 2$ and let $r$ satisfy
$F_\ell \le r < F_{\ell+1}$, where $F_1 = F_2 = 1, F_3 = 2, \dots$ are the Fibonacci numbers. For
a Zeckendorf-adic integer $x = (x_i)_{i \ge 2}$ let $v_k(x) = \sum_{i=2}^{k+1} x_i F_i$, and let
$\mathrm{NIZ}_k$ be the new-information zone of order $k$ for $r$. Then for every
Zeckendorf-adic integer $x$: $x \notin \mathrm{NIZ}_k$ whenever $2 \le k \le \ell - 1$;
$x \in \mathrm{NIZ}_\ell$ if and only if $v_\ell(x) + r < F_{\ell+1}$;
$x \in \mathrm{NIZ}_{\ell+1}$ if and only if $F_{\ell+1} \le v_{\ell+1}(x) + r < F_{\ell+2}$; and
for every $k > \ell + 1$, $x \in \mathrm{NIZ}_k$ if and only if $F_k \le v_k(x) + r$ and
$v_k(x) < F_k$.

Since level $j$ of the large tower of order $k$ is $\{v_k = j - 1\}$, this says that
$\mathrm{NIZ}_\ell$ consists of the first $F_{\ell+1} - r$ levels of the large tower of order
$\ell$, $\mathrm{NIZ}_{\ell+1}$ of the levels $F_{\ell+1} - r + 1, \dots, F_{\ell+2} - r$ of the
large tower of order $\ell + 1$, and $\mathrm{NIZ}_k$ for $k > \ell + 1$ of the levels
$F_k - r + 1, \dots, F_k$ of the large tower of order $k$ (as subsets of the Zeckendorf-adic
integers).

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 29 (`jis-2024-24.3.2-prop-29`). -/
public theorem zeckNIZ_levels {r ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hr : Nat.fib ℓ ≤ r)
    (hr' : r < Nat.fib (ℓ + 1)) {x : ℕ → Bool} (hx : x ∈ zeckAdic) :
    (∀ k, 2 ≤ k → k ≤ ℓ - 1 → x ∉ zeckNIZ r k) ∧
    (x ∈ zeckNIZ r ℓ ↔ zeckAdicPrefixValue ℓ x + r < Nat.fib (ℓ + 1)) ∧
    (x ∈ zeckNIZ r (ℓ + 1) ↔ Nat.fib (ℓ + 1) ≤ zeckAdicPrefixValue (ℓ + 1) x + r ∧
      zeckAdicPrefixValue (ℓ + 1) x + r < Nat.fib (ℓ + 2)) ∧
    ∀ k, ℓ + 1 < k → (x ∈ zeckNIZ r k ↔
      Nat.fib k ≤ zeckAdicPrefixValue k x + r ∧ zeckAdicPrefixValue k x < Nat.fib k) := by
  have hrpos : 1 ≤ r := (Nat.fib_pos.2 (by omega : 0 < ℓ)).trans_le hr
  have hinterval k (hk : 2 ≤ k) := mem_zeckNIZ_iff_interval hrpos hk hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk hkℓ h
    have hle : fib (k + 1) ≤ fib ℓ := Nat.fib_mono (by omega)
    have := ((hinterval k hk).1 h).2.2
    omega
  · rw [hinterval ℓ hℓ]
    have hf : fib (ℓ + 1) = fib (ℓ - 1) + fib ℓ := by
      simpa only [show ℓ - 1 + 2 = ℓ + 1 by omega, show ℓ - 1 + 1 = ℓ by omega]
        using (Nat.fib_add_two (n := ℓ - 1))
    have hle : fib (ℓ - 1) ≤ fib ℓ := Nat.fib_mono (by omega)
    omega
  · rw [hinterval (ℓ + 1) (by omega)]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    have hf : fib (ℓ + 2) = fib ℓ + fib (ℓ + 1) := Nat.fib_add_two
    omega
  · intro k hk
    rw [hinterval k (by omega)]
    have hle : fib (ℓ + 1) ≤ fib (k - 1) := Nat.fib_mono (by omega)
    have hf : fib (k + 1) = fib (k - 1) + fib k := by
      simpa only [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega]
        using (Nat.fib_add_two (n := k - 1))
    omega

/-! ### The variation of the Zeckendorf sum of digits -/

@[expose] public section

/-- **Truncated variation of the Zeckendorf digit sum.** Let $T$ be the Zeckendorf odometer
$x \mapsto x + 1$ on binary sequences, and write $x + r = T^r(x)$ for its $r$-th iterate. For
$r, k \in \mathbb{N}$ and a binary sequence $x = (x_i)_{i \in \mathbb{N}}$, let
$s_k(x) = x_2 + \dots + x_k$. The truncated variation is the integer
$\Delta_k^{(r)}(x) = s_k(x + r) - s_k(x)$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 4 (definition of `s_k` and `Δ_k^{(r)}`). -/
public noncomputable def zeckAdicTruncVariation (r k : ℕ) (x : ℕ → Bool) : ℤ :=
  ∑ i ∈ Finset.Icc 2 k, ((zeckOdometer^[r] x i).toNat : ℤ) -
    ∑ i ∈ Finset.Icc 2 k, ((x i).toNat : ℤ)

/-- **Change of the truncated variation at the next digit.** Let $r \in \mathbb{N}$, $k \ge 1$,
let $x$ be a binary sequence, and let $T$ be the Zeckendorf odometer. Then
$\Delta_{k+1}^{(r)}(x) = \Delta_k^{(r)}(x) + (T^r x)_{k+1} - x_{k+1}$, where each digit is
read as an integer. -/
public theorem zeckAdicTruncVariation_succ (r : ℕ) (x : ℕ → Bool) {k : ℕ} (hk : 1 ≤ k) :
    zeckAdicTruncVariation r (k + 1) x = zeckAdicTruncVariation r k x +
      ((zeckOdometer^[r] x (k + 1)).toNat : ℤ) - ((x (k + 1)).toNat : ℤ) := by
  simp only [zeckAdicTruncVariation, Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1)]
  omega

/-- **The truncated variation vanishes for zero steps.** Let $T$ be the Zeckendorf odometer and,
for a binary sequence $x$, let $s_k(x) = x_2 + \dots + x_k$ and
$\Delta_k^{(r)}(x) = s_k(T^r(x)) - s_k(x)$. Then $\Delta_k^{(0)}(x) = 0$ for every
$k \in \mathbb{N}$ and every binary sequence $x$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 4 (characteristic lemma for `Δ_k^{(r)}`). -/
public theorem zeckAdicTruncVariation_zero (k : ℕ) (x : ℕ → Bool) :
    zeckAdicTruncVariation 0 k x = 0 := by
  simp [zeckAdicTruncVariation]

/-- **The variation of the Zeckendorf digit sum.** For $r \in \mathbb{N}$ and a digit sequence
$x : \mathbb{N} \to \{0, 1\}$, let $\Delta_k^{(r)}(x)$ be the truncated variation of order $k$. If
the integer sequence $(\Delta_k^{(r)}(x))_k$ is eventually constant, the variation
$\Delta^{(r)}(x) = \lim_{k \to \infty} \Delta_k^{(r)}(x)$ is its eventual value; otherwise
$\Delta^{(r)}(x) = 0$.

The value $0$ is a junk value. The paper shows that the Zeckendorf-adic integers at which the
limit does not exist form a finite set.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 4 (definition of `Δ^{(r)}` on `𝕏`). -/
public noncomputable def zeckAdicVariation (r : ℕ) (x : ℕ → Bool) : ℤ :=
  open Classical in
  if h : ∃ d, ∀ᶠ k in Filter.atTop, zeckAdicTruncVariation r k x = d then h.choose else 0

/-- **The variation is the eventual value of the truncated variations.** Let $r \in \mathbb{N}$,
let $x$ be a binary sequence and let $d \in \mathbb{Z}$. If the truncated variation
$\Delta_k^{(r)}(x)$ equals $d$ for all sufficiently large $k$, then the variation
$\Delta^{(r)}(x)$ equals $d$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 4 (characteristic lemma for `Δ^{(r)}`). -/
public theorem zeckAdicVariation_eq_of_eventually {r : ℕ} {x : ℕ → Bool} {d : ℤ}
    (h : ∀ᶠ k in Filter.atTop, zeckAdicTruncVariation r k x = d) :
    zeckAdicVariation r x = d := by
  have hex : ∃ d, ∀ᶠ k in Filter.atTop, zeckAdicTruncVariation r k x = d := ⟨d, h⟩
  unfold zeckAdicVariation
  split
  · rename_i hex'
    obtain ⟨k, hk1, hk2⟩ := (hex'.choose_spec.and h).exists
    rw [← hk1, hk2]
  · exact absurd hex ‹_›

/-- **The variation for $r = 0$ vanishes.** For every digit sequence $x : \mathbb{N} \to \{0, 1\}$,
not only for Zeckendorf-adic integers, the variation satisfies $\Delta^{(0)}(x) = 0$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 4 (characteristic lemma for `Δ^{(r)}`). -/
public theorem zeckAdicVariation_zero (x : ℕ → Bool) : zeckAdicVariation 0 x = 0 :=
  zeckAdicVariation_eq_of_eventually (Filter.Eventually.of_forall fun k =>
    zeckAdicTruncVariation_zero k x)

end

namespace zeckNIZ_fib_variation_order_succ

open Nat (fib zeckendorf)

/-- Adding $F_{k+1}$ to a number $w < F_k$ puts the index $k + 1$ in front of its Zeckendorf
representation. -/
private theorem zeckendorf_fib_add {k w : ℕ} (hw : w < fib k) :
    zeckendorf (fib (k + 1) + w) = (k + 1) :: zeckendorf w := by
  have hpos : 0 < fib (k + 1) + w := by
    have : 0 < fib (k + 1) := Nat.fib_pos.2 (by omega)
    omega
  have h2 : fib (k + 2) = fib k + fib (k + 1) := Nat.fib_add_two
  have hg : Nat.greatestFib (fib (k + 1) + w) = k + 1 := by
    refine le_antisymm (Nat.lt_add_one_iff.1 (Nat.greatestFib_lt.2 ?_))
      (Nat.le_greatestFib.2 (by omega))
    change fib (k + 1) + w < fib (k + 2)
    omega
  rw [Nat.zeckendorf_of_pos hpos, hg, Nat.add_sub_cancel_left]

/-- **Prepending a Fibonacci summand.** For $w < F_k$, the Zeckendorf representation of
$F_{k+1} + w$ has one more term than that of $w$. -/
public theorem length_fib_add {k w : ℕ} (hw : w < fib k) :
    (zeckendorf (fib (k + 1) + w)).length = (zeckendorf w).length + 1 := by
  rw [zeckendorf_fib_add hw, List.length_cons]

/-- Every term $F_i$ of the Zeckendorf representation of $n$ is at most $n$. -/
private theorem fib_le_of_mem {n i : ℕ} (hi : i ∈ zeckendorf n) : fib i ≤ n := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fib) hi)
  rwa [Nat.sum_zeckendorf_fib] at this

/-- The indices of a Zeckendorf representation are at least $2$, and each is at least $2$ more
than the next one. -/
private theorem pairwise_zeckendorf (n : ℕ) :
    (zeckendorf n).Pairwise (fun a b => b + 2 ≤ a) ∧ ∀ i ∈ zeckendorf n, 2 ≤ i := by
  have : Trans (fun a b : ℕ => b + 2 ≤ a) (fun a b : ℕ => b + 2 ≤ a)
      (fun a b : ℕ => b + 2 ≤ a) := ⟨fun h₁ h₂ => by omega⟩
  have h := (List.isChain_iff_pairwise (R := fun a b : ℕ => b + 2 ≤ a)).1
    (Nat.isZeckendorfRep_zeckendorf n)
  rw [List.pairwise_append] at h
  exact ⟨h.1, fun i hi => by simpa using h.2.2 i hi 0 (List.mem_singleton_self 0)⟩

/-- For $n < F_{k+1}$ and any $f : \mathbb{N} \to M$ with $M$ an additive commutative monoid,
summing $f(i)$ over the indices $i \in \{2, \dots, k\}$ that occur in the Zeckendorf
representation of $n$ gives the sum of $f$ over that representation. -/
private theorem sum_Icc_ite_mem_zeckendorf {M : Type*} [AddCommMonoid M] {n k : ℕ}
    (hn : n < fib (k + 1)) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 2 k, (if i ∈ (zeckendorf n).toFinset then f i else 0) =
      ((zeckendorf n).map f).sum := by
  obtain ⟨hp, h2⟩ := pairwise_zeckendorf n
  have hnd : (zeckendorf n).Nodup := hp.imp fun h => by omega
  have hsub : (zeckendorf n).toFinset ⊆ Finset.Icc 2 k := fun i hi => by
    rw [List.mem_toFinset] at hi
    have hlt : i < k + 1 := lt_of_not_ge fun h =>
      (hn.trans_le ((Nat.fib_mono h).trans (fib_le_of_mem hi))).false
    exact Finset.mem_Icc.2 ⟨h2 i hi, by omega⟩
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, List.sum_toFinset _ hnd]

/-- The prefix value of order $k$ of the digit sequence of $n < F_{k+2}$ is $n$. -/
private theorem prefixValue_ofNat {n k : ℕ} (hn : n < fib (k + 2)) :
    zeckAdicPrefixValue k (zeckAdicOfNat n) = n := by
  have hc : ∀ i ∈ Finset.Icc 2 (k + 1), (if zeckAdicOfNat n i = true then fib i else 0) =
      if i ∈ (zeckendorf n).toFinset then fib i else 0 := fun i _ => by
    simp [zeckAdicOfNat]
  rw [zeckAdicPrefixValue, Finset.sum_congr rfl hc, sum_Icc_ite_mem_zeckendorf hn,
    Nat.sum_zeckendorf_fib]

/-- Among the indices $2, \dots, k$, the digit sequence of $n < F_{k+1}$ has as many digits $1$
as the Zeckendorf representation of $n$ has terms. -/
private theorem sum_toNat_ofNat {n k : ℕ} (hk : n < fib (k + 1)) :
    ∑ i ∈ Finset.Icc 2 k, ((zeckAdicOfNat n i).toNat : ℤ) = (zeckendorf n).length := by
  have hc : ∀ i ∈ Finset.Icc 2 k, ((zeckAdicOfNat n i).toNat : ℤ) =
      if i ∈ (zeckendorf n).toFinset then 1 else 0 := fun i _ => by
    by_cases h : i ∈ zeckendorf n <;> simp [zeckAdicOfNat, h]
  rw [Finset.sum_congr rfl hc, sum_Icc_ite_mem_zeckendorf hk, List.map_const', List.sum_replicate,
    nsmul_eq_mul, mul_one]

/-- **Digit-sum variation at a natural number.** For natural numbers $r$ and $v$, the
variation after adding $r$ to the Zeckendorf-adic image of $v$ is the number of Fibonacci
summands in the Zeckendorf representation of $v+r$ minus that in the representation of $v$. -/
public theorem _root_.MetaMathlibExt.zeckAdicVariation_zeckAdicOfNat (r v : ℕ) :
    zeckAdicVariation r (zeckAdicOfNat v) =
      ((zeckendorf (v + r)).length : ℤ) - (zeckendorf v).length := by
  apply zeckAdicVariation_eq_of_eventually
  rw [Filter.eventually_atTop]
  refine ⟨v + r + 1, fun k hk => ?_⟩
  have hf : k ≤ fib (k + 1) := by have := Nat.le_fib_add_one (k + 1); omega
  rw [zeckAdicTruncVariation, zeckOdometer_iterate_zeckAdicOfNat,
    sum_toNat_ofNat (show v + r < fib (k + 1) by omega), sum_toNat_ofNat (by omega)]

/-- For $v < F_{n+5}$, the digit sequence of $v$ lies in $\mathrm{NIZ}_{n+3}$ for the shift
$F_{n+2}$ exactly when $F_{n+1} \le v < F_{n+3}$. -/
private theorem mem_zeckNIZ_iff {n v : ℕ} (hv : v < fib (n + 5)) :
    zeckAdicOfNat v ∈ zeckNIZ (fib (n + 2)) (n + 3) ↔ fib (n + 1) ≤ v ∧ v < fib (n + 3) := by
  set x := zeckAdicOfNat v with hx
  have f3 : fib (n + 3) = fib (n + 1) + fib (n + 2) := Nat.fib_add_two
  have f4 : fib (n + 4) = fib (n + 2) + fib (n + 3) := Nat.fib_add_two
  have f5 : fib (n + 5) = fib (n + 3) + fib (n + 4) := Nat.fib_add_two
  have e3 : zeckAdicPrefixValue (n + 3) x = v := prefixValue_ofNat hv
  have e2 : zeckAdicPrefixValue (n + 3) x = zeckAdicPrefixValue (n + 2) x +
      if x (n + 4) = true then fib (n + 4) else 0 :=
    zeckAdicPrefixValue_succ (n + 2) x
  -- A number in `[F_{n+4}, F_{n+5})` has the digit `1` at index `n + 4`.
  have hdig : fib (n + 4) ≤ v → x (n + 4) = true := fun h => by
    have hz : zeckendorf (fib (n + 4) + (v - fib (n + 4))) =
        (n + 4) :: zeckendorf (v - fib (n + 4)) :=
      zeckendorf_fib_add (k := n + 3) (by omega)
    rw [Nat.add_sub_cancel' h] at hz
    simp [hx, zeckAdicOfNat, hz]
  change (zeckAdicPrefixValue (n + 3) x + fib (n + 2) < fib (n + 4) ∨
        (fib (n + 4) ≤ zeckAdicPrefixValue (n + 3) x ∧
          zeckAdicPrefixValue (n + 3) x + fib (n + 2) < fib (n + 5))) ∧
      ¬(zeckAdicPrefixValue (n + 2) x + fib (n + 2) < fib (n + 3) ∨
        (fib (n + 3) ≤ zeckAdicPrefixValue (n + 2) x ∧
          zeckAdicPrefixValue (n + 2) x + fib (n + 2) < fib (n + 4))) ↔ _
  rw [e3] at e2 ⊢
  cases h4 : x (n + 4)
  · -- The digit at index `n + 4` is `0`, so `v < F_{n+4}` and `v_{n+2} = v`.
    simp only [h4, Bool.false_eq_true, ite_false, add_zero] at e2
    have hv4 : v < fib (n + 4) := lt_of_not_ge fun h => by simp [hdig h] at h4
    rw [← e2]
    omega
  · -- The digit at index `n + 4` is `1`, so `v_{n+2} = v - F_{n+4}`.
    simp only [h4, ite_true] at e2
    omega

/-- The number of $u < N$ with $s(a + u + F_m) - s(a + u) = c$, where $s(n)$ is the number of
terms of the Zeckendorf representation of $n$. -/
private def cnt (m a N : ℕ) (c : ℤ) : ℕ :=
  ((Finset.range N).filter fun u =>
    ((zeckendorf (a + u + fib m)).length : ℤ) - (zeckendorf (a + u)).length = c).card

/-- Splitting the range of `cnt` in two. -/
private theorem cnt_add (m a N₁ N₂ : ℕ) (c : ℤ) :
    cnt m a (N₁ + N₂) c = cnt m a N₁ c + cnt m (a + N₁) N₂ c := by
  simp only [cnt, Finset.card_filter, Finset.sum_range_add, Nat.add_assoc]

/-- `cnt` only depends on the values of the variations it counts. -/
private theorem cnt_congr {m a m' a' N : ℕ} {c : ℤ}
    (h : ∀ u < N, ((zeckendorf (a + u + fib m)).length : ℤ) - (zeckendorf (a + u)).length =
      ((zeckendorf (a' + u + fib m')).length : ℤ) - (zeckendorf (a' + u)).length) :
    cnt m a N c = cnt m' a' N c := by
  unfold cnt
  congr 1
  exact Finset.filter_congr fun u hu => by rw [h u (Finset.mem_range.1 hu)]

/-- `cnt` of a constant variation. -/
private theorem cnt_const {m a N : ℕ} {d c : ℤ}
    (h : ∀ u < N, ((zeckendorf (a + u + fib m)).length : ℤ) - (zeckendorf (a + u)).length = d) :
    cnt m a N c = if d = c then N else 0 := by
  unfold cnt
  split_ifs with hdc
  · rw [Finset.filter_true_of_mem fun u hu => (h u (Finset.mem_range.1 hu)).trans hdc,
      Finset.card_range]
  · rw [Finset.filter_false_of_mem fun u hu => by rw [h u (Finset.mem_range.1 hu)]; exact hdc,
      Finset.card_empty]

/-- $s(u + F_{n+2}) - s(u) = 1$ for $u < F_{n+1}$. -/
private theorem diff_low {n u : ℕ} (hu : u < fib (n + 1)) :
    ((zeckendorf (0 + u + fib (n + 2))).length : ℤ) - (zeckendorf (0 + u)).length = 1 := by
  have h : (zeckendorf (fib (n + 2) + u)).length = (zeckendorf u).length + 1 :=
    length_fib_add (k := n + 1) hu
  rw [show 0 + u + fib (n + 2) = fib (n + 2) + u by omega, Nat.zero_add, h]
  omega

/-- **Combining consecutive Fibonacci summands.** For $u < F_n$, adding $F_{n+2}$ to
$F_{n+1}+u$ does not change the number of terms in its Zeckendorf representation. -/
public theorem diff_mid {n u : ℕ} (hu : u < fib n) :
    ((zeckendorf (fib (n + 1) + u + fib (n + 2))).length : ℤ) -
      (zeckendorf (fib (n + 1) + u)).length = 0 := by
  have f3 : fib (n + 3) = fib (n + 1) + fib (n + 2) := Nat.fib_add_two
  have hmono : fib n ≤ fib (n + 2) := Nat.fib_mono (by omega)
  have h1 : (zeckendorf (fib (n + 3) + u)).length = (zeckendorf u).length + 1 :=
    length_fib_add (k := n + 2) (by omega)
  have h2 : (zeckendorf (fib (n + 1) + u)).length = (zeckendorf u).length + 1 :=
    length_fib_add hu
  rw [show fib (n + 1) + u + fib (n + 2) = fib (n + 3) + u by omega, h1, h2, sub_self]

/-- $s(F_{n+2} + u + F_{n+2}) - s(F_{n+2} + u) = s(u + F_n) - s(u)$ for $u < F_{n+1}$. -/
private theorem diff_high {n u : ℕ} (hu : u < fib (n + 1)) :
    ((zeckendorf (fib (n + 2) + u + fib (n + 2))).length : ℤ) -
        (zeckendorf (fib (n + 2) + u)).length =
      ((zeckendorf (0 + u + fib n)).length : ℤ) - (zeckendorf (0 + u)).length := by
  have f2 : fib (n + 2) = fib n + fib (n + 1) := Nat.fib_add_two
  have f3 : fib (n + 3) = fib (n + 1) + fib (n + 2) := Nat.fib_add_two
  have h1 : (zeckendorf (fib (n + 3) + (fib n + u))).length =
      (zeckendorf (fib n + u)).length + 1 := length_fib_add (k := n + 2) (by omega)
  have h2 : (zeckendorf (fib (n + 2) + u)).length = (zeckendorf u).length + 1 :=
    length_fib_add (k := n + 1) hu
  rw [show fib (n + 2) + u + fib (n + 2) = fib (n + 3) + (fib n + u) by omega, h1, h2,
    show 0 + u + fib n = fib n + u by omega, Nat.zero_add]
  omega

/-- For a natural number $n$ and an integer $c$, the number of inputs in $[F_{n+1}, F_{n+3})$
with digit-sum variation $c$ under addition of $F_{n+2}$ equals the number of inputs in
$[0,F_{n+1})$ with variation $c$ under addition of $F_n$, plus $F_n$ when $c=0$. -/
private theorem cnt_upper (n : ℕ) (c : ℤ) :
    cnt (n + 2) (fib (n + 1)) (fib (n + 2)) c =
      (if (0 : ℤ) = c then fib n else 0) + cnt n 0 (fib (n + 1)) c := by
  have f2 : fib (n + 2) = fib n + fib (n + 1) := Nat.fib_add_two
  rw [f2, cnt_add, cnt_const (d := 0) fun u hu => diff_mid hu]
  congr 1
  exact cnt_congr fun u hu => by
    rw [show fib (n + 1) + fib n = fib (n + 2) by omega]
    exact diff_high hu

/-- Among the $u < F_{n+1}$, exactly $F_n$ satisfy $s(u + F_n) - s(u) = 1$, and the other
$F_{n+1} - F_n$ satisfy $s(u + F_n) - s(u) = 0$. -/
private theorem cnt_full : ∀ n : ℕ,
    cnt n 0 (fib (n + 1)) 1 = fib n ∧ cnt n 0 (fib (n + 1)) 0 + fib n = fib (n + 1)
  | 0 => by
    -- `F_0 = 0`, so every variation counted is `0`.
    have h : ∀ c : ℤ, cnt 0 0 (fib (0 + 1)) c = if (0 : ℤ) = c then fib (0 + 1) else 0 :=
      fun c => cnt_const fun u _ => by simp
    rw [h, h]
    simp
  | 1 => by
    -- The only `u < F_2 = 1` is `u = 0`, and `s(1) - s(0) = 1`.
    have h1 : (zeckendorf (fib (1 + 1) + 0)).length = (zeckendorf 0).length + 1 :=
      length_fib_add (by simp)
    have h : ∀ c : ℤ, cnt 1 0 (fib (1 + 1)) c = if (1 : ℤ) = c then fib (1 + 1) else 0 :=
      fun c => cnt_const fun u hu => by
        have hu0 : u = 0 := by simpa using hu
        subst hu0
        rw [show 0 + 0 + fib 1 = fib (1 + 1) + 0 from rfl, h1]
        simp
    rw [h, h]
    simp
  | n + 2 => by
    obtain ⟨ih1, ih0⟩ := cnt_full n
    have f2 : fib (n + 2) = fib n + fib (n + 1) := Nat.fib_add_two
    have f3 : fib (n + 3) = fib (n + 1) + fib (n + 2) := Nat.fib_add_two
    -- Split `[0, F_{n+3})` into `[0, F_{n+1})`, `[F_{n+1}, F_{n+2})` and `[F_{n+2}, F_{n+3})`.
    have hsplit : ∀ c : ℤ, cnt (n + 2) 0 (fib (n + 3)) c =
        (if (1 : ℤ) = c then fib (n + 1) else 0) + (if (0 : ℤ) = c then fib n else 0) +
          cnt n 0 (fib (n + 1)) c := fun c => by
      rw [f3, cnt_add, cnt_const fun u hu => diff_low hu, Nat.zero_add, cnt_upper, Nat.add_assoc]
    change cnt (n + 2) 0 (fib (n + 3)) 1 = fib (n + 2) ∧
      cnt (n + 2) 0 (fib (n + 3)) 0 + fib (n + 2) = fib (n + 3)
    rw [hsplit, hsplit, ih1]
    simp only [ite_true, ite_false, show ((1 : ℤ) = 0) = False by decide,
      show ((0 : ℤ) = 1) = False by decide]
    omega

end zeckNIZ_fib_variation_order_succ

open zeckNIZ_fib_variation_order_succ in
/-- **Values of the variation by $F_\ell$ on $\mathrm{NIZ}_{\ell+1}$.** Let $\ell \ge 3$, let
$F_1 = F_2 = 1, F_3 = 2, \dots$ be the Fibonacci numbers, and let $\Delta^{(F_\ell)}$ be the
variation of the Zeckendorf sum of digits under adding $F_\ell$ on the Zeckendorf-adic integers.
For $v \in \mathbb{N}$ write $i(v)$ for the Zeckendorf-adic integer whose digits are the
Zeckendorf digits of $v$. Among the $v < F_{\ell+3}$ with $i(v)$ in the new-information zone
$\mathrm{NIZ}_{\ell+1}$ of order $\ell + 1$ for $r = F_\ell$, exactly $F_{\ell-1}$ satisfy
$\Delta^{(F_\ell)}(i(v)) = 0$ and exactly $F_{\ell-2}$ satisfy $\Delta^{(F_\ell)}(i(v)) = 1$.

Each such $v$ stands for the level (cylinder of order $\ell + 1$) whose name is its digits.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 41 (`jis-2024-24.3.2-prop-41`). -/
public theorem zeckNIZ_fib_variation_order_succ {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    {v | v < Nat.fib (ℓ + 3) ∧ zeckAdicOfNat v ∈ zeckNIZ (Nat.fib ℓ) (ℓ + 1) ∧
        zeckAdicVariation (Nat.fib ℓ) (zeckAdicOfNat v) = 0}.ncard = Nat.fib (ℓ - 1) ∧
      {v | v < Nat.fib (ℓ + 3) ∧ zeckAdicOfNat v ∈ zeckNIZ (Nat.fib ℓ) (ℓ + 1) ∧
        zeckAdicVariation (Nat.fib ℓ) (zeckAdicOfNat v) = 1}.ncard = Nat.fib (ℓ - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 2 := ⟨ℓ - 2, by omega⟩
  have f3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  -- The levels of `NIZ_{ℓ+1}` below `F_{ℓ+3}` are the `v = F_{ℓ-1} + u` with `u < F_ℓ`, and
  -- there `Δ^{(F_ℓ)}(i(v)) = s(v + F_ℓ) - s(v)`.
  have key : ∀ c : ℤ, {v | v < Nat.fib (n + 2 + 3) ∧
      zeckAdicOfNat v ∈ zeckNIZ (Nat.fib (n + 2)) (n + 2 + 1) ∧
      zeckAdicVariation (Nat.fib (n + 2)) (zeckAdicOfNat v) = c}.ncard =
      cnt (n + 2) (Nat.fib (n + 1)) (Nat.fib (n + 2)) c := by
    intro c
    have h35 : Nat.fib (n + 3) ≤ Nat.fib (n + 5) := Nat.fib_mono (by omega)
    have hset : {v | v < Nat.fib (n + 2 + 3) ∧
        zeckAdicOfNat v ∈ zeckNIZ (Nat.fib (n + 2)) (n + 2 + 1) ∧
        zeckAdicVariation (Nat.fib (n + 2)) (zeckAdicOfNat v) = c} =
        ↑(((Finset.range (Nat.fib (n + 2))).filter fun u =>
          ((Nat.zeckendorf (Nat.fib (n + 1) + u + Nat.fib (n + 2))).length : ℤ) -
            (Nat.zeckendorf (Nat.fib (n + 1) + u)).length = c).image (Nat.fib (n + 1) + ·)) := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · rintro ⟨hv, hniz, hc⟩
        obtain ⟨h1, h2⟩ := (mem_zeckNIZ_iff (n := n) hv).1 hniz
        refine ⟨v - Nat.fib (n + 1), ⟨by omega, ?_⟩, by omega⟩
        rw [Nat.add_sub_cancel' h1, ← hc, zeckAdicVariation_zeckAdicOfNat]
      · rintro ⟨u, ⟨hu, hc⟩, rfl⟩
        have hlt : Nat.fib (n + 1) + u < Nat.fib (n + 3) := by omega
        refine ⟨show Nat.fib (n + 1) + u < Nat.fib (n + 5) by omega,
          (mem_zeckNIZ_iff (by omega)).2 ⟨by omega, hlt⟩, ?_⟩
        rw [zeckAdicVariation_zeckAdicOfNat, hc]
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (add_right_injective _)]
    rfl
  obtain ⟨h1, h0⟩ := cnt_full n
  rw [key, key, cnt_upper, cnt_upper, h1, show n + 2 - 1 = n + 1 by omega,
    show n + 2 - 2 = n by omega]
  simp only [ite_true, ite_false, show ((0 : ℤ) = 1) = False by decide]
  omega

open Nat (fib) in
open zeckNIZ_cylinder_shift (prefixValue_lt) in
open zeckNIZ_fib_variation_order_succ (length_fib_add sum_toNat_ofNat) in
/-- **The variation by $F_\ell$ on $\mathrm{NIZ}_{\ell+2}$ is $0$.** Let $\ell \ge 3$, let
$F_1 = F_2 = 1, F_3 = 2, \dots$ be the Fibonacci numbers, and let $\Delta^{(F_\ell)}$ be the
variation of the Zeckendorf sum of digits under adding $F_\ell$ on the Zeckendorf-adic integers
$\mathbb{X}$. Then $\Delta^{(F_\ell)}(x) = 0$ for every $x \in \mathbb{X}$ in the
new-information zone $\mathrm{NIZ}_{\ell+2}$ of order $\ell + 2$ for $r = F_\ell$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 42 (`jis-2024-24.3.2-prop-42`). -/
public theorem zeckNIZ_fib_variation_order_add_two {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∀ x ∈ zeckAdic ∩ zeckNIZ (Nat.fib ℓ) (ℓ + 2), zeckAdicVariation (Nat.fib ℓ) x = 0 := by
  rintro x ⟨hx, hniz⟩
  have hℓ' : 2 ≤ ℓ := by omega
  have hr := Nat.fib_lt_fib_succ hℓ'
  have hrpos : 0 < fib ℓ := Nat.fib_pos.2 (by omega)
  obtain ⟨h3, h2⟩ := zeckNIZ_leading_zeros (r := fib ℓ) (k := ℓ + 2) hrpos (by omega) hx hniz
  let v := zeckAdicPrefixValue ℓ x
  have hstep : zeckAdicPrefixValue (ℓ + 1) x = v := by
    simpa [h2] using zeckAdicPrefixValue_succ ℓ x
  have hv : v < fib (ℓ + 2) := prefixValue_lt hx ℓ
  have hf : fib (ℓ + 2) = fib ℓ + fib (ℓ + 1) := Nat.fib_add_two
  have hvge : fib (ℓ + 1) ≤ v := by
    by_contra! hvlt
    have hnot : x ∉ zeckCST (fib ℓ) (ℓ + 1) := hniz.2
    apply hnot
    left
    rw [hstep]
    change v + fib ℓ < fib (ℓ + 2)
    omega
  -- The Fibonacci addition changes one summand of the low word and retains all the others.
  let w := v - fib (ℓ + 1)
  have hw : w < fib ℓ := by dsimp [w]; omega
  have hvw : fib (ℓ + 1) + w = v := Nat.add_sub_cancel' hvge
  have hvw' : fib (ℓ + 2) + w = v + fib ℓ := by omega
  have hlen : (Nat.zeckendorf (v + fib ℓ)).length = (Nat.zeckendorf v).length := by
    rw [← hvw', ← hvw, length_fib_add (k := ℓ + 1) (hw.trans hr), length_fib_add hw]
  have hv' : v + fib ℓ < fib (ℓ + 3) := by
    rw [Nat.fib_add_two (n := ℓ + 1)]
    exact (Nat.add_lt_add hv hr).trans_eq (Nat.add_comm ..)
  have hin (i : ℕ) (hi : i ≤ ℓ + 2) : x i = zeckAdicOfNat v i := by
    have h := zeckOdometer_iterate_eq_of_two_zeros hx hℓ' (r := 0) (hrpos.trans hr) h2 h3 i
    simpa only [Function.iterate_zero, id_eq, ite_eq_left hi, Nat.add_zero, v, zeckAdicPrefixValue]
      using h
  have hout (i : ℕ) (hi : i ≤ ℓ + 2) : zeckOdometer^[fib ℓ] x i = zeckAdicOfNat (v + fib ℓ) i := by
    simpa only [ite_eq_left hi, v, zeckAdicPrefixValue] using
      zeckOdometer_iterate_eq_of_two_zeros hx hℓ' hr h2 h3 i
  have hbase : zeckAdicTruncVariation (fib ℓ) (ℓ + 2) x = 0 := by
    unfold zeckAdicTruncVariation
    have hhi (i : ℕ) (hi : i ∈ Finset.Icc 2 (ℓ + 2)) : i ≤ ℓ + 2 := (Finset.mem_Icc.mp hi).2
    rw [Finset.sum_congr rfl (fun i hi =>
        congrArg (fun b : Bool => (b.toNat : ℤ)) (hout i (hhi i hi))),
      Finset.sum_congr rfl (fun i hi =>
        congrArg (fun b : Bool => (b.toNat : ℤ)) (hin i (hhi i hi))),
      sum_toNat_ofNat hv', sum_toNat_ofNat (show v < fib (ℓ + 3) by omega), hlen, sub_self]
  -- Above the stopping zeros the digits agree, so every larger truncation has variation zero.
  apply zeckAdicVariation_eq_of_eventually
  refine Filter.eventually_atTop.2 ⟨ℓ + 2, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    rw [zeckAdicTruncVariation_succ _ _ (by omega),
      zeckOdometer_iterate_high_digits hx hℓ' hr h2 h3 (k + 1) (by omega), ih, zero_add, sub_self]

/-- **The variation by $F_\ell$ on $\mathrm{NIZ}_\ell$ is $1$.** Let $\ell \ge 3$, let
$F_1 = F_2 = 1, F_3 = 2, \dots$ be the Fibonacci numbers, and let $\Delta^{(F_\ell)}$ be the
variation of the Zeckendorf sum of digits under adding $F_\ell$ on the Zeckendorf-adic integers
$\mathbb{X}$. Then $\Delta^{(F_\ell)}(x) = 1$ for every $x \in \mathbb{X}$ in the
new-information zone $\mathrm{NIZ}_\ell$ of order $\ell$ for $r = F_\ell$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Lemma 40 (`jis-2024-24.3.2-lem-40`). -/
public theorem zeckNIZ_fib_variation_order {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∀ x ∈ zeckAdic ∩ zeckNIZ (Nat.fib ℓ) ℓ, zeckAdicVariation (Nat.fib ℓ) x = 1 := by
  rintro x ⟨hx, hniz⟩
  have hℓ₂ : 2 ≤ ℓ := by omega
  have hlt := Nat.fib_lt_fib_succ hℓ₂
  have hr : 1 ≤ Nat.fib ℓ := Nat.fib_pos.2 (by omega)
  have hv := (zeckNIZ_levels hℓ₂ le_rfl hlt hx).2.1.mp hniz
  have hf : Nat.fib (ℓ + 1) = Nat.fib (ℓ - 1) + Nat.fib ℓ := by
    simpa only [show ℓ - 1 + 2 = ℓ + 1 by omega, show ℓ - 1 + 1 = ℓ by omega] using
      (Nat.fib_add_two (n := ℓ - 1))
  have hprev : x (ℓ - 1) = false := by
    by_contra h
    have hp : x (ℓ - 1) = true := by
      cases hb : x (ℓ - 1) <;> simp_all
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 3 := ⟨ℓ - 3, by omega⟩
    rw [show m + 3 - 1 = m + 2 by omega] at hp hf
    rw [zeckAdicPrefixValue_succ (m + 2) x, zeckAdicPrefixValue_succ (m + 1) x,
      zeckAdicPrefixValue_succ m x, hp, ite_eq_left rfl] at hv
    omega
  obtain ⟨hnext, hmid⟩ := zeckNIZ_leading_zeros hr hℓ₂ hx hniz
  have hshift := zeckOdometer_iterate_fib_eq_update hx hℓ₂ hprev hmid hnext
  apply zeckAdicVariation_eq_of_eventually
  refine Filter.eventually_atTop.2 ⟨ℓ, fun k hk => ?_⟩
  rw [zeckAdicTruncVariation, hshift]
  have hd (i : ℕ) (_ : i ∈ Finset.Icc 2 k) :
      ((Function.update x ℓ true i).toNat : ℤ) =
        (x i).toNat + if i = ℓ then 1 else 0 := by
    by_cases hi : i = ℓ
    · subst i
      simp [hmid]
    · simp [hi]
  rw [Finset.sum_congr rfl hd, Finset.sum_add_distrib]
  simp [Finset.mem_Icc, hℓ₂, hk]

open Nat (fib zeckendorf) in
open zeckNIZ_fib_variation_order_succ (length_fib_add prefixValue_ofNat) in
/-- **Values of the variation on $\mathrm{NIZ}_{k+2}$ are shifted by $-1$.** Let $\ell \ge 2$,
let $r$ satisfy $F_\ell \le r < F_{\ell+1}$, where $F_1 = F_2 = 1, F_3 = 2, \dots$ are the
Fibonacci numbers, and let $k \ge \ell + 4$. Write $\Delta^{(r)}$ for the variation of the
Zeckendorf sum of digits under adding $r$ on the Zeckendorf-adic integers, $\mathrm{NIZ}_m$ for
the new-information zone of order $m$ for $r$, and $i(v)$ for the Zeckendorf-adic integer whose
digits are the Zeckendorf digits of $v \in \mathbb{N}$. Then for every integer $d$, the number
of $v < F_{k+4}$ with $i(v) \in \mathrm{NIZ}_{k+2}$ and $\Delta^{(r)}(i(v)) = d - 1$ equals
the number of $v < F_{k+2}$ with $i(v) \in \mathrm{NIZ}_k$ and $\Delta^{(r)}(i(v)) = d$.

Each $v < F_{m+2}$ stands for the cylinder of order $m$ whose name is its digits, so the values
of $\Delta^{(r)}$ on the cylinders in $\mathrm{NIZ}_{k+2}$ are those on the cylinders in
$\mathrm{NIZ}_k$ shifted by $-1$, with multiplicity.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Corollary 36 (`jis-2024-24.3.2-cor-36`). -/
public theorem zeckNIZ_values_shift {r ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hr : Nat.fib ℓ ≤ r)
    (hr' : r < Nat.fib (ℓ + 1)) (hk : ℓ + 4 ≤ k) (d : ℤ) :
    {v | v < Nat.fib (k + 4) ∧ zeckAdicOfNat v ∈ zeckNIZ r (k + 2) ∧
        zeckAdicVariation r (zeckAdicOfNat v) = d - 1}.ncard =
      {v | v < Nat.fib (k + 2) ∧ zeckAdicOfNat v ∈ zeckNIZ r k ∧
        zeckAdicVariation r (zeckAdicOfNat v) = d}.ncard := by
  have window (m v : ℕ) (hm : ℓ + 1 < m) :
      (v < fib (m + 2) ∧ zeckAdicOfNat v ∈ zeckNIZ r m) ↔ fib m ≤ v + r ∧ v < fib m := by
    have hlevel := (zeckNIZ_levels hℓ hr hr' (zeckAdicOfNat_mem_zeckAdic v)).2.2.2 m hm
    refine ⟨fun ⟨hv, hz⟩ => ?_, fun hv => ?_⟩
    · simpa only [prefixValue_ofNat hv] using hlevel.mp hz
    · have hcut := hv.2.trans_le (Nat.fib_mono (show m ≤ m + 2 by omega))
      exact ⟨hcut, hlevel.mpr (by simpa only [prefixValue_ofNat hcut] using hv)⟩
  have hf : fib (k + 2) = fib k + fib (k + 1) := Nat.fib_add_two
  have hrk : r < fib (k - 1) := hr'.trans_le (Nat.fib_mono (by omega))
  have hrk' : r < fib k := hrk.trans_le (Nat.fib_mono (by omega))
  have shift (v : ℕ) (hv : fib k ≤ v + r) (hv' : v < fib k) :
      zeckAdicVariation r (zeckAdicOfNat (fib (k + 1) + v)) =
        zeckAdicVariation r (zeckAdicOfNat v) - 1 := by
    -- After adding r the same low word remains below the leading Fibonacci summand.
    let w := v + r - fib k
    have hw : w < fib (k - 1) := by dsimp [w]; omega
    have hw' : w < fib (k + 1) := hw.trans_le (Nat.fib_mono (by omega))
    have hbase : fib (k - 1 + 1) + w = v + r := by
      rw [show k - 1 + 1 = k by omega]
      exact Nat.add_sub_cancel' hv
    have hnext : fib (k + 2) + w = (fib (k + 1) + v) + r := by dsimp [w]; omega
    rw [zeckAdicVariation_zeckAdicOfNat, zeckAdicVariation_zeckAdicOfNat,
      ← hnext, ← hbase, length_fib_add hw', length_fib_add hw, length_fib_add hv']
    omega
  symm
  refine Set.ncard_congr (fun v _ => fib (k + 1) + v) ?_ ?_ ?_
  · rintro v ⟨hv, hniz, hd⟩
    obtain ⟨hlo, hhi⟩ := (window k v (by omega)).mp ⟨hv, hniz⟩
    obtain ⟨hv', hniz'⟩ := (window (k + 2) (fib (k + 1) + v) (by omega)).mpr
      ⟨by omega, by omega⟩
    exact ⟨hv', hniz', (shift v hlo hhi).trans (congrArg (· - 1) hd)⟩
  · intro a b _ _ hab
    exact Nat.add_left_cancel hab
  · rintro u ⟨hu, hniz, hd⟩
    obtain ⟨hlo, hhi⟩ := (window (k + 2) u (by omega)).mp ⟨hu, hniz⟩
    let v := u - fib (k + 1)
    have huv : fib (k + 1) + v = u := Nat.add_sub_cancel' (by omega)
    have hvlo : fib k ≤ v + r := by omega
    have hvhi : v < fib k := by omega
    obtain ⟨hv, hniz'⟩ := (window k v (by omega)).mpr ⟨hvlo, hvhi⟩
    rw [← huv, shift v hvlo hvhi] at hd
    exact ⟨v, ⟨hv, hniz', by omega⟩, huv⟩

end MetaMathlibExt
