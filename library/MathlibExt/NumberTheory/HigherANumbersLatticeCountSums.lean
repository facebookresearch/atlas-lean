/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import MathlibExt.NumberTheory.HigherANumbersDeltaDigitCriterion

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher `a`-numbers as lattice and floor sums

For a prime `p`, a natural number `d` dividing `p - 1`, and natural numbers `r` and `n`,
we express the lattice-point formula for the higher `a`-number as two finite sums. Counting
one row at a time gives the first form. Since `γ - τ` is integral, it passes through the
floor in each row and gives the second form. The arithmetic identities also cover `p = 2`,
`r = 0` (the cutoffs coincide), and `n = 0` (the lattice region and the sums are empty).
We do not formalize the identification of the lattice count with a geometric `a`-number.

## References

* Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
  *Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026),
  Article A78, pp. 1–28, Notation 1, Definitions 2, 3, 7 and 8, Theorem 1, Lemma 5, and
  Proposition 3.
  https://math.colgate.edu/~integers/aa78/aa78.pdf
* Jeremy Booher, Bryden Cais, Joe Kramer-Miller, and James Upton,
  *Iwasawa theory of Frobenius-torsion class group schemes*, arXiv:2407.13966,
  Theorem 1.1, is the original source for the geometric identification used in Theorem 1.
-/

open Finset

namespace MetaMathlibExt

@[expose] public section

/-- **The constant $\gamma$.** For natural numbers $p$, $d$ and $r$,
$\gamma = ((p - 1) r + (p + 1))/d$, a rational number (taken to be $0$ when $d = 0$).

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78, Notation 1 (ii). -/
def towerGamma (p d r : ℕ) : ℚ := (((p : ℚ) - 1) * r + (p + 1)) / d

/-- **Values of $\tau$ and $\gamma$ for $p = 5$, $d = 4$, $r = 2$.** With $\tau = (p + 1)/d$ and
$\gamma = ((p - 1)r + (p + 1))/d$, taking $p = 5$, $d = 4$ and $r = 2$ gives $\tau = 3/2$ and
$\gamma = 7/2$.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78, Notation 1 (`p = 5`, `d = 4`,
`r = 2`). -/
theorem towerTau_towerGamma_five_four : towerTau 5 4 = 3 / 2 ∧ towerGamma 5 4 2 = 7 / 2 := by
  constructor <;> norm_num [towerTau, towerGamma]

/-- **The lattice boundary $\mu$.** Let $p$, $d$ and $i$ be natural numbers and let
$\tau = (p + 1)/d$, taken to be $0$ when $d = 0$. For a rational $x$ and an integer $k$, write
$[p^k](x)$ for the residue of $\lfloor x/p^k \rfloor$ modulo $p$, the $k$-th base-$p$ digit
of $x$. Then $\mu(i)$ is $\lfloor \tau i \rfloor$ if the integer-part digit sequence
$([p^n](\tau i))_{n \ge 0}$ is lexicographically larger than the fractional digit sequence
$([p^{-1-n}](\tau i))_{n \ge 0}$, that is, the two sequences agree at every index below some
$m$ and the first is larger at $m$; otherwise $\mu(i) = \lceil \tau i \rceil$.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Definition 2 (`μ`). -/
noncomputable def towerMu (p d i : ℕ) : ℤ :=
  open Classical in
  if SeqLexGt (fun n => basePDigit p (towerTau p d * i) n)
      (fun n => basePDigit p (towerTau p d * i) (-1 - n)) then ⌊towerTau p d * i⌋
  else ⌈towerTau p d * i⌉

/-- **$\mu(2) = 3$ for $p = 5$ and $d = 4$.** For $p = 5$ and $d = 4$ the lattice boundary
$\mu(2)$ equals $3$; here $\tau = (p + 1)/d = 3/2$, so $\tau \cdot 2 = 3$ is an integer and
its floor and ceiling agree.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Definition 2 (`μ(2) = 3` for `p = 5`, `d = 4`, where `τ · 2 = 3`). -/
theorem towerMu_five_four_two : towerMu 5 4 2 = 3 := by
  unfold towerMu
  split_ifs <;> norm_num [towerTau]

/-- **The lattice-point count of Theorem 1.** For natural numbers $p$, $d$, $r$ and $n$, put
$\tau = (p + 1)/d$, $\gamma = ((p - 1) r + (p + 1))/d$ and $t_n = \lfloor \gamma^{-1} p^n \rfloor$
(a floor in $\mathbb{N}$, so $0$ for negative arguments), with the convention that division by
$0$ gives $0$; thus $\tau = \gamma = 0$ when $d = 0$, and $t_n = 0$ when $\gamma = 0$. For a
rational $x$ and an integer $k$ let $[p^k](x) = \lfloor x / p^k \rfloor \bmod p$, the base-$p$
digit of $x$ at $p^k$ when $p \ge 2$ (reduction mod $0$ is the identity). Let $\mu(i)$ be the
lattice boundary of Definition 2: $\mu(i) = \lfloor \tau i \rfloor$ if the sequence
$([p^k](\tau i))_{k \ge 0}$ is lexicographically larger than the sequence
$([p^{-1-k}](\tau i))_{k \ge 0}$, and $\mu(i) = \lceil \tau i \rceil$ otherwise. Let $\Delta_n$
be the set of pairs of integers $(i, j)$ with $t_n < i \le p^n$, $1 \le j \le p^n - 1$ and
$\mu(i) \le j$. The lattice-point count is the rational number
$r (p - 1) t_n (t_n + 1)/(2d) + |\Delta_n|$ (which is $|\Delta_n|$ when $d = 0$).

Theorem 1 (Booher, Cais, Kramer-Miller, Upton) identifies it with the higher $a$-number
$a^r(X_n)$ of a $\mathbb{Z}_p$-tower with minimal break ratios and ramification invariant
$d \mid p - 1$. Bounding $i$ by $p^n$ loses nothing when $\tau \ge 1$, since then
$\mu(i) \ge \lfloor \tau i \rfloor \ge i$.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Definition 3 and Theorem 1. -/
noncomputable def higherANumberLatticeCount (p d r n : ℕ) : ℚ :=
  (r : ℚ) * ((p : ℚ) - 1) * ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊ *
      (⌊(p : ℚ) ^ n / towerGamma p d r⌋₊ + 1) / (2 * d) +
    (((Icc 1 (p ^ n) ×ˢ Icc 1 (p ^ n - 1)).filter fun ij : ℕ × ℕ =>
        ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊ < ij.1 ∧ towerMu p d ij.1 ≤ ij.2).card : ℚ)

/-- **The lattice-point count at $p = 3$, $d = 2$, $r = 1$, $n = 0$.** Let
$\gamma = ((p - 1) r + (p + 1))/d$ and $t_n = \lfloor \gamma^{-1} p^n \rfloor$, and let $\Delta_n$
be the set of pairs of integers $(i, j)$ with $t_n < i \le p^n$, $1 \le j \le p^n - 1$ and
$\mu(i) \le j$, where $\mu$ is the lattice boundary of Definition 2. For $p = 3$, $d = 2$,
$r = 1$ and $n = 0$ the lattice-point count $r (p - 1) t_n (t_n + 1)/(2d) + |\Delta_n|$ of
Theorem 1 equals $0$: here $\gamma = 3$ and $t_0 = 0$, and $\Delta_0$ is empty because
$1 \le j \le p^0 - 1 = 0$ is impossible.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Definition 3 (`n = 0`, `p = 3`, `d = 2`, `r = 1`: no lattice points). -/
theorem higherANumberLatticeCount_three_two_one_zero : higherANumberLatticeCount 3 2 1 0 = 0 := by
  have h0 : ⌊(1 : ℚ) / 3⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have h1 : Icc 1 (3 ^ 0 - 1) = (∅ : Finset ℕ) := by decide
  norm_num [higherANumberLatticeCount, towerGamma]
  rw [h0, h1]
  simp

/- The first nonzero digit of a positive integer occurs at its `p`-adic valuation. -/
private theorem intDigits_gt_fracDigits_natCast (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : 0 < a) :
    SeqLexGt (fun j => basePDigit p (a : ℚ) j) (fun j => basePDigit p (a : ℚ) (-1 - j)) := by
  have hp : p.Prime := Fact.out
  have hdvd {j : ℕ} : p ^ j ∣ a ↔ j ≤ multiplicity p a :=
    Nat.pow_dvd_iff_le_multiplicity hp.ne_one ha.ne'
  have hfrac (j : ℕ) : basePDigit p (a : ℚ) (-1 - j) = 0 := by
    have hj : (-1 - (j : ℤ)) = -((j + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [basePDigit, hj, zpow_neg, div_inv_eq_mul, zpow_natCast, ← Nat.cast_pow, ← Nat.cast_mul,
      Int.floor_natCast, pow_succ, ← mul_assoc, Nat.cast_mul]
    simp
  have hdigit (j : ℕ) : basePDigit p (a : ℚ) j = ↑(a / p ^ j % p : ℕ) := by
    rw [basePDigit, zpow_natCast, ← Nat.cast_pow, Rat.floor_natCast_div_natCast]
    simp
  let m := multiplicity p a
  have hm : p ^ m ∣ a := hdvd.2 le_rfl
  have hdiv (j : ℕ) (hj : p ^ j ∣ a) : p ∣ a / p ^ j ↔ p ^ (j + 1) ∣ a := by
    rw [pow_succ, ← Nat.dvd_div_iff_mul_dvd hj]
  refine ⟨m, fun j hj => ?_, ?_⟩
  · have hpow : p ^ (j + 1) ∣ a := hdvd.2 hj
    have hj' : p ^ j ∣ a := dvd_trans (by rw [pow_succ]; exact dvd_mul_right _ _) hpow
    dsimp only
    rw [hfrac, hdigit, Nat.mod_eq_zero_of_dvd ((hdiv j hj').2 hpow), Nat.cast_zero]
  · have hn : ¬p ∣ a / p ^ m := fun h => Nat.not_succ_le_self m (hdvd.1 ((hdiv m hm).1 h))
    dsimp only
    rw [hfrac, hdigit]
    exact_mod_cast Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hn)

/-- **The lattice boundary as a floor plus a rounding correction.** If $p$ is prime and
$\tau i > 0$, where $\tau = (p+1)/d$ and $d$ and $i$ are natural numbers, then $\mu(i)$ is
the floor of $\tau i$ plus the rounding indicator $\delta(i)$. -/
public theorem towerMu_eq_floor_add_delta (p d : ℕ) [Fact p.Prime] {i : ℕ}
    (hi : 0 < towerTau p d * i) :
    towerMu p d i = ⌊towerTau p d * i⌋ + (higherANumberDelta p d i : ℤ) := by
  classical
  unfold towerMu higherANumberDelta
  split_ifs with h
  · simp
  · have hnot : towerTau p d * i ∉ Set.range (Int.cast : ℤ → ℚ) := by
      rintro ⟨a, ha⟩
      have hap : 0 < a := by exact_mod_cast (ha ▸ hi : (0 : ℚ) < (a : ℚ))
      have ha' : (a.toNat : ℚ) = towerTau p d * i := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hap.le, ha]
      exact h (ha' ▸ intDigits_gt_fracDigits_natCast p (by omega))
    rw [(Int.ceil_eq_floor_add_one_iff_notMem _).2 hnot, Nat.cast_one]

/- The `i`-rows that contribute are contained in the two cutoffs, and each is an interval. -/
private theorem latticeCard_eq_sum (p d M t : ℕ) [Fact p.Prime] (hτ : 1 ≤ towerTau p d)
    (hM : 0 < M) :
    (((Icc 1 M ×ˢ Icc 1 (M - 1)).filter fun ij : ℕ × ℕ =>
        t < ij.1 ∧ towerMu p d ij.1 ≤ ij.2).card : ℚ) =
      ∑ i ∈ Ioc t ⌊(M : ℚ) / towerTau p d⌋₊,
        ((M : ℚ) - ⌊towerTau p d * i⌋ - (higherANumberDelta p d i : ℚ)) := by
  classical
  let τ := towerTau p d
  have hτpos : 0 < τ := zero_lt_one.trans_le hτ
  let s := ⌊(M : ℚ) / τ⌋₊
  have hcut {i : ℕ} (hi : 0 < i) : i ≤ s ↔ τ * i ≤ M := by
    rw [Nat.le_floor_iff' hi.ne', le_div_iff₀ hτpos, mul_comm (i : ℚ)]
  have hi_le (i : ℕ) : (i : ℚ) ≤ τ * i := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg i)
  have hfloor (i : ℕ) : ⌊τ * i⌋ ≤ towerMu p d i := by
    unfold towerMu
    split_ifs
    · rfl
    · exact Int.floor_le_ceil _
  have hmu (i : ℕ) : (i : ℤ) ≤ towerMu p d i := (Int.le_floor.mpr (by simpa using hi_le i)).trans
    (hfloor i)
  have hceil (i : ℕ) : towerMu p d i ≤ ⌈τ * i⌉ := by
    unfold towerMu
    split_ifs
    · exact Int.floor_le_ceil _
    · rfl
  let row (i : ℕ) := ({i} : Finset ℕ) ×ˢ Icc (towerMu p d i).toNat (M - 1)
  have hrows : ((Icc 1 M ×ˢ Icc 1 (M - 1)).filter fun ij : ℕ × ℕ =>
      t < ij.1 ∧ towerMu p d ij.1 ≤ ij.2) = (Ioc t s).biUnion row := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_Icc, mem_biUnion, mem_Ioc, row, mem_singleton]
    constructor
    · rintro ⟨⟨⟨hi, _⟩, ⟨_, hj⟩⟩, ht, hij⟩
      have hfi := (hfloor i).trans hij
      have hf : ⌊τ * i⌋ < (j : ℤ) + 1 := by omega
      have hlt : τ * i < (j : ℚ) + 1 := by
        simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using Int.floor_lt.mp hf
      have hjM : (j : ℚ) + 1 ≤ M := by exact_mod_cast (show j + 1 ≤ M by omega)
      have hμ := hmu i
      exact ⟨i, ⟨ht, (hcut hi).2 (hlt.le.trans hjM)⟩, rfl, by omega, hj⟩
    · rintro ⟨k, ⟨ht, hk⟩, rfl, hkj, hj⟩
      have hipos : 0 < i := (Nat.zero_le t).trans_lt ht
      have hiM : i ≤ M := by exact_mod_cast (hi_le i).trans ((hcut hipos).1 hk)
      have hμ := hmu i
      exact ⟨⟨⟨hipos, hiM⟩, ⟨by omega, hj⟩⟩, ht, by omega⟩
  have hdisj : (↑(Ioc t s) : Set ℕ).PairwiseDisjoint row := by
    intro i _ j _ hij
    simp only [disjoint_left, row, mem_product, mem_singleton]
    rintro ⟨a, b⟩ ⟨rfl, _⟩ ⟨rfl, _⟩
    exact hij rfl
  rw [hrows, card_biUnion hdisj, Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hti, his⟩ := mem_Ioc.mp hi
  have hip : 0 < i := (Nat.zero_le t).trans_lt hti
  have hμM : towerMu p d i ≤ (M : ℤ) := (hceil i).trans (Int.ceil_le.mpr (by
    simpa using (hcut hip).1 his))
  have hcard : ((row i).card : ℤ) = (M : ℤ) - towerMu p d i := by
    simp only [row, card_product, card_singleton, one_mul, Nat.card_Icc]
    have := hmu i
    omega
  have hround := towerMu_eq_floor_add_delta p d (i := i) (mul_pos hτpos (by exact_mod_cast hip))
  simpa [hround, sub_sub] using congrArg (fun z : ℤ => (z : ℚ)) hcard

/-- **Higher $a$-numbers as sums of floors and of $\delta$.** Let $p$ be a prime, let $d$ be a
natural number dividing $p - 1$, let $r$ and $n$ be natural numbers, let $\tau = (p + 1)/d$ and
$\gamma = ((p - 1) r + (p + 1))/d$, let $\delta$ be the rounding indicator for $p$ and $d$, and let
$A_r(n)$ be the lattice-point count for the $r$-th higher $a$-number at level $n$. Put
$t_n = \lfloor \gamma^{-1} p^n \rfloor$ and $s_n = \lfloor \tau^{-1} p^n \rfloor$. Then
$$A_r(n) = \sum_{i=1}^{t_n} (\gamma - \tau) i +
\sum_{i=t_n+1}^{s_n} (p^n - \lfloor \tau i \rfloor) - \sum_{i=t_n+1}^{s_n} \delta(i)$$
and
$$A_r(n) = \left(\sum_{i=1}^{s_n} (p^n - \lfloor \tau i \rfloor) -
\sum_{i=1}^{t_n} (p^n - \lfloor \gamma i \rfloor)\right) -
\left(\sum_{i=1}^{s_n} \delta(i) - \sum_{i=1}^{t_n} \delta(i)\right).$$

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Proposition 3 (`integers-2026-A78-prop-3`). -/
public theorem higherANumberLatticeCount_eq_sums (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    (r n : ℕ) :
    higherANumberLatticeCount p d r n =
        ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊, (towerGamma p d r - towerTau p d) * i +
          ∑ i ∈ Ioc ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊ ⌊(p : ℚ) ^ n / towerTau p d⌋₊,
            ((p : ℚ) ^ n - ⌊towerTau p d * i⌋) -
          ∑ i ∈ Ioc ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊ ⌊(p : ℚ) ^ n / towerTau p d⌋₊,
            (higherANumberDelta p d i : ℚ) ∧
      higherANumberLatticeCount p d r n =
        (∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / towerTau p d⌋₊, ((p : ℚ) ^ n - ⌊towerTau p d * i⌋) -
            ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊,
              ((p : ℚ) ^ n - ⌊towerGamma p d r * i⌋)) -
          (∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / towerTau p d⌋₊, (higherANumberDelta p d i : ℚ) -
            ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊, (higherANumberDelta p d i : ℚ)) := by
  classical
  let M : ℕ := p ^ n
  have hMcast : (p : ℚ) ^ n = (M : ℚ) := (Nat.cast_pow p n).symm
  rw [hMcast]
  set τ := towerTau p d with hτdef
  set γ := towerGamma p d r with hγdef
  set t := ⌊(M : ℚ) / γ⌋₊ with htdef
  set s := ⌊(M : ℚ) / τ⌋₊ with hsdef
  have hp := (Fact.out : p.Prime).one_lt
  have hM : 0 < M := pow_pos (Fact.out : p.Prime).pos _
  have hp1 : 0 < p - 1 := by omega
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hp1
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hdpos
  have hpQ : (1 : ℚ) < p := by exact_mod_cast hp
  have hτ : 1 < τ := by
    rw [hτdef, towerTau, lt_div_iff₀ hdQ, one_mul]
    have hdle : (d : ℚ) ≤ p - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ p)]
      exact_mod_cast Nat.le_of_dvd hp1 hd
    linarith
  obtain ⟨k, hk⟩ := hd
  have hkQ : (p : ℚ) - 1 = d * k := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ p)]
    exact_mod_cast hk
  have hshift : γ - τ = (k : ℚ) * r := by
    rw [hγdef, towerGamma, hτdef, towerTau, hkQ]
    field_simp
    ring
  have hγ : τ ≤ γ := sub_nonneg.mp (hshift ▸ by positivity)
  have hts : t ≤ s := Nat.floor_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg M)
    (zero_lt_one.trans hτ) hγ)
  have htriangle : (∑ i ∈ Icc 1 t, (γ - τ) * i : ℚ) =
      (r : ℚ) * ((p : ℚ) - 1) * t * ((t : ℚ) + 1) / (2 * d) := by
    have hsum : (∑ i ∈ Icc 1 t, (i : ℚ)) * 2 = (t + 1 : ℚ) * t := by
      have hIcc : Icc 1 t = Ico 1 (t + 1) := by ext; simp
      rw [hIcc, ← show (∑ i ∈ range (t + 1), (i : ℚ)) = ∑ i ∈ Ico 1 (t + 1), (i : ℚ) by
        simpa using sum_range_eq_add_Ico (fun i : ℕ => (i : ℚ)) (Nat.succ_pos t)]
      have hnat : (∑ i ∈ range (t + 1), i) * 2 = (t + 1) * t := by
        simpa using sum_range_id_mul_two (t + 1)
      simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
        congrArg (fun x : ℕ => (x : ℚ)) hnat
    rw [← mul_sum, hshift, hkQ]
    have hsum' : (∑ i ∈ Icc 1 t, (i : ℚ)) = (t + 1) * t / 2 := by linarith
    rw [hsum']
    field_simp
  have hfirst : higherANumberLatticeCount p d r n =
      ∑ i ∈ Icc 1 t, (γ - τ) * i + ∑ i ∈ Ioc t s, ((M : ℚ) - ⌊τ * i⌋) -
        ∑ i ∈ Ioc t s, (higherANumberDelta p d i : ℚ) := by
    unfold higherANumberLatticeCount
    rw [hMcast, ← hγdef, ← htdef, ← htriangle,
      latticeCard_eq_sum p d M t (hτdef ▸ hτ.le) hM, ← hτdef, ← hsdef, sum_sub_distrib]
    ring
  refine ⟨hfirst, ?_⟩
  have hsplit (f : ℕ → ℚ) : ∑ i ∈ Icc 1 s, f i = ∑ i ∈ Icc 1 t, f i + ∑ i ∈ Ioc t s, f i := by
    have heq : Icc 1 t ∪ Ioc t s = Icc 1 s := by ext i; simp; omega
    rw [← heq, sum_union (by simp [disjoint_left]; omega)]
  have hfloor (i : ℕ) : ⌊γ * i⌋ = ⌊τ * i⌋ + ((k : ℤ) * r) * i := by
    rw [show γ * i = τ * i + ((((k : ℤ) * r) * i : ℤ) : ℚ) by
      push_cast
      calc
        γ * i = τ * i + (γ - τ) * i := by ring
        _ = τ * i + (k * r) * i := by rw [hshift], Int.floor_add_intCast]
  have hprefix : (∑ i ∈ Icc 1 t, (γ - τ) * i : ℚ) =
      (∑ i ∈ Icc 1 t, ((M : ℚ) - ⌊τ * i⌋)) - ∑ i ∈ Icc 1 t, ((M : ℚ) - ⌊γ * i⌋) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hfloor, hshift]
    push_cast
    ring
  rw [hfirst, hprefix, hsplit (fun i => (M : ℚ) - ⌊τ * i⌋),
    hsplit (fun i => (higherANumberDelta p d i : ℚ))]
  ring

/-- **The boundary in the third row for $p = 5$, $d = 4$.** Here $\tau \cdot 3 = 9/2$;
its units digit $4$ exceeds its first fractional digit $2$, so $\mu(3) = 4$. -/
public theorem towerMu_five_four_three : towerMu 5 4 3 = 4 := by
  classical
  unfold towerMu
  rw [ite_eq_left (by
    refine ⟨0, by simp, ?_⟩
    norm_num [basePDigit, towerTau, zpow_neg])]
  norm_num [towerTau]

/-- **A nonzero lattice count for $p = 5$, $d = 4$, $r = 2$, $n = 1$.** The triangular term is
$2$, and the lattice points beyond the $\gamma$-cutoff are $(2,3)$, $(2,4)$ and $(3,4)$,
so the total is $5$. -/
public theorem higherANumberLatticeCount_five_four_two_one :
    higherANumberLatticeCount 5 4 2 1 = 5 := by
  have hcut : ⌊((5 : ℕ) : ℚ) ^ 1 / towerGamma 5 4 2⌋₊ = 1 := by
    rw [towerTau_towerGamma_five_four.2]
    exact (Nat.floor_eq_iff' (by decide)).2 (by norm_num)
  have hfour : towerMu 5 4 4 = 6 := by
    unfold towerMu
    split_ifs <;> norm_num [towerTau]
  have hfive : towerMu 5 4 5 ≥ 7 := by
    unfold towerMu
    split_ifs <;> norm_num [towerTau]
  have hpoints : ((Icc 1 (5 ^ 1) ×ˢ Icc 1 (5 ^ 1 - 1)).filter fun ij : ℕ × ℕ =>
      ⌊((5 : ℕ) : ℚ) ^ 1 / towerGamma 5 4 2⌋₊ < ij.1 ∧ towerMu 5 4 ij.1 ≤ ij.2) =
      ({(2, 3), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_Icc, mem_insert, mem_singleton, Prod.mk.injEq, hcut]
    norm_num only [pow_one, Nat.reduceSub]
    have hcases : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i < 2 ∨ 5 < i := by omega
    rcases hcases with rfl | rfl | rfl | rfl | hi | hi
    · rw [towerMu_five_four_two, show (3 : ℤ) ≤ j ↔ 3 ≤ j by exact_mod_cast Iff.rfl]
      omega
    · rw [towerMu_five_four_three, show (4 : ℤ) ≤ j ↔ 4 ≤ j by exact_mod_cast Iff.rfl]
      omega
    · rw [hfour]
      omega
    all_goals omega
  rw [higherANumberLatticeCount, hpoints, hcut]
  have hcard : ({(2, 3), (2, 4), (3, 4)} : Finset (ℕ × ℕ)).card = 3 := by decide
  rw [hcard]
  norm_num

end

end MetaMathlibExt
