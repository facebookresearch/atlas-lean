/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.InclExclLikeSumBounds
public import MathlibExt.NumberTheory.InclExclLikeSumRelations
public import MathlibExt.NumberTheory.TverbergSumPeriodic
public import MathlibExt.Algebra.Order.Floor.HalfShift
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FinCases

/-!
# Sharp bounds for Tverberg's sum with nearest-integer rounding

For tuples of length at least two, fixing two indices groups the subsets into blocks of four.
Each block contributes a signed second difference of the rounding function, bounded by one in
absolute value. When all coordinates are `r > 0`, `m = 2r`, and `k` is either `0` or `r`, all blocks
have the same signed contribution for that `k`.

Reflection transfers the round-half-up bounds to rounding half down, including modulus zero.
At the same constant tuples, periodicity in the coordinates and in `k` recovers the two sharp
values after reflection.

The private helpers `split_univ`, `secondDiff` and `secondDiff_bounds` are copied verbatim from
the private helpers of the same names in `MathlibExt.NumberTheory.InclExclLikeSumBounds`.

For two integer coordinates, the half-up sum over shifts `0, …, K` lies between
`-⌊m/2⌋` and `⌊m/2⌋` for every natural modulus `m` and endpoint `K`. At zero modulus
the sum is zero. Otherwise, periodicity reduces to at most one period, and the discrete
Hermite identity counts the increases in the two shifted quotients and their complements.
For every natural `r`, the first `r + 1` terms at coordinates `(r + 1, r + 1)` and modulus
`2 * (r + 1)` attain the lower bound.

For two integer coordinates, the half-down sum over shifts `1, …, K` has the same bounds
for every natural `m` and `K`. After discarding complete periods, reflection and cancellation
of a full period identify it with the complementary half-up prefix with negated coordinates.
The lower bound is attained at shifts `1, …, r` for coordinates `(r, r)` and modulus `2 * r`.

## References

* Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
  *Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
  Functions*, INTEGERS 25 (2025), Article A45, pp. 1–37, Theorems 5–6 (pp. 26–28) and Lemma 3
  (p. 9); the two-coordinate partial-sum bounds are Theorems 9 (pp. 34–35) and 10 (pp. 35–36).
  Theorem 9 uses Lemmas 7 and 8. The proof of Theorem 10 below uses the half-up bound and
  reflection formula from this module.
  https://math.colgate.edu/~integers/z45/z45.pdf
* The half-down proof uses `tverbergSum_periodic` from
  `MathlibExt.NumberTheory.TverbergSumPeriodic` for Lemma 3. The partial-sum proof uses
  `tverbergPartialSum_vanish_and_periodic` from that module for Lemma 7 and
  `floor_ceil_div_add_half` from `MathlibExt.Algebra.Order.Floor.HalfShift` for Lemma 8.
-/

namespace MetaMathlibExt

private theorem round_div_natCast_eq_ediv (q : ℤ) {m : ℕ} (hm : 0 < m) :
    round ((q : ℝ) / m) = (q + (m / 2 : ℕ)) / (m : ℤ) := by
  rw [round_eq, (floor_ceil_div_add_half q m hm).1, Int.floor_div_natCast, Int.floor_intCast]

namespace tverbergSum_round_bounds

open Finset

private theorem split_univ {n : ℕ} (hn : 2 ≤ n) :
    ∃ (a b : Fin n) (s : Finset (Fin n)), a ∉ insert b s ∧ b ∉ s ∧
      insert a (insert b s) = univ ∧ s.card = n - 2 := by
  obtain ⟨a, t, ha, ht, hc⟩ := card_eq_succ.mp
    (show (univ : Finset (Fin n)).card = (n - 2 + 1) + 1 by simp; omega)
  obtain ⟨b, s, hb, rfl, hs⟩ := card_eq_succ.mp hc
  exact ⟨a, b, s, ha, hb, ht, hs⟩

private def secondDiff (F : ℝ → ℤ) (a b t : ℝ) : ℤ :=
  F (a + t) + F (b + t) - F t - F (a + (b + t))

private theorem secondDiff_bounds {F : ℝ → ℤ} (hm : Monotone F)
    (hz : ∀ (t : ℝ) (z : ℤ), F (t + z) = F t + z) (a b t : ℝ) :
    -1 ≤ secondDiff F a b t ∧ secondDiff F a b t ≤ 1 := by
  have step (u : ℝ) : F u + ⌊a⌋ ≤ F (a + u) ∧ F (a + u) ≤ F u + ⌊a⌋ + 1 := by
    constructor
    · rw [← hz, add_comm a]
      exact hm (add_le_add_right (Int.floor_le a) _)
    · rw [add_assoc, ← hz, Int.cast_add, Int.cast_one, add_comm a]
      exact hm (add_le_add_right (Int.lt_floor_add_one a).le _)
  have := step t
  have := step (b + t)
  unfold secondDiff
  omega

/-- Grouping the subsets by their intersection with `{a, b}` writes Tverberg's sum as a signed
sum of second differences. -/
private theorem tverbergSum_eq_sum_secondDiff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a b : Fin ℓ}
    {s : Finset (Fin ℓ)} (ha : a ∉ insert b s) (hb : b ∉ s) (hu : insert a (insert b s) = univ)
    (hc : s.card = ℓ - 2) (F : ℝ → ℤ) (x : Fin ℓ → ℤ) (m : ℕ) (k : ℤ) :
    tverbergSum F x m k = ∑ S ∈ s.powerset, -((-1 : ℤ) ^ (ℓ - S.card) *
      secondDiff F ((x a : ℝ) / m) ((x b : ℝ) / m) (((k + ∑ i ∈ S, x i : ℤ) : ℝ) / m)) := by
  rw [tverbergSum, ← powerset_univ, ← hu, sum_powerset_insert ha, sum_powerset_insert hb,
    sum_powerset_insert hb, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hsub := mem_powerset.mp hS
  have hbS := notMem_mono hsub hb
  have haS := notMem_mono (hsub.trans (subset_insert b s)) ha
  have habS := notMem_mono (insert_subset_insert b hsub) ha
  have hle := card_le_card hsub
  obtain ⟨e, he⟩ : ∃ e, ℓ - S.card = e + 2 := ⟨ℓ - S.card - 2, by omega⟩
  simp only [card_insert_of_notMem hbS, card_insert_of_notMem haS, card_insert_of_notMem habS,
    sum_insert hbS, sum_insert haS, sum_insert habS, he, show ℓ - (S.card + 1) = e + 1 by omega,
    show ℓ - (S.card + 1 + 1) = e by omega, secondDiff, ← add_div, ← Int.cast_add, pow_succ,
    add_left_comm k]
  ring

private theorem tverberg_bounds_aux {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (F : ℝ → ℤ)
    (hm : Monotone F) (hz : ∀ (t : ℝ) (z : ℤ), F (t + z) = F t + z)
    (x : Fin ℓ → ℤ) (m : ℕ) (k : ℤ) :
    -2 ^ (ℓ - 2) ≤ tverbergSum F x m k ∧ tverbergSum F x m k ≤ 2 ^ (ℓ - 2) := by
  obtain ⟨a, b, s, ha, hb, hu, hc⟩ := split_univ hℓ
  rw [tverbergSum_eq_sum_secondDiff hℓ ha hb hu hc, ← abs_le]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun S _ => ?_).trans ?_)
  · rw [abs_neg, abs_mul, abs_neg_one_pow, one_mul]
    exact abs_le.mpr (secondDiff_bounds hm hz _ _ _)
  · simp [card_powerset, hc]

/-- At half-integers the second difference of `round` with both steps `1 / 2` alternates in
sign. -/
private theorem secondDiff_round_half (n : ℕ) :
    secondDiff round (1 / 2) (1 / 2) ((n : ℝ) / 2) = (-1) ^ n := by
  have h (z : ℤ) : round ((z : ℝ) / 2) = (z + 1) / 2 := by
    simpa using round_div_natCast_eq_ediv z two_pos
  have h₀ := h n
  have h₁ := h (n + 1)
  have h₂ := h (n + 2)
  push_cast at h₀ h₁ h₂
  rw [secondDiff, show (1 / 2 + n / 2 : ℝ) = (n + 1) / 2 by ring,
    show (1 / 2 + (n + 1) / 2 : ℝ) = (n + 2) / 2 by ring, h₀, h₁, h₂]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp [pow_succ, pow_mul] <;> omega

/-- At coordinates `r`, modulus `2 * r` and shift `d * r`, all blocks have the same sign. -/
private theorem tverbergSum_round_const {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (r d : ℕ) (hr : 0 < r) :
    tverbergSum round (fun _ : Fin ℓ => (r : ℤ)) (2 * r) (d * r) =
      (-1 : ℤ) ^ (ℓ + d + 1) * 2 ^ (ℓ - 2) := by
  obtain ⟨a, b, s, ha, hb, hu, hc⟩ := split_univ hℓ
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hhalf : ((r : ℤ) : ℝ) / (2 * r : ℕ) = 1 / 2 := by push_cast; field_simp
  rw [tverbergSum_eq_sum_secondDiff hℓ ha hb hu hc,
    sum_congr rfl (g := fun _ => (-1 : ℤ) ^ (ℓ + d + 1)) fun S _ => ?_]
  · simp [card_powerset, hc, mul_comm]
  · have hS : S.card ≤ ℓ := by simpa using S.card_le_univ
    have ht : ((d * r + ∑ _i ∈ S, (r : ℤ) : ℤ) : ℝ) / (2 * r : ℕ) = (d + S.card : ℕ) / 2 := by
      simp only [sum_const, nsmul_eq_mul]
      push_cast
      field_simp
    rw [hhalf, ht, secondDiff_round_half, ← pow_add,
      show ℓ - S.card + (d + S.card) = ℓ + d by omega, pow_succ, mul_neg_one]

private theorem round_mono : Monotone (round : ℝ → ℤ) := by
  intro u v huv
  simpa only [round_eq] using Int.floor_mono (add_le_add_left huv (1 / 2))

end tverbergSum_round_bounds

open tverbergSum_round_bounds in
/-- **Sharp bounds for Tverberg's sum with rounding half up.** Let $\ell \ge 2$ and let $F$ be
rounding to the nearest integer with ties rounded up, $F(y) = \lfloor y + 1/2 \rfloor$.
For integers $a_1, \dots, a_\ell$, a natural number $m$ and an integer $k$, let
$f(a, m, k) =
\sum_{U \subseteq \{1, \dots, \ell\}} (-1)^{\ell - |U|} F((k + \sum_{i \in U} a_i)/m)$
be Tverberg's sum of $F$, with $x/0 = 0$. Then $-2^{\ell-2} \le f(a, m, k) \le 2^{\ell-2}$ for
all such $a$, $m$ and $k$. Both bounds are attained: for every integer $r \ge 1$, if $a_i = r$
for all $i$ and $m = 2r$, then $f(a, m, 0) = (-1)^{\ell+1} 2^{\ell-2}$ and
$f(a, m, r) = (-1)^{\ell} 2^{\ell-2}$.

The paper states the equality cases separately for odd and even $\ell$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 5. -/
public theorem tverbergSum_round_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∀ (a : Fin ℓ → ℤ) (m : ℕ) (k : ℤ),
      -2 ^ (ℓ - 2) ≤ tverbergSum round a m k ∧ tverbergSum round a m k ≤ 2 ^ (ℓ - 2)) ∧
      ∀ r : ℕ, 0 < r →
        tverbergSum round (fun _ : Fin ℓ => (r : ℤ)) (2 * r) 0 = (-1) ^ (ℓ + 1) * 2 ^ (ℓ - 2) ∧
          tverbergSum round (fun _ : Fin ℓ => (r : ℤ)) (2 * r) r = (-1) ^ ℓ * 2 ^ (ℓ - 2) := by
  constructor
  · intro a m k
    exact tverberg_bounds_aux hℓ round round_mono round_add_intCast a m k
  · intro r hr
    exact ⟨by simpa using tverbergSum_round_const hℓ r 0 hr,
      by simpa [pow_succ] using tverbergSum_round_const hℓ r 1 hr⟩

namespace tverbergSum_round_bounds

private theorem tverbergSum_roundDown_eq_neg_round {ℓ : ℕ} (a : Fin ℓ → ℤ) (m : ℕ) (k : ℤ) :
    tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) a m k =
      -tverbergSum round (fun i => -a i) m (-k) := by
  have reflect (x : ℝ) : ⌈x - 1 / 2⌉ = -round (-x) := by
    rw [round_eq, ← Int.ceil_neg]
    congr 1
    ring
  simp only [tverbergSum, reflect, Finset.sum_neg_distrib, ← neg_add, Int.cast_neg, neg_div,
    mul_neg]

-- At modulus `2 * r`, replace `-r` by `r` one coordinate at a time.
private theorem tverbergSum_round_neg_const {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (r : ℕ) (k : ℤ) :
    tverbergSum round (fun _ : Fin ℓ => -(r : ℤ)) (2 * r) k =
      tverbergSum round (fun _ : Fin ℓ => (r : ℤ)) (2 * r) k := by
  let a (s : Finset (Fin ℓ)) (j : Fin ℓ) : ℤ := if j ∈ s then r else -(r : ℤ)
  have h (s : Finset (Fin ℓ)) :
      tverbergSum round (a s) (2 * r) k = tverbergSum round (a ∅) (2 * r) k := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      have ha : a (insert i s) = Function.update (a s) i (a s i + 1 * (↑(2 * r : ℕ) : ℤ)) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [a, hi, Nat.cast_mul]
          ring
        · simp [a, hji, Function.update_of_ne]
      rw [ha, (tverbergSum_periodic hℓ round (by simp) (a s) (2 * r) k i 1).1, ih]
  simpa [a] using (h Finset.univ).symm

end tverbergSum_round_bounds

open tverbergSum_round_bounds in
/-- **Sharp bounds for Tverberg's sum with rounding half down.** Let $\ell \ge 2$ and let $F$ be
rounding to the nearest integer with ties rounded down, $F(y) = \lceil y - 1/2 \rceil$.
For integers $a_1, \dots, a_\ell$, a natural number $m$ and an integer $k$, let
$f(a, m, k) =
\sum_{U \subseteq \{1, \dots, \ell\}} (-1)^{\ell - |U|} F((k + \sum_{i \in U} a_i)/m)$
be Tverberg's sum of $F$, with $x/0 = 0$. Then $-2^{\ell-2} \le f(a, m, k) \le 2^{\ell-2}$ for
all such $a$, $m$ and $k$. Both bounds are attained: for every integer $r \ge 1$, if $a_i = r$
for all $i$ and $m = 2r$, then $f(a, m, 0) = (-1)^{\ell} 2^{\ell-2}$ and
$f(a, m, r) = (-1)^{\ell+1} 2^{\ell-2}$.

The paper states the equality cases separately for odd and even $\ell$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 6. -/
public theorem tverbergSum_roundDown_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∀ (a : Fin ℓ → ℤ) (m : ℕ) (k : ℤ),
      -2 ^ (ℓ - 2) ≤ tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) a m k ∧
        tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) a m k ≤ 2 ^ (ℓ - 2)) ∧
      ∀ r : ℕ, 0 < r →
        tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) (fun _ : Fin ℓ => (r : ℤ)) (2 * r) 0 =
            (-1) ^ ℓ * 2 ^ (ℓ - 2) ∧
          tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) (fun _ : Fin ℓ => (r : ℤ)) (2 * r) r =
            (-1) ^ (ℓ + 1) * 2 ^ (ℓ - 2) := by
  obtain ⟨bounds, sharp⟩ := tverbergSum_round_bounds hℓ
  constructor
  · intro a m k
    rw [tverbergSum_roundDown_eq_neg_round]
    obtain ⟨hlo, hhi⟩ := bounds (fun i => -a i) m (-k)
    exact ⟨neg_le_neg hhi, by simpa only [neg_neg] using neg_le_neg hlo⟩
  · intro r hr
    obtain ⟨hzero, hhalf⟩ := sharp r hr
    have hperiod := (tverbergSum_periodic hℓ round (by simp)
      (fun _ : Fin ℓ => (r : ℤ)) (2 * r) (-(r : ℤ)) ⟨0, by omega⟩ 1).2
    have hk : -(r : ℤ) + 1 * (↑(2 * r : ℕ) : ℤ) = r := by push_cast; ring
    rw [hk] at hperiod
    simp only [tverbergSum_roundDown_eq_neg_round, neg_zero, tverbergSum_round_neg_const hℓ r,
      ← hperiod, hzero, hhalf, pow_succ, mul_neg_one, neg_mul, neg_neg, and_self]

open Finset in
private theorem sum_ediv_increment_bounds {m L : ℕ} (hm : 0 < m) (hL : L ≤ m)
    (r c : ℤ) (hr : 0 ≤ r) (hrm : r < m) :
    let S := ∑ k ∈ range L, ((c + r + k) / (m : ℤ) - (c + k) / (m : ℤ))
    0 ≤ S ∧ S ≤ r ∧ (L : ℤ) + r - m ≤ S ∧ S ≤ L := by
  let d (k : ℕ) := (c + r + k) / (m : ℤ) - (c + k) / (m : ℤ)
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hd (k : ℕ) : 0 ≤ d k ∧ d k ≤ 1 := by
    have hlo := Int.ediv_le_ediv hmz (show c + (k : ℤ) ≤ c + r + k by omega)
    have hhi := Int.ediv_le_ediv hmz
      (show c + r + (k : ℤ) ≤ c + k + m by omega)
    rw [Int.add_ediv_of_dvd_right (Int.dvd_refl _), Int.ediv_self hmz.ne'] at hhi
    dsimp [d]
    omega
  have hfull : ∑ k ∈ range m, d k = r := by
    simp only [d, sum_sub_distrib, Int.sum_range_add_ediv _ hm]
    omega
  have hsub := range_mono hL
  have hu := sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (hd k).1)
  have hl := sum_le_sum_of_subset_of_nonneg (f := fun k => 1 - d k) hsub
    (fun k _ _ => sub_nonneg.mpr (hd k).2)
  have h₀ := sum_nonneg (s := range L) (fun k _ => (hd k).1)
  have h₁ := sum_le_sum (s := range L) (fun k _ => (hd k).2)
  simp only [hfull] at hu
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, hfull] at hl
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h₁
  change 0 ≤ (∑ k ∈ range L, d k) ∧ (∑ k ∈ range L, d k) ≤ r ∧
    (L : ℤ) + r - m ≤ (∑ k ∈ range L, d k) ∧ (∑ k ∈ range L, d k) ≤ L
  exact ⟨h₀, hu, by omega, h₁⟩

open Finset in
private theorem tverbergPartialSum_round_two_of_le (a b : ℤ) {m L : ℕ}
    (hm : 0 < m) (hL : L ≤ m) :
    -((m / 2 : ℕ) : ℤ) ≤ ∑ k ∈ range L, tverbergSum round ![a, b] m k ∧
      ∑ k ∈ range L, tverbergSum round ![a, b] m k ≤ ((m / 2 : ℕ) : ℤ) := by
  let c : ℤ := (m / 2 : ℕ)
  let r := a % (m : ℤ)
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hr : 0 ≤ r := Int.emod_nonneg _ hmz.ne'
  have hrm : r < m := Int.emod_lt_of_pos _ hmz
  have hstep (x : ℤ) : (x + a) / (m : ℤ) = (x + r) / (m : ℤ) + a / (m : ℤ) := by
    have ha := Int.ediv_mul_add_emod a (m : ℤ)
    rw [show x + a = x + r + a / (m : ℤ) * m by dsimp [r]; omega,
      Int.add_mul_ediv_right _ _ hmz.ne']
  have hterm (k : ℕ) : tverbergSum round ![a, b] m k =
      (((c + b + r + k) / (m : ℤ)) - (c + b + k) / (m : ℤ)) -
        (((c + r + k) / (m : ℤ)) - (c + k) / (m : ℤ)) := by
    simp only [tverbergSum_two, round_div_natCast_eq_ediv _ hm, show ((m / 2 : ℕ) : ℤ) = c from rfl]
    rw [show (k : ℤ) + a + b + c = c + b + k + a by ring,
      show (k : ℤ) + a + c = c + k + a by ring, hstep, hstep,
      show c + b + (k : ℤ) + r = c + b + r + k by ring,
      show c + (k : ℤ) + r = c + r + k by ring,
      show (k : ℤ) + b + c = c + b + k by ring, show (k : ℤ) + c = c + k by ring]
    ring
  simp only [hterm]
  rw [sum_sub_distrib]
  obtain ⟨h0, h1, h2, h3⟩ := sum_ediv_increment_bounds hm hL r c hr hrm
  obtain ⟨h4, h5, h6, h7⟩ := sum_ediv_increment_bounds hm hL r (c + b) hr hrm
  have hc : (c : ℤ) = (m : ℤ) / 2 := by simp [c, Int.natCast_ediv]
  change -c ≤ _ ∧ _ ≤ c
  omega

open Finset in
private theorem tverbergPartialSum_round_two_sharp (h : ℕ) (hh : 0 < h) :
    ∑ k ∈ range h, tverbergSum round ![(h : ℤ), (h : ℤ)] (2 * h) k = -(h : ℤ) := by
  have hmod : 0 < 2 * h := by omega
  have hhalf : 2 * h / 2 = h := by omega
  calc
    _ = ∑ _ ∈ range h, (-1 : ℤ) := by
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      rw [tverbergSum_two]
      simp only [round_div_natCast_eq_ediv _ hmod, hhalf]
      push_cast
      have hz : ((k : ℤ) + h) / (2 * h) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      have hstep (z : ℤ) (h₀ : 0 ≤ z) (h₁ : z < 2 * (h : ℤ)) :
          (z + 2 * h) / (2 * h) = 1 := by
        rw [Int.add_ediv_of_dvd_right (Int.dvd_refl _), Int.ediv_self (by omega),
          Int.ediv_eq_zero_of_lt h₀ h₁, zero_add]
      rw [show (k : ℤ) + h + h + h = (k + h : ℤ) + 2 * h by ring,
        show (k : ℤ) + h + h = (k : ℤ) + 2 * h by ring, hstep _ (by omega) (by omega),
        hstep _ (by omega) (by omega), hz]
      norm_num
    _ = _ := by simp

open Finset in
/-- **Bounds for partial Tverberg sums of two integers under rounding half up.** Let
$r^+(y) = \lfloor y + 1/2 \rfloor$ be rounding to the nearest integer with ties rounded up. For
integers $a, b, k$ and a natural number $m$, let
$f(a, b; m, k) = r^+(k/m) - r^+((k + a)/m) - r^+((k + b)/m) + r^+((k + a + b)/m)$ be
Tverberg's sum of $r^+$ at $(a, b)$, with $x/0 = 0$. For all integers $a, b$ and natural
numbers $m, K$,
$-\lfloor m/2 \rfloor \le \sum_{k=0}^{K} f(a, b; m, k) \le \lfloor m/2 \rfloor$. The lower bound
is attained: for every natural number $r$,
$\sum_{k=0}^{r} f(r + 1, r + 1; 2(r + 1), k) = -(r + 1)$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 9. -/
public theorem tverbergPartialSum_round_two_bounds :
    (∀ (a b : ℤ) (m K : ℕ),
      -((m / 2 : ℕ) : ℤ) ≤ ∑ k ∈ Finset.range (K + 1), tverbergSum round ![a, b] m k ∧
        ∑ k ∈ Finset.range (K + 1), tverbergSum round ![a, b] m k ≤ ((m / 2 : ℕ) : ℤ)) ∧
      ∀ r : ℕ, ∑ k ∈ Finset.range (r + 1),
        tverbergSum round ![((r + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ)] (2 * (r + 1)) k =
          -((r + 1 : ℕ) : ℤ) := by
  constructor
  · intro a b m K
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [tverbergSum_two]
    have hperiod := (((tverbergPartialSum_vanish_and_periodic le_rfl ![a, b] m).1
      round (by simp)).2 (K % m) (K / m)).1
    rw [show K % m + K / m * m = K by
      simpa only [add_comm, mul_comm] using Nat.div_add_mod K m] at hperiod
    rw [hperiod]
    exact tverbergPartialSum_round_two_of_le a b hm (Nat.mod_lt K hm)
  · intro r
    exact tverbergPartialSum_round_two_sharp (r + 1) (Nat.succ_pos r)

open Finset tverbergSum_round_bounds in
private theorem sum_Icc_tverbergSum_roundDown_eq_sum_range_round (a b : ℤ) {m K : ℕ} (hK : K ≤ m) :
    ∑ k ∈ Icc 1 K, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![a, b] m k =
      ∑ k ∈ range (m - K), tverbergSum round ![-a, -b] m k := by
  let g (k : ℤ) := tverbergSum round ![-a, -b] m k
  have hneg : (fun i : Fin 2 => -(![a, b] i)) = ![-a, -b] := by
    funext i
    fin_cases i <;> rfl
  have hreflect : ∑ k ∈ Icc 1 K, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![a, b] m k =
      -(∑ k ∈ Icc 1 K, g (-(k : ℤ))) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by rw [tverbergSum_roundDown_eq_neg_round, hneg]
  -- The negative indices -K, …, -1 translate to the last K indices of a period.
  have htail : ∑ k ∈ Icc 1 K, g (-(k : ℤ)) = ∑ i ∈ range K, g ((m - K + i : ℕ) : ℤ) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    calc
      _ = ∑ i ∈ range K, g (-((1 + (K - 1 - i) : ℕ) : ℤ)) := (sum_range_reflect _ _).symm
      _ = _ := by
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        have h := (tverbergSum_periodic (ℓ := 2) le_rfl round (by simp) ![-a, -b] m
          (-((1 + (K - 1 - i) : ℕ) : ℤ)) 0 1).2.symm
        change g (-((1 + (K - 1 - i) : ℕ) : ℤ)) = g (_ + 1 * m) at h
        convert h using 2
        omega
  have hfull : ∑ k ∈ range m, g k = 0 :=
    ((tverbergPartialSum_vanish_and_periodic le_rfl ![-a, -b] m).1 round (by simp)).1
  rw [← Nat.sub_add_cancel hK, sum_range_add] at hfull
  rw [hreflect, htail]
  change -(∑ i ∈ range K, g ((m - K + i : ℕ) : ℤ)) = ∑ k ∈ range (m - K), g k
  omega

/-- **Bounds for two-term tail sums of Tverberg's sum with half-down rounding.** Let
$r^-(x) = \lceil x - 1/2 \rceil$. For integers $a, b$ and natural numbers $m, K$, let
$T(a, b, m, K) = \sum_{k=1}^{K} f^{(r^-)}((a, b), m, k)$, where $f^{(r^-)}$ is Tverberg's sum
with $F = r^-$. Then $-\lfloor m/2 \rfloor \le T(a, b, m, K) \le \lfloor m/2 \rfloor$ for all
such $a, b, m, K$, and the lower bound is attained: for every natural number $r$,
$T(r, r, 2r, r) = -r$.

The paper assumes $m, K \ge 1$ and states attainment as an existence claim; here it is stated
through the witness of the paper's proof, and the claims hold trivially at $m = 0$ or $K = 0$.

Source: Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Prapanpong Pongsriiam,
*Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer
Functions*, INTEGERS 25 (2025), Article A45, Theorem 10. -/
public theorem tverbergTailSum_roundDown_two_bounds :
    (∀ (a b : ℤ) (m K : ℕ),
      -((m / 2 : ℕ) : ℤ) ≤
          ∑ k ∈ Finset.Icc 1 K, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![a, b] m k ∧
        ∑ k ∈ Finset.Icc 1 K, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![a, b] m k ≤
          ((m / 2 : ℕ) : ℤ)) ∧
      ∀ r : ℕ,
        ∑ k ∈ Finset.Icc 1 r, tverbergSum (fun y : ℝ => ⌈y - 1 / 2⌉) ![(r : ℤ), r] (2 * r) k =
          -(r : ℤ) := by
  constructor
  · intro a b m K
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [tverbergSum_two]
    let R := K % m
    have hR : R < m := Nat.mod_lt K hm
    have hper := (((tverbergPartialSum_vanish_and_periodic le_rfl ![a, b] m).2
      (fun y : ℝ => ⌈y - 1 / 2⌉) (by simp)).2 R (K / m)).1
    rw [show R + K / m * m = K by
      simpa only [R, add_comm, mul_comm] using Nat.div_add_mod K m] at hper
    rw [hper, sum_Icc_tverbergSum_roundDown_eq_sum_range_round a b hR.le]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hR).ne'
    rw [hj]
    exact tverbergPartialSum_round_two_bounds.1 (-a) (-b) m j
  · intro r
    rw [sum_Icc_tverbergSum_roundDown_eq_sum_range_round _ _ (by omega),
      show 2 * r - r = r by omega]
    calc
      _ = ∑ k ∈ Finset.range r, tverbergSum round ![(r : ℤ), r] (2 * r) k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hvec (x : ℤ) : ![x, x] = (fun _ : Fin 2 => x) := by
          funext i
          fin_cases i <;> rfl
        simp only [hvec, tverbergSum_round_bounds.tverbergSum_round_neg_const le_rfl r]
      _ = _ := by
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp
        · exact tverbergPartialSum_round_two_sharp r hr

end MetaMathlibExt
