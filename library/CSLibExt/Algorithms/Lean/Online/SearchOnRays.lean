/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.SearchInTwoDirections
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Searching on several rays without knowing how far to go

**Question.** A reward lies on one of $m$ rays that leave the origin, at a distance $d \ge 1$ not
given to the explorer. The explorer visits the rays in cyclic order, going out along a ray and
coming back each time. In the worst case, how much longer than $d$ is its walk?

On the trip $i = 0, 1, 2, \dots$ the explorer goes to the distance $x_i$ on the ray $i \bmod m$ and
comes back. A target at the distance $d$ on the ray $r$ is found on the first trip $i$ with
$i \equiv r \pmod m$ and $x_i \ge d$, after a walk of $2(x_0 + \dots + x_{i-1}) + d$. The strategy
has ratio at most $c$ if every target with $d \ge 1$ is found after a walk of at most $c d$.

* `IsFirstReach`, `HasRatio`: the trip on which a target is found, and the ratio of a strategy;
  the walk is `walkLength` of the search in two directions.
* `geometric`: for $m \ge 1$ and $b > 1$, with the turning points $x_i = b^i$, every target at a
  distance $d \ge 1$ is found after a walk of at most $(1 + 2b^m/(b - 1))\, d$; a target on the ray
  $k \bmod m$ with $b^k < d \le b^{k+m}$ is found on the trip $k + m$ after a walk of
  $2(b^{k+m} - 1)/(b - 1) + d$; and for every $\varepsilon > 0$ some target at a distance $d \ge 1$
  needs a walk of more than $(1 + 2b^m/(b - 1) - \varepsilon)\, d$.
* `best_base`: for $m \ge 2$, the factor $b^m/(b - 1)$ over $b > 1$ is least at $b = m/(m - 1)$,
  where it is $m^m/(m - 1)^{m-1}$; the turning points $x_i = (m/(m - 1))^i$ have ratio at most
  $1 + 2m^m/(m - 1)^{m-1}$.
* `no_ratio_below`: for $m \ge 2$, every strategy that visits the rays in cyclic order, each trip
  going farther than the previous trip on its ray, with $x_i \ge 0$, and every
  $c < 1 + 2m^m/(m - 1)^{m-1}$: some target at a distance $d \ge 1$ is found after a walk of more
  than $c d$, or is never found.

**Reading.** For $m \ge 2$, among the strategies with $x_i \ge 0$ that visit the rays in cyclic
order, each trip going farther than the previous trip on its ray, the least ratio is
$1 + 2m^m/(m - 1)^{m-1}$, attained by the turning points $(m/(m - 1))^i$: $9$ for two rays and
$29/2$ for three (tests).

## References

* S. Gal, *Search Games*, Academic Press, 1980.
* R. A. Baeza-Yates, J. C. Culberson and G. J. E. Rawlins, *Searching in the plane*, Information and
  Computation 106 (1993), 234–252.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.SearchOnRays

open Finset Cslib.Algorithms.Lean.Online.SearchInTwoDirections

/-- **Trip on which a target is found.** For a number $m$ of rays, real $x_0, x_1, \dots$ and $d$,
a ray $r \in \{0, \dots, m - 1\}$ and a trip index $n \ge 0$, the predicate requires
$n \equiv r \pmod m$, $x_n \ge d$ and $x_j < d$ for every $j < n$ with $j \equiv r \pmod m$. For
nonnegative turning distances and $d > 0$, it says that the trip $n$, which goes to the ray
$n \bmod m$, is the first trip to reach the target at the distance $d$ on the ray $r$.

Source: the search on $m$ rays of S. Gal, *Search Games*, Academic Press, 1980; written here for
the trips that visit the rays in cyclic order. -/
def IsFirstReach (m : ℕ) (x : ℕ → ℝ) (r : Fin m) (d : ℝ) (n : ℕ) : Prop :=
  n % m = r.val ∧ d ≤ x n ∧ ∀ j < n, j % m = r.val → x j < d

/-- **Ratio of a strategy on $m$ rays.** For a number $m$ of rays, a real sequence $(x_i)_{i \ge 0}$
and real $c$: for every ray $r$ and every $d \ge 1$ there is a first trip $n$ to reach the target
at the distance $d$ on the ray $r$, and $2(x_0 + \dots + x_{n-1}) + d \le c d$. For nonnegative
turning distances the left side is the distance walked.

Source: the worst-case ratio of R. A. Baeza-Yates, J. C. Culberson and G. J. E. Rawlins,
*Searching in the plane*, Information and Computation 106 (1993), 234–252, with the distance
threshold one. -/
def HasRatio (m : ℕ) (x : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ (r : Fin m) (d : ℝ), 1 ≤ d → ∃ n, IsFirstReach m x r d n ∧ walkLength x d n ≤ c * d

/-! ### Trips on one ray -/

-- The first reach of a target is unique.
private theorem isFirstReach_unique {m : ℕ} {x : ℕ → ℝ} {r : Fin m} {d : ℝ} {i j : ℕ}
    (hi : IsFirstReach m x r d i) (hj : IsFirstReach m x r d j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hj.2.2 i h hi.1) (not_lt.2 hi.2.1)
  · exact h
  · exact absurd (hi.2.2 j h hj.1) (not_lt.2 hj.2.1)

/-! ### Geometric turning points -/

/-- **For m ≥ 1 rays and b > 1, with the turning points x_i = b^i, every target at a distance
d ≥ 1 is found after a walk of at most (1 + 2b^m/(b − 1))d; a target on the ray k mod m at a
distance d with b^k < d ≤ b^(k+m) is found on the trip k + m after a walk of
2(b^(k+m) − 1)/(b − 1) + d; and for every ε > 0 some target at a distance d ≥ 1 needs a walk of more
than (1 + 2b^m/(b − 1) − ε)d.** An explorer makes trips $0, 1, 2, \dots$ from the origin: on the
trip $i$ it goes to the distance $x_i = b^i$ on the ray $i \bmod m$ and comes back. A target at
the distance $d$ on the ray $r$ is found on the first trip $i$ with $i \equiv r \pmod m$ and
$x_i \ge d$, after a walk of $2(x_0 + \dots + x_{i-1}) + d$. Then:

1. every target at a distance $d \ge 1$ on every ray is found after a walk of at most
   $(1 + 2b^m/(b - 1))\, d$;
2. for every $k$ and every $d$ with $b^k < d \le b^{k+m}$, a target at the distance $d$ on the ray
   $k \bmod m$ is found on the trip $k + m$, after a walk of $2(b^{k+m} - 1)/(b - 1) + d$;
3. for every $\varepsilon > 0$ there is a target at a distance $d \ge 1$ on some ray whose walk is
   more than $(1 + 2b^m/(b - 1) - \varepsilon)\, d$.

Source: the geometric strategies of S. Gal, *Search Games*, Academic Press, 1980, and of R. A.
Baeza-Yates, J. C. Culberson and G. J. E. Rawlins, *Searching in the plane*, Information and
Computation 106 (1993), 234–252, in substance; the statement with the threshold $d \ge 1$ is
derived here. -/
theorem geometric {m : ℕ} [NeZero m] {b : ℝ} (hb : 1 < b) :
    HasRatio m (fun t => b ^ t) (1 + 2 * b ^ m / (b - 1)) ∧
      (∀ (k : ℕ) (d : ℝ), b ^ k < d → d ≤ b ^ (k + m) →
        IsFirstReach m (fun t => b ^ t) ⟨k % m, Nat.mod_lt _ (NeZero.pos m)⟩ d (k + m) ∧
          walkLength (fun t => b ^ t) d (k + m) = 2 * (b ^ (k + m) - 1) / (b - 1) + d) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (r : Fin m) (d : ℝ), 1 ≤ d ∧
        ∀ n, IsFirstReach m (fun t => b ^ t) r d n →
          (1 + 2 * b ^ m / (b - 1) - ε) * d < walkLength (fun t => b ^ t) d n := by
  classical
  have hm : 0 < m := NeZero.pos m
  have hb0 : 0 < b - 1 := by linarith
  have hwalk : ∀ d n, walkLength (fun t => b ^ t) d n = 2 * (b ^ n - 1) / (b - 1) + d := by
    intro d n
    rw [walkLength, geom_sum_eq hb.ne' n]
    ring
  have hexact : ∀ (k : ℕ) (d : ℝ), b ^ k < d → d ≤ b ^ (k + m) →
      IsFirstReach m (fun t => b ^ t) ⟨k % m, Nat.mod_lt _ hm⟩ d (k + m) ∧
        walkLength (fun t => b ^ t) d (k + m) = 2 * (b ^ (k + m) - 1) / (b - 1) + d := by
    intro k d hk hd
    refine ⟨⟨by simp [Nat.add_mod_right], hd, fun j hj hjr => ?_⟩, hwalk d _⟩
    have hjk : j ≤ k := Nat.ModEq.le_of_lt_add hjr hj
    exact lt_of_le_of_lt (pow_le_pow_right₀ hb.le hjk) hk
  refine ⟨fun r d hd => ?_, hexact, fun ε hε => ?_⟩
  · -- Every target is reached, and the walk is short.
    have hex : ∃ i, i % m = r.val ∧ d ≤ b ^ i := by
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt d hb
      refine ⟨m * N + r.val, by simp [Nat.add_mod, Nat.mod_eq_of_lt r.isLt], hN.le.trans ?_⟩
      exact pow_le_pow_right₀ hb.le (by nlinarith)
    set i := Nat.find hex with hi
    obtain ⟨hi1, hi2⟩ := Nat.find_spec hex
    have hfirst : IsFirstReach m (fun t => b ^ t) r d i :=
      ⟨hi1, hi2, fun j hj hjr => lt_of_not_ge fun h => Nat.find_min hex hj ⟨hjr, h⟩⟩
    refine ⟨i, hfirst, ?_⟩
    rw [hwalk]
    have hbm : b ^ i ≤ b ^ m * d := by
      rcases Nat.lt_or_ge i m with him | him
      · have h1 : b ^ i ≤ b ^ m := pow_le_pow_right₀ hb.le him.le
        have h2 : b ^ m ≤ b ^ m * d := le_mul_of_one_le_right (by positivity) hd
        linarith
      · have hlt : b ^ (i - m) < d := hfirst.2.2 (i - m) (by omega)
          (by rw [← Nat.add_mod_right, Nat.sub_add_cancel him]; exact hi1)
        rw [show i = m + (i - m) by omega, pow_add]
        exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
    have : 2 * (b ^ i - 1) / (b - 1) ≤ 2 * b ^ m / (b - 1) * d := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hb0]
      linarith
    linarith
  · -- A target just beyond the trip `k` needs nearly the full factor.
    set B := b ^ m with hB
    have hB1 : 1 < B := one_lt_pow₀ hb (NeZero.ne m)
    set η := min (ε * (b - 1) / (4 * B)) (B - 1) with hη
    have hη0 : 0 < η := lt_min (by positivity) (by linarith)
    have hηε : η ≤ ε * (b - 1) / (4 * B) := min_le_left _ _
    have hηB : η ≤ B - 1 := min_le_right _ _
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 / (ε * (b - 1))) hb
    set P := b ^ k with hP
    have hP1 : 1 ≤ P := one_le_pow₀ hb.le
    have hPpos : 0 < P := by linarith
    set d := P * (1 + η) with hd
    have hd1 : 1 ≤ d := by nlinarith
    have hkd : P < d := by nlinarith
    have hdk : d ≤ b ^ (k + m) := by
      rw [pow_add, ← hP, ← hB]
      exact mul_le_mul_of_nonneg_left (by linarith) hPpos.le
    refine ⟨⟨k % m, Nat.mod_lt _ hm⟩, d, hd1, fun n hn => ?_⟩
    obtain ⟨hreach, hwk⟩ := hexact k d hkd hdk
    rw [← isFirstReach_unique hreach hn, hwk, pow_add, ← hP, ← hB]
    -- The three estimates.
    have h1 : 2 * B * P * η / (b - 1) ≤ ε * P / 2 := by
      rw [div_le_iff₀ hb0]
      have := mul_le_mul_of_nonneg_left hηε (by positivity : (0 : ℝ) ≤ 2 * B * P)
      rw [show 2 * B * P * (ε * (b - 1) / (4 * B)) = ε * P / 2 * (b - 1) by
        field_simp; ring] at this
      linarith
    have h2 : 2 / (b - 1) < ε * P / 2 := by
      rw [div_lt_iff₀ hb0]
      have := (div_lt_iff₀ (by positivity : 0 < ε * (b - 1))).1 hk
      nlinarith
    have h3 : 2 * (P * B - 1) / (b - 1) - 2 * B / (b - 1) * (P * (1 + η)) =
        -(2 / (b - 1)) - 2 * B * P * η / (b - 1) := by
      field_simp
      ring
    have h4 : ε * P ≤ ε * (P * (1 + η)) := by nlinarith
    nlinarith

/-! ### The best base -/

-- **Bernoulli's bound for the factor:** `z ^ m ≥ m ^ m / (m - 1) ^ (m - 1) * (z - 1)` for `z ≥ 1`.
private theorem mul_sub_one_le_pow {m : ℕ} (hm : 2 ≤ m) {z : ℝ} (hz : 1 ≤ z) :
    (m : ℝ) ^ m / (m - 1) ^ (m - 1) * (z - 1) ≤ z ^ m := by
  set M : ℝ := (m : ℝ) with hM
  have hM1 : 1 < M := by rw [hM]; exact_mod_cast hm
  have hM0 : 0 < M - 1 := by linarith
  have hbern := one_add_mul_le_pow (a := z * (M - 1) / M - 1)
    (by have : 0 ≤ z * (M - 1) / M := by positivity
        linarith) m
  rw [show 1 + (z * (M - 1) / M - 1) = z * (M - 1) / M by ring, div_pow, mul_pow,
    show 1 + (m : ℝ) * (z * (M - 1) / M - 1) = (M - 1) * (z - 1) by
      rw [← hM]; field_simp; ring] at hbern
  have hpow : (M - 1) ^ m = (M - 1) ^ (m - 1) * (M - 1) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity), hpow] at hbern
  nlinarith [pow_pos hM0 (m - 1), pow_pos (by linarith : (0 : ℝ) < M) m]

/-- **For m ≥ 2 rays, the factor b^m/(b − 1) over b > 1 is least at b = m/(m − 1), where it is
m^m/(m − 1)^(m−1), and the turning points (m/(m − 1))^i have ratio at most
1 + 2m^m/(m − 1)^(m−1).** Let $m \ge 2$. For every real $b > 1$,
$b^m/(b - 1) \ge m^m/(m - 1)^{m-1}$, with equality at $b = m/(m - 1)$. Hence an explorer that
visits the $m$ rays in cyclic order with the turning points $x_i = (m/(m - 1))^i$ finds every
target at a distance $d \ge 1$ after a walk of at most

$$\Bigl(1 + \frac{2m^m}{(m - 1)^{m-1}}\Bigr) d.$$

Source: the optimal geometric strategy of S. Gal, *Search Games*, Academic Press, 1980, and of
R. A. Baeza-Yates, J. C. Culberson and G. J. E. Rawlins, *Searching in the plane*, Information and
Computation 106 (1993), 234–252, in substance; the proof by Bernoulli's inequality is derived
here. -/
theorem best_base {m : ℕ} (hm : 2 ≤ m) :
    (∀ b : ℝ, 1 < b → (m : ℝ) ^ m / (m - 1) ^ (m - 1) ≤ b ^ m / (b - 1)) ∧
      ((m : ℝ) / (m - 1)) ^ m / ((m : ℝ) / (m - 1) - 1) = (m : ℝ) ^ m / (m - 1) ^ (m - 1) ∧
      HasRatio m (fun t => ((m : ℝ) / (m - 1)) ^ t)
        (1 + 2 * (m : ℝ) ^ m / (m - 1) ^ (m - 1)) := by
  have : NeZero m := ⟨by omega⟩
  have hM1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hM0 : (0 : ℝ) < m - 1 := by linarith
  have hpow : ((m : ℝ) - 1) ^ m = ((m : ℝ) - 1) ^ (m - 1) * (m - 1) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have heq : ((m : ℝ) / (m - 1)) ^ m / ((m : ℝ) / (m - 1) - 1) =
      (m : ℝ) ^ m / (m - 1) ^ (m - 1) := by
    rw [show (m : ℝ) / (m - 1) - 1 = 1 / (m - 1) by field_simp; ring, div_pow, hpow]
    field_simp
  refine ⟨fun b hb => ?_, heq, ?_⟩
  · have h := mul_sub_one_le_pow hm hb.le
    rw [le_div_iff₀ (by linarith)]
    exact h
  · have hb : 1 < (m : ℝ) / (m - 1) := by rw [one_lt_div hM0]; linarith
    have h := (geometric (m := m) hb).1
    rwa [mul_div_assoc, heq, ← mul_div_assoc] at h

/-! ### No smaller ratio -/

-- Along one ray the turning distances increase.
private theorem le_of_mod_eq_of_le {m : ℕ} {x : ℕ → ℝ} (hfar : ∀ a, x a < x (a + m)) {j k : ℕ}
    (hjk : j ≤ k) (h : j % m = k % m) : x j ≤ x k := by
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hjk).1 h
  rw [show k = j + m * q by omega]
  clear hq
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.trans (hfar _).le

/-- **For m ≥ 2 rays, every strategy that visits the rays in cyclic order, each trip going farther
than the previous trip on its ray, with turning distances x_i ≥ 0, and every
c < 1 + 2m^m/(m − 1)^(m−1), some target at a distance d ≥ 1 is found after a walk of more than
c d, or is never found.** An explorer makes trips $0, 1, 2, \dots$ from the origin: on the trip $i$
it goes to the distance $x_i \ge 0$ on the ray $i \bmod m$ and comes back, with
$x_i < x_{i+m}$ for every $i$. A target at the distance $d$ on the ray $r$ is found on the first
trip $i$ with $i \equiv r \pmod m$ and $x_i \ge d$, after a walk of $2(x_0 + \dots + x_{i-1}) + d$.
Let $c < 1 + 2m^m/(m - 1)^{m-1}$. Then there are a ray $r$ and a distance $d \ge 1$ such that the
target at the distance $d$ on the ray $r$ is never found, or is found after a walk of more than
$c d$.

Source: the lower bound for cyclic strategies of S. Gal, *Search Games*, Academic Press, 1980, and
of R. A. Baeza-Yates, J. C. Culberson and G. J. E. Rawlins, *Searching in the plane*, Information
and Computation 106 (1993), 234–252, in substance; the proof through the infimum of ratios of
successive positive partial sums is derived here. -/
theorem no_ratio_below {m : ℕ} (hm : 2 ≤ m) (x : ℕ → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hfar : ∀ a, x a < x (a + m)) {c : ℝ}
    (hc : c < 1 + 2 * (m : ℝ) ^ m / (m - 1) ^ (m - 1)) :
    ∃ (r : Fin m) (d : ℝ), 1 ≤ d ∧ ∀ n, IsFirstReach m x r d n → c * d < walkLength x d n := by
  classical
  have hm0 : 0 < m := by omega
  by_contra hne
  have H : HasRatio m x c := by
    intro r d hd
    by_contra h
    exact hne ⟨r, d, hd, fun i hi => lt_of_not_ge fun hw => h ⟨i, hi, hw⟩⟩
  set A : ℝ := (m : ℝ) ^ m / (m - 1) ^ (m - 1) with hA
  set a : ℝ := (c - 1) / 2 with ha
  have haA : a < A := by
    rw [ha, hA]
    rw [mul_div_assoc] at hc
    linarith
  set S : ℕ → ℝ := fun n => ∑ j ∈ range n, x j with hS
  -- The walk before the next trip on the ray of a trip `k` with `x k ≥ 1`.
  have hkey : ∀ k, 1 ≤ x k → S (k + m) ≤ a * x k := by
    intro k hk1
    have hall : ∀ t : ℝ, 0 < t → 2 * S (k + m) ≤ (c - 1) * (x k + t) := by
      intro t ht
      obtain ⟨n, hn, hw⟩ := H ⟨k % m, Nat.mod_lt _ hm0⟩ (x k + t) (by linarith)
      have hnk : k < n := by
        by_contra hle
        push Not at hle
        have := le_of_mod_eq_of_le hfar hle (by simpa using hn.1)
        linarith [hn.2.1]
      have hmod : k % m = n % m := by simpa using hn.1.symm
      have hkm : k + m ≤ n := Nat.ModEq.add_le_of_lt hmod hnk
      have hsub : S (k + m) ≤ ∑ j ∈ range n, x j :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hkm) fun j _ _ => hx j
      simp only [walkLength] at hw
      nlinarith
    rw [ha]
    rcases le_or_gt (c - 1) 0 with hc1 | hc1
    · have := hall 1 one_pos
      nlinarith
    · have : 2 * S (k + m) ≤ (c - 1) * x k := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have := hall (ε / (c - 1)) (div_pos hε hc1)
        rw [mul_add, mul_div_cancel₀ _ hc1.ne'] at this
        exact this
      linarith
  -- From some trip on, every turning distance is at least `1`.
  choose n0 hn0 using fun r : Fin m => H r 1 le_rfl
  set K := univ.sup n0 with hK
  have hge : ∀ k, K ≤ k → 1 ≤ x k := by
    intro k hk
    set r : Fin m := ⟨k % m, Nat.mod_lt _ hm0⟩
    have hle : n0 r ≤ k := (le_sup (mem_univ r)).trans hk
    have hmod : n0 r % m = k % m := (hn0 r).1.1
    exact (hn0 r).1.2.1.trans (le_of_mod_eq_of_le hfar hle hmod)
  -- The walks `T i` from the trip `K + 1` on.
  set T : ℕ → ℝ := fun i => S (K + 1 + i) with hT
  have hTstep : ∀ i, T (i + 1) = T i + x (K + 1 + i) := by
    intro i
    simp only [hT, hS, ← add_assoc, sum_range_succ]
  have hx1 : ∀ i, 1 ≤ x (K + 1 + i) := fun i => hge _ (by omega)
  have hTpos : ∀ i, 0 < T i := by
    intro i
    have h : x K ≤ T i := by
      simp only [hT, hS]
      exact single_le_sum (fun j _ => hx j) (mem_range.2 (by omega))
    linarith [hge K le_rfl]
  have hrec : ∀ i, T (i + m) ≤ a * x (K + 1 + i) := by
    intro i
    have := hkey (K + 1 + i) (hx1 i)
    simpa [hT, add_assoc] using this
  have ha0 : 0 < a := by
    have h1 := hrec 0
    have h2 := hTpos m
    simp only [zero_add] at h1
    by_contra h
    push Not at h
    nlinarith [hx1 0]
  -- The infimum `μ` of ratios of successive positive partial sums.
  set ρ : ℕ → ℝ := fun i => T (i + 1) / T i with hρ
  have hρ1 : ∀ i, 1 ≤ ρ i := by
    intro i
    rw [hρ, le_div_iff₀ (hTpos i), one_mul, hTstep]
    linarith [hx (K + 1 + i)]
  have hbdd : BddBelow (Set.range ρ) := ⟨1, by rintro _ ⟨i, rfl⟩; exact hρ1 i⟩
  set μ := ⨅ i, ρ i with hμ
  have hμρ : ∀ i, μ ≤ ρ i := fun i => ciInf_le hbdd i
  have hμ1 : 1 ≤ μ := le_ciInf hρ1
  have hgrow : ∀ i j, μ ^ j * T i ≤ T (i + j) := by
    intro i j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : μ * T (i + j) ≤ T (i + j + 1) := by
        have := hμρ (i + j)
        rw [hρ, le_div_iff₀ (hTpos _)] at this
        exact this
      rw [pow_succ, ← add_assoc]
      nlinarith [hTpos (i + j), hTpos i]
  -- Every ratio is at least `a / (a - μ ^ (m - 1))`, hence so is `μ`.
  have hbound : ∀ i, μ ^ (m - 1) * T (i + 1) ≤ a * (T (i + 1) - T i) := by
    intro i
    have h1 := hgrow (i + 1) (m - 1)
    rw [show i + 1 + (m - 1) = i + m by omega] at h1
    have h2 := hrec i
    have h3 := hTstep i
    nlinarith
  have hlt : μ ^ (m - 1) < a := by
    have h := hbound 0
    have h0 := hTpos 0
    have h1 := hTpos 1
    nlinarith
  have hρlow : ∀ i, a / (a - μ ^ (m - 1)) ≤ ρ i := by
    intro i
    rw [hρ, div_le_div_iff₀ (by linarith) (hTpos i)]
    nlinarith [hbound i]
  have hμlow : a / (a - μ ^ (m - 1)) ≤ μ := le_ciInf hρlow
  rw [div_le_iff₀ (by linarith)] at hμlow
  have hμm : μ ^ m = μ * μ ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  -- Bernoulli's bound contradicts `μ ^ m ≤ a (μ - 1)`.
  have hB := mul_sub_one_le_pow hm hμ1
  rw [← hA] at hB
  have : (A - a) * (μ - 1) ≤ 0 := by nlinarith
  have hμeq : μ = 1 := by
    by_contra h
    have : 0 < μ - 1 := by
      rcases hμ1.lt_or_eq with h' | h'
      · linarith
      · exact absurd h'.symm h
    nlinarith
  rw [hμeq, one_pow] at hμlow
  linarith

end Cslib.Algorithms.Lean.Online.SearchOnRays
