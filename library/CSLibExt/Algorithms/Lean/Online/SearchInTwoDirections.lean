/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Searching in two directions without knowing how far to go

A reward lies to the left or to the right of the origin, at an unknown distance $d \ge 1$. An
explorer goes one way, comes back, goes the other way, and so on. In the worst case, how much longer
than $d$ is its walk?

On the trip $i = 0, 1, 2, \dots$ the explorer goes to the distance $x_i$ on the side $i \bmod 2$ and
comes back. A target at the distance $d$ on the side $s$ is found on the first trip $i$ with
$i \equiv s \pmod 2$ and $x_i \ge d$, after a walk of $2(x_0 + \dots + x_{i-1}) + d$. The strategy
has ratio at most $c$ if every target with $d \ge 1$ is found after a walk of at most $c d$.

* `IsFirstReach`: the trip on which a target is found.
* `walkLength`: the walk until a target is found.
* `HasRatio`: every target at a distance $d \ge 1$ on either side is found after a walk of at most
  $c d$.
* `sideOf`: the side $k \bmod 2$ of the trip $k$.
* `doubling`: with the turning points $x_i = 2^i$ every target at a distance $d \ge 1$ is found
  after a walk of at most $9d$; a target on the side of the trip $k$ with $2^k < d \le 2^{k+2}$ is
  found on the trip $k + 2$ after a walk of $2^{k+3} - 2 + d$, and for every $\varepsilon > 0$
  some target at a distance $d \ge 1$ needs a walk of more than $(9 - \varepsilon) d$.
* `no_ratio_below_nine`: for every sequence of turning points $x_i \ge 0$ and every $c < 9$, some
  target at a distance $d \ge 1$ is found after a walk of more than $c d$, or never.
* `known_distance`: for a known distance $d > 0$ and an unknown side, the turning points $x_i = d$
  find the two possible targets after walks of $d$ and $3d$, and for every sequence of turning
  points $x_i \ge 0$ one of the two targets needs a walk of at least $3d$, or is never found. The
  formulas hold for every real $d$; only $d > 0$ is read as a distance.

**Reading.** No sequence of nonnegative turning distances guarantees a smaller factor than doubling
the distance at every turn. With the side unknown in both problems, the optimal worst-case factor is
$3$ when the positive distance is known and $9$ when only the lower bound $d \ge 1$ is known: not
knowing the distance multiplies the optimal guarantee by $3$.

Nothing is claimed for random strategies, more than two directions, targets with a known law or
rewards that can be missed.

## References

* A. Beck and D. J. Newman, *Yet more on the linear search problem*, Israel Journal of Mathematics
  8 (1970), 419–429 (not read; unverified).
* R. A. Baeza-Yates, J. C. Culberson and G. J. E. Rawlins, *Searching in the plane*, Information and
  Computation 106 (1993), 234–252 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.SearchInTwoDirections

open Finset

/-- **Trip on which a target is found.** For real $x_0,x_1,\dots$ and $d$, a side $s$ in $\{0,1\}$
and a trip index $i \ge 0$, the predicate requires $i \equiv s \pmod 2$, $x_i \ge d$ and $x_j < d$
for every $j<i$ on that side. For nonnegative turning distances and $d>0$, this is the first trip to
reach the target on side $s$.

Source: First encounter in the classical line-search model; see A. Beck and D. J. Newman, *Yet more
on the linear search problem*, Israel Journal of Mathematics 8 (1970), 419–429 (not read;
unverified). The parity predicate is notation here. -/
def IsFirstReach (x : ℕ → ℝ) (s : Fin 2) (d : ℝ) (n : ℕ) : Prop :=
  n % 2 = s.val ∧ d ≤ x n ∧ ∀ j < n, j % 2 = s.val → x j < d

/-- **Walk until a target is found.** For real $x_0,x_1,\dots$ and $d$ and trip index $i \ge 0$, the
sum below is empty for $i=0$. For nonnegative turning distances and a target at $d>0$ first reached
on trip $i$, the formula gives the distance walked:

$$2(x_0 + x_1 + \dots + x_{i-1}) + d.$$

Source: The line-search cost of completed excursions plus the final outward distance; see R. A.
Baeza-Yates, J. C. Culberson and G. J. E. Rawlins, *Searching in the plane*, Information and
Computation 106 (1993), 234–252 (not read; unverified). -/
def walkLength (x : ℕ → ℝ) (d : ℝ) (n : ℕ) : ℝ := 2 * ∑ j ∈ range n, x j + d

/-- **Ratio of a search strategy.** For a real sequence $(x_i)_{i\ge0}$ and real $c$, for every side
$s\in\{0,1\}$ and every $d\ge1$ there must be a first index $i$ with $i\equiv s\pmod 2$ and $x_i\ge
d$, and it must satisfy $2\sum_{j<i} x_j+d\le cd$. For nonnegative $x_i$ the left side is the walk
to the target on alternating trips from the origin.

Source: Worst-case search cost relative to target distance, as in R. A. Baeza-Yates, J. C. Culberson
and G. J. E. Rawlins, *Searching in the plane*, Information and Computation 106 (1993), 234–252 (not
read; unverified). The distance threshold here is one. -/
def HasRatio (x : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ (s : Fin 2) (d : ℝ), 1 ≤ d → ∃ n, IsFirstReach x s d n ∧ walkLength x d n ≤ c * d

/-! ### Doubling -/

/-- **Side of a trip.** The trip $k$ goes to the side $k \bmod 2$, one of the two sides $0$ and $1$.

Source: introduced here. -/
def sideOf (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt k two_pos⟩

-- The sum of the first `i` powers of two.
private theorem sum_two_pow (i : ℕ) : ∑ j ∈ range i, (2 : ℝ) ^ j = 2 ^ i - 1 := by
  have h := geom_sum_mul (2 : ℝ) i
  rwa [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at h

-- The first reach of a target is unique.
private theorem isFirstReach_unique {x : ℕ → ℝ} {s : Fin 2} {d : ℝ} {i j : ℕ}
    (hi : IsFirstReach x s d i) (hj : IsFirstReach x s d j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hj.2.2 i h hi.1) (not_lt.2 hi.2.1)
  · exact h
  · exact absurd (hi.2.2 j h hj.1) (not_lt.2 hj.2.1)

-- For doubling, every target at a distance `d ≥ 1` has a first reach.
private theorem exists_doubling_reach (s : Fin 2) (d : ℝ) :
    ∃ i, i % 2 = s.val ∧ d ≤ (2 : ℝ) ^ i := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 * n + s.val, by omega, hn.le.trans ?_⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **With the turning points $x_i = 2^i$, every target at a distance $d \ge 1$ on either side is
found after a walk of at most $9d$; a target on the side $k \bmod 2$ at a distance $d$ with
$2^k < d \le 2^{k+2}$ is found on the trip $k + 2$ after a walk of $2^{k+3} - 2 + d$; and for every
$\varepsilon > 0$ some target at a distance $d \ge 1$ needs a walk of more than
$(9 - \varepsilon) d$.** An explorer makes trips $0, 1, 2, \dots$ from the origin of a line: on the
trip $i$ it goes to the distance $x_i$ on the side $i \bmod 2$ (the sides are $0$ and $1$) and comes
back. A target at a distance $d$ on a side $s$ is found on the first trip $i$ with
$i \equiv s \pmod 2$ and $x_i \ge d$, after a walk of $2(x_0 + \dots + x_{i-1}) + d$. Let
$x_i = 2^i$. Then:

1. every target at a distance $d \ge 1$ on either side is found after a walk of at most $9d$;
2. for every $k$ and every $d$ with $2^k < d \le 2^{k+2}$, a target at the distance $d$ on the side
   $k \bmod 2$ is found on the trip $k + 2$, after a walk of $2^{k+3} - 2 + d$;
3. for every $\varepsilon > 0$ there is a target at a distance $d \ge 1$ on one side whose walk is
   more than $(9 - \varepsilon) d$.

Source: Items 1 and 3 are the known worst-case factor $9$ of doubling: A. Beck and D. J. Newman,
*Yet more on the linear search problem*, Israel Journal of Mathematics 8 (1970), 419–429 (not read;
unverified); R. A. Baeza-Yates, J. C. Culberson and G. J. E. Rawlins, *Searching in the plane*,
Information and Computation 106 (1993), 234–252 (not read; unverified). Item 2 writes the usual
excursion cost explicitly for the trip numbering starting at zero. -/
theorem doubling :
    HasRatio (fun t => (2 : ℝ) ^ t) 9 ∧
      (∀ (k : ℕ) (d : ℝ), 2 ^ k < d → d ≤ 2 ^ (k + 2) →
        IsFirstReach (fun t => (2 : ℝ) ^ t) (sideOf k) d (k + 2) ∧
          walkLength (fun t => (2 : ℝ) ^ t) d (k + 2) = 2 ^ (k + 3) - 2 + d) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (s : Fin 2) (d : ℝ), 1 ≤ d ∧
        ∀ n, IsFirstReach (fun t => (2 : ℝ) ^ t) s d n →
          (9 - ε) * d < walkLength (fun t => (2 : ℝ) ^ t) d n := by
  classical
  have hwalk : ∀ d i, walkLength (fun t => (2 : ℝ) ^ t) d i = 2 ^ (i + 1) - 2 + d := by
    intro d i
    simp only [walkLength, sum_two_pow, pow_succ]
    ring
  have hexact : ∀ (k : ℕ) (d : ℝ), 2 ^ k < d → d ≤ 2 ^ (k + 2) →
      IsFirstReach (fun t => (2 : ℝ) ^ t) (sideOf k) d (k + 2) ∧
        walkLength (fun t => (2 : ℝ) ^ t) d (k + 2) = 2 ^ (k + 3) - 2 + d := by
    intro k d hk hd
    refine ⟨⟨by simp [sideOf], hd, fun j hj hjs => ?_⟩, by rw [hwalk]⟩
    have hjk : j ≤ k := by simp [sideOf] at hjs; omega
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) hjk) hk
  refine ⟨fun s d hd => ?_, hexact, fun ε hε => ?_⟩
  · have hex := exists_doubling_reach s d
    set i := Nat.find hex with hi
    obtain ⟨hi1, hi2⟩ := Nat.find_spec hex
    have hfirst : IsFirstReach (fun t => (2 : ℝ) ^ t) s d i :=
      ⟨hi1, hi2, fun j hj hjs => lt_of_not_ge fun h => Nat.find_min hex hj ⟨hjs, h⟩⟩
    refine ⟨i, hfirst, ?_⟩
    rw [hwalk]
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · have : (2 : ℝ) ^ (i + 1) ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    · have hlt := hfirst.2.2 (i - 2) (by omega) (by omega)
      have heq : (2 : ℝ) ^ (i + 1) = 8 * 2 ^ (i - 2) := by
        rw [show i + 1 = (i - 2) + 3 by omega, pow_add]
        norm_num
        ring
      simp only at hlt
      rw [heq]
      linarith
  · set e := min ε 1 with he
    have he0 : 0 < e := lt_min hε one_pos
    have he1 : e ≤ 1 := min_le_right _ _
    have heε : e ≤ ε := min_le_left _ _
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 / e) (by norm_num : (1 : ℝ) < 2)
    set d := (2 : ℝ) ^ k * (1 + e / 16) with hd
    have hpos : (0 : ℝ) < 2 ^ k := by positivity
    have h1 : (2 : ℝ) ^ k < d := by rw [hd]; nlinarith
    have h2 : d ≤ 2 ^ (k + 2) := by
      rw [hd, pow_add]
      nlinarith
    obtain ⟨hfr, hw⟩ := hexact k d h1 h2
    refine ⟨sideOf k, d, le_trans (one_le_pow₀ (by norm_num)) h1.le, fun i hi => ?_⟩
    rw [isFirstReach_unique hi hfr, hw]
    have h8 : (2 : ℝ) ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
    rw [h8]
    have hk' : 4 < 2 ^ k * e := by
      have := (div_lt_iff₀ he0).1 hk
      linarith
    rw [hd]
    nlinarith

/-! ### No strategy has a ratio below nine -/

-- A trip that goes at least to distance `1` and further than every earlier trip on its side.
private def Useful (x : ℕ → ℝ) (j : ℕ) : Prop :=
  1 ≤ x j ∧ ∀ l < j, l % 2 = j % 2 → x l < x j

-- A strategy of finite ratio goes arbitrarily far on each side.
private theorem exists_reach {x : ℕ → ℝ} {c : ℝ} (H : HasRatio x c) (s : ℕ) (hs : s < 2)
    (D : ℝ) : ∃ i, i % 2 = s ∧ D ≤ x i := by
  obtain ⟨i, hi, -⟩ := H ⟨s, hs⟩ (max D 1) (le_max_right _ _)
  exact ⟨i, hi.1, (le_max_left _ _).trans hi.2.1⟩

-- A strategy of finite ratio has useful trips on each side after every trip.
private theorem exists_useful {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {c : ℝ} (H : HasRatio x c)
    (s : ℕ) (hs : s < 2) (n : ℕ) : ∃ j, n ≤ j ∧ j % 2 = s ∧ Useful x j := by
  classical
  set D := 1 + ∑ l ∈ range n, x l with hD
  have hex := exists_reach H s hs D
  set j := Nat.find hex
  obtain ⟨hj1, hj2⟩ := Nat.find_spec hex
  have hsum : 0 ≤ ∑ l ∈ range n, x l := sum_nonneg fun l _ => hx l
  refine ⟨j, ?_, hj1, ⟨by linarith, fun l hl hls => ?_⟩⟩
  · by_contra h
    have : x j ≤ ∑ l ∈ range n, x l :=
      single_le_sum (f := x) (fun l _ => hx l) (mem_range.2 (by omega))
    linarith
  · exact lt_of_lt_of_le (lt_of_not_ge fun h => Nat.find_min hex hl ⟨by omega, h⟩) hj2

-- After a useful trip, the first trip of the same side that goes further is useful.
private theorem exists_useful_of_exceed {x : ℕ → ℝ} {e l : ℕ} (he : Useful x e) (hl : e < l)
    (hls : l % 2 = e % 2) (hlt : x e < x l) :
    ∃ l', e < l' ∧ l' ≤ l ∧ l' % 2 = e % 2 ∧ Useful x l' ∧
      ∀ l'', e < l'' → l'' < l' → l'' % 2 = e % 2 → x l'' ≤ x e := by
  classical
  have hex : ∃ l', e < l' ∧ l' % 2 = e % 2 ∧ x e < x l' := ⟨l, hl, hls, hlt⟩
  set l' := Nat.find hex
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  have hmin : ∀ l'', e < l'' → l'' < l' → l'' % 2 = e % 2 → x l'' ≤ x e :=
    fun l'' h1' h2' h3' => le_of_not_gt fun h => Nat.find_min hex h2' ⟨h1', h3', h⟩
  refine ⟨l', h1, Nat.find_min' hex ⟨hl, hls, hlt⟩, h2, ⟨by linarith [he.1], fun m hm hms => ?_⟩,
    hmin⟩
  rcases lt_trichotomy m e with h | h | h
  · exact (he.2 m h (by omega)).trans h3
  · rw [h]; exact h3
  · exact lt_of_le_of_lt (hmin m h hm (by omega)) h3

-- The end of a block: a useful trip followed by a useful trip on the other side, with no trip of
-- its own side going further in between.
private def BlockEnd (x : ℕ → ℝ) (e : ℕ) : Prop :=
  Useful x e ∧ ∃ v, e < v ∧ Useful x v ∧ v % 2 ≠ e % 2 ∧
    ∀ l, e < l → l ≤ v → l % 2 = e % 2 → x l ≤ x e

-- The next block end: it lies after `e`, and no trip of the side of `e` up to it goes further.
private theorem exists_next_blockEnd {x : ℕ → ℝ} {c : ℝ} (H : HasRatio x c)
    {e : ℕ} (he : BlockEnd x e) :
    ∃ f, e < f ∧ BlockEnd x f ∧ ∀ j ≤ f, j % 2 = e % 2 → x j ≤ x e := by
  classical
  obtain ⟨heu, v, hev, hvu, hvs, hvle⟩ := he
  -- the first trip after `e` on its side that goes further
  obtain ⟨i, hi1, hi2⟩ := exists_reach H (e % 2) (Nat.mod_lt _ two_pos) (x e + 1)
  have hexJ : ∃ j, e < j ∧ j % 2 = e % 2 ∧ x e < x j := by
    refine ⟨i, ?_, hi1, by linarith⟩
    by_contra h
    rcases (show i < e ∨ i = e by omega) with h' | h'
    · linarith [heu.2 i h' hi1]
    · rw [h'] at hi2; linarith
  set J := Nat.find hexJ
  obtain ⟨hJ1, hJ2, hJ3⟩ := Nat.find_spec hexJ
  have hJmin : ∀ l, e < l → l < J → l % 2 = e % 2 → x l ≤ x e :=
    fun l h1 h2 h3 => le_of_not_gt fun h => Nat.find_min hexJ h2 ⟨h1, h3, h⟩
  have hvJ : v < J := by
    by_contra h
    linarith [hvle J hJ1 (by omega) hJ2]
  -- the last useful trip before `J`
  set f := Nat.findGreatest (Useful x) (J - 1)
  have hvf : v ≤ f := Nat.le_findGreatest (by omega) hvu
  have hfu : Useful x f := Nat.findGreatest_spec (P := Useful x) (by omega) hvu
  have hfJ : f < J := lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
  have hdom : ∀ j ≤ f, j % 2 = e % 2 → x j ≤ x e := by
    intro j hj hjs
    rcases lt_trichotomy j e with h | h | h
    · exact (heu.2 j h hjs).le
    · rw [h]
    · exact hJmin j h (by omega) hjs
  have hfs : f % 2 ≠ e % 2 := by
    intro h
    linarith [hdom f le_rfl h, hfu.2 e (by omega) h.symm]
  refine ⟨f, by omega, ⟨hfu, J, hfJ, ?_, by omega, fun l hl1 hl2 hls => ?_⟩, hdom⟩
  · obtain ⟨J', hJ'1, hJ'2, hJ'3, hJ'u, -⟩ := exists_useful_of_exceed heu hJ1 hJ2 hJ3
    have : J' = J := le_antisymm hJ'2 (Nat.find_min' hexJ ⟨hJ'1, hJ'3, by
      by_contra h
      exact absurd hJ'u.2 (by
        push Not
        refine ⟨e, hJ'1, hJ'3.symm, by linarith⟩)⟩)
    rw [← this]; exact hJ'u
  · have hlJ : l < J := by
      rcases (show l < J ∨ l = J by omega) with h | h
      · exact h
      · exfalso; rw [h] at hls; omega
    by_contra hgt
    obtain ⟨l', hl'1, hl'2, hl'3, hl'u, -⟩ :=
      exists_useful_of_exceed hfu hl1 hls (lt_of_not_ge hgt)
    have := Nat.findGreatest_is_greatest (P := Useful x) (n := J - 1) (k := l')
      (by omega) (by omega)
    exact this hl'u

-- A strategy of finite ratio has a block end.
private theorem exists_blockEnd {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {c : ℝ} (H : HasRatio x c) :
    ∃ e, BlockEnd x e := by
  classical
  obtain ⟨u, -, hu0, huu⟩ := exists_useful hx H 0 two_pos 0
  obtain ⟨v, hv1, hv0, hvu⟩ := exists_useful hx H 1 one_lt_two (u + 1)
  set P : ℕ → Prop := fun j => Useful x j ∧ j % 2 = 0
  set e := Nat.findGreatest P (v - 1)
  have hue : u ≤ e := Nat.le_findGreatest (by omega) ⟨huu, hu0⟩
  obtain ⟨heu, he0⟩ : P e := Nat.findGreatest_spec (P := P) (by omega) ⟨huu, hu0⟩
  have hev : e < v := lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
  refine ⟨e, heu, v, hev, hvu, by omega, fun l hl1 hl2 hls => ?_⟩
  by_contra hgt
  obtain ⟨l', hl'1, hl'2, hl'3, hl'u, -⟩ := exists_useful_of_exceed heu hl1 hls (lt_of_not_ge hgt)
  have hlv : l' < v := by
    rcases (show l' < v ∨ l' = v by omega) with h | h
    · exact h
    · exfalso; rw [h] at hl'3; omega
  exact Nat.findGreatest_is_greatest (P := P) (n := v - 1) (k := l') (by omega) (by omega)
    ⟨hl'u, by omega⟩

-- The partial sums along a recursion `W (k + 2) ≤ m (W (k + 1) - W k)` with `0 < m < 4` cannot
-- stay positive.
private theorem not_pos_of_recursion {W : ℕ → ℝ} {m : ℝ} (hpos : ∀ k, 0 < W k)
    (hm4 : m < 4) (hm0 : 0 < m) (hrec : ∀ k, W (k + 2) ≤ m * (W (k + 1) - W k)) : False := by
  set δ := m * (4 - m) / 16 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; nlinarith
  have hP : ∀ n : ℕ, W (n + 2) ≤ (m - n * δ) * W (n + 1) := by
    intro n
    induction n with
    | zero =>
      have := hrec 0
      have := hpos 0
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      nlinarith
    | succ n ih =>
      set a := m - n * δ with ha
      have h1 := hpos (n + 1)
      have h2 := hpos (n + 2)
      have hapos : 0 < a := by
        by_contra h
        nlinarith
      have hale : a ≤ m := by rw [ha]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h3 := hrec (n + 1)
      have hkey : 0 ≤ a * ((a - δ) * W (n + 2) - W (n + 1 + 2)) := by
        have hq : 0 ≤ a ^ 2 - (δ + m) * a + m := by rw [hδ]; nlinarith [sq_nonneg (a - m / 2)]
        have : (a ^ 2 - (δ + m) * a + m) * W (n + 2) ≤
            a * ((a - δ) * W (n + 2) - W (n + 1 + 2)) := by
          nlinarith [mul_le_mul_of_nonneg_left ih hm0.le]
        nlinarith [mul_nonneg hq h2.le]
      have : W (n + 1 + 2) ≤ (a - δ) * W (n + 2) := by
        by_contra h
        nlinarith
      push_cast
      rw [show m - (n + 1) * δ = a - δ by rw [ha]; ring]
      exact this
  obtain ⟨n, hn⟩ := exists_nat_ge (m / δ)
  have h := hP n
  have hn' : m - n * δ ≤ 0 := by
    have := (div_le_iff₀ hδ0).1 hn
    linarith
  nlinarith [hpos (n + 1), hpos (n + 2)]

/-- **For every sequence of turning points $x_i \ge 0$ and every $c < 9$, some target at a distance
$d \ge 1$ on one side is found after a walk of more than $c d$, or is never found.** An explorer
makes trips $0, 1, 2, \dots$ from the origin of a line: on the trip $i$ it goes to the distance
$x_i$ on the side $i \bmod 2$ (the sides are $0$ and $1$) and comes back. A target at a distance $d$
on a side $s$ is found on the first trip $i$ with $i \equiv s \pmod 2$ and $x_i \ge d$, after a walk
of $2(x_0 + \dots + x_{i-1}) + d$. Let $x_i \ge 0$ for every $i$ and $c < 9$. Then there are a side
$s$ and a distance $d \ge 1$ such that the target at the distance $d$ on the side $s$ is never
found, or is found after a walk of more than $c d$.

Source: it is the known lower bound $9$ for the search on a line: A. Beck and D. J. Newman, *Yet
more on the linear search problem*, Israel Journal of Mathematics 8 (1970), 419–429 (not read;
unverified); R. A. Baeza-Yates, J. C. Culberson and G. J. E. Rawlins, *Searching in the plane*,
Information and Computation 106 (1993), 234–252 (not read; unverified). -/
theorem no_ratio_below_nine (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) {c : ℝ} (hc : c < 9) :
    ∃ (s : Fin 2) (d : ℝ), 1 ≤ d ∧ ∀ n, IsFirstReach x s d n → c * d < walkLength x d n := by
  by_contra hne
  have H : HasRatio x c := by
    intro s d hd
    by_contra h
    exact hne ⟨s, d, hd, fun i hi => lt_of_not_ge fun hw => h ⟨i, hi, hw⟩⟩
  have hstep : ∀ e, ∃ f, BlockEnd x e →
      e < f ∧ BlockEnd x f ∧ ∀ j ≤ f, j % 2 = e % 2 → x j ≤ x e := by
    intro e
    by_cases he : BlockEnd x e
    · obtain ⟨f, hf⟩ := exists_next_blockEnd H he
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose next hnext using hstep
  obtain ⟨e₀, he₀⟩ := exists_blockEnd hx H
  set e : ℕ → ℕ := fun k => next^[k] e₀ with hedef
  have heBE : ∀ k, BlockEnd x (e k) := by
    intro k
    induction k with
    | zero => exact he₀
    | succ k ih =>
      rw [hedef]
      simp only [Function.iterate_succ_apply']
      exact (hnext _ ih).2.1
  have hesucc : ∀ k, e (k + 1) = next (e k) := fun k => by
    simp only [hedef, Function.iterate_succ_apply']
  set W : ℕ → ℝ := fun k => ∑ j ∈ range (e k + 1), x j with hW
  set m := (c - 1) / 2 with hm
  -- the walk before the trip that goes beyond a block end
  have hkey : ∀ k, W (k + 1) ≤ m * x (e k) := by
    intro k
    obtain ⟨hlt, -, hdom⟩ := hnext _ (heBE k)
    rw [← hesucc] at hlt hdom
    have hone : 1 ≤ x (e k) := (heBE k).1.1
    have hall : ∀ t : ℝ, 0 < t → 2 * W (k + 1) ≤ (c - 1) * (x (e k) + t) := by
      intro t ht
      obtain ⟨i, hi, hw⟩ := H (sideOf (e k)) (x (e k) + t) (by linarith)
      have hi_gt : e (k + 1) < i := by
        by_contra h
        have := hdom i (by omega) (by simpa [sideOf] using hi.1)
        linarith [hi.2.1]
      have hsub : W (k + 1) ≤ ∑ j ∈ range i, x j :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ => hx j
      simp only [walkLength] at hw
      nlinarith
    rw [hm]
    rcases le_or_gt (c - 1) 0 with hc1 | hc1
    · have := hall 1 one_pos
      nlinarith
    · have : 2 * W (k + 1) ≤ (c - 1) * x (e k) := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have := hall (ε / (c - 1)) (div_pos hε hc1)
        rw [mul_add, mul_div_cancel₀ _ hc1.ne'] at this
        exact this
      linarith
  have hgrow : ∀ k, W k + x (e (k + 1)) ≤ W (k + 1) := by
    intro k
    have hlt := (hnext _ (heBE k)).1
    rw [← hesucc] at hlt
    simp only [hW]
    rw [sum_range_succ _ (e (k + 1))]
    have := sum_le_sum_of_subset_of_nonneg (f := x)
      (range_subset_range.2 (show e k + 1 ≤ e (k + 1) by omega)) fun j _ _ => hx j
    linarith
  have hpos : ∀ k, 0 < W k := by
    intro k
    have hone : 1 ≤ x (e k) := (heBE k).1.1
    have : x (e k) ≤ W k := by
      simp only [hW]
      rw [sum_range_succ]
      linarith [sum_nonneg (s := range (e k)) fun j _ => hx j]
    linarith
  have hm0 : 0 < m := by
    have h1 := hkey 0
    have h2 := hpos 1
    have : 1 ≤ x (e 0) := (heBE 0).1.1
    by_contra h
    nlinarith
  refine not_pos_of_recursion hpos (by rw [hm]; linarith) hm0 fun k => ?_
  have h1 := hkey (k + 1)
  have h2 := hgrow k
  nlinarith

/-! ### A known distance -/

/-- **For a known distance $d > 0$ and an unknown side, going to $d$ on one side and then on the
other finds the two possible targets after walks of $d$ and $3d$, and for every sequence of turning
points $x_i \ge 0$ one of the two targets is found after a walk of at least $3d$, or is never
found.** An explorer makes trips $0, 1, 2, \dots$ from the origin of a line: on the trip $i$ it goes
to the distance $x_i$ on the side $i \bmod 2$ (the sides are $0$ and $1$) and comes back. A target
at a distance $d$ on a side $s$ is found on the first trip $i$ with $i \equiv s \pmod 2$ and
$x_i \ge d$, after a walk of $2(x_0 + \dots + x_{i-1}) + d$. Let $d$ be a real number; only $d > 0$
is read as a distance, and the statements below hold for every real $d$. Then:

1. with $x_i = d$ for every $i$, the target at the distance $d$ on the side $0$ is found on the trip
   $0$ after a walk of $d$;
2. with $x_i = d$ for every $i$, the target at the distance $d$ on the side $1$ is found on the trip
   $1$ after a walk of $3d$;
3. for every sequence of turning points $x_i \ge 0$ there is a side $s$ such that the target at the
   distance $d$ on the side $s$ is never found, or is found after a walk of at least $3d$.

So for $d > 0$ the best worst-case factor is $3$.

Source: Items 1–3 for positive distance are the elementary known-distance benchmark for two
directions in the search model of R. A. Baeza-Yates, J. C. Culberson and G. J. E. Rawlins,
*Searching in the plane*, Information and Computation 106 (1993), 234–252 (not read; unverified).
Derived here: the algebraic extension to all real $d$. -/
theorem known_distance (d : ℝ) :
    (IsFirstReach (fun _ => d) (sideOf 0) d 0 ∧ walkLength (fun _ => d) d 0 = d) ∧
      (IsFirstReach (fun _ => d) (sideOf 1) d 1 ∧ walkLength (fun _ => d) d 1 = 3 * d) ∧
      ∀ x : ℕ → ℝ, (∀ i, 0 ≤ x i) →
        ∃ s : Fin 2, ∀ n, IsFirstReach x s d n → 3 * d ≤ walkLength x d n := by
  classical
  refine ⟨⟨⟨rfl, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩, by simp [walkLength]⟩,
    ⟨⟨rfl, le_rfl, fun j hj hjs => ?_⟩, by simp [walkLength]; ring⟩, fun x hx => ?_⟩
  · have : j = 0 := by omega
    subst this
    simp [sideOf] at hjs
  · by_cases h : ∃ i, d ≤ x i
    · set i₀ := Nat.find h
      have hi₀ : d ≤ x i₀ := Nat.find_spec h
      refine ⟨sideOf (i₀ + 1), fun j hj => ?_⟩
      have hji : i₀ ≤ j := Nat.find_min' h hj.2.1
      have hne : j ≠ i₀ := by
        rintro rfl
        have := hj.1
        simp [sideOf] at this
        omega
      have hsum : x i₀ ≤ ∑ l ∈ range j, x l :=
        single_le_sum (f := x) (fun l _ => hx l) (mem_range.2 (by omega))
      simp only [walkLength]
      linarith
    · push Not at h
      exact ⟨sideOf 0, fun i hi => absurd hi.2.1 (not_le.2 (h i))⟩

end Cslib.Algorithms.Lean.Online.SearchInTwoDirections
