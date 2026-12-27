/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.DiophantineApproximation.DistToNearestInt

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Topology.Order.Compact

/-!
# Intersections of weighted badly approximable sets

This file proves Schmidt's conjecture (AIM workshop Emerging applications of measure rigidity,
Conjecture 32) in the form `Bad(i₁, j₁) ∩ Bad(i₂, j₂) ≠ ∅` for any two weight pairs, as
`schmidtWeightedBadIntersect_holds`. Badziahin, Pollington and Velani proved this in 2011. Their
Theorem 1 says more: every finite intersection of these sets has Hausdorff dimension `2`. That
stronger statement is not proved here.

## The sets

For `0 ≤ i, j ≤ 1` with `i + j = 1`, `Bad(i, j)` is Badziahin, Pollington and Velani's set of
points `(x, y)` such that, for some `c > 0` and every integer `q ≥ 1`,
`max {‖qx‖^{1/i}, ‖qy‖^{1/j}} > c / q`. Here `‖x‖` is the distance from `x` to the nearest integer
(`MetaMathlibExt.distToNearestInt`). Their convention `t^{1/0} = 0` (`weightedRoot`) makes
`Bad(0, 1) = ℝ × Bad`.

The problem list writes the sets as
`C_s = {(α, β) | inf_{q ≥ 1} max {q^s ‖qα‖, q^{1-s} ‖qβ‖} > 0}`. For `0 < s < 1`, raising the two
terms to the powers `1/s` and `1/(1 - s)` shows `C_s = Bad(s, 1 - s)`. At `s = 0`, the literal
`C_0` contains `Bad(0, 1)`. So the statement proved here implies the list's `C_s ∩ C_t ≠ ∅`.

## Proof

The argument follows J. An's proof, which avoids Badziahin, Pollington and Velani's method. A
pigeonhole argument attaches to each rational point `(p/q, r/q)` an integer line `ax + by + d = 0`
through it with `|a| ≤ q^s` and `|b| ≤ q^t` (`integerLine`, An's Lemma 3.1). The line gives each
point a height. A point lies outside `Bad(s, t)` only if it falls in arbitrarily thin rectangles
around rational points (`bad_of_rectangle_avoidance`). Within one square of the construction, the
rational points of comparable height and denominator that threaten it all lie on one line
(`pair_incidence`, An's Lemma 4.1). Their rectangles therefore lie in one thin strip. Splitting
each square into 64 sub-squares, each strip meets at most eight of them. Charging every strip
from both weight pairs against its deadline lets a single nested sequence of squares avoid both
families at once (`choose_square`, `simultaneous_avoidance`). This simultaneous step replaces An's
Schmidt game. The limit point lies in both sets.

## References

* AIM workshop Emerging applications of measure rigidity (June 2004), open problems,
  Conjecture 32 (W. M. Schmidt), <https://aimath.org/WWN/measrigid/measrigid.pdf>. Problem
  statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
  UM-20003313, `AIM-OTHER-0120`), CC BY 4.0.
* D. Badziahin, A. Pollington and S. Velani, *On a problem in simultaneous Diophantine
  approximation: Schmidt's conjecture*, Ann. of Math. (2) 174 (2011), no. 3, 1837–1883,
  Theorem 1, arXiv:1001.2694, <https://doi.org/10.4007/annals.2011.174.3.9>.
* J. An, *Two-dimensional badly approximable vectors and Schmidt's game*, Duke Math. J. 165
  (2016), no. 2, 267–284, Lemma 3.1 and Lemma 4.1 (numbering of arXiv:1204.3610v2),
  <https://doi.org/10.1215/00127094-3165862>.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SchmidtWeightedBadlyApproximableAIMOtherProblem120Wanted

open MetaMathlibExt (distToNearestInt)

/-- `t ^ (1 / i)`, with the convention `t ^ (1 / 0) = 0` of Badziahin, Pollington and Velani. -/
noncomputable def weightedRoot (i t : ℝ) : ℝ :=
  if i = 0 then 0 else t ^ (1 / i)

/-- `(x, y) ∈ Bad(i, j)`: some `c > 0` has `max {‖q x‖^{1/i}, ‖q y‖^{1/j}} > c / q` for every
integer `q ≥ 1`, where `‖·‖` is the distance to the nearest integer and `t^{1/0} = 0`. -/
def IsWeightedBadlyApproximable (i j : ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ c > 0, ∀ q : ℕ, 1 ≤ q →
    c / q < max (weightedRoot i (distToNearestInt (q * p.1)))
      (weightedRoot j (distToNearestInt (q * p.2)))

/-- Schmidt's conjecture (AIM Emerging applications of measure rigidity, Conjecture 32) as a claim:
for any two weight pairs `(i₁, j₁)`, `(i₂, j₂)` with `0 ≤ i, j` and `i + j = 1`, the sets
`Bad(i₁, j₁)` and `Bad(i₂, j₂)` intersect. -/
def schmidtWeightedBadIntersect : Prop :=
  ∀ i₁ j₁ i₂ j₂ : ℝ, 0 ≤ i₁ → 0 ≤ j₁ → i₁ + j₁ = 1 → 0 ≤ i₂ → 0 ≤ j₂ → i₂ + j₂ = 1 →
    ∃ p : ℝ × ℝ, IsWeightedBadlyApproximable i₁ j₁ p ∧ IsWeightedBadlyApproximable i₂ j₂ p

section Helpers

-- The coefficients through a rational point are obtained by a pigeonhole argument.
private lemma integerLine (s t : ℝ) (hst : s + t = 1) (p r : ℤ) {q : ℕ} (hq : 0 < q) :
    ∃ a b d : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ |(a : ℝ)| ≤ (q : ℝ) ^ s ∧
      |(b : ℝ)| ≤ (q : ℝ) ^ t ∧ a * p + b * r + d * q = 0 := by
  let u := (q : ℝ) ^ s
  let v := (q : ℝ) ^ t
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hu : 0 < u := Real.rpow_pos_of_pos hq' _
  have hv : 0 < v := Real.rpow_pos_of_pos hq' _
  have huv : u * v = q := by
    dsimp [u, v]
    rw [← Real.rpow_add hq', hst, Real.rpow_one]
  let : NeZero q := ⟨hq.ne'⟩
  let f (z : Fin (⌊u⌋₊ + 1) × Fin (⌊v⌋₊ + 1)) : ZMod q :=
    (z.1.val : ZMod q) * p + (z.2.val : ZMod q) * r
  have hcard : q < (⌊u⌋₊ + 1) * (⌊v⌋₊ + 1) := by
    exact_mod_cast (show (q : ℝ) < (⌊u⌋₊ + 1) * (⌊v⌋₊ + 1) by
      rw [← huv]
      exact mul_lt_mul_of_pos_of_nonneg (Nat.lt_floor_add_one u).le
        (Nat.lt_floor_add_one v) hu (by positivity))
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hcard)
  let a : ℤ := (x.1.val : ℤ) - y.1.val
  let b : ℤ := (x.2.val : ℤ) - y.2.val
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hxy
    apply Prod.ext <;> apply Fin.ext
    · dsimp [a] at h
      omega
    · dsimp [b] at h
      omega
  have hbound {z : ℝ} (hz : 0 ≤ z) (i j : Fin (⌊z⌋₊ + 1)) :
      |(i.val : ℝ) - j.val| ≤ z := by
    have hi : (i.val : ℝ) ≤ z :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)).trans (Nat.floor_le hz)
    have hj : (j.val : ℝ) ≤ z :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)).trans (Nat.floor_le hz)
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val],
      by linarith [Nat.cast_nonneg (α := ℝ) j.val]⟩
  have hd : (q : ℤ) ∣ a * p + b * r := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simpa only [f, a, b, Int.cast_natCast, Int.cast_sub, sub_mul, sub_add_sub_comm] using
      sub_eq_zero.mpr hf
  obtain ⟨d, hd⟩ := hd
  refine ⟨a, b, -d, hab, ?_, ?_, ?_⟩
  · simpa [a] using hbound hu.le x.1 y.1
  · simpa [b] using hbound hv.le x.2 y.2
  · rw [hd]
    ring

private structure RationalPoint where
  p : ℤ
  r : ℤ
  q : ℕ
  q_pos : 0 < q

private structure IntegerLine where
  a : ℤ
  b : ℤ
  d : ℤ
  nonzero : a ≠ 0 ∨ b ≠ 0

private noncomputable def RationalPoint.x (P : RationalPoint) : ℝ := P.p / (P.q : ℝ)

private noncomputable def RationalPoint.y (P : RationalPoint) : ℝ := P.r / (P.q : ℝ)

private noncomputable def IntegerLine.size (L : IntegerLine) : ℝ :=
  max |(L.a : ℝ)| |(L.b : ℝ)|

private noncomputable def IntegerLine.eval (L : IntegerLine) (x y : ℝ) : ℝ :=
  L.a * x + L.b * y + L.d

private lemma one_le_abs_cast {a : ℤ} (ha : a ≠ 0) : 1 ≤ |(a : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast (show (1 : ℤ) ≤ |a| by
    by_cases h : 0 ≤ a
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg (lt_of_not_ge h)]; omega)

private lemma IntegerLine.one_le_size (L : IntegerLine) : 1 ≤ L.size := by
  rcases L.nonzero with ha | hb
  · exact (one_le_abs_cast ha).trans (le_max_left _ _)
  · exact (one_le_abs_cast hb).trans (le_max_right _ _)

private lemma RationalPoint.one_le_den (P : RationalPoint) : 1 ≤ (P.q : ℝ) := by
  exact_mod_cast P.q_pos

private lemma RationalPoint.den_pos (P : RationalPoint) : 0 < (P.q : ℝ) :=
  zero_lt_one.trans_le P.one_le_den

private structure LineAssignment (s t : ℝ) where
  line : RationalPoint → IntegerLine
  a_bound (P) : |((line P).a : ℝ)| ≤ (P.q : ℝ) ^ s
  b_bound (P) : |((line P).b : ℝ)| ≤ (P.q : ℝ) ^ t
  incidence (P) : (line P).eval P.x P.y = 0

private lemma exists_lineAssignment {s t : ℝ} (hst : s + t = 1) :
    Nonempty (LineAssignment s t) := by
  classical
  have h (P : RationalPoint) :
      ∃ L : IntegerLine, |(L.a : ℝ)| ≤ (P.q : ℝ) ^ s ∧
        |(L.b : ℝ)| ≤ (P.q : ℝ) ^ t ∧ L.eval P.x P.y = 0 := by
    obtain ⟨a, b, d, hab, ha, hb, he⟩ := integerLine s t hst P.p P.r P.q_pos
    refine ⟨⟨a, b, d, hab⟩, ha, hb, ?_⟩
    have he' : (a : ℝ) * P.p + (b : ℝ) * P.r + (d : ℝ) * P.q = 0 := by
      exact_mod_cast he
    dsimp [IntegerLine.eval, RationalPoint.x, RationalPoint.y]
    field_simp [P.den_pos.ne']
    linear_combination he'
  choose L ha hb hL using h
  exact ⟨⟨L, ha, hb, hL⟩⟩

private noncomputable def LineAssignment.height {s t : ℝ} (A : LineAssignment s t)
    (P : RationalPoint) : ℝ :=
  (P.q : ℝ) * (A.line P).size

private lemma LineAssignment.den_le_height {s t : ℝ} (A : LineAssignment s t)
    (P : RationalPoint) : (P.q : ℝ) ≤ A.height P := by
  simpa [LineAssignment.height] using
    mul_le_mul_of_nonneg_left (A.line P).one_le_size P.den_pos.le

private lemma LineAssignment.height_le {s t : ℝ} (A : LineAssignment s t) (hst : s ≤ t)
    (P : RationalPoint) : A.height P ≤ (P.q : ℝ) * (P.q : ℝ) ^ t := by
  apply mul_le_mul_of_nonneg_left _ P.den_pos.le
  exact max_le ((A.a_bound P).trans (Real.rpow_le_rpow_of_exponent_le P.one_le_den hst))
    (A.b_bound P)

private noncomputable def rectangle (c s t : ℝ) (P : RationalPoint) : Set (ℝ × ℝ) :=
  {z | |z.1 - P.x| ≤ c / ((P.q : ℝ) * (P.q : ℝ) ^ s) ∧
    |z.2 - P.y| ≤ c / ((P.q : ℝ) * (P.q : ℝ) ^ t)}

private lemma abs_linear_le (a b x y : ℝ) :
    |a * x + b * y| ≤ |a| * |x| + |b| * |y| := by
  simpa only [abs_mul] using abs_add_le (a * x) (b * y)

private lemma IntegerLine.eval_sub (L : IntegerLine) (x y u v : ℝ) :
    L.eval x y - L.eval u v = L.a * (x - u) + L.b * (y - v) := by
  unfold IntegerLine.eval
  ring

private lemma LineAssignment.eval_le {s t c : ℝ} (A : LineAssignment s t) (hc : 0 ≤ c)
    {P : RationalPoint} {z : ℝ × ℝ} (hz : z ∈ rectangle c s t P) :
    |(A.line P).eval z.1 z.2| ≤ 2 * c / (P.q : ℝ) := by
  have hs := Real.rpow_pos_of_pos P.den_pos s
  have ht := Real.rpow_pos_of_pos P.den_pos t
  have he := (A.line P).eval_sub z.1 z.2 P.x P.y
  rw [A.incidence, sub_zero] at he
  rw [he]
  refine (abs_linear_le _ _ _ _).trans ?_
  calc
    _ ≤ (P.q : ℝ) ^ s * (c / ((P.q : ℝ) * (P.q : ℝ) ^ s)) +
        (P.q : ℝ) ^ t * (c / ((P.q : ℝ) * (P.q : ℝ) ^ t)) := by
      have hcs : 0 ≤ c / ((P.q : ℝ) * (P.q : ℝ) ^ s) := by positivity
      have hct : 0 ≤ c / ((P.q : ℝ) * (P.q : ℝ) ^ t) := by positivity
      gcongr
      · exact A.a_bound P
      · exact hz.1
      · exact A.b_bound P
      · exact hz.2
    _ = _ := by field_simp; ring

private lemma mul_abs_sub_div (q : ℝ) (hq : 0 < q) (x p : ℝ) :
    |q * x - p| = q * |x - p / q| := by
  calc
    _ = |q * (x - p / q)| := by congr 1; field_simp
    _ = _ := by rw [abs_mul, abs_of_pos hq]

private lemma bad_of_rectangle_avoidance {c s t : ℝ} (hc : 0 < c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (z : ℝ × ℝ)
    (hz : ∀ P, z ∉ rectangle c s t P) : IsWeightedBadlyApproximable s t z := by
  have hav {q : ℕ} (hq : 0 < q) (p r : ℤ) :
      c < (q : ℝ) ^ s * |(q : ℝ) * z.1 - p| ∨
      c < (q : ℝ) ^ t * |(q : ℝ) * z.2 - r| := by
    let P : RationalPoint := ⟨p, r, q, hq⟩
    have hq' : 0 < (q : ℝ) := P.den_pos
    specialize hz P
    change ¬ (_ ≤ _ ∧ _ ≤ _) at hz
    rcases not_and_or.mp hz with h | h
    all_goals replace h := lt_of_not_ge h
    · left
      rw [mul_abs_sub_div _ hq', ← mul_assoc, mul_comm ((q : ℝ) ^ s) (q : ℝ),
        mul_comm ((q : ℝ) * (q : ℝ) ^ s)]
      exact (div_lt_iff₀ (by positivity)).mp h
    · right
      rw [mul_abs_sub_div _ hq', ← mul_assoc, mul_comm ((q : ℝ) ^ t) (q : ℝ),
        mul_comm ((q : ℝ) * (q : ℝ) ^ t)]
      exact (div_lt_iff₀ (by positivity)).mp h
  have endpoint {a b : ℝ}
      (h : ∀ (q : ℕ), 0 < q → ∀ p r : ℤ,
        c < |(q : ℝ) * a - p| ∨ c < (q : ℝ) * |(q : ℝ) * b - r|) :
      ∃ d > 0, ∀ q : ℕ, 0 < q → d / (q : ℝ) < distToNearestInt (q * b) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
    have hN' : 0 < (N : ℝ) := (by positivity : 0 < 1 / c).trans hN
    have hNN : 0 < N := by exact_mod_cast hN'
    have hsmall : 1 / ((N : ℝ) + 1) ≤ c := by
      apply (div_le_iff₀ (by positivity)).mpr
      have h := (div_lt_iff₀ hc).mp hN
      nlinarith
    refine ⟨c / (N : ℝ) ^ 2, by positivity, fun q hq => ?_⟩
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    let r := round ((q : ℝ) * b)
    obtain ⟨k, hk, hkN, hap⟩ := Real.exists_nat_abs_mul_sub_round_le ((q : ℝ) * a) hNN
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
    have hv := h (k * q) (Nat.mul_pos hk hq) (round ((k : ℝ) * ((q : ℝ) * a))) ((k : ℤ) * r)
    push_cast at hv
    rw [mul_assoc (k : ℝ) (q : ℝ) a, or_iff_right (not_lt.mpr (hap.trans hsmall))] at hv
    rw [mul_assoc (k : ℝ) (q : ℝ) b, ← mul_sub, abs_mul, abs_of_pos hk'] at hv
    apply (div_lt_iff₀ hq').mpr
    apply (div_lt_iff₀ (by positivity : 0 < (N : ℝ) ^ 2)).mpr
    have hd : 0 ≤ |(q : ℝ) * b - (r : ℝ)| := abs_nonneg _
    change c < distToNearestInt (q * b) * (q : ℝ) * (N : ℝ) ^ 2
    unfold distToNearestInt
    change c < |(q : ℝ) * b - (r : ℝ)| * (q : ℝ) * (N : ℝ) ^ 2
    calc
      c < ((k : ℝ) * q) * ((k : ℝ) * |(q : ℝ) * b - (r : ℝ)|) := hv
      _ = |(q : ℝ) * b - (r : ℝ)| * (q : ℝ) * (k : ℝ) ^ 2 := by ring
      _ ≤ _ := by gcongr
  by_cases hs0 : s = 0
  · subst s
    have ht1 : t = 1 := by simpa using hst
    subst t
    obtain ⟨d, hd, h⟩ := endpoint (a := z.1) (b := z.2) (fun q hq p r => by simpa using hav hq p r)
    refine ⟨d, hd, fun q hq => ?_⟩
    simpa [weightedRoot] using
      (h q hq).trans_le (le_max_right (0 : ℝ) (distToNearestInt (q * z.2)))
  by_cases ht0 : t = 0
  · subst t
    have hs1 : s = 1 := by simpa using hst
    subst s
    obtain ⟨d, hd, h⟩ := endpoint (a := z.2) (b := z.1) (fun q hq r p => by
      simpa [or_comm] using hav hq p r)
    refine ⟨d, hd, fun q hq => ?_⟩
    simpa [weightedRoot] using
      (h q hq).trans_le (le_max_left (distToNearestInt (q * z.1)) (0 : ℝ))
  have hs1 : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have ht1 : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  refine ⟨min (c ^ (1 / s)) (c ^ (1 / t)), lt_min (by positivity) (by positivity),
    fun q hq => ?_⟩
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpow {v e : ℝ} (he : 0 < e) (hv : 0 ≤ v) (h : c < (q : ℝ) ^ e * v) :
      c ^ (1 / e) / (q : ℝ) < v ^ (1 / e) := by
    apply (div_lt_iff₀ hq').mpr
    have hh := Real.rpow_lt_rpow hc.le h (one_div_pos.mpr he)
    rw [Real.mul_rpow (Real.rpow_nonneg hq'.le _) hv, ← Real.rpow_mul hq'.le,
      mul_one_div_cancel he.ne', Real.rpow_one, mul_comm] at hh
    exact hh
  rcases hav hq (round ((q : ℝ) * z.1)) (round ((q : ℝ) * z.2)) with h | h
  · simp only [weightedRoot, ite_false, hs0, ht0]
    exact ((div_le_div_of_nonneg_right (min_le_left _ _) hq'.le).trans_lt
      (hpow hs1 (abs_nonneg _) h)).trans_le (le_max_left _ _)
  · simp only [weightedRoot, ite_false, hs0, ht0]
    exact ((div_le_div_of_nonneg_right (min_le_right _ _) hq'.le).trans_lt
      (hpow ht1 (abs_nonneg _) h)).trans_le (le_max_right _ _)

private def square (z : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {w | |w.1 - z.1| ≤ r ∧ |w.2 - z.2| ≤ r}

private noncomputable def IntegerLine.strip (L : IntegerLine) (r : ℝ) : Set (ℝ × ℝ) :=
  {z | |L.eval z.1 z.2| ≤ L.size * r}

private lemma abs_sub_le_add (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
  convert abs_add_le (a - b) (b - c) using 2
  ring

private lemma IntegerLine.eval_difference_le (L : IntegerLine) {z w : ℝ × ℝ} {r : ℝ}
    (hx : |z.1 - w.1| ≤ r) (hy : |z.2 - w.2| ≤ r) :
    |L.eval z.1 z.2 - L.eval w.1 w.2| ≤ 2 * L.size * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  rw [L.eval_sub]
  refine (abs_linear_le _ _ _ _).trans ?_
  calc
    _ ≤ L.size * r + L.size * r := by
      exact add_le_add (mul_le_mul (le_max_left _ _) hx (abs_nonneg _)
        (zero_le_one.trans L.one_le_size)) (mul_le_mul (le_max_right _ _) hy
        (abs_nonneg _) (zero_le_one.trans L.one_le_size))
    _ = _ := by ring

private lemma scaled_coefficient_le {e c d q Q K a : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1) (hd : 0 ≤ d)
    (hq : 0 < q) (hQ : 0 < Q) (hK : 1 ≤ K) (hQq : Q ≤ q * K)
    (ha : |a| ≤ Q ^ e) (h : d ≤ c / (q * q ^ e)) :
    |a| * d ≤ c * K / q := by
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hqe := Real.rpow_pos_of_pos hq e
  have hQe : |a| ≤ q ^ e * K := by
    refine ha.trans ((Real.rpow_le_rpow hQ.le hQq he).trans ?_)
    rw [Real.mul_rpow hq.le hK'.le]
    gcongr
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK he'
  calc
    _ ≤ (q ^ e * K) * (c / (q * q ^ e)) := mul_le_mul hQe h hd (by positivity)
    _ = _ := by field_simp

private lemma cross_eval_bound {s t c r K : ℝ} (A : LineAssignment s t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hc : 0 ≤ c)
    {P Q : RationalPoint} (hK : 1 ≤ K) (hq : (Q.q : ℝ) ≤ P.q * K)
    {z u v : ℝ × ℝ} (hu : u ∈ square z r) (hv : v ∈ square z r)
    (hP : u ∈ rectangle c s t P) (hQ : v ∈ rectangle c s t Q) :
    |(A.line Q).eval P.x P.y| ≤ 2 * c * K / P.q + 4 * r * (A.line Q).size + 2 * c / Q.q := by
  let L := A.line Q
  have hPu : |L.eval P.x P.y - L.eval u.1 u.2| ≤ 2 * c * K / P.q := by
    rw [L.eval_sub]
    refine (abs_linear_le _ _ _ _).trans ?_
    have hx : |P.x - u.1| ≤ c / ((P.q : ℝ) * (P.q : ℝ) ^ s) := by
      rw [abs_sub_comm]; exact hP.1
    have hy : |P.y - u.2| ≤ c / ((P.q : ℝ) * (P.q : ℝ) ^ t) := by
      rw [abs_sub_comm]; exact hP.2
    have ha := scaled_coefficient_le hs (by linarith : s ≤ 1) (abs_nonneg _)
      P.den_pos Q.den_pos hK hq (A.a_bound Q) hx
    have hb := scaled_coefficient_le ht (by linarith : t ≤ 1) (abs_nonneg _)
      P.den_pos Q.den_pos hK hq (A.b_bound Q) hy
    rw [show 2 * c * K / P.q = c * K / P.q + c * K / P.q by ring]
    exact add_le_add ha hb
  have huv : |L.eval u.1 u.2 - L.eval v.1 v.2| ≤ 4 * r * L.size := by
    convert L.eval_difference_le (z := u) (w := v) (r := 2 * r) ?_ ?_ using 1
    · ring
    · calc
        _ ≤ |u.1 - z.1| + |z.1 - v.1| := abs_sub_le_add _ _ _
        _ ≤ 2 * r := by have h := hv.1; rw [abs_sub_comm v.1] at h; linarith [hu.1]
    · calc
        _ ≤ |u.2 - z.2| + |z.2 - v.2| := abs_sub_le_add _ _ _
        _ ≤ 2 * r := by have h := hv.2; rw [abs_sub_comm v.2] at h; linarith [hu.2]
  calc
    _ ≤ |L.eval P.x P.y - L.eval u.1 u.2| + |L.eval u.1 u.2| := by
      simpa using abs_sub_le_add (L.eval P.x P.y) (L.eval u.1 u.2) 0
    _ ≤ _ := by
      have h := abs_sub_le_add (L.eval u.1 u.2) (L.eval v.1 v.2) 0
      simp only [sub_zero] at h
      linarith [A.eval_le hc hQ]

private lemma incidence_of_small_eval (L : IntegerLine) (P : RationalPoint)
    (h : (P.q : ℝ) * |L.eval P.x P.y| < 1) : L.eval P.x P.y = 0 := by
  let D : ℤ := L.a * P.p + L.b * P.r + L.d * P.q
  have hD : (D : ℝ) = (P.q : ℝ) * L.eval P.x P.y := by
    dsimp [D, IntegerLine.eval, RationalPoint.x, RationalPoint.y]
    push_cast
    field_simp [P.den_pos.ne']
  have hz : D = 0 := by
    by_contra hne
    have hh := one_le_abs_cast hne
    rw [hD, abs_mul, abs_of_pos P.den_pos] at hh
    linarith
  rw [hz, Int.cast_zero] at hD
  exact (mul_eq_zero.mp hD.symm).resolve_left P.den_pos.ne'

private lemma abs_int_cross (L M : IntegerLine) :
    |((L.a * M.b - M.a * L.b : ℤ) : ℝ)| ≤
      |(L.a : ℝ)| * M.size + |(M.a : ℝ)| * L.size := by
  push_cast
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr
  · exact le_max_right _ _
  · exact le_max_right _ _

private lemma cross_identities (L M : IntegerLine) (x y : ℝ) (h : L.eval x y = 0) :
    let D : ℤ := L.a * M.b - M.a * L.b
    let X : ℤ := L.b * M.d - M.b * L.d
    let Y : ℤ := L.d * M.a - M.d * L.a
    (D : ℝ) * x - X = -(L.b : ℝ) * M.eval x y ∧
    (D : ℝ) * y - Y = (L.a : ℝ) * M.eval x y := by
  simp only [Int.cast_sub, Int.cast_mul]
  unfold IntegerLine.eval at *
  constructor
  · linear_combination (M.b : ℝ) * h
  · linear_combination - (M.a : ℝ) * h

private lemma rationalPoint_of_int_den {D : ℤ} (hD : D ≠ 0) (X Y : ℤ) :
    ∃ P : RationalPoint, (P.q : ℝ) = |(D : ℝ)| ∧
      (∀ x : ℝ, |(P.q : ℝ) * x - P.p| = |(D : ℝ) * x - X|) ∧
      (∀ y : ℝ, |(P.q : ℝ) * y - P.r| = |(D : ℝ) * y - Y|) := by
  have hd : 0 < D.natAbs := Int.natAbs_pos.mpr hD
  have hd' : (D.natAbs : ℝ) = |(D : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  by_cases h : 0 ≤ D
  · refine ⟨⟨X, Y, D.natAbs, hd⟩, hd', ?_, ?_⟩ <;>
      intro z <;> rw [hd', abs_of_nonneg (by exact_mod_cast h : 0 ≤ (D : ℝ))]
  · have h' : (D : ℝ) < 0 := by exact_mod_cast lt_of_not_ge h
    refine ⟨⟨-X, -Y, D.natAbs, hd⟩, hd', ?_, ?_⟩
    · intro z
      change |(D.natAbs : ℝ) * z - ((-X : ℤ) : ℝ)| = _
      rw [hd', abs_of_neg h', Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm]
    · intro z
      change |(D.natAbs : ℝ) * z - ((-Y : ℤ) : ℝ)| = _
      rw [hd', abs_of_neg h', Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm]

private noncomputable def tolerance : ℝ := 1 / 100 ^ 20

private noncomputable def levelRadius (n : ℕ) : ℝ := 200 * tolerance / (100 : ℝ) ^ n

private lemma tolerance_pos : 0 < tolerance := by norm_num [tolerance]

private lemma levelRadius_pos (n : ℕ) : 0 < levelRadius n := by
  unfold levelRadius
  positivity [tolerance_pos]

private lemma levelRadius_succ (n : ℕ) : levelRadius (n + 1) = levelRadius n / 100 := by
  unfold levelRadius
  rw [pow_succ]
  ring

private lemma one_le_scale (n : ℕ) : 1 ≤ (100 : ℝ) ^ n := one_le_pow₀ (by norm_num)

private noncomputable def denScale (t : ℝ) (n : ℕ) : ℝ := ((100 : ℝ) ^ n) ^ (1 / (1 + t))

private lemma denScale_pos (t : ℝ) (n : ℕ) : 0 < denScale t n := by
  unfold denScale
  positivity

private lemma denScale_mul {s t : ℝ} (ht : 0 ≤ t) (hst : s + t = 1) (n : ℕ) :
    denScale t n ^ s * denScale t n ^ t = denScale t n ∧
    denScale t n * denScale t n ^ t = (100 : ℝ) ^ n := by
  have h := denScale_pos t n
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_add h, hst, Real.rpow_one]
  · rw [mul_comm, ← Real.rpow_add_one h.ne']
    unfold denScale
    rw [← Real.rpow_mul (by positivity), add_comm t 1, one_div_mul_cancel (by positivity),
      Real.rpow_one]

private lemma denScale_le {s t : ℝ} (A : LineAssignment s t) (ht : 0 ≤ t) (hst : s ≤ t)
    (P : RationalPoint) {n : ℕ} (h : (100 : ℝ) ^ n ≤ A.height P) :
    denScale t n ≤ (P.q : ℝ) := by
  apply (Real.rpow_le_rpow_iff (denScale_pos t n).le P.den_pos.le (by positivity : 0 < 1 + t)).mp
  rw [denScale, ← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
  rw [add_comm, Real.rpow_add_one P.den_pos.ne', mul_comm]
  exact h.trans (A.height_le hst P)

private def inDenClass (U : ℝ) (k : ℕ) (q : ℝ) : Prop :=
  if k = 1 then U ≤ q ∧ q < U * 100 ^ 10
  else U * (100 : ℝ) ^ (2 * k + 6) ≤ q ∧ q < U * (100 : ℝ) ^ (2 * k + 8)

private lemma exists_denClass {U q : ℝ} {n : ℕ} (hU : 1 ≤ U) (hlo : U ≤ q)
    (hhi : q < (100 : ℝ) ^ (n + 1)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧ inDenClass U k q := by
  by_cases h : q < U * 100 ^ 10
  · exact ⟨1, by omega, by omega, by simpa [inDenClass] using And.intro hlo h⟩
  have hex : ∃ k : ℕ, 2 ≤ k ∧ q < U * (100 : ℝ) ^ (2 * k + 8) := by
    refine ⟨n + 2, by omega, hhi.trans_le ?_⟩
    exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega))
      (le_mul_of_one_le_left (by positivity) hU)
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have hn : k ≤ n + 1 := by
    by_contra! hn
    have hh : U * (100 : ℝ) ^ 10 ≤ q := le_of_not_gt h
    have hn0 : n ≠ 0 := by
      intro hn0
      subst n
      norm_num at hhi hh
      linarith
    apply Nat.find_min hex hn
    refine ⟨by omega, hhi.trans_le ?_⟩
    exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega))
      (le_mul_of_one_le_left (by positivity) hU)
  refine ⟨k, by omega, hn, ?_⟩
  simp only [inDenClass, show k ≠ 1 by omega, ite_false]
  refine ⟨?_, hk.2⟩
  by_cases hk2 : k = 2
  · rw [hk2]; norm_num at h ⊢; exact h
  · have hb : ¬ (2 ≤ k - 1 ∧ q < U * (100 : ℝ) ^ (2 * (k - 1) + 8)) :=
      Nat.find_min hex (by omega : k - 1 < k)
    exact le_of_not_gt (fun hl => hb ⟨by omega, by
      rwa [show 2 * (k - 1) + 8 = 2 * k + 6 by omega]⟩)

private lemma coord_le_of_cross {c U q Q x y p e : ℝ}
    (hc : 0 ≤ c) (hU : 0 < U) (hq : 0 < q) (hQ : 0 < Q) (he : 0 ≤ e)
    (hQU : Q ≤ U) (hQq : Q ≤ q / 2)
    (hxy : |x - y| ≤ c / (q * q ^ e)) (hyp : |Q * y - p| ≤ c / (2 * U ^ e)) :
    |x - p / Q| ≤ c / (Q * Q ^ e) := by
  have hUe := Real.rpow_pos_of_pos hU e
  have hqe := Real.rpow_pos_of_pos hq e
  have hQe := Real.rpow_pos_of_pos hQ e
  have hc' : 0 ≤ c / (q * q ^ e) := by positivity
  have h1 : Q ^ e * |Q * y - p| ≤ c / 2 := by
    calc
      _ ≤ U ^ e * (c / (2 * U ^ e)) :=
        mul_le_mul (Real.rpow_le_rpow hQ.le hQU he) hyp (abs_nonneg _) hUe.le
      _ = _ := by field_simp
  have h2 : Q ^ e * (Q * |x - y|) ≤ c / 2 := by
    calc
      _ ≤ q ^ e * (q / 2 * (c / (q * q ^ e))) := by
        exact mul_le_mul (Real.rpow_le_rpow hQ.le (by linarith) he)
          (mul_le_mul hQq hxy (abs_nonneg _) (by positivity)) (by positivity) hqe.le
      _ = _ := by field_simp
  apply (le_div_iff₀ (mul_pos hQ hQe)).mpr
  rw [show |x - p / Q| * (Q * Q ^ e) = Q ^ e * (Q * |x - p / Q|) by ring, ← mul_abs_sub_div Q hQ]
  calc
    _ ≤ Q ^ e * (Q * |x - y| + |Q * y - p|) := by
      apply mul_le_mul_of_nonneg_left _ hQe.le
      simpa only [← mul_sub, abs_mul, abs_of_pos hQ] using abs_sub_le_add (Q * x) (Q * y) p
    _ ≤ _ := by rw [mul_add]; linarith

private lemma intersection_eval {s t c U : ℝ} (A : LineAssignment s t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 ≤ c) (hc1 : c < 1)
    (hU : 0 < U) {P Q : RationalPoint} (hq : U ≤ (P.q : ℝ) / 2)
    (hD : |(((A.line P).a * (A.line Q).b - (A.line Q).a * (A.line P).b : ℤ) : ℝ)| ≤ U)
    {C : ℝ} (hC : |(((A.line P).a * (A.line Q).b - (A.line Q).a * (A.line P).b : ℤ) : ℝ)| ≤ C)
    (ha : |((A.line P).a : ℝ)| * |(A.line Q).eval P.x P.y| ≤ c / (2 * U ^ t))
    (hb : |((A.line P).b : ℝ)| * |(A.line Q).eval P.x P.y| ≤ c / (2 * U ^ s))
    {z : ℝ × ℝ} (hz : z ∈ rectangle c s t P)
    (havoid : ∀ Z : RationalPoint, (Z.q : ℝ) ≤ C → z ∉ rectangle c s t Z) (hU1 : 1 ≤ U) :
    (A.line Q).eval P.x P.y = 0 := by
  let L := A.line P
  let M := A.line Q
  let D : ℤ := L.a * M.b - M.a * L.b
  let X : ℤ := L.b * M.d - M.b * L.d
  let Y : ℤ := L.d * M.a - M.d * L.a
  have ⟨hx, hy⟩ := cross_identities L M P.x P.y (A.incidence P)
  change (D : ℝ) * P.x - X = -(L.b : ℝ) * M.eval P.x P.y at hx
  change (D : ℝ) * P.y - Y = (L.a : ℝ) * M.eval P.x P.y at hy
  have hx' : |(D : ℝ) * P.x - X| ≤ c / (2 * U ^ s) := by
    rw [hx, abs_mul, abs_neg]; exact hb
  have hy' : |(D : ℝ) * P.y - Y| ≤ c / (2 * U ^ t) := by
    rw [hy, abs_mul]; exact ha
  by_cases hd : D = 0
  · have hs' : 1 ≤ U ^ s := Real.one_le_rpow hU1 hs
    have ht' : 1 ≤ U ^ t := Real.one_le_rpow hU1 ht
    simp only [hd, Int.cast_zero, zero_mul, zero_sub, abs_neg] at hx' hy'
    have hx0 : X = 0 := by
      by_contra h
      have h' := (one_le_abs_cast h).trans hx'
      have := (le_div_iff₀ (by positivity : 0 < 2 * U ^ s)).mp h'
      linarith
    have hy0 : Y = 0 := by
      by_contra h
      have h' := (one_le_abs_cast h).trans hy'
      have := (le_div_iff₀ (by positivity : 0 < 2 * U ^ t)).mp h'
      linarith
    simp only [hd, hx0, Int.cast_zero, zero_mul, sub_self] at hx
    simp only [hd, hy0, Int.cast_zero, zero_mul, sub_self] at hy
    rcases L.nonzero with h | h
    · exact (mul_eq_zero.mp hy.symm).resolve_left (by exact_mod_cast h)
    · exact (mul_eq_zero.mp hx.symm).resolve_left (neg_ne_zero.mpr (by exact_mod_cast h))
  · obtain ⟨Z, hZ, hZx, hZy⟩ := rationalPoint_of_int_den hd X Y
    have hZle : (Z.q : ℝ) ≤ U := hZ.trans_le hD
    apply False.elim (havoid Z (hZ.trans_le hC) ?_)
    exact ⟨coord_le_of_cross hc hU P.den_pos Z.den_pos hs hZle (hZle.trans hq)
       hz.1 ((hZx P.x).trans_le hx'),
      coord_le_of_cross hc hU P.den_pos Z.den_pos ht hZle (hZle.trans hq)
       hz.2 ((hZy P.y).trans_le hy')⟩

private lemma level_scales {n m : ℕ} (hm : m < n) :
    (100 : ℝ) ^ (n - 1) * 100 = (100 : ℝ) ^ m * (100 : ℝ) ^ (n - m) ∧
    levelRadius m * (100 : ℝ) ^ (n - 1) = 2 * tolerance * (100 : ℝ) ^ (n - m) := by
  have h : (100 : ℝ) ^ (n - 1) * 100 = (100 : ℝ) ^ m * (100 : ℝ) ^ (n - m) := by
    rw [← pow_succ, ← pow_add, show n - 1 + 1 = m + (n - m) by omega]
  refine ⟨h, ?_⟩
  unfold levelRadius
  field_simp
  linear_combination (2 * tolerance) * h

-- The denominator classes and line-incidence argument follow J. An,
-- *Two dimensional badly approximable vectors and Schmidt's game* (Lemma 4.1).
private lemma pair_incidence {s t : ℝ} (A : LineAssignment s t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hle : s ≤ t)
    {m n : ℕ} (hm : m < n) {z u v : ℝ × ℝ} {P Q : RationalPoint}
    (hp : u ∈ rectangle tolerance s t P) (hq : v ∈ rectangle tolerance s t Q)
    (hu : u ∈ square z (levelRadius m)) (hv : v ∈ square z (levelRadius m))
    (havoid : ∀ S : RationalPoint, A.height S < (100 : ℝ) ^ m →
      u ∉ rectangle tolerance s t S)
    (hP : A.height P < (100 : ℝ) ^ (n - 1) * 100)
    (hQ : A.height Q < (100 : ℝ) ^ (n - 1) * 100)
    (hPc : inDenClass (denScale t (n - 1)) (n - m) P.q)
    (hQc : inDenClass (denScale t (n - 1)) (n - m) Q.q) :
    (A.line Q).eval P.x P.y = 0 := by
  let H : ℝ := (100 : ℝ) ^ (n - 1)
  let W : ℝ := (100 : ℝ) ^ (n - m)
  let U := denScale t (n - 1)
  let c := tolerance
  have hc : 0 < c := tolerance_pos
  have hU : 0 < U := denScale_pos t _
  have hU1 : 1 ≤ U := Real.one_le_rpow (one_le_scale _) (by positivity)
  have hW : 1 ≤ W := one_le_scale _
  have hW' : 0 < W := zero_lt_one.trans_le hW
  have hH : 0 < H := by dsimp [H]; positivity
  have ⟨hUV, hUH⟩ := denScale_mul ht hst (n - 1)
  change U ^ s * U ^ t = U at hUV
  change U * U ^ t = H at hUH
  have ⟨hscale, hr⟩ := level_scales hm
  change H * 100 = (100 : ℝ) ^ m * W at hscale
  change levelRadius m * H = 2 * c * W at hr
  have hb (S : RationalPoint) (hS : A.height S ≤ H * 100) :
      (A.line S).size ≤ H * 100 / (S.q : ℝ) := (le_div_iff₀ S.den_pos).mpr (by
    simpa only [LineAssignment.height, mul_comm] using hS)
  have hsizeQ : 4 * levelRadius m * (A.line Q).size ≤ 800 * c * W / (Q.q : ℝ) := by
    calc
      _ ≤ 4 * levelRadius m * (H * 100 / (Q.q : ℝ)) :=
        mul_le_mul_of_nonneg_left (hb Q hQ.le) (by positivity [levelRadius_pos m])
      _ = _ := by
        rw [show 4 * levelRadius m * (H * 100 / (Q.q : ℝ)) =
          400 * (levelRadius m * H) / (Q.q : ℝ) by ring, hr]
        ring
  have hE {K : ℝ} (hK : 1 ≤ K) (hKq : (Q.q : ℝ) ≤ P.q * K) :
      |(A.line Q).eval P.x P.y| ≤ 2 * c * K / P.q + (800 * c * W + 2 * c) / Q.q := by
    have hh := cross_eval_bound A hs ht hst hc.le hK hKq hu hv hp hq
    rw [add_div]
    linarith
  by_cases hk : n - m = 1
  · have hw : W = 100 := by simp [W, hk]
    simp only [inDenClass, hk, ite_true] at hPc hQc
    have hpq : (P.q : ℝ) ≤ Q.q * 100 ^ 10 := hPc.2.le.trans
      (mul_le_mul_of_nonneg_right hQc.1 (by positivity))
    have hqp : (Q.q : ℝ) ≤ P.q * 100 ^ 10 := hQc.2.le.trans
      (mul_le_mul_of_nonneg_right hPc.1 (by positivity))
    apply incidence_of_small_eval
    calc
      _ ≤ (P.q : ℝ) * (2 * c * 100 ^ 10 / P.q + (800 * c * W + 2 * c) / Q.q) :=
        mul_le_mul_of_nonneg_left (hE (by norm_num) hqp) P.den_pos.le
      _ = 2 * c * 100 ^ 10 + (P.q : ℝ) / (Q.q : ℝ) * (800 * c * W + 2 * c) := by
        field_simp [P.den_pos.ne', Q.den_pos.ne']
      _ ≤ 2 * c * 100 ^ 10 + 100 ^ 10 * (800 * c * W + 2 * c) := by
        gcongr
        exact (div_le_iff₀ Q.den_pos).mpr (by simpa only [mul_comm] using hpq)
      _ < 1 := by rw [hw]; norm_num [c, tolerance]
  have hW2 : 10000 ≤ W := by
    simpa only [W, show (100 : ℝ) ^ 2 = 10000 by norm_num] using
      (pow_le_pow_right₀ (show (1 : ℝ) ≤ 100 by norm_num) (show 2 ≤ n - m by omega))
  have hclass (S : RationalPoint) (hS : inDenClass U (n - m) S.q) :
      U * W ^ 2 * 100 ^ 6 ≤ (S.q : ℝ) ∧ (S.q : ℝ) ≤ U * W ^ 2 * 100 ^ 8 := by
    simp only [inDenClass, hk, ite_false] at hS
    have he (j : ℕ) : (100 : ℝ) ^ (2 * (n - m) + j) = W ^ 2 * 100 ^ j := by
      rw [pow_add, mul_comm 2 (n - m), pow_mul]
    rw [he, he] at hS
    exact ⟨by simpa only [mul_assoc] using hS.1, by simpa only [mul_assoc] using hS.2.le⟩
  have ⟨hpLo, hpHi⟩ := hclass P hPc
  have ⟨hqLo, hqHi⟩ := hclass Q hQc
  have hqp : (Q.q : ℝ) ≤ P.q * 10000 := by
    refine hqHi.trans ?_
    calc
      _ = (U * W ^ 2 * 100 ^ 6) * 10000 := by ring
      _ ≤ _ := by gcongr
  have hE' : |(A.line Q).eval P.x P.y| ≤ c / (U * W * 100 ^ 4 * 10) := by
    have hden : 0 < U * W ^ 2 * 100 ^ 6 := by positivity
    calc
      _ ≤ 2 * c * 10000 / P.q + (800 * c * W + 2 * c) / Q.q := hE (by norm_num) hqp
      _ ≤ 2 * c * 10000 / (U * W ^ 2 * 100 ^ 6) + (800 * c * W + 2 * c) / (U * W ^ 2 * 100 ^ 6) := by gcongr
      _ = (20002 * c / W + 800 * c) / (U * W * 100 ^ 6) := by field_simp; ring
      _ ≤ (20002 * c / 10000 + 800 * c) / (U * W * 100 ^ 6) := by gcongr
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        ring_nf
        nlinarith [mul_nonneg hc.le (mul_nonneg hU.le hW'.le)]
  have ha (S : RationalPoint) (hS : (S.q : ℝ) ≤ U * W ^ 2 * 100 ^ 8) :
      |((A.line S).a : ℝ)| ≤ U ^ s * W * 100 ^ 4 := by
    refine (A.a_bound S).trans ((Real.rpow_le_rpow S.den_pos.le hS hs).trans ?_)
    rw [show U * W ^ 2 * 100 ^ 8 = U * (W * 100 ^ 4) ^ 2 by ring,
      Real.mul_rpow hU.le (by positivity), mul_assoc (U ^ s)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast_mul (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ W * 100 ^ 4 by nlinarith)
      (show ((2 : ℕ) : ℝ) * s ≤ 1 by norm_num; linarith)).trans_eq (Real.rpow_one _)
  have hM (S : RationalPoint) (hS : A.height S ≤ H * 100)
      (hqS : U * W ^ 2 * 100 ^ 6 ≤ (S.q : ℝ)) :
      (A.line S).size ≤ U ^ t / (W ^ 2 * 100 ^ 5) := by
    calc
      _ ≤ H * 100 / (S.q : ℝ) := hb S hS
      _ ≤ H * 100 / (U * W ^ 2 * 100 ^ 6) := by gcongr
      _ = _ := by rw [← hUH]; field_simp
  have hMp := hM P hP.le hpLo
  have hMq := hM Q hQ.le hqLo
  have hD : |(((A.line P).a * (A.line Q).b - (A.line Q).a * (A.line P).b : ℤ) : ℝ)| ≤ U / W := by
    calc
      _ ≤ |((A.line P).a : ℝ)| * (A.line Q).size +
          |((A.line Q).a : ℝ)| * (A.line P).size := abs_int_cross _ _
      _ ≤ (U ^ s * W * 100 ^ 4) * (U ^ t / (W ^ 2 * 100 ^ 5)) +
          (U ^ s * W * 100 ^ 4) * (U ^ t / (W ^ 2 * 100 ^ 5)) := by
        exact add_le_add (mul_le_mul (ha P hpHi) hMq
          (zero_le_one.trans (A.line Q).one_le_size) (by positivity))
          (mul_le_mul (ha Q hqHi) hMp (zero_le_one.trans (A.line P).one_le_size)
            (by positivity))
      _ = (2 / 100 : ℝ) * (U ^ s * U ^ t) / W := by field_simp; norm_num
      _ ≤ U / W := by rw [hUV]; gcongr <;> linarith
  have hDU : U / W ≤ U := div_le_self hU.le hW
  have hhalf : U ≤ (P.q : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    refine le_trans ?_ hpLo
    have hww : 1 ≤ W ^ 2 := one_le_pow₀ hW
    calc
      U * 2 ≤ U * (W ^ 2 * 100 ^ 6) := by gcongr <;> nlinarith
      _ = _ := by ring
  refine intersection_eval A hs ht hc.le (by norm_num [c, tolerance]) hU hhalf
    (hD.trans hDU) hD ?_ ?_ hp ?_ hU1
  · calc
      _ ≤ (U ^ s * W * 100 ^ 4) * (c / (U * W * 100 ^ 4 * 10)) :=
        mul_le_mul (ha P hpHi) hE' (abs_nonneg _) (by positivity)
      _ = c / (10 * U ^ t) := by
        field_simp
        nlinarith only [hUV]
      _ ≤ _ := by gcongr <;> norm_num
  · have hB : |((A.line P).b : ℝ)| ≤ U ^ t := by
      refine (le_max_right _ _).trans (hMp.trans ?_)
      apply div_le_self (by positivity)
      have hww : 1 ≤ W ^ 2 := one_le_pow₀ hW
      nlinarith
    calc
      _ ≤ U ^ t * (c / (U * W * 100 ^ 4 * 10)) := mul_le_mul hB hE' (abs_nonneg _) (by positivity)
      _ ≤ U ^ t * (c / (U * 1 * 100 ^ 4 * 10)) := by gcongr
      _ = c / (100 ^ 4 * 10 * U ^ s) := by
        field_simp
        nlinarith only [hUV]
      _ ≤ _ := by gcongr <;> norm_num
  · intro S hS
    apply havoid S
    calc
      _ ≤ (S.q : ℝ) * (S.q : ℝ) ^ t := A.height_le hle S
      _ ≤ (U / W) * U ^ t := mul_le_mul hS
        (Real.rpow_le_rpow S.den_pos.le (hS.trans hDU) ht) (by positivity) (by positivity)
      _ = H / W := by rw [← hUH]; ring
      _ < (100 : ℝ) ^ m := by
        apply (div_lt_iff₀ hW').mpr
        rw [← hscale]
        linarith

private noncomputable def LineAssignment.bad {s t : ℝ} (A : LineAssignment s t)
    (n m : ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ P : RationalPoint, (100 : ℝ) ^ (n - 1) ≤ A.height P ∧
    A.height P < (100 : ℝ) ^ (n - 1) * 100 ∧
    inDenClass (denScale t (n - 1)) (n - m) P.q ∧ z ∈ rectangle tolerance s t P}

private lemma exists_pow100_gt (x : ℝ) : ∃ n : ℕ, x < (100 : ℝ) ^ n := by
  have h : ∀ n : ℕ, (n : ℝ) + 1 ≤ (100 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact ⟨n, hn.trans_le (by linarith [h n])⟩

private lemma LineAssignment.mem_bad {s t : ℝ} (A : LineAssignment s t) (ht : 0 ≤ t)
    (hle : s ≤ t) (P : RationalPoint) {z : ℝ × ℝ} (hz : z ∈ rectangle tolerance s t P) :
    ∃ n m : ℕ, m < n ∧ A.height P < (100 : ℝ) ^ n ∧
      (100 : ℝ) ^ (n - 1) ≤ A.height P ∧ z ∈ A.bad n m := by
  have hex : ∃ n : ℕ, A.height P < (100 : ℝ) ^ n :=
    exists_pow100_gt _
  let n := Nat.find hex
  have hn : A.height P < (100 : ℝ) ^ n := Nat.find_spec hex
  have h1 : 1 ≤ A.height P := P.one_le_den.trans (A.den_le_height P)
  have hn0 : 0 < n := by
    by_contra! hh
    rw [show n = 0 by omega, pow_zero] at hn
    linarith
  have hlo : (100 : ℝ) ^ (n - 1) ≤ A.height P :=
    le_of_not_gt (Nat.find_min hex (by omega))
  have hpow : (100 : ℝ) ^ (n - 1) * 100 = (100 : ℝ) ^ n := by
    rw [← pow_succ, show n - 1 + 1 = n by omega]
  obtain ⟨k, hk, hk', hcl⟩ := exists_denClass
    (U := denScale t (n - 1)) (n := n - 1) (Real.one_le_rpow (one_le_scale _) (by positivity))
    (denScale_le A ht hle P hlo)
    (by rw [show n - 1 + 1 = n by omega]; exact (A.den_le_height P).trans_lt hn)
  refine ⟨n, n - k, by omega, hn, hlo, P, hlo, hpow.symm ▸ hn, ?_, hz⟩
  rwa [show n - (n - k) = k by omega]

private lemma LineAssignment.cover {s t : ℝ} (A : LineAssignment s t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hle : s ≤ t)
    {n m : ℕ} (hm : m < n) (z : ℝ × ℝ)
    (hgood : ∀ P : RationalPoint, A.height P < (100 : ℝ) ^ m →
      ∀ u ∈ square z (levelRadius m), u ∉ rectangle tolerance s t P) :
    ∃ L : IntegerLine, square z (levelRadius m) ∩ A.bad n m ⊆ L.strip (levelRadius n) := by
  classical
  let eligible (P : RationalPoint) : Prop :=
    ((100 : ℝ) ^ (n - 1) ≤ A.height P ∧ A.height P < (100 : ℝ) ^ (n - 1) * 100) ∧
    inDenClass (denScale t (n - 1)) (n - m) P.q ∧
    ∃ w ∈ square z (levelRadius m), w ∈ rectangle tolerance s t P
  by_cases h : ∃ q : ℕ, ∃ P : RationalPoint, P.q = q ∧ eligible P
  · obtain ⟨P, hq, ⟨hPlo, hPhi⟩, hPc, u, hu, hp⟩ := Nat.find_spec h
    refine ⟨A.line P, fun v ⟨hv, Q, hQlo, hQhi, hQc, hqv⟩ => ?_⟩
    have hqmin : P.q ≤ Q.q := hq ▸ Nat.find_min' h ⟨Q, rfl, ⟨hQlo, hQhi⟩, hQc, v, hv, hqv⟩
    have hi := pair_incidence A hs ht hst hle hm hqv hp hv hu
      (fun S hS => hgood S hS v hv) hQhi hPhi hQc hPc
    have hcoef {e : ℝ} (he : 0 ≤ e) (a : ℝ) (ha : |a| ≤ (P.q : ℝ) ^ e)
        {d : ℝ} (hd : 0 ≤ d) (h : d ≤ tolerance / ((Q.q : ℝ) * (Q.q : ℝ) ^ e)) :
        |a| * d ≤ tolerance / (Q.q : ℝ) := by
      have hqq : (P.q : ℝ) ≤ Q.q := by exact_mod_cast hqmin
      have hqe := Real.rpow_pos_of_pos Q.den_pos e
      calc
        _ ≤ (Q.q : ℝ) ^ e * (tolerance / ((Q.q : ℝ) * (Q.q : ℝ) ^ e)) :=
          mul_le_mul (ha.trans (Real.rpow_le_rpow P.den_pos.le hqq he)) h hd hqe.le
        _ = _ := by field_simp
    have hsub := (A.line P).eval_sub v.1 v.2 Q.x Q.y
    rw [hi, sub_zero] at hsub
    change |(A.line P).eval v.1 v.2| ≤ (A.line P).size * levelRadius n
    rw [hsub]
    have hQr : (P.q : ℝ) ≤ Q.q := by exact_mod_cast hqmin
    have ht0 := tolerance_pos
    calc
      _ ≤ |((A.line P).a : ℝ)| * |v.1 - Q.x| +
          |((A.line P).b : ℝ)| * |v.2 - Q.y| := abs_linear_le _ _ _ _
      _ ≤ 2 * tolerance / (Q.q : ℝ) := by
        rw [show 2 * tolerance / (Q.q : ℝ) = tolerance / (Q.q : ℝ) +
          tolerance / (Q.q : ℝ) by ring]
        exact add_le_add (hcoef hs _ (A.a_bound P) (abs_nonneg _) hqv.1)
          (hcoef ht _ (A.b_bound P) (abs_nonneg _) hqv.2)
      _ ≤ 2 * tolerance / (P.q : ℝ) := by gcongr; exact P.den_pos
      _ = (A.line P).size * (2 * tolerance / A.height P) := by
        unfold LineAssignment.height
        have hh := (A.line P).one_le_size
        field_simp [P.den_pos.ne', (zero_lt_one.trans_le hh).ne']
      _ ≤ (A.line P).size * levelRadius n := by
        have hr : levelRadius n = 2 * tolerance / (100 : ℝ) ^ (n - 1) := by
          have hh : n = (n - 1) + 1 := by omega
          unfold levelRadius
          conv_lhs => rw [hh, pow_succ]
          ring
        rw [hr]
        gcongr
        exact zero_le_one.trans (A.line P).one_le_size
  · refine ⟨⟨1, 0, 0, Or.inl (by decide)⟩, fun w ⟨hw, P, hlo, hhi, hclass, hp⟩ => ?_⟩
    exact False.elim (h ⟨P.q, P, rfl, ⟨hlo, hhi⟩, hclass, w, hw, hp⟩)

private lemma levelRadius_anti : Antitone levelRadius := by
  intro i j hij
  unfold levelRadius
  exact div_le_div_of_nonneg_left (by positivity [tolerance_pos]) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)

private noncomputable def subcenter (z : ℝ × ℝ) (r : ℝ) (ij : Fin 8 × Fin 8) : ℝ × ℝ :=
  (z.1 + (10 * (ij.1.val : ℝ) - 35) * r, z.2 + (10 * (ij.2.val : ℝ) - 35) * r)

private lemma subcenter_square (z : ℝ × ℝ) (m : ℕ) (ij : Fin 8 × Fin 8) :
    square (subcenter z (levelRadius (m + 1)) ij) (levelRadius (m + 1)) ⊆
      square z (levelRadius m) := by
  let r := levelRadius (m + 1)
  have hr : 0 < r := levelRadius_pos _
  have he : 100 * r = levelRadius m := by
    dsimp [r]
    rw [levelRadius_succ]
    ring
  have step (a x : ℝ) (i : Fin 8) (h : |x - (a + (10 * (i.val : ℝ) - 35) * r)| ≤ r) :
      |x - a| ≤ levelRadius m := by
    have h0 : 0 ≤ (i.val : ℝ) := by positivity
    have h7 : (i.val : ℝ) ≤ 7 := by exact_mod_cast (show i.val ≤ 7 by omega)
    calc
      _ ≤ |x - (a + (10 * (i.val : ℝ) - 35) * r)| +
          |a + (10 * (i.val : ℝ) - 35) * r - a| := abs_sub_le_add _ _ _
      _ ≤ r + 35 * r := by
        rw [show a + (10 * (i.val : ℝ) - 35) * r - a = (10 * (i.val : ℝ) - 35) * r by ring,
          abs_mul, abs_of_pos hr]
        exact add_le_add h (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,
          by linarith⟩) hr.le)
      _ ≤ _ := by rw [← he]; linarith
  exact fun w hw => ⟨step z.1 w.1 ij.1 hw.1, step z.2 w.2 ij.2 hw.2⟩

private lemma fin_separation {i j : Fin 8}
    (h : |(i.val : ℝ) - j.val| < 1) : i = j := by
  have h' := abs_lt.mp h
  have h₁ : (i.val : ℝ) < (j.val : ℝ) + 1 := by linarith [h'.2]
  have h₂ : (j.val : ℝ) < (i.val : ℝ) + 1 := by linarith [h'.1]
  apply Fin.ext
  exact le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast h₁))
    (Nat.lt_succ_iff.mp (by exact_mod_cast h₂))

private lemma strip_child_card (L : IntegerLine) (z : ℝ × ℝ) {r b : ℝ}
    (hr : 0 < r) (hb : b ≤ r)
    [DecidablePred (fun ij : Fin 8 × Fin 8 =>
      (square (subcenter z r ij) r ∩ L.strip b).Nonempty)] :
    (Finset.univ.filter (fun ij : Fin 8 × Fin 8 =>
      (square (subcenter z r ij) r ∩ L.strip b).Nonempty)).card ≤ 8 := by
  let S := Finset.univ.filter (fun ij : Fin 8 × Fin 8 =>
    (square (subcenter z r ij) r ∩ L.strip b).Nonempty)
  have hsize := L.one_le_size
  have hcenter {ij} (hi : ij ∈ S) :
      |L.eval (subcenter z r ij).1 (subcenter z r ij).2| ≤ 3 * L.size * r := by
    obtain ⟨x, hx, hl⟩ := (Finset.mem_filter.mp hi).2
    have hd := L.eval_difference_le (z := x) (w := subcenter z r ij) hx.1 hx.2
    rw [abs_sub_comm] at hd
    have he := (abs_sub_le_add (L.eval (subcenter z r ij).1 (subcenter z r ij).2)
      (L.eval x.1 x.2) 0)
    simp only [sub_zero] at he
    have hl' : |L.eval x.1 x.2| ≤ L.size * b := hl
    linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ L.size by linarith)]
  have hdiff {i j} (hi : i ∈ S) (hj : j ∈ S) :
      |L.eval (subcenter z r i).1 (subcenter z r i).2 -
        L.eval (subcenter z r j).1 (subcenter z r j).2| ≤ 6 * L.size * r := by
    have h := abs_sub (L.eval (subcenter z r i).1 (subcenter z r i).2)
      (L.eval (subcenter z r j).1 (subcenter z r j).2)
    linarith [hcenter hi, hcenter hj]
  have sep {a : ℝ} {i j : Fin 8} (ha : |a| = L.size)
      (hd : |a * ((10 * (i.val : ℝ) - 10 * j.val) * r)| ≤ 6 * L.size * r) : i = j := by
    rw [show (10 * (i.val : ℝ) - 10 * j.val) * r =
      (10 * r) * ((i.val : ℝ) - j.val) by ring, abs_mul, abs_mul, ha,
      abs_of_pos (by positivity : 0 < 10 * r)] at hd
    have hpos : 0 < L.size * r := mul_pos (by linarith) hr
    apply fin_separation
    by_contra! hh
    have hmul := mul_le_mul_of_nonneg_left hh hpos.le
    nlinarith only [hd, hmul, hpos]
  by_cases hab : |(L.b : ℝ)| ≤ |(L.a : ℝ)|
  · have hs : |(L.a : ℝ)| = L.size := (max_eq_left hab).symm
    have hi : (S : Set (Fin 8 × Fin 8)).InjOn Prod.snd := by
      intro i hi j hj he
      have hd := hdiff (Finset.mem_coe.mp hi) (Finset.mem_coe.mp hj)
      rw [L.eval_sub] at hd
      dsimp [subcenter] at hd
      have he' : i.2 = j.2 := he
      rw [he', sub_self, mul_zero, add_zero] at hd
      apply Prod.ext _ he'
      apply sep hs
      convert hd using 2
      ring
    simpa using Finset.card_le_card_of_injOn Prod.snd
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hi
  · have hs : |(L.b : ℝ)| = L.size := (max_eq_right (le_of_not_ge hab)).symm
    have hi : (S : Set (Fin 8 × Fin 8)).InjOn Prod.fst := by
      intro i hi j hj he
      have hd := hdiff (Finset.mem_coe.mp hi) (Finset.mem_coe.mp hj)
      rw [L.eval_sub] at hd
      dsimp [subcenter] at hd
      have he' : i.1 = j.1 := he
      rw [he', sub_self, mul_zero, zero_add] at hd
      apply Prod.ext he'
      apply sep hs
      convert hd using 2
      ring
    simpa using Finset.card_le_card_of_injOn Prod.fst
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hi

private structure ScheduledStrip where
  due : ℕ
  line : IntegerLine

private noncomputable def ScheduledStrip.region (e : ScheduledStrip) : Set (ℝ × ℝ) :=
  e.line.strip (levelRadius e.due)

private def stripCost (N : ℕ) (E : List ScheduledStrip) : ℕ :=
  (E.map (fun e => 2 ^ (N - e.due))).sum

-- Each active strip meets at most eight of the 64 candidate squares.
-- Weighting future strips by their deadlines lets us choose one square for both families.
private lemma choose_square (N m : ℕ) (hm : m < N) (z : ℝ × ℝ)
    (E : List ScheduledStrip) (htime : ∀ e ∈ E, m < e.due)
    (hcost : stripCost N E ≤ 3 * 2 ^ (N - m)) :
    ∃ ij : Fin 8 × Fin 8, ∃ F : List ScheduledStrip,
      (∀ e ∈ F, e ∈ E) ∧ stripCost N F < 2 ^ (N - (m + 1)) ∧
      ∀ e ∈ E, (square (subcenter z (levelRadius (m + 1)) ij) (levelRadius (m + 1)) ∩
        e.region).Nonempty → e ∈ F := by
  classical
  let S (ij : Fin 8 × Fin 8) := square (subcenter z (levelRadius (m + 1)) ij) (levelRadius (m + 1))
  let F (ij : Fin 8 × Fin 8) (E : List ScheduledStrip) :=
    E.filter (fun e => decide (S ij ∩ e.region).Nonempty)
  have hsum (E : List ScheduledStrip) (htime : ∀ e ∈ E, m < e.due) :
      (∑ ij : Fin 8 × Fin 8, stripCost N (F ij E)) ≤ 8 * stripCost N E := by
    induction E with
    | nil => simp [F, stripCost]
    | cons e E ih =>
      have hcard := strip_child_card e.line z (levelRadius_pos (m + 1))
        (levelRadius_anti (htime e (by simp)))
      have hcard' :
          (∑ ij : Fin 8 × Fin 8, if (S ij ∩ e.region).Nonempty
            then 2 ^ (N - e.due) else 0) ≤ 8 * 2 ^ (N - e.due) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ hcard
      have he (ij : Fin 8 × Fin 8) : stripCost N (F ij (e :: E)) =
          (if (S ij ∩ e.region).Nonempty then 2 ^ (N - e.due) else 0) +
            stripCost N (F ij E) := by
        by_cases h : (S ij ∩ e.region).Nonempty <;> simp [F, stripCost, h]
      simp only [he, Finset.sum_add_distrib]
      have ht := ih (fun a ha => htime a (by simp [ha]))
      simp only [stripCost, List.map_cons, List.sum_cons, Nat.mul_add]
      exact add_le_add hcard' ht
  have hex : ∃ ij, stripCost N (F ij E) < 2 ^ (N - (m + 1)) := by
    by_contra! h
    have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    have hh := hsum E htime
    have he : N - m = N - (m + 1) + 1 := by omega
    have hp : 0 < (2 : ℕ) ^ (N - (m + 1)) := by positivity
    rw [he, pow_succ] at hcost
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] at ha
    omega
  obtain ⟨ij, hij⟩ := hex
  refine ⟨ij, F ij E, ?_, hij, ?_⟩
  · intro e he
    exact (List.mem_filter.mp he).1
  · intro e he h
    exact List.mem_filter.mpr ⟨he, decide_eq_true h⟩

private def schedule (N : ℕ) (line : Fin 2 → ℕ → IntegerLine) : ℕ → List ScheduledStrip
  | 0 => []
  | k + 1 => ⟨N - k, line 0 (N - k)⟩ :: ⟨N - k, line 1 (N - k)⟩ :: schedule N line k

private lemma mem_schedule (N : ℕ) (L : Fin 2 → ℕ → IntegerLine)
    (K : ℕ) (e : ScheduledStrip) :
    e ∈ schedule N L K ↔ ∃ j < K, ∃ i : Fin 2, e = ⟨N - j, L i (N - j)⟩ := by
  induction K with
  | zero => simp [schedule]
  | succ K ih =>
    simp only [schedule, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨j, hj, i, h⟩)
      · exact ⟨K, by omega, 0, h⟩
      · exact ⟨K, by omega, 1, h⟩
      · exact ⟨j, by omega, i, h⟩
    · rintro ⟨j, hj, i, h⟩
      by_cases hj' : j = K
      · subst j
        fin_cases i
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, by omega, i, h⟩)

private lemma schedule_cost (N : ℕ) (L : Fin 2 → ℕ → IntegerLine) (K : ℕ) (hK : K ≤ N) :
    stripCost N (schedule N L K) ≤ 2 * 2 ^ K := by
  induction K with
  | zero => simp [schedule, stripCost]
  | succ K ih =>
    simp only [schedule, stripCost, List.map_cons, List.sum_cons, show N - (N - K) = K by omega]
    have h := ih (by omega)
    rw [pow_succ]
    change (List.map (fun e : ScheduledStrip => 2 ^ (N - e.due)) (schedule N L K)).sum ≤ _ at h
    omega

private lemma due_gt_of_cost {N m : ℕ} {E : List ScheduledStrip}
    (h : stripCost N E < 2 ^ (N - m)) {e : ScheduledStrip} (he : e ∈ E) : m < e.due := by
  by_contra! hle
  have hh : 2 ^ (N - e.due) ≤ stripCost N E :=
    List.le_sum_of_mem (List.mem_map_of_mem he)
  have hh' : (2 : ℕ) ^ (N - m) ≤ 2 ^ (N - e.due) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_le_of_gt h) (hh'.trans hh)

private structure AvoidanceFamily where
  height : RationalPoint → ℝ
  rectangle : RationalPoint → Set (ℝ × ℝ)
  interior : RationalPoint → Set (ℝ × ℝ)
  isOpen_interior (P) : IsOpen (interior P)
  interior_subset (P) : interior P ⊆ rectangle P
  bad : ℕ → ℕ → Set (ℝ × ℝ)
  classify {P z} : z ∈ rectangle P →
    ∃ n m : ℕ, m < n ∧ (100 : ℝ) ^ (n - 1) ≤ height P ∧ z ∈ bad n m
  cover {n m} (hm : m < n) (z : ℝ × ℝ)
    (hgood : ∀ P, height P < (100 : ℝ) ^ m →
      ∀ u ∈ square z (levelRadius m), u ∉ rectangle P) :
    ∃ L : IntegerLine, square z (levelRadius m) ∩ bad n m ⊆ L.strip (levelRadius n)

private lemma finite_avoidance (A : Fin 2 → AvoidanceFamily) (N : ℕ) :
    ∃ z ∈ square (0, 0) (levelRadius 0),
      ∀ (i : Fin 2) (P : RationalPoint), (A i).height P < (100 : ℝ) ^ N →
        z ∉ (A i).rectangle P := by
  classical
  let good (m : ℕ) (z : ℝ × ℝ) (E : List ScheduledStrip) : Prop :=
    square z (levelRadius m) ⊆ square (0, 0) (levelRadius 0) ∧
    stripCost N E < 2 ^ (N - m) ∧
    ∀ i n k, k < m → k < n → n ≤ N → ∀ w ∈ square z (levelRadius m),
      w ∈ (A i).bad n k → ∃ e ∈ E, e.due = n ∧ w ∈ e.region
  have hav {m z E} (hm : m ≤ N) (hg : good m z E) (i : Fin 2)
      (P : RationalPoint) (hP : (A i).height P < (100 : ℝ) ^ m)
      {w} (hw : w ∈ square z (levelRadius m)) : w ∉ (A i).rectangle P := by
    intro hp
    obtain ⟨n, k, hkn, hn, hb⟩ := (A i).classify hp
    have hnm : n ≤ m := by
      by_contra! h
      exact (not_lt_of_ge (le_trans
        (pow_le_pow_right₀ (show (1 : ℝ) ≤ 100 by norm_num) (show m ≤ n - 1 by omega))
        hn)) hP
    obtain ⟨e, he, edue, _⟩ := hg.2.2 i n k (hkn.trans_le hnm) hkn (hnm.trans hm) w hw hb
    have he' := due_gt_of_cost hg.2.1 he
    omega
  have hex (m : ℕ) (hm : m ≤ N) : ∃ z E, good m z E := by
    induction m with
    | zero =>
      refine ⟨(0, 0), [], Set.Subset.rfl, ?_, ?_⟩
      · simp [stripCost]
      · intro i n k hk
        omega
    | succ m ih =>
      obtain ⟨z, E, hg⟩ := ih (by omega)
      have hL (i : Fin 2) (n : ℕ) : ∃ L : IntegerLine, m < n →
          square z (levelRadius m) ∩ (A i).bad n m ⊆ L.strip (levelRadius n) := by
        by_cases h : m < n
        · obtain ⟨L, hL⟩ := (A i).cover h z (fun P hP u hu =>
            hav (by omega) hg i P hP hu)
          exact ⟨L, fun _ => hL⟩
        · exact ⟨⟨1, 0, 0, Or.inl (by decide)⟩, fun hn => (h hn).elim⟩
      choose L hL using hL
      let T := schedule N L (N - m)
      have hT (e : ScheduledStrip) (he : e ∈ T) : m < e.due := by
        obtain ⟨j, hj, i, rfl⟩ := (mem_schedule _ _ _ _).mp he
        change m < N - j
        omega
      have hcost : stripCost N (E ++ T) ≤ 3 * 2 ^ (N - m) := by
        have h := schedule_cost N L (N - m) (by omega)
        have h' : stripCost N (E ++ T) = stripCost N E + stripCost N T := by simp [stripCost]
        rw [h']
        have he := hg.2.1
        change stripCost N T ≤ _ at h
        omega
      obtain ⟨ij, F, _, hFcost, hF⟩ := choose_square N m (by omega) z (E ++ T)
        (fun e he => (List.mem_append.mp he).elim (due_gt_of_cost hg.2.1) (hT e)) hcost
      let z' := subcenter z (levelRadius (m + 1)) ij
      have hs := subcenter_square z m ij
      refine ⟨z', F, hs.trans hg.1, hFcost, ?_⟩
      intro i n k hk hkn hn w hw hb
      have hw' := hs hw
      by_cases h : k < m
      · obtain ⟨e, he, hd, hwe⟩ := hg.2.2 i n k h hkn hn w hw' hb
        exact ⟨e, hF e (List.mem_append_left _ he) ⟨w, hw, hwe⟩, hd, hwe⟩
      · have heq : k = m := by omega
        subst k
        let e : ScheduledStrip := ⟨n, L i n⟩
        have he : e ∈ T := (mem_schedule _ _ _ _).mpr
          ⟨N - n, by omega, i, by simp [e, show N - (N - n) = n by omega]⟩
        have hwe : w ∈ e.region := hL i n hkn ⟨hw', hb⟩
        exact ⟨e, hF e (List.mem_append_right _ he) ⟨w, hw, hwe⟩, rfl, hwe⟩
  obtain ⟨z, E, hg⟩ := hex N le_rfl
  have hz : z ∈ square z (levelRadius N) := by
    exact ⟨by simpa using (levelRadius_pos N).le, by simpa using (levelRadius_pos N).le⟩
  exact ⟨z, hg.1 hz, fun i P hP => hav le_rfl hg i P hP hz⟩

private lemma square_eq_intervals (z : ℝ × ℝ) (r : ℝ) :
    square z r = Set.Icc (z.1 - r) (z.1 + r) ×ˢ Set.Icc (z.2 - r) (z.2 + r) := by
  ext u
  change (|u.1 - z.1| ≤ r ∧ |u.2 - z.2| ≤ r) ↔
    (z.1 - r ≤ u.1 ∧ u.1 ≤ z.1 + r) ∧ (z.2 - r ≤ u.2 ∧ u.2 ≤ z.2 + r)
  rw [abs_le, abs_le]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma simultaneous_avoidance (A : Fin 2 → AvoidanceFamily) :
    ∃ z : ℝ × ℝ, ∀ (i : Fin 2) (P : RationalPoint), z ∉ (A i).interior P := by
  let B := square (0, 0) (levelRadius 0)
  let K (n : ℕ) := B ∩ ⋂ (i : Fin 2) (P : RationalPoint)
    (_ : (A i).height P < (100 : ℝ) ^ n), ((A i).interior P)ᶜ
  have hB : IsCompact B := by
    dsimp only [B]
    rw [square_eq_intervals]
    exact isCompact_Icc.prod isCompact_Icc
  have hK (n : ℕ) : IsClosed (K n) :=
    hB.isClosed.inter (isClosed_iInter fun i => isClosed_iInter fun P =>
      isClosed_iInter fun _ => (A i).isOpen_interior P |>.isClosed_compl)
  have hanti (n : ℕ) : K (n + 1) ⊆ K n := by
    intro z ⟨hz, h⟩
    refine ⟨hz, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun P =>
      Set.mem_iInter.mpr fun hp => ?_⟩
    exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp h i) P)
      (hp.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)))
  have hnon (n : ℕ) : (K n).Nonempty := by
    obtain ⟨z, hz, h⟩ := finite_avoidance A n
    refine ⟨z, hz, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun P =>
      Set.mem_iInter.mpr fun hp hi => ?_⟩
    exact h i P hp ((A i).interior_subset P hi)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hanti hnon (hB.of_isClosed_subset (hK 0) Set.inter_subset_left) hK
  refine ⟨z, fun i P => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow100_gt ((A i).height P)
  have h := (Set.mem_iInter.mp hz n : z ∈ K n).2
  exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp h i) P) hn

private def orient (flip : Bool) (z : ℝ × ℝ) : ℝ × ℝ :=
  if flip then z.swap else z

private lemma orient_involutive (flip : Bool) (z : ℝ × ℝ) :
    orient flip (orient flip z) = z := by
  cases flip <;> simp [orient]

private lemma orient_square (flip : Bool) (z w : ℝ × ℝ) (r : ℝ) :
    orient flip w ∈ square (orient flip z) r ↔ w ∈ square z r := by
  cases flip <;> simp [orient, square, and_comm]

private def IntegerLine.orient (L : IntegerLine) (flip : Bool) : IntegerLine :=
  if flip then ⟨L.b, L.a, L.d, L.nonzero.symm⟩ else L

private lemma orient_strip (L : IntegerLine) (flip : Bool) (w : ℝ × ℝ) (r : ℝ) :
    w ∈ (L.orient flip).strip r ↔ orient flip w ∈ L.strip r := by
  cases flip <;>
    simp [IntegerLine.orient, orient, IntegerLine.strip, IntegerLine.eval, IntegerLine.size,
      add_comm, max_comm]

private noncomputable def openRectangle (s t : ℝ) (P : RationalPoint) : Set (ℝ × ℝ) :=
  {z | |z.1 - P.x| < tolerance / ((P.q : ℝ) * (P.q : ℝ) ^ s) ∧
    |z.2 - P.y| < tolerance / ((P.q : ℝ) * (P.q : ℝ) ^ t)}

private noncomputable def family {s t : ℝ} (A : LineAssignment s t) (flip : Bool)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hle : s ≤ t) : AvoidanceFamily where
  height := A.height
  rectangle P := orient flip ⁻¹' rectangle tolerance s t P
  interior P := orient flip ⁻¹' openRectangle s t P
  isOpen_interior P := by
    have ho : Continuous (orient flip) := by
      cases flip
      · exact (continuous_id : Continuous (id : ℝ × ℝ → ℝ × ℝ))
      · exact (continuous_swap : Continuous (Prod.swap : ℝ × ℝ → ℝ × ℝ))
    apply IsOpen.preimage ho
    exact (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const)
  interior_subset _ _ h := ⟨h.1.le, h.2.le⟩
  bad n m := orient flip ⁻¹' A.bad n m
  classify h := by
    obtain ⟨n, m, hk, _, hh, hb⟩ := A.mem_bad ht hle _ h
    exact ⟨n, m, hk, hh, hb⟩
  cover hm z hgood := by
    obtain ⟨L, hL⟩ := A.cover hs ht hst hle hm (orient flip z) (by
      intro P hp w hw
      have hw' := (orient_square flip (orient flip z) w _).mpr hw
      rw [orient_involutive] at hw'
      have he := hgood P hp (orient flip w) hw'
      change orient flip (orient flip w) ∉ rectangle tolerance s t P at he
      rwa [orient_involutive] at he)
    exact ⟨L.orient flip, fun w ⟨hw, hb⟩ => (orient_strip L flip w _).mpr
      (hL ⟨(orient_square flip z w _).mpr hw, hb⟩)⟩

private lemma bad_of_family {s t : ℝ} (A : LineAssignment s t) (flip : Bool)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hle : s ≤ t) (z : ℝ × ℝ)
    (hz : ∀ P, z ∉ (family A flip hs ht hst hle).interior P) :
    IsWeightedBadlyApproximable s t (orient flip z) := by
  have hc := tolerance_pos
  refine bad_of_rectangle_avoidance (c := tolerance / 2) (by positivity) hs ht hst _ ?_
  intro P hp
  apply hz P
  change orient flip z ∈ openRectangle s t P
  refine ⟨hp.1.trans_lt ?_, hp.2.trans_lt ?_⟩ <;>
    exact div_lt_div_of_pos_right (by linarith) (by positivity [P.den_pos])

private lemma exists_family (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    ∃ A : AvoidanceFamily, ∀ z, (∀ P, z ∉ A.interior P) →
      IsWeightedBadlyApproximable s t z := by
  by_cases h : s ≤ t
  · obtain ⟨A⟩ := exists_lineAssignment hst
    refine ⟨family A false hs ht hst h, fun z hz => ?_⟩
    simpa [orient] using bad_of_family A false hs ht hst h z hz
  · have h' : t ≤ s := le_of_not_ge h
    have hst' : t + s = 1 := by linarith
    obtain ⟨A⟩ := exists_lineAssignment hst'
    refine ⟨family A true ht hs hst' h', fun z hz => ?_⟩
    simpa [orient, IsWeightedBadlyApproximable, max_comm] using
      bad_of_family A true ht hs hst' h' z hz

end Helpers

/--
Resolved true: Badziahin, Pollington and Velani proved Schmidt's conjecture,
`Bad(i₁, j₁) ∩ Bad(i₂, j₂) ≠ ∅`. Their Theorem 1 gives more, not proved here: any finite
intersection of the sets `Bad(i, j)` (`0 ≤ i, j ≤ 1`, `i + j = 1`) has full Hausdorff dimension
`2`. Source: AIM workshop Emerging applications of measure rigidity (June 2004), open problems,
Conjecture 32 (W. M. Schmidt), https://aimath.org/WWN/measrigid/measrigid.pdf; resolution: D.
Badziahin, A. Pollington and S. Velani, On a problem in simultaneous Diophantine approximation:
Schmidt's conjecture, Ann. of Math. (2) 174 (2011), no. 3, 1837-1883, arXiv:1001.2694, Theorem 1:
for finitely many pairs (i_t, j_t) with 0 ≤ i_t, j_t ≤ 1, i_t + j_t = 1, the intersection of the
sets Bad(i_t, j_t) has Hausdorff dimension 2 (with x^{1/0} := 0), which the paper states establishes
Schmidt's conjecture Bad(i₁, j₁) ∩ Bad(i₂, j₂) ≠ ∅, https://doi.org/10.4007/annals.2011.174.3.9.
-/
public theorem schmidtWeightedBadIntersect_holds : schmidtWeightedBadIntersect := by
  intro i₁ j₁ i₂ j₂ hi₁ hj₁ h₁ hi₂ hj₂ h₂
  obtain ⟨A, hA⟩ := exists_family i₁ j₁ hi₁ hj₁ h₁
  obtain ⟨B, hB⟩ := exists_family i₂ j₂ hi₂ hj₂ h₂
  let F : Fin 2 → AvoidanceFamily := ![A, B]
  obtain ⟨z, hz⟩ := simultaneous_avoidance F
  exact ⟨z, hA z (hz 0), hB z (hz 1)⟩

end MathlibExt.NumberTheory.SchmidtWeightedBadlyApproximableAIMOtherProblem120Wanted
