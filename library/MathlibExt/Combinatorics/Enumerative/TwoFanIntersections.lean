/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Intersections of two fans of rays

For two fans of positive sizes based at `(-1, 0)` and `(1, 0)`, each with its rays
equally spaced in angle, the first fan starting leftward and the second rightward, we
count their distinct off-axis intersection points together with the two origins. The
upper-half-plane count comes from a strict angle inequality; reflection supplies the
lower-half-plane count.

## References

* Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
  (2026), Article 26.1.8, §2.10 and Theorem 16, pp. 18–20, equations (29)–(33).
-/

namespace MetaMathlibExt

open Real

namespace TwoFan

private def ray (a θ : ℝ) : Set (ℝ × ℝ) :=
  {X | ∃ r : ℝ, 0 ≤ r ∧ X = (a + r * cos θ, r * sin θ)}

/-- The angle of ray `j` in a regular fan of `n` rays, measured from its initial direction. -/
@[expose] public noncomputable def angle (n j : ℕ) : ℝ := 2 * π * j / n

private def upperIndices (n : ℕ) : Finset ℕ := Finset.Icc 1 ((n - 1) / 2)

private theorem mem_upperIndices {n j : ℕ} : j ∈ upperIndices n ↔ 0 < j ∧ 2 * j < n := by
  simp only [upperIndices, Finset.mem_Icc]
  omega

/-- The upper-half-plane ray indices give angles strictly between `0` and `π`. -/
public theorem angle_mem_Ioo {n j : ℕ} (hj : j ∈ Finset.Icc 1 ((n - 1) / 2)) :
    angle n j ∈ Set.Ioo 0 π := by
  obtain ⟨hj, hjn⟩ := mem_upperIndices.mp hj
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hjn' : 2 * (j : ℝ) < n := by exact_mod_cast hjn
  refine ⟨by unfold angle; positivity, (div_lt_iff₀ hn).mpr ?_⟩
  nlinarith only [mul_lt_mul_of_pos_left hjn' pi_pos]

private theorem ray_equation {a θ : ℝ} {X : ℝ × ℝ} (hθ : 0 < sin θ) (hX : 0 < X.2) :
    X ∈ ray a θ ↔ (X.1 - a) * sin θ = X.2 * cos θ := by
  constructor
  · rintro ⟨r, -, rfl⟩
    dsimp
    ring
  · intro h
    refine ⟨X.2 / sin θ, (div_pos hX hθ).le, Prod.ext ?_ ?_⟩
    · change X.1 = a + (X.2 / sin θ) * cos θ
      field_simp
      linarith only [h]
    · exact (div_mul_cancel₀ _ hθ.ne').symm

private theorem ray_angle_unique {a α β : ℝ} {X : ℝ × ℝ} (hX : 0 < X.2)
    (hα : 0 < α ∧ α < π) (hβ : 0 < β ∧ β < π)
    (hA : X ∈ ray a α) (hB : X ∈ ray a β) : α = β := by
  have ha := sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hb := sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
  have eA := (ray_equation ha hX).mp hA
  have eB := (ray_equation hb hX).mp hB
  have e : X.2 * sin (β - α) = 0 := by
    rw [sin_sub]
    linear_combination sin α * eB - sin β * eA
  have hz := (mul_eq_zero.mp e).resolve_left hX.ne'
  rcases lt_trichotomy α β with h | h | h
  · exact ((sin_pos_of_pos_of_lt_pi (by linarith : 0 < β - α) (by linarith)).ne' hz).elim
  · exact h
  · exact ((sin_neg_of_neg_of_neg_pi_lt (by linarith : β - α < 0) (by linarith)).ne hz).elim

private noncomputable def intersection (α β : ℝ) : ℝ × ℝ :=
  let y := 2 * sin α * sin β / sin (β - α)
  (-1 + y * cos α / sin α, y)

private theorem upper_intersection {α β : ℝ} (hα : 0 < α ∧ α < π) (hβ : 0 < β ∧ β < π)
    (X : ℝ × ℝ) :
    (0 < X.2 ∧ X ∈ ray (-1) α ∧ X ∈ ray 1 β) ↔ α < β ∧ X = intersection α β := by
  have ha := sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hb := sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
  constructor
  · rintro ⟨hX, hP, hQ⟩
    have eP := (ray_equation ha hX).mp hP
    have eQ := (ray_equation hb hX).mp hQ
    have hy : X.2 * sin (β - α) = 2 * sin α * sin β := by
      rw [sin_sub]
      linear_combination sin α * eQ - sin β * eP
    have hsin : 0 < sin (β - α) := (mul_pos_iff_of_pos_left hX).mp
      (hy.symm ▸ (by positivity : 0 < 2 * sin α * sin β))
    have hlt : α < β := by
      by_contra! h
      exact hsin.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
    have hy' : X.2 = 2 * sin α * sin β / sin (β - α) := (eq_div_iff hsin.ne').mpr hy
    refine ⟨hlt, Prod.ext ?_ hy'⟩
    change X.1 = -1 + (2 * sin α * sin β / sin (β - α)) * cos α / sin α
    rw [← hy']
    field_simp
    linarith only [eP]
  · rintro ⟨hlt, rfl⟩
    have hc : 0 < sin (β - α) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    let y := 2 * sin α * sin β / sin (β - α)
    have hy : 0 < y := by dsimp [y]; positivity
    have he : y * (sin β * cos α - cos β * sin α) = 2 * sin α * sin β := by
      rw [← sin_sub]
      exact (eq_div_iff hc.ne').mp rfl
    refine ⟨hy, (ray_equation ha hy).mpr ?_, (ray_equation hb hy).mpr ?_⟩
    · change (-1 + y * cos α / sin α - -1) * sin α = y * cos α
      field_simp
      ring
    · change (-1 + y * cos α / sin α - 1) * sin β = y * cos β
      field_simp
      linear_combination he

private theorem mem_upperIndices_of_sin_pos {n j : ℕ} (hj : j < n)
    (hs : 0 < sin (angle n j)) : j ∈ upperIndices n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hj' : (j : ℝ) < n := by exact_mod_cast hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp [angle] at hs
  refine mem_upperIndices.mpr ⟨Nat.pos_of_ne_zero hj0, ?_⟩
  by_contra! h
  have ha : π ≤ angle n j := (le_div_iff₀ hn).mpr (by
    have h' : (n : ℝ) ≤ 2 * j := by exact_mod_cast h
    nlinarith only [mul_le_mul_of_nonneg_left h' pi_pos.le])
  have hb : angle n j < 2 * π := (div_lt_iff₀ hn).mpr
    (by nlinarith only [mul_lt_mul_of_pos_left hj' pi_pos])
  have hp := sin_nonneg_of_nonneg_of_le_pi (x := 2 * π - angle n j) (by linarith) (by linarith)
  rw [sin_two_pi_sub] at hp
  exact hs.not_ge (neg_nonneg.mp hp)

private theorem upper_indices_of_mem_ray {n j : ℕ} {a : ℝ} {X : ℝ × ℝ} (hj : j < n)
    (hX : 0 < X.2) (h : X ∈ ray a (angle n j)) : j ∈ upperIndices n := by
  obtain ⟨r, hr, h⟩ := h
  rw [h] at hX
  exact mem_upperIndices_of_sin_pos hj
    (pos_of_mul_pos_right hX hr)

private theorem upper_indices_of_mem_left_ray {n j : ℕ} {a : ℝ} {X : ℝ × ℝ} (hj : j < n)
    (hX : 0 < X.2) (h : X ∈ ray a (π - angle n j)) : j ∈ upperIndices n := by
  obtain ⟨r, hr, h⟩ := h
  rw [h] at hX
  change 0 < r * sin (π - angle n j) at hX
  rw [sin_pi_sub] at hX
  exact mem_upperIndices_of_sin_pos hj (pos_of_mul_pos_right hX hr)

private theorem angle_injective {n : ℕ} (hn : 0 < n) : Function.Injective (angle n) := by
  intro i j h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h' := (div_left_inj₀ hn').mp h
  exact_mod_cast (mul_left_cancel₀ (by positivity : 2 * π ≠ 0) h')

private theorem angle_lt_iff {m n s t : ℕ} (hn : 0 < n) :
    π - angle m s < angle n t ↔ (n : ℚ) / 2 - (n * s : ℚ) / m < t := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < 2 * π := by positivity
  have hl : π - angle m s = (2 * π) * (1 / 2 - (s : ℝ) / m) := by unfold angle; ring
  have hr : angle n t = (2 * π) * ((t : ℝ) / n) := by unfold angle; ring
  rw [hl, hr, mul_lt_mul_iff_right₀ hp, lt_div_iff₀ hnR, sub_mul, div_mul_eq_mul_div,
    div_mul_eq_mul_div, one_mul, mul_comm (s : ℝ), ← Rat.cast_natCast (α := ℝ) t,
    ← Rat.cast_natCast (α := ℝ) m, ← Rat.cast_natCast (α := ℝ) n, ← Rat.cast_natCast (α := ℝ) s]
  norm_cast

private def threshold (m n s : ℕ) : ℚ := (n : ℚ) / 2 - (n * s : ℚ) / m

private theorem threshold_bounds {m n s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs : s ∈ upperIndices m) :
    0 < threshold m n s ∧ threshold m n s < (n : ℚ) / 2 := by
  obtain ⟨hs0, hs2⟩ := mem_upperIndices.mp hs
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hs0' : (0 : ℚ) < s := by exact_mod_cast hs0
  have hs2' : 2 * (s : ℚ) < m := by exact_mod_cast hs2
  refine ⟨sub_pos.mpr ((div_lt_iff₀ hm').mpr ?_), sub_lt_self _ (by positivity)⟩
  nlinarith only [mul_lt_mul_of_pos_left hs2' hn']

private def secondIndices (m n s : ℕ) : Finset ℤ :=
  Finset.Icc (⌊threshold m n s⌋ + 1) (((n - 1) / 2 : ℕ) : ℤ)

private theorem mem_secondIndices {m n s t : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs : s ∈ upperIndices m) :
    (t : ℤ) ∈ secondIndices m n s ↔ t ∈ upperIndices n ∧ threshold m n s < t := by
  have hlow := (Int.floor_nonneg.mpr (threshold_bounds hm hn hs).1.le)
  simp only [secondIndices, Finset.mem_Icc, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast,
    upperIndices, Int.ofNat_le]
  constructor
  · rintro ⟨ht, h⟩
    have ht0 : (0 : ℚ) < t := (threshold_bounds hm hn hs).1.trans ht
    have := (show 0 < t by exact_mod_cast ht0)
    exact ⟨⟨by omega, h⟩, ht⟩
  · rintro ⟨⟨-, h⟩, ht⟩
    exact ⟨ht, h⟩

private theorem secondIndices_pos {m n s : ℕ} {t : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hs : s ∈ upperIndices m) (ht : t ∈ secondIndices m n s) : 0 < t := by
  have h := Int.floor_nonneg.mpr (threshold_bounds hm hn hs).1.le
  have ht' := (Finset.mem_Icc.mp ht).1
  omega

private def upperPairs (m n : ℕ) : Finset (Σ _ : ℕ, ℤ) :=
  (upperIndices m).sigma (secondIndices m n)

private theorem left_angle_bounds {m s : ℕ} (hs : s ∈ upperIndices m) :
    0 < π - angle m s ∧ π - angle m s < π :=
  ⟨sub_pos.mpr (angle_mem_Ioo hs).2, sub_lt_self _ (angle_mem_Ioo hs).1⟩

private noncomputable def pairPoint (m n : ℕ) (p : Σ _ : ℕ, ℤ) : ℝ × ℝ :=
  intersection (π - angle m p.1) (angle n p.2.toNat)

private def meets (m n : ℕ) (X : ℝ × ℝ) : Prop :=
  ∃ s < m, ∃ t < n, X ∈ ray (-1) (π - angle m s) ∧ X ∈ ray 1 (angle n t)

private theorem pairPoint_spec {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {p : Σ _ : ℕ, ℤ}
    (hp : p ∈ upperPairs m n) :
    0 < (pairPoint m n p).2 ∧
      pairPoint m n p ∈ ray (-1) (π - angle m p.1) ∧
      pairPoint m n p ∈ ray 1 (angle n p.2.toNat) := by
  obtain ⟨hs, ht⟩ := Finset.mem_sigma.mp hp
  have ht' : (p.2.toNat : ℤ) ∈ secondIndices m n p.1 := by
    rwa [Int.toNat_of_nonneg (secondIndices_pos hm hn hs ht).le]
  obtain ⟨ht'', hlt⟩ := (mem_secondIndices hm hn hs).mp ht'
  exact (upper_intersection (left_angle_bounds hs) (angle_mem_Ioo ht'') _).mpr
    ⟨(angle_lt_iff hn).mpr hlt, rfl⟩

private theorem pairPoint_injOn {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Set.InjOn (pairPoint m n) ↑(upperPairs m n) := by
  rintro ⟨s, t⟩ hp ⟨s', t'⟩ hp' h
  obtain ⟨hs, ht⟩ := Finset.mem_sigma.mp hp
  obtain ⟨hs', ht'⟩ := Finset.mem_sigma.mp hp'
  have ht0 := (secondIndices_pos hm hn hs ht).le
  have ht0' := (secondIndices_pos hm hn hs' ht').le
  have ht1 := ((mem_secondIndices hm hn hs).mp (by rwa [Int.toNat_of_nonneg ht0])).1
  have ht1' := ((mem_secondIndices hm hn hs').mp (by rwa [Int.toNat_of_nonneg ht0'])).1
  obtain ⟨hy, hpL, hpR⟩ := pairPoint_spec hm hn hp
  obtain ⟨-, hpL', hpR'⟩ := pairPoint_spec hm hn hp'
  rw [← h] at hpL' hpR'
  have hleft := ray_angle_unique hy (left_angle_bounds hs) (left_angle_bounds hs') hpL hpL'
  have hright := ray_angle_unique hy (angle_mem_Ioo ht1) (angle_mem_Ioo ht1') hpR hpR'
  have hss : s = s' := angle_injective hm (sub_right_inj.mp hleft)
  have htt := congrArg (fun x : ℕ => (x : ℤ)) (angle_injective hn hright)
  simp only [Int.toNat_of_nonneg ht0, Int.toNat_of_nonneg ht0'] at htt
  subst s'
  subst t'
  rfl

private theorem upper_image {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    {X | 0 < X.2 ∧ meets m n X} = (pairPoint m n) '' (↑(upperPairs m n) : Set _) := by
  ext X
  constructor
  · rintro ⟨hX, s, hs, t, ht, hP, hQ⟩
    have hs' := upper_indices_of_mem_left_ray hs hX hP
    have ht' := upper_indices_of_mem_ray ht hX hQ
    obtain ⟨hlt, he⟩ := (upper_intersection (left_angle_bounds hs') (angle_mem_Ioo ht') X).mp
      ⟨hX, hP, hQ⟩
    refine ⟨⟨s, t⟩, Finset.mem_sigma.mpr ⟨hs', (mem_secondIndices hm hn hs').mpr
      ⟨ht', (angle_lt_iff hn).mp hlt⟩⟩, ?_⟩
    simpa only [pairPoint, Int.toNat_natCast] using he.symm
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hs, ht⟩ := Finset.mem_sigma.mp hp
    have ht0 := (secondIndices_pos hm hn hs ht).le
    have ht' := ((mem_secondIndices hm hn hs).mp (by rwa [Int.toNat_of_nonneg ht0])).1
    obtain ⟨hy, hP, hQ⟩ := pairPoint_spec hm hn hp
    exact ⟨hy, _, by have := (mem_upperIndices.mp hs).2; omega,
      _, by have := (mem_upperIndices.mp ht').2; omega, hP, hQ⟩

private def reflect (X : ℝ × ℝ) : ℝ × ℝ := (X.1, -X.2)

private theorem reflect_involutive : Function.Involutive reflect := by
  intro X
  simp [reflect]

/-- Complementary ray indices have angles adding to one full turn. -/
public theorem angle_complement {n j : ℕ} (hj : j ≤ n) (hn : 0 < n) :
    angle n (n - j) = 2 * π - angle n j := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [angle, Nat.cast_sub hj]
  field_simp

private theorem meets_reflect {m n : ℕ} {X : ℝ × ℝ} (hX : X.2 ≠ 0)
    (h : meets m n X) : meets m n (reflect X) := by
  obtain ⟨s, hs, t, ht, ⟨r, hr, hP⟩, ⟨u, hu, hQ⟩⟩ := h
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hX
    rw [hP]
    simp [angle]
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hX
    rw [hQ]
    simp [angle]
  refine ⟨m - s, by omega, n - t, by omega, ⟨r, hr, ?_⟩, ⟨u, hu, ?_⟩⟩
  · rw [angle_complement hs.le (by omega), show π - (2 * π - angle m s) = -(π - angle m s) by ring,
      hP]
    simp [reflect]
  · rw [angle_complement ht.le (by omega), hQ]
    simp [reflect, sin_two_pi_sub, cos_two_pi_sub]

private theorem count_points {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (({(-1, 0), (1, 0)} : Set (ℝ × ℝ)) ∪ {X | X.2 ≠ 0 ∧ meets m n X}).ncard =
      2 * (upperPairs m n).card + 2 := by
  classical
  let upper : Set (ℝ × ℝ) := {X | 0 < X.2 ∧ meets m n X}
  let lower : Set (ℝ × ℝ) := {X | X.2 < 0 ∧ meets m n X}
  let axes : Set (ℝ × ℝ) := {(-1, 0), (1, 0)}
  have hdisj : Disjoint upper lower := by
    rw [Set.disjoint_left]
    exact fun _ h₁ h₂ => (lt_asymm h₁.1 h₂.1)
  have hsplit : {X | X.2 ≠ 0 ∧ meets m n X} = upper ∪ lower := by
    ext X
    change X.2 ≠ 0 ∧ meets m n X ↔ (0 < X.2 ∧ meets m n X) ∨ (X.2 < 0 ∧ meets m n X)
    rw [ne_iff_lt_or_gt, or_comm, or_and_right]
  have haxes : Disjoint axes (upper ∪ lower) := by
    rw [← hsplit, Set.disjoint_left]
    intro X h h'
    have hX := h'.1
    rcases (show X = (-1, 0) ∨ X = (1, 0) by simpa [axes] using h) with rfl | rfl <;> simp at hX
  have himage : reflect '' upper = lower := by
    ext X
    constructor
    · rintro ⟨Y, ⟨hy, hY⟩, rfl⟩
      exact ⟨neg_lt_zero.mpr hy, meets_reflect hy.ne' hY⟩
    · rintro ⟨hX, h⟩
      exact ⟨reflect X, ⟨neg_pos.mpr hX, meets_reflect hX.ne h⟩, reflect_involutive X⟩
  have hfin : upper.Finite := by
    change {X | 0 < X.2 ∧ meets m n X}.Finite
    rw [upper_image hm hn]
    exact (upperPairs m n).finite_toSet.image _
  have hfin' : lower.Finite := himage ▸ hfin.image _
  have hc : upper.ncard = (upperPairs m n).card := by
    change {X | 0 < X.2 ∧ meets m n X}.ncard = _
    rw [upper_image hm hn, ← Finset.coe_image, Set.ncard_coe_finset,
      Finset.card_image_of_injOn (pairPoint_injOn hm hn)]
  have hcl : lower.ncard = upper.ncard := by
    rw [← himage, Set.ncard_image_of_injective _ reflect_involutive.injective]
  have haxc : axes.ncard = 2 := Set.ncard_pair (by norm_num)
  rw [hsplit, Set.ncard_union_eq haxes (by simp [axes]) (hfin.union hfin'),
    Set.ncard_union_eq hdisj hfin hfin', hcl, hc, haxc]
  omega

private theorem row_count {m n s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs : s ∈ upperIndices m) :
    ((secondIndices m n s).card : ℤ) =
      if Odd n then ⌈(n * s : ℚ) / m - 1 / 2⌉ else ⌈(n * s : ℚ) / m⌉ - 1 := by
  let k := (n - 1) / 2
  have hodd : Odd n → (n : ℚ) = 2 * (k : ℚ) + 1 := by
    rintro ⟨j, hj⟩
    exact_mod_cast (show n = 2 * k + 1 by dsimp [k]; omega)
  have heven : ¬ Odd n → (n : ℚ) = 2 * (k : ℚ) + 2 := by
    intro h
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp h
    exact_mod_cast (show n = 2 * k + 2 by dsimp [k]; omega)
  have hbound : threshold m n s < (k : ℚ) + 1 := by
    have h := (threshold_bounds hm hn hs).2
    by_cases ho : Odd n
    · linarith only [h, hodd ho]
    · linarith only [h, heven ho]
  have hf : ⌊threshold m n s⌋ ≤ (k : ℤ) := Int.floor_le_iff.mpr (by simpa using hbound)
  have hle : ⌊threshold m n s⌋ + 1 ≤ (k : ℤ) + 1 := by omega
  rw [secondIndices, Int.card_Icc_of_le _ _ hle]
  change (k : ℤ) + 1 - (⌊threshold m n s⌋ + 1) = _
  rw [add_sub_add_right_eq_sub, sub_eq_add_neg, ← Int.ceil_neg, ← Int.ceil_intCast_add]
  push_cast
  by_cases ho : Odd n
  · rw [ite_eq_left ho]
    congr 1
    unfold threshold
    rw [hodd ho]
    ring
  · rw [ite_eq_right ho, ← Int.ceil_sub_intCast]
    congr 1
    unfold threshold
    rw [heven ho]
    push_cast
    ring

end TwoFan

/-- **Intersection points of two fans of rays.** Let $m, n \ge 1$, $P = (-1, 0)$ and
$Q = (1, 0)$. From $P$ draw the $m$ closed rays at angles $\pi - 2\pi s/m$ for $0 \le s < m$, and
from $Q$ the $n$ closed rays at angles $2\pi t/n$ for $0 \le t < n$. Let
$h = \lfloor (m - 1)/2 \rfloor$. Then the number of points that are $P$, $Q$, or a point off the
$x$-axis lying on a ray from $P$ and on a ray from $Q$ is
$2 \sum_{s=1}^{h} \lceil ns/m - 1/2 \rceil + 2$ for odd $n$ and
$2 \sum_{s=1}^{h} \lceil ns/m \rceil - 2h + 2$ for even $n$.

The only counted points on the $x$-axis are $P$ and $Q$, even when rays from the two fans have an
unbounded overlap.

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Theorem 16 (`jis-2026-26.1.8-thm-16`). -/
public theorem two_fan_ray_intersection_count (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let rayP : ℕ → Set (ℝ × ℝ) := fun s => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (-1 + r * Real.cos (Real.pi - 2 * Real.pi * s / m),
        r * Real.sin (Real.pi - 2 * Real.pi * s / m))}
    let rayQ : ℕ → Set (ℝ × ℝ) := fun t => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (1 + r * Real.cos (2 * Real.pi * t / n), r * Real.sin (2 * Real.pi * t / n))}
    let pts : Set (ℝ × ℝ) := {(-1, 0), (1, 0)} ∪
      {X | X.2 ≠ 0 ∧ ∃ s < m, ∃ t < n, X ∈ rayP s ∧ X ∈ rayQ t}
    (pts.ncard : ℤ) =
      if Odd n then 2 * ∑ s ∈ Finset.Icc 1 ((m - 1) / 2), ⌈(n * s : ℚ) / m - 1 / 2⌉ + 2
      else 2 * ∑ s ∈ Finset.Icc 1 ((m - 1) / 2), ⌈(n * s : ℚ) / m⌉ - 2 * ((m - 1) / 2 : ℕ) + 2 := by
  classical
  dsimp only
  change ((({(-1, 0), (1, 0)} : Set (ℝ × ℝ)) ∪
    {X | X.2 ≠ 0 ∧ TwoFan.meets m n X}).ncard : ℤ) = _
  rw [TwoFan.count_points hm hn]
  push_cast
  rw [TwoFan.upperPairs, Finset.card_sigma, Nat.cast_sum]
  rw [show (∑ s ∈ TwoFan.upperIndices m, ((TwoFan.secondIndices m n s).card : ℤ)) =
      ∑ s ∈ TwoFan.upperIndices m, (if Odd n then ⌈(n * s : ℚ) / m - 1 / 2⌉
        else ⌈(n * s : ℚ) / m⌉ - 1) from
    Finset.sum_congr rfl fun _ hs => TwoFan.row_count hm hn hs]
  have hc : (TwoFan.upperIndices m).card = (m - 1) / 2 := by
    rw [TwoFan.upperIndices, Nat.card_Icc]
    omega
  by_cases ho : Odd n
  · simp [ho, TwoFan.upperIndices]
  · simp only [ho, ite_false, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hc]
    change 2 * ((∑ s ∈ Finset.Icc 1 ((m - 1) / 2), ⌈(n * s : ℚ) / m⌉) -
        (((m - 1) / 2 : ℕ) : ℤ)) + 2 = _
    push_cast
    ring

end MetaMathlibExt
