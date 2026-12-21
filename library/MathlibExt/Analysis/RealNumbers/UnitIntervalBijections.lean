/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Explicit bijections between unit intervals

Move the points on the chain $0,1,1/2,1/3,\ldots$ one place forward and fix every
other real number. One step removes the right endpoint from the half-open interval;
two steps remove both endpoints from the closed interval.
-/

public section

open Set

namespace Real

/-- **Reciprocal shift on the real line.**
Define $S(0)=1$ and $S(1/n)=1/(n+1)$ for each positive integer $n$. At every other
real number $x$, set $S(x)=x$. For nonzero $x$ the exceptional case is detected by
checking whether $1/x$ equals its floor truncated to a nonnegative integer.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§1.4, Exercises 1.4.4–5, p. 43, https://www.jirka.org/ra/. The exercises ask for explicit
bijections; this reciprocal shift is a construction derived here, not the interval rearrangement
in the hint. -/
@[expose] noncomputable def unitReciprocalShift (x : ℝ) : ℝ :=
  if x⁻¹ = (⌊x⁻¹⌋₊ : ℝ) then ((⌊x⁻¹⌋₊ + 1 : ℕ) : ℝ)⁻¹ else x

private noncomputable def undoShift (y : ℝ) : ℝ :=
  if y⁻¹ = (⌊y⁻¹⌋₊ : ℝ) then ((⌊y⁻¹⌋₊ - 1 : ℕ) : ℝ)⁻¹ else y

private lemma shift_reciprocal (n : ℕ) :
    unitReciprocalShift (n : ℝ)⁻¹ = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  simp [unitReciprocalShift]

private lemma undo_reciprocal (n : ℕ) : undoShift (n : ℝ)⁻¹ = ((n - 1 : ℕ) : ℝ)⁻¹ := by
  simp [undoShift]

private lemma reciprocal_cases {x : ℝ} (hx : 0 < x) :
    (∃ n : ℕ, 0 < n ∧ x = (n : ℝ)⁻¹) ∨ x⁻¹ ≠ (⌊x⁻¹⌋₊ : ℝ) := by
  by_cases h : x⁻¹ = (⌊x⁻¹⌋₊ : ℝ)
  · have hn := inv_pos.mpr hx
    rw [h] at hn
    exact Or.inl ⟨_, by exact_mod_cast hn, by simpa only [inv_inv] using congrArg Inv.inv h⟩
  · exact Or.inr h

private lemma shift_maps : MapsTo unitReciprocalShift (Ioc 0 1) (Ioo 0 1) := by
  intro x hx
  rcases reciprocal_cases hx.1 with ⟨n, hn, rfl⟩ | h
  · rw [shift_reciprocal]
    refine ⟨by positivity, (inv_lt_one₀ (by positivity)).mpr ?_⟩
    exact_mod_cast (show 1 < n + 1 by omega)
  · rw [unitReciprocalShift, ite_eq_right h]
    refine ⟨hx.1, hx.2.lt_of_ne ?_⟩
    rintro rfl
    exact h (by simp)

private lemma undo_shift {x : ℝ} (hx : x ∈ Ioc 0 1) : undoShift (unitReciprocalShift x) = x := by
  rcases reciprocal_cases hx.1 with ⟨n, _, rfl⟩ | h
  · rw [shift_reciprocal, undo_reciprocal]; simp
  · simp [unitReciprocalShift, undoShift, h]

private lemma preimage_of_mem_open {y : ℝ} (hy : y ∈ Ioo 0 1) :
    undoShift y ∈ Ioc 0 1 ∧ unitReciprocalShift (undoShift y) = y := by
  rcases reciprocal_cases hy.1 with ⟨n, hn, rfl⟩ | h
  · have h₁ : 1 < (n : ℝ) := (inv_lt_one₀ (by exact_mod_cast hn)).mp hy.2
    have hn' : 1 < n := by exact_mod_cast h₁
    have hp : 0 < n - 1 := by omega
    rw [undo_reciprocal, shift_reciprocal]
    refine ⟨⟨inv_pos.mpr (by exact_mod_cast hp), (inv_le_one₀ (by positivity)).mpr ?_⟩, ?_⟩
    · exact_mod_cast (show 1 ≤ n - 1 by omega)
    · rw [show n - 1 + 1 = n by omega]
  · have hu : undoShift y = y := by simp [undoShift, h]
    rw [hu]
    exact ⟨⟨hy.1, hy.2.le⟩, by simp [unitReciprocalShift, h]⟩

/-- **An explicit bijection from the half-open unit interval to the open unit interval.**
On $(0,1]$ the map sending $1/n$ to $1/(n+1)$ for each positive integer $n$ and fixing
all other points is a bijection onto $(0,1)$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§1.4, Exercise 1.4.4, p. 43, https://www.jirka.org/ra/. The reciprocal-shift solution is derived
here. -/
theorem bijOn_unitReciprocalShift_Ioc_Ioo : BijOn unitReciprocalShift (Ioc 0 1) (Ioo 0 1) := by
  refine ⟨shift_maps, ?_, ?_⟩
  · intro x hx y hy hxy
    simpa only [undo_shift hx, undo_shift hy] using congrArg undoShift hxy
  · intro y hy
    exact ⟨undoShift y, (preimage_of_mem_open hy).1, (preimage_of_mem_open hy).2⟩

/-- **An explicit bijection from the closed unit interval to the half-open unit interval.**
On $[0,1]$, send zero to one, send $1/n$ to $1/(n+1)$ for every positive integer $n$,
and fix the other points. This map is a bijection onto $(0,1]$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§1.4, Exercises 1.4.4–5, p. 43, https://www.jirka.org/ra/. This intermediate bijection is
derived here. -/
theorem bijOn_unitReciprocalShift_Icc_Ioc : BijOn unitReciprocalShift (Icc 0 1) (Ioc 0 1) := by
  have hz : unitReciprocalShift 0 = 1 := by simp [unitReciprocalShift]
  have h := bijOn_unitReciprocalShift_Ioc_Ioo.insert (a := 0) (by simp [hz])
  simpa only [hz, insert_left_Ioc zero_le_one, insert_right_Ioo zero_lt_one] using h

/-- **An explicit bijection from the closed unit interval to the open unit interval.**
Applying the reciprocal shift twice maps $[0,1]$ bijectively onto $(0,1)$. Explicitly,
zero goes to $1/2$, each $1/n$ with $n$ a positive integer goes to $1/(n+2)$, and all
other points stay fixed.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§1.4, Exercise 1.4.5, p. 43, https://www.jirka.org/ra/. The two-step solution using the same
shift is derived here. -/
theorem bijOn_twice_unitReciprocalShift_Icc_Ioo :
    BijOn (unitReciprocalShift ∘ unitReciprocalShift) (Icc 0 1) (Ioo 0 1) :=
  bijOn_unitReciprocalShift_Ioc_Ioo.comp bijOn_unitReciprocalShift_Icc_Ioc

end Real
