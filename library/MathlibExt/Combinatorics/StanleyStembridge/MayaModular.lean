/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.Maya
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two-step coefficients for rational Maya weights

Removing `b` models the change of threshold that deactivates the top entry of column `b`.
For two distinct empty columns, adding in opposite orders makes the mixed second differences
cancel. The formulas do not divide by differences of neighboring column indices minus one.

## References

* [T. Hikita, *A proof of the Stanley–Stembridge conjecture* (the coefficient calculations in
  Propositions 4.13–4.14, specialized at one)][hikita2026stanleyStembridge].
-/

namespace StanleyStembridge.Maya

/-- The coefficient for adding first in `c`, then in `d`, with the second threshold raised past
column `b`, minus the mean of the coefficients for the two constant-threshold additions. -/
@[expose] public def mixedWeight (s : Finset ℕ) (b c d : ℕ) : ℚ :=
  weight s c * weight (insert c (s.erase b)) d - (weight s c * weight (insert c s) d +
    weight (s.erase b) c * weight (insert c (s.erase b)) d) / 2

private theorem mixed_algebra (b c d u v : ℚ) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ((c-d-1)/(c-d)*u) * ((d-b-1)/(d-b)*v) -
      (((c-d-1)/(c-d)*u)*v + (c-b-1)/(c-b)*((c-d-1)/(c-d)*u)*((d-b-1)/(d-b)*v)) / 2 =
    -((c-d-1)*(c-d+1)) / (2*(b-c)*(b-d)*(c-d)) * u * v := by
  field_simp [sub_ne_zero.mpr hbc, sub_ne_zero.mpr hbc.symm, sub_ne_zero.mpr hbd,
    sub_ne_zero.mpr hbd.symm, sub_ne_zero.mpr hcd]
  ring

/-- With `b` occupied and positive, `c` and `d` distinct and empty, and the origin occupied,
the mixed difference for adding first in `c`, then in `d`, has this signed factorization. -/
public theorem mixedWeight_eq {s : Finset ℕ} {b c d : ℕ} (hs : 0 ∈ s) (hb : b ∈ s)
    (hb0 : b ≠ 0) (hc : c ∉ s) (hd : d ∉ s) (hcd : c ≠ d) :
    mixedWeight s b c d = -(((c : ℚ) - d - 1) * (c - d + 1)) /
      (2 * ((b : ℚ) - c) * (b - d) * (c - d)) * weight (insert d s) c * weight (insert c s) d := by
  have hbc : b ≠ c := fun h => hc (h ▸ hb)
  have hbd : b ≠ d := fun h => hd (h ▸ hb)
  have hcomm : insert c (s.erase b) = (insert c s).erase b :=
    (Finset.erase_insert_of_ne hbc.symm).symm
  rw [mixedWeight, hcomm, weight_erase (Finset.mem_insert_of_mem hs) (Finset.mem_insert_of_mem hb)
    hb0 hbd.symm, weight_erase hs hb hb0 hbc.symm, weight_insert hs hd hcd]
  exact mixed_algebra b c d _ _ (by exact_mod_cast hbc) (by exact_mod_cast hbd)
    (by exact_mod_cast hcd)

/-- An occupied column cannot be selected and has transition weight zero. -/
public theorem weight_of_mem {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) : weight s i = 0 := by
  have hw : i ∉ white s := fun h => (Finset.mem_sdiff.mp h).2 hi
  simp [weight, hw]

private theorem cancel_distinct_empty {s : Finset ℕ} {b c d : ℕ} (hs : 0 ∈ s) (hb : b ∈ s)
    (hb0 : b ≠ 0) (hc : c ∉ s) (hd : d ∉ s) (hcd : c ≠ d) :
    mixedWeight s b c d + mixedWeight s b d c = 0 := by
  rw [mixedWeight_eq hs hb hb0 hc hd hcd, mixedWeight_eq hs hb hb0 hd hc hcd.symm]
  have hbc : (b : ℚ) - c ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (show b ≠ c from fun h => hc (h ▸ hb)))
  have hbd : (b : ℚ) - d ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (show b ≠ d from fun h => hd (h ▸ hb)))
  have hcd' : (c : ℚ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hcd)
  have hdc' : (d : ℚ) - c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hcd.symm)
  field_simp
  ring

private theorem cancel_at_threshold {s : Finset ℕ} {b c : ℕ} (hs : 0 ∈ s) (hb : b ∈ s)
    (hb0 : b ≠ 0) (hc : c ∉ s) : mixedWeight s b c b + mixedWeight s b b c = 0 := by
  have hbc : b ≠ c := fun h => hc (h ▸ hb)
  have hse : 0 ∈ s.erase b := Finset.mem_erase.mpr ⟨hb0.symm, hs⟩
  have hce : c ∉ s.erase b := fun h => hc (Finset.mem_erase.mp h).2
  have hcb' : (c : ℚ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hbc.symm)
  have hbc' : (b : ℚ) - c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hbc)
  simp only [mixedWeight, weight_of_mem hb, weight_of_mem (Finset.mem_insert_of_mem hb :
    b ∈ insert c s), Finset.insert_erase hb, zero_mul, mul_zero, zero_add]
  rw [weight_erase hs hb hb0 hbc.symm, weight_insert hse hce hbc]
  field_simp
  ring

private theorem zero_left_of_mem {s : Finset ℕ} {b c : ℕ} (hc : c ∈ s) (hcb : c ≠ b) (d : ℕ) :
    mixedWeight s b c d = 0 := by
  simp [mixedWeight, weight_of_mem hc, weight_of_mem (Finset.mem_erase.mpr ⟨hcb, hc⟩)]

private theorem zero_right_of_mem {s : Finset ℕ} {b d : ℕ} (hd : d ∈ s) (hdb : d ≠ b) (c : ℕ) :
    mixedWeight s b c d = 0 := by
  have he : d ∈ s.erase b := Finset.mem_erase.mpr ⟨hdb, hd⟩
  simp [mixedWeight, weight_of_mem (Finset.mem_insert_of_mem (b := c) he),
    weight_of_mem (Finset.mem_insert_of_mem (b := c) hd)]

/-- For a diagram with occupied origin and a positive occupied site `b`, the two mixed
second differences for adding in the two orders `c, d` and `d, c` sum to zero, including
when the sites coincide or one of them is `b`. -/
public theorem mixedWeight_add_swap {s : Finset ℕ} {b : ℕ} (hs : 0 ∈ s) (hb : b ∈ s)
    (hb0 : b ≠ 0) (c d : ℕ) : mixedWeight s b c d + mixedWeight s b d c = 0 := by
  by_cases hcd : c = d
  · subst d
    simp [mixedWeight, weight_of_mem (Finset.mem_insert_self ..)]
  by_cases hc : c ∈ s
  · by_cases hcb : c = b
    · subst c
      by_cases hd : d ∈ s
      · rw [zero_right_of_mem hd (Ne.symm hcd), zero_left_of_mem hd (Ne.symm hcd), add_zero]
      · rw [add_comm]
        exact cancel_at_threshold hs hb hb0 hd
    · rw [zero_left_of_mem hc hcb, zero_right_of_mem hc hcb, add_zero]
  by_cases hd : d ∈ s
  · by_cases hdb : d = b
    · subst d
      exact cancel_at_threshold hs hb hb0 hc
    · rw [zero_right_of_mem hd hdb, zero_left_of_mem hd hdb, add_zero]
  exact cancel_distinct_empty hs hb hb0 hc hd hcd

/-- For two distinct empty sites `a, b` of a diagram with occupied origin, the transition
weights after either one-site insertion linearly interpolate those before either and after both.
The adjacent case `b = a + 1` has multipliers `2` and `0`, respectively. -/
public theorem weight_two_inserts {s : Finset ℕ} {a b : ℕ} (hs : 0 ∈ s) (ha : a ∉ s)
    (hb : b ∉ s) (hab : a ≠ b) (c : ℕ) :
    (((a : ℚ) - b - 1) / (a - b)) * weight (insert b s) c +
      (((b : ℚ) - a - 1) / (b - a)) * weight (insert a s) c =
    weight (insert a (insert b s)) c + weight s c := by
  have hbs : 0 ∈ insert b s := Finset.mem_insert_of_mem hs
  have has : 0 ∈ insert a s := Finset.mem_insert_of_mem hs
  have habs : a ∉ insert b s := by simp [hab, ha]
  have hbas : b ∉ insert a s := by simp [hab.symm, hb]
  by_cases hca : c = a
  · subst c
    simp only [weight_of_mem (Finset.mem_insert_self ..), mul_zero, add_zero, zero_add]
    exact (weight_insert hs hb hab).symm
  by_cases hcb : c = b
  · subst c
    simp only [weight_of_mem (Finset.mem_insert_self ..), weight_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_self b s) : b ∈ insert a (insert b s)), mul_zero, zero_add]
    exact (weight_insert hs ha hab.symm).symm
  rw [weight_insert hs hb hcb, weight_insert hbs habs hca, weight_insert has hbas hcb,
    Finset.insert_comm b a]
  have qab : (a : ℚ) ≠ b := by exact_mod_cast hab
  have qca : (c : ℚ) ≠ a := by exact_mod_cast hca
  have qcb : (c : ℚ) ≠ b := by exact_mod_cast hcb
  field_simp [sub_ne_zero.mpr qab, sub_ne_zero.mpr qab.symm, sub_ne_zero.mpr qca,
    sub_ne_zero.mpr qcb]
  ring

end StanleyStembridge.Maya
