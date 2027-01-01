/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational transition weights of Maya diagrams

A finite set records the occupied nonnegative integer sites; zero is occupied and represents
the end of the permanently occupied negative half-line. At a transition from occupied to empty,
the weight is the quotient of the products of differences with all opposite and other like
transitions, respectively. Cancelling the interior sites gives an equivalent sitewise product.

## References

* [T. Hikita, *A proof of the Stanley–Stembridge conjecture* (Definitions 1.1–1.2,
  Corollary 4.11, specialized at one)][hikita2026stanleyStembridge].
-/

namespace StanleyStembridge.Maya

/-- The empty sites immediately following an occupied site. -/
@[expose] public def white (s : Finset ℕ) : Finset ℕ := s.image Nat.succ \ s

/-- The occupied positive sites immediately following an empty site. -/
@[expose] public def red (s : Finset ℕ) : Finset ℕ := (s \ s.image Nat.succ).erase 0

/-- The rational transition weight at site `c`; it is zero outside the white sites. -/
@[expose] public def weight (s : Finset ℕ) (c : ℕ) : ℚ :=
  if c ∈ white s then
    (∏ b ∈ red s, ((c : ℚ) - b)) / ∏ a ∈ (white s).erase c, ((c : ℚ) - a)
  else 0

private def gap (c j : ℕ) : ℚ := if c = j then 1 else (c : ℚ) - j

private theorem gap_ne_zero (c j : ℕ) : gap c j ≠ 0 := by
  by_cases h : c = j
  · simp [gap, h]
  · simp [gap, h, sub_ne_zero]

private theorem cancel_intersection (s t : Finset ℕ) (c : ℕ) :
    (∏ i ∈ s \ t, gap c i) / ∏ i ∈ t \ s, gap c i = (∏ i ∈ s, gap c i) / ∏ i ∈ t, gap c i := by
  have hs := Finset.prod_sdiff (f := gap c) (Finset.inter_subset_left (s₁ := s) (s₂ := t))
  have ht := Finset.prod_sdiff (f := gap c) (Finset.inter_subset_left (s₁ := t) (s₂ := s))
  rw [Finset.sdiff_inter_self_left] at hs ht
  rw [Finset.inter_comm t s] at ht
  rw [← hs, ← ht, mul_div_mul_right]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => gap_ne_zero c j

private theorem product_at_white {s : Finset ℕ} {c : ℕ} (hs : 0 ∈ s) (hc : c ∈ white s) :
    weight s c * gap c 0 = ∏ i ∈ s, gap c i / gap c (i + 1) := by
  let t := s.image Nat.succ
  have hc' : c ∉ s := (Finset.mem_sdiff.mp hc).2
  have hz : 0 ∈ s \ t := by simp [t, hs]
  have hr : (∏ i ∈ red s, ((c : ℚ) - i)) = ∏ i ∈ red s, gap c i := by
    apply Finset.prod_congr rfl
    intro i hi
    have his : i ∈ s := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).1
    have hne : c ≠ i := fun h => hc' (h ▸ his)
    simp [gap, hne]
  have hw : (∏ i ∈ (white s).erase c, ((c : ℚ) - i)) = ∏ i ∈ white s, gap c i := by
    rw [← Finset.prod_erase (white s) (f := gap c) (a := c) (by simp [gap])]
    exact Finset.prod_congr rfl fun i hi => by simp [gap, (Finset.ne_of_mem_erase hi).symm]
  simp only [weight, hc, ↓reduceIte, hr, hw, div_mul_eq_mul_div]
  change (∏ i ∈ (s \ t).erase 0, gap c i) * gap c 0 / _ = _
  rw [Finset.prod_erase_mul _ _ hz, white, cancel_intersection, Finset.prod_div_distrib,
    Finset.prod_image Nat.succ_injective.injOn]

private theorem ratio_pos {c i : ℕ} (hne : c ≠ i) : 0 < gap c i / gap c (i + 1) := by
  by_cases hadj : c = i + 1
  · simp [gap, hadj]
  simp only [gap, hne, hadj, ↓reduceIte]
  rcases lt_or_gt_of_ne hne with h | h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (by exact_mod_cast h))
      (sub_neg.mpr (by exact_mod_cast Nat.lt_succ_of_lt h))
  · exact div_pos (sub_pos.mpr (by exact_mod_cast h))
      (sub_pos.mpr (by exact_mod_cast (show i + 1 < c by omega)))

/-- In a diagram with occupied origin, every white site has strictly positive weight. -/
public theorem weight_pos_of_mem_white {s : Finset ℕ} {c : ℕ} (hs : 0 ∈ s) (hc : c ∈ white s) :
    0 < weight s c := by
  have hcs : c ∉ s := (Finset.mem_sdiff.mp hc).2
  have hc0 : c ≠ 0 := fun h => hcs (h ▸ hs)
  have hbase : 0 < gap c 0 := by simp [gap, hc0, Nat.pos_of_ne_zero hc0]
  have hp : 0 < ∏ i ∈ s, gap c i / gap c (i + 1) :=
    Finset.prod_pos fun i hi => ratio_pos (fun h => hcs (h ▸ hi))
  rw [← product_at_white hs hc] at hp
  exact pos_of_mul_pos_left hp hbase.le

/-- Every site of a diagram with occupied origin has nonnegative transition weight. -/
public theorem weight_nonneg {s : Finset ℕ} (hs : 0 ∈ s) (c : ℕ) : 0 ≤ weight s c := by
  by_cases hc : c ∈ white s
  · exact (weight_pos_of_mem_white hs hc).le
  · simp [weight, hc]

private theorem mem_white_erase_iff {s : Finset ℕ} {c d : ℕ} (hcd : c ≠ d) :
    c ∈ white (s.erase d) ↔ c ∈ white s ∧ c ≠ d + 1 := by
  simp only [white, Finset.mem_sdiff, Finset.mem_image, Finset.mem_erase]
  grind

/-- Flipping an occupied positive site `d` to empty multiplies the weight at every other site
`c` by `(c - d - 1) / (c - d)`. This includes the vanishing factor at `c = d + 1`. -/
public theorem weight_erase {s : Finset ℕ} {c d : ℕ} (hs : 0 ∈ s) (hd : d ∈ s) (hd0 : d ≠ 0)
    (hcd : c ≠ d) : weight (s.erase d) c =
      (((c : ℚ) - d - 1) / ((c : ℚ) - d)) * weight s c := by
  by_cases hcw : c ∈ white s
  · by_cases hsucc : c = d + 1
    · have hn : c ∉ white (s.erase d) := fun h => ((mem_white_erase_iff hcd).mp h).2 hsucc
      subst c
      simp [weight, hn]
    have he := (mem_white_erase_iff hcd).mpr ⟨hcw, hsucc⟩
    have hse : 0 ∈ s.erase d := Finset.mem_erase.mpr ⟨hd0.symm, hs⟩
    have hm : weight (s.erase d) c * (gap c d / gap c (d + 1)) = weight s c := by
      apply mul_right_cancel₀ (gap_ne_zero c 0)
      rw [mul_right_comm _ _ (gap c 0), product_at_white hse he, product_at_white hs hcw]
      exact Finset.prod_erase_mul s (fun i => gap c i / gap c (i + 1)) hd
    rw [← hm, gap, gap]
    simp only [hcd, hsucc, ↓reduceIte, Nat.cast_add_one]
    have h₁ : (c : ℚ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hcd)
    have h₂ : (c : ℚ) - (d + 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hsucc)
    field_simp
    ring
  · have hn : c ∉ white (s.erase d) := fun h => hcw ((mem_white_erase_iff hcd).mp h).1
    simp [weight, hcw, hn]

/-- Inserting an empty site `d` into a diagram with occupied origin gives the inverse flip
relation at `c ≠ d`, without dividing by a factor that could vanish at `c = d + 1`. -/
public theorem weight_insert {s : Finset ℕ} {c d : ℕ} (hs : 0 ∈ s) (hd : d ∉ s)
    (hcd : c ≠ d) : weight s c =
      (((c : ℚ) - d - 1) / ((c : ℚ) - d)) * weight (insert d s) c := by
  have hd0 : d ≠ 0 := fun h => hd (h ▸ hs)
  simpa [Finset.erase_insert hd] using weight_erase (s := insert d s)
    (Finset.mem_insert_of_mem hs) (Finset.mem_insert_self ..) hd0 hcd

/-- A diagram filled through site `k`, with no later occupied sites, has only `k + 1` as a
white site. -/
public theorem white_range (k : ℕ) : white (Finset.range (k + 1)) = {k + 1} := by
  ext i
  simp only [white, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hi⟩
    omega
  · rintro rfl
    exact ⟨⟨k, by omega, rfl⟩, by omega⟩

/-- For a diagram consisting of the occupied sites `0, …, k` the only transition is the
addition at `k + 1`, of weight one. -/
public theorem weight_range (k c : ℕ) :
    weight (Finset.range (k + 1)) c = if c = k + 1 then 1 else 0 := by
  have hr : red (Finset.range (k + 1)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi0, his, hn⟩ := Finset.mem_erase.mp hi |>.imp_right Finset.mem_sdiff.mp
    have hit := Finset.mem_range.mp his
    exact hn (Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩)
  by_cases hc : c = k + 1 <;> simp [weight, white_range, hr, hc]

end StanleyStembridge.Maya
