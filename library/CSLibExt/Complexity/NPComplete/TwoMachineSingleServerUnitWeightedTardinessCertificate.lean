/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardinessDefs
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Short schedules for two machines with a single server and unit processing times

Delete the time slots during which both machines are idle. Every occupied interval keeps its
length, and no job finishes later. Bounding the number of remaining slots by the sum of the job
durations gives a quadratic bit bound for the machine assignments and setup start times, even
when the input uses noncanonical binary payloads.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness

open Finset BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF

private def clock (busy : Finset ℕ) (a : ℕ) : ℕ := (busy ∩ Iio a).card

private theorem clock_gap {busy : Finset ℕ} {a b d : ℕ} (h : Ico a (a + d) ⊆ busy)
    (hab : a + d ≤ b) : clock busy a + d ≤ clock busy b := by
  have hd : Disjoint (busy ∩ Iio a) (Ico a (a + d)) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    exact (not_lt_of_ge (mem_Ico.mp hx').1) (mem_Iio.mp (mem_inter.mp hx).2)
  have hs : (busy ∩ Iio a) ∪ Ico a (a + d) ⊆ busy ∩ Iio b := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hx, hxa⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨hx, mem_Iio.mpr ((mem_Iio.mp hxa).trans_le (by omega))⟩
    · exact mem_inter.mpr ⟨h hx, mem_Iio.mpr ((mem_Ico.mp hx).2.trans_le hab)⟩
  simpa only [clock, card_union_of_disjoint hd, Nat.card_Ico, Nat.add_sub_cancel_left] using
    card_le_card hs

private theorem clock_disjoint {busy : Finset ℕ} {a b d e : ℕ}
    (ha : Ico a (a + d) ⊆ busy) (hb : Ico b (b + e) ⊆ busy)
    (h : Disjoint (Ico a (a + d)) (Ico b (b + e))) :
    Disjoint (Ico (clock busy a) (clock busy a + d)) (Ico (clock busy b) (clock busy b + e)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨h₁, h₂⟩ := mem_Ico.mp hx
  obtain ⟨h₃, h₄⟩ := mem_Ico.mp hy
  have hab : b < a + d := lt_of_not_ge fun h' => by have := clock_gap ha h'; omega
  have hba : a < b + e := lt_of_not_ge fun h' => by have := clock_gap hb h'; omega
  exact (disjoint_left.mp h) (a := max a b) (mem_Ico.mpr (by omega)) (mem_Ico.mpr (by omega))

/-- Every feasible schedule admits a schedule on the same machines with no later starts, all
bounded by the sum of the machine occupation times. This includes empty setup intervals. -/
public theorem IsSingleServerSchedule.compact {n m : ℕ} {s p t : Fin n → ℕ}
    {μ : Fin n → Fin m} (h : IsSingleServerSchedule m s p μ t) :
    ∃ u : Fin n → ℕ, IsSingleServerSchedule m s p μ u ∧
      (∀ j, u j ≤ t j) ∧ ∀ j, u j ≤ ∑ k, (s k + p k) := by
  let slots := fun j => Ico (t j) (t j + (s j + p j))
  let busy := univ.biUnion slots
  have full (j) : slots j ⊆ busy := fun _ hx => mem_biUnion.mpr ⟨j, mem_univ _, hx⟩
  have setup (j) : Ico (t j) (t j + s j) ⊆ busy := by
    intro x hx
    obtain ⟨hl, hr⟩ := mem_Ico.mp hx
    exact full j (mem_Ico.mpr ⟨hl, by omega⟩)
  refine ⟨fun j => clock busy (t j), ⟨fun j k hjk => clock_disjoint (setup j) (setup k)
    (h.1 j k hjk), ?_⟩, ?_, ?_⟩
  · intro j k hjk hμ
    have hd := h.2 j k hjk hμ
    simp only [Nat.add_assoc] at hd ⊢
    exact clock_disjoint (full j) (full k) hd
  · intro j
    exact (card_le_card inter_subset_right).trans (Nat.card_Iio (t j)).le
  · intro j
    calc
      clock busy (t j) ≤ busy.card := card_le_card inter_subset_left
      _ ≤ ∑ k, (slots k).card := card_biUnion_le
      _ = _ := by simp [slots]

private theorem duration_bound {x : List Bool} {i : TwoMachineSingleServerUnitInstance}
    (hx : bitDecode x = some i) :
    (∑ j : Fin i.1.length, ((i.1.get j).1 + 1)) < 2 ^ (2 * x.length) := by
  obtain ⟨bits, rest, he, hjobs, -⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
  have hlen : bits.length ≤ x.length := by rw [he, List.length_append]; simp [length_delimit]; omega
  let size := fun job : ℕ × ℕ × ℕ => job.1.size
  have hs : (i.1.map size).sum ≤ bits.length := by
    apply FrameLoop.sum_le_of_decode size _ hjobs
    intro raw job h
    obtain ⟨a, b, rfl, ha, -⟩ := decoded_pair_parts (a := job.1) (b := job.2) h
    have hn : Computability.decodeNat a = job.1 := Option.some.inj ha
    have hl := length_normalizeNat_le a
    rw [normalizeNat_eq_encode_decode, hn, BinaryNatEncoding.length_encodeNat] at hl
    simp only [size, List.length_append, length_delimit]
    omega
  have hj (j : Fin i.1.length) : (i.1.get j).1 + 1 ≤ 2 ^ x.length := by
    have hmem : size (i.1.get j) ∈ i.1.map size := List.mem_map_of_mem (List.get_mem _ _)
    exact Nat.size_le.mp ((List.le_sum_of_mem hmem).trans (hs.trans hlen))
  calc
    _ ≤ ∑ _j : Fin i.1.length, 2 ^ x.length := sum_le_sum fun j _ => hj j
    _ = i.1.length * 2 ^ x.length := by rw [sum_const, card_fin, smul_eq_mul]
    _ < 2 ^ x.length * 2 ^ x.length := Nat.mul_lt_mul_of_pos_right
      (((decoded_list_length_le hjobs).trans hlen).trans_lt Nat.lt_two_pow_self)
      (Nat.pow_pos (by decide))
    _ = _ := by rw [two_mul, pow_add]

/-- For any bit string decoding to a feasible instance, a schedule meeting its bound can be
encoded as two lists of binary naturals (machine indices and setup starts) in at most
`N * (4 * N + 7) + 1` bits, where `N` is the length of the input. -/
public theorem exists_short_schedule {x : List Bool} {i : TwoMachineSingleServerUnitInstance}
    (hx : bitDecode x = some i) (hi : TwoMachineSingleServerUnitWeightedTardinessFeasible i) :
    ∃ μ : Fin i.1.length → Fin 2, ∃ t : Fin i.1.length → ℕ,
      IsSingleServerSchedule 2 (fun j => (i.1.get j).1) (fun _ => 1) μ t ∧
      (∑ j, (i.1.get j).2.1 * (t j + (i.1.get j).1 + 1 - (i.1.get j).2.2)) ≤ i.2 ∧
      (bitEncode (List.ofFn (fun j => (μ j).val), List.ofFn t)).length ≤
        x.length * (4 * x.length + 7) + 1 := by
  obtain ⟨μ, t, hf, hc⟩ := hi
  obtain ⟨u, hu, hle, hub⟩ := hf.compact
  refine ⟨μ, u, hu, le_trans (sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_) hc, ?_⟩
  · have := hle j
    omega
  · have hm := list_nat_encode_length_le (List.ofFn (fun j => (μ j).val)) 1 (by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact Nat.size_le.mpr (μ j).isLt)
    have ht := list_nat_encode_length_le (List.ofFn u) (2 * x.length) (by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact Nat.size_le.mpr ((hub j).trans_lt (duration_bound hx)))
    rw [List.length_ofFn] at hm ht
    change (delimit (bitEncode (List.ofFn (fun j => (μ j).val))) ++
      bitEncode (List.ofFn u)).length ≤ _
    rw [List.length_append, length_delimit]
    have hn : i.1.length ≤ x.length := decoded_fst_list_length_le (as := i.1) (b := i.2) hx
    apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1)
    rw [← Nat.mul_assoc 2 2, show 2 * 2 = 4 by rfl, Nat.mul_add] at ht
    rw [Nat.mul_add]
    omega

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness
