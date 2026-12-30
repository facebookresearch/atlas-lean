/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.RowCheck
import Mathlib.Tactic

/-!
# Combining the two coefficient bounds

Use the principal part at the second cusp to bound all sufficiently
high indices. The finite test supplies the missing divisibilities,
using only the low Fourier coefficients of the twisted average.
-/

open UpperHalfPlane PowerSeries Finset

namespace MathlibExt.PartitionCongruences.Packed

variable {p : ℕ} [Fact p.Prime] {F : ℕ → ℍ → ℂ} {A : ℕ → ℂ⟦X⟧} {B : ℕ → ℕ}
  {m e M x : ℕ} {a : ℂ⟦X⟧} {c : ℕ → ℂ}

private theorem required [Fact (p ≤ 11)] (hp : Supported p) (h : Family (integral p) p F A)
    (hm : m < cutoff p) (he : e ≤ 1)
    (ha : ∀ k, coeff k a = ∑ j ∈ Icc (start p) M, c j * coeff k (A j))
    (hc : ∀ j ∈ Icc (start p) M, Multiple p (supplied p e m j) (c j))
    (hb : ∀ j, start p ≤ j → Jet p (depth p + 1) (B j) (A j))
    (hx : Jet p (depth p + 1) x a) (ht : check p e m B (depth p) 1 x = true) :
    ∀ j ∈ Icc (start p) M, Multiple p (needed p e m j) (c j) := by
  let s := Icc (start p) (M + depth p + 2)
  let u (j : ℕ) := if j ≤ M then c j else 0
  have hs (j) (hj : j ∈ s) := (mem_Icc.mp hj).1
  have hi : Icc (start p) M ⊆ s := Icc_subset_Icc le_rfl (by omega)
  have hrest : rest p 1 s A u = a := by
    ext1 k
    rw [rest, map_sum, ha]
    symm
    refine (sum_congr rfl ?_).trans (sum_subset hi ?_)
    · intro j hj
      rw [ite_eq_left (show 1 ≤ degree p j from degree_pos (mem_Icc.mp hj).1), coeff_C_mul,
        show u j = c j by
          simp [u, (mem_Icc.mp hj).2]]
    · intro j hj hn
      have hn' : ¬ j ≤ M := fun he ↦ hn (mem_Icc.mpr ⟨hs j hj, he⟩)
      simp [u, hn']
  have hu (j : ℕ) (hj : j ∈ s) : Multiple p (supplied p e m j) (u j) := by
    unfold u
    split
    · exact hc j (mem_Icc.mpr ⟨hs j hj, by assumption⟩)
    · exact Multiple.zero
  rw [← hrest] at hx
  have ht' := check_sound hs (fun j hj ↦ (h.basis j (hs j hj)).pivot) hu (by decide : 0 < 1)
    (by omega) (B := B) (fun k hk hk' ↦
      ⟨mem_Icc.mpr ⟨(index_degree p hk).1, by unfold indexAt; split_ifs <;> omega⟩,
        hb _ (index_degree p hk).1⟩) hx ht
  intro j hj
  rcases lt_or_ge (depth p) (degree p j) with hl | hl
  · exact (hc j hj).mono (hp.tail he hm hl)
  · have hh := ht' (degree p j) (degree_pos (mem_Icc.mp hj).1) (by omega)
    rw [index_pole (mem_Icc.mp hj).1, show u j = c j by simp [u, (mem_Icc.mp hj).2]] at hh
    exact hh

private theorem scale_bound {s g t : ℕ} {z : ℂ} (hz : Multiple p (t + g - s) z) :
    Multiple p t ((p ^ s / (p : ℂ) ^ g) * z) := by
  obtain ⟨a, ha, rfl⟩ := hz
  refine ⟨(p : ℂ) ^ (s - (t + g)) * a, mul_mem (pow_mem (natCast_mem _ _) _) ha, ?_⟩
  have hn : (p : ℂ) ≠ 0 := NeZero.ne _
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hn), ← mul_assoc, ← pow_add,
    ← mul_assoc, ← pow_add, mul_right_comm, ← pow_add,
    show s + (t + g - s) = t + (s - (t + g)) + g by omega]

/-- For a family at five, seven or eleven satisfying the twist
conditions, take twist zero or one and an allowed positive input below the cutoff,
or twist one with input zero. If every allowed positive basis prefix
and the transformed prefix are certified through the finite depth, a
successful row check proves the gain condition. -/
public theorem checked_average (hp : Supported p) (t : Twist p)
    (h : Family (integral p) p F A) (he : e ≤ 1)
    (hi : m = 0 ∧ e = 1 ∨ start p ≤ m) (hm : m < cutoff p)
    (hb : ∀ j, start p ≤ j → Jet p (depth p + 1) (B j) (A j))
    (hx : Jet p (depth p + 1) x (transform p e (A m)))
    (ht : check p e m B (depth p) 1 x = true) : Good p F e m := by
  have : Fact (p ≤ 11) := ⟨by rcases hp with rfl | rfl | rfl <;> decide⟩
  have hf := h.at_index (hi.imp And.left id)
  have hz : 0 < degree p m ∨ 0 < e := by
    rcases hi with ⟨_, rfl⟩ | h
    · exact Or.inr one_pos
    · exact Or.inl (degree_pos h)
  obtain ⟨c, hc, hq, hu⟩ := h.coordinates (t.level e hf.level) (t.series e hf.fourier)
    (transform_integral e hf.pivot.integral) (t.zero hf hz) (t.principal e hf)
  have hr := required hp h hm he hq (fun j hj ↦ Multiple.cancel (hu j hj).1 (hu j hj).2) hb hx ht
  rw [Good, hc, smul_sum]
  refine Weighted.sum fun j hj ↦ ?_
  rw [smul_smul]
  exact Weighted.single (mem_Icc.mp hj).1 (scale_bound (hr j hj))

end MathlibExt.PartitionCongruences.Packed
