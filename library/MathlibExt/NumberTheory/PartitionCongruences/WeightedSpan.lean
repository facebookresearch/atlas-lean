/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.LocalCoefficients
import Mathlib.Tactic

/-!
# Weighted span of a pole family

Scale each allowed positive-index member by a power of the level. Multiplying
two members of the resulting span costs at most one power of the
level. Thus, after one more factor of the level, every member belongs
to the ring of functions preserving this span by multiplication.
-/

open UpperHalfPlane PowerSeries Finset
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein

namespace MathlibExt.PartitionCongruences

/-- Weight exponent of a basis function at a given pole order. -/
@[expose] public def slope (p m : ℕ) := if p = 11 then (m + 1) / 5 else m - 1

/-- Required gain of a step. The twist of exponent one at seven
requires no gain on positive input indices. -/
@[expose] public def gain (p e m : ℕ) := if p = 7 ∧ e = 1 ∧ 0 < m then 0 else 1

/-- The span over the local coefficient ring at prime level of the
allowed positive-index family members, each scaled by its weight. -/
public inductive Weighted (p : ℕ) [Fact p.Prime] (F : ℕ → ℍ → ℂ) : (ℍ → ℂ) → Prop
  | zero : Weighted p F 0
  | atom (m : ℕ) (hm : start p ≤ m) : Weighted p F ((p : ℂ) ^ slope p m • F m)
  | scale {f} (c : ℂ) (hc : c ∈ integral p) (hf : Weighted p F f) : Weighted p F (c • f)
  | add {f g} (hf : Weighted p F f) (hg : Weighted p F g) : Weighted p F (f + g)

variable {p : ℕ} [Fact p.Prime] {F : ℕ → ℍ → ℂ} {A : ℕ → ℂ⟦X⟧} {f g : ℍ → ℂ}

/-- The gain condition on a single input member at a prime level. -/
@[expose] public def Good (p : ℕ) [Fact p.Prime] (F : ℕ → ℍ → ℂ) (e m : ℕ) :=
  Weighted p F (((p : ℂ) ^ slope p m / p ^ gain p e m) • average p e (F m))

/-- Closure of the weighted span at prime level under finite sums. -/
public theorem Weighted.sum {ι : Type*} {s : Finset ι} {u : ι → ℍ → ℂ}
    (hu : ∀ i ∈ s, Weighted p F (u i)) : Weighted p F (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Weighted.zero (p := p) (F := F))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hu i (mem_insert_self ..)).add (ih fun j hj ↦ hu j (mem_insert_of_mem hj))

/-- A multiple at least as divisible as the prescribed weight times
an allowed positive-index family member lies in the weighted span. -/
public theorem Weighted.single {m : ℕ} (hm : start p ≤ m) {c : ℂ}
    (hc : Multiple p (slope p m) c) : Weighted p F (c • F m) := by
  obtain ⟨r, hr, rfl⟩ := hc
  rw [mul_comm, ← smul_smul]
  exact .scale r hr (.atom m hm)

/-- Every element of the weighted span of a prime-level family has a
Fourier series over the local coefficient ring. -/
public theorem Weighted.series (h : Family (integral p) p F A) (hf : Weighted p F f) :
    ∃ a ∈ seriesOver (integral p), HasQSeries a f := by
  induction hf with
  | zero => exact ⟨0, zero_mem _, by simpa using! HasQSeries.constant 0⟩
  | atom m hm =>
    have ht := h.basis m hm
    refine ⟨_, ?_, ht.fourier.smul _⟩
    rw [map_pow, map_natCast]
    exact mul_mem (pow_mem (natCast_mem _ _) _) ht.pivot.integral
  | scale c hc _ ih =>
    obtain ⟨a, ia, qa⟩ := ih
    refine ⟨_, mul_mem ?_ ia, qa.smul c⟩
    refine mem_seriesOver.mpr fun n ↦ ?_
    rw [coeff_C]
    split
    · exact hc
    · exact zero_mem _
  | add _ _ ih ig =>
    obtain ⟨a, ia, qa⟩ := ih
    obtain ⟨b, ib, qb⟩ := ig
    exact ⟨_, add_mem ia ib, qa.add qb⟩

/-- The subring of functions whose pointwise multiplication preserves
the weighted span at prime level. -/
@[expose] public def multipliers (p : ℕ) [Fact p.Prime] (F : ℕ → ℍ → ℂ) : Subring (ℍ → ℂ) where
  carrier := {x | ∀ y, Weighted p F y → Weighted p F (x * y)}
  zero_mem' _ _ := by rw [zero_mul]; exact .zero
  one_mem' _ hy := by rw [one_mul]; exact hy
  add_mem' ha hb y hy := by rw [add_mul]; exact (ha y hy).add (hb y hy)
  mul_mem' ha hb y hy := by rw [mul_assoc]; exact ha _ (hb y hy)
  neg_mem' ha y hy := by
    rw [neg_mul, ← neg_one_smul ℂ]
    exact .scale _ (neg_mem (one_mem _)) (ha y hy)

/-- Multipliers are closed under multiplication by a scalar in the
local coefficient ring at prime level. -/
public theorem scale_multiplier {c : ℂ} (hc : c ∈ integral p) (hf : f ∈ multipliers p F) :
    c • f ∈ multipliers p F := by
  intro g hg
  rw [smul_mul_assoc]
  exact .scale _ hc (hf g hg)

private theorem weighted_product (h : Family (integral p) p F A)
    (hf : Weighted p F f) (hg : Weighted p F g) : Weighted p F ((p : ℂ) • (f * g)) := by
  induction hf with
  | zero => simp only [zero_mul, smul_zero]; exact .zero
  | add _ _ ih ik =>
    rw [add_mul, smul_add]
    exact ih.add ik
  | scale c hc _ ih =>
    rw [smul_mul_assoc, smul_comm]
    exact .scale _ hc ih
  | atom m hm =>
    induction hg with
    | zero => simp only [mul_zero, smul_zero]; exact .zero
    | add _ _ ih ik =>
      rw [mul_add, smul_add]
      exact ih.add ik
    | scale c hc _ ih =>
      rw [mul_smul_comm, smul_comm]
      exact .scale _ hc ih
    | atom n hn =>
      obtain ⟨c, hc, hi⟩ := h.product hm hn
      rw [smul_mul_assoc, mul_smul_comm, hc, smul_sum, smul_sum, smul_sum]
      refine Weighted.sum fun i hmem ↦ ?_
      have hl : slope p i ≤ 1 + (slope p m + slope p n) := by
        have := (mem_Icc.mp hmem).2
        unfold slope
        unfold start at hm hn
        split_ifs <;> omega
      rw [smul_smul, smul_smul, smul_smul]
      apply Weighted.single (mem_Icc.mp hmem).1
      exact Multiple.mono ⟨_, hi i hmem, by rw [pow_add, pow_one, pow_add]; ring⟩ hl

/-- One extra power of the prime level makes any element of a
family's weighted span a multiplier of that span. -/
public theorem Weighted.multiplier (h : Family (integral p) p F A) (hf : Weighted p F f) :
    (p : ℂ) • f ∈ multipliers p F := by
  intro g hg
  rw [smul_mul_assoc]
  exact weighted_product h hf hg

end MathlibExt.PartitionCongruences
