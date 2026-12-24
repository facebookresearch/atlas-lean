/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.RealChabauty.Chart
public import Mathlib.Topology.Instances.Irrational
import Mathlib.Tactic

/-!
# Approximating any subgroup pair by incommensurable lattices
-/

public noncomputable section

open Set Function Filter Topology
open scoped ENNReal Topology
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted

namespace Topology.RealChabauty

local notation "C" => {H : Subgroup (Multiplicative ℝ) // IsClosed (H : Set (Multiplicative ℝ))}
attribute [local instance] chabautyTopology

lemma find_lattice {U : Set C} (op : IsOpen U) (ne : U.Nonempty) :
    ∃ a : ℝ, 0 < a ∧ lattice a ∈ U := by
  obtain ⟨H, hH⟩ := ne; obtain ⟨s, hs⟩ := grid_bijective.surjective H
  have d : Dense (Ioo (0 : ℝ≥0∞) ∞) := by
    rw [dense_iff_closure_eq, closure_Ioo ENNReal.zero_ne_top]; exact Icc_bot_top
  obtain ⟨t, ht, inU⟩ := d.exists_mem_open (op.preimage grid_continuous)
    ⟨s, show grid s ∈ U from hs.symm ▸ hH⟩
  exact ⟨t.toReal, ENNReal.toReal_pos ht.1.ne' ht.2.ne, by simpa [grid, ht.1.ne'] using inU⟩

/-- **Pairs of positive lattices of irrational spacing ratio are dense.**
Every neighborhood of every ordered pair of closed subgroups of the real line contains a
pair $(a\mathbb Z, b\mathbb Z)$ with both spacings positive and $a/b$ irrational. This also
holds when either subgroup in the original pair is the full line or the zero subgroup.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′1x, 28.6x–28.9x, printed p. 151, for context on closed subgroups only.
This statement is derived here. -/
theorem dense_pairs : Dense {p : C × C | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Irrational (a/b) ∧
    p = (lattice a, lattice b)} := by
  apply dense_iff_inter_open.mpr; intro N op ⟨⟨H, K⟩, h⟩
  obtain ⟨U, V, oU, oV, inU, inV, sub⟩ := isOpen_prod_iff.mp op H K h
  obtain ⟨a, ha, la⟩ := find_lattice oU ⟨H, inU⟩; obtain ⟨b, hb, lb⟩ := find_lattice oV ⟨K, inV⟩
  let f (c : ℝ) := grid (ENNReal.ofReal (c*b))
  have cont : Continuous f := grid_continuous.comp (ENNReal.continuous_ofReal.comp
    (continuous_id.mul continuous_const))
  have inside : a/b ∈ Ioi 0 ∩ f ⁻¹' U := ⟨div_pos ha hb, by
    change grid (ENNReal.ofReal (a/b*b)) ∈ U; rwa [div_mul_cancel₀ _ hb.ne', at_spacing ha]⟩
  obtain ⟨c, irr, good⟩ := dense_irrational.exists_mem_open
    (isOpen_Ioi.inter (oU.preimage cont)) ⟨_, inside⟩
  have pos := mul_pos good.1 hb
  have lc : lattice (c*b) ∈ U := by simpa [f, at_spacing pos] using good.2
  exact ⟨_, sub (show (lattice (c*b), lattice b) ∈ U ×ˢ V from ⟨lc, lb⟩), c*b, b, pos, hb,
    by rwa [mul_div_cancel_right₀ _ hb.ne'], rfl⟩

end Topology.RealChabauty
