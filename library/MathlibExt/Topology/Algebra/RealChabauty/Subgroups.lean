/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ChabautySpaceDisconnectedRealSubgroup
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-!
# Closed subgroups of the additive real line
-/

public noncomputable section

open Set Function Filter Topology
open scoped ENNReal Topology
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted

namespace Topology.RealChabauty

local notation "C" => {H : Subgroup (Multiplicative ℝ) // IsClosed (H : Set (Multiplicative ℝ))}
attribute [local instance] chabautyTopology

abbrev carrier (H : C) : AddSubgroup ℝ := AddSubgroup.toSubgroup.symm H.val
abbrev pack (A : AddSubgroup ℝ) (cl : IsClosed (A : Set ℝ)) : C := ⟨AddSubgroup.toSubgroup A, cl⟩
abbrev line : C := pack ⊤ isClosed_univ
abbrev origin : C := pack ⊥ isClosed_singleton
abbrev lattice (a : ℝ) : C := pack (.zmultiples a) AddSubgroup.isClosed_of_discreteTopology

lemma ext' {H K : C} (h : carrier H = carrier K) : H = K :=
  Subtype.ext (AddSubgroup.toSubgroup.symm.injective h)

lemma mem_lattice (a x : ℝ) : x ∈ carrier (lattice a) ↔ ∃ n : ℤ, (n : ℝ) * a = x := by
  change x ∈ AddSubgroup.zmultiples a ↔ _
  simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]

lemma gap {a x : ℝ} (pos : 0 < a) (hx : x ∈ carrier (lattice a)) (ne : x ≠ 0) : a ≤ |x| := by
  obtain ⟨n, rfl⟩ := (mem_lattice ..).mp hx
  have nz : n ≠ 0 := by rintro rfl; simp at ne
  have bound : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs nz
  rw [abs_mul, abs_of_pos pos]; nlinarith [mul_le_mul_of_nonneg_right bound pos.le]

lemma spacing_unique {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (e : lattice a = lattice b) : a = b := by
  have same : AddSubgroup.zmultiples a = AddSubgroup.zmultiples b := congrArg carrier e
  exact ((AddSubgroup.zmultiples_eq_zmultiples_iff
    (not_isOfFinAddOrder_of_isAddTorsionFree ha.ne')).mp same).resolve_right (by linarith)

lemma lattice_ne_origin {a : ℝ} (h : 0 < a) : lattice a ≠ origin := fun e =>
  h.ne' (AddSubgroup.zmultiples_eq_bot.mp (congrArg carrier e))

lemma lattice_ne_line (a : ℝ) : lattice a ≠ line := by
  intro e; have dense : Dense (carrier (lattice a) : Set ℝ) := by rw [e]; exact dense_univ
  exact not_denseRange_zsmul (a := a) dense

/-- **Every proper nonzero closed subgroup of the real line has a unique positive spacing.**
Each closed subgroup different from both the whole line and zero is exactly the integer
multiples of a unique positive real number.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′1x, 28.6x–28.9x, printed p. 151, for context on closed subgroups only.
The spacing description is classical and is not stated in those exercises. -/
theorem positive_spacing (H : C) (proper : H ≠ line) (nonzero : H ≠ origin) :
    ∃! a : ℝ, 0 < a ∧ H = lattice a := by
  obtain dense | cyc := (carrier H).dense_or_isCyclic
  · exfalso; apply proper; apply ext'; apply SetLike.coe_injective
    exact (show IsClosed (carrier H : Set ℝ) from H.property).closure_eq.symm.trans
      dense.closure_eq
  · obtain ⟨r, hr⟩ := (carrier H).isAddCyclic_iff_exists_zmultiples_eq.mp cyc
    have eq : H = lattice r := ext' hr.symm
    have ne : r ≠ 0 := by
      rintro rfl; apply nonzero; rw [eq]
      exact ext' AddSubgroup.zmultiples_zero_eq_bot
    have eq' : H = lattice |r| := by
      rcases le_total 0 r with pos | neg
      · simpa [abs_of_nonneg pos] using eq
      · rw [abs_of_nonpos neg, eq]; exact ext' AddSubgroup.zmultiples_neg.symm
    refine ⟨|r|, ⟨abs_pos.mpr ne, eq'⟩, ?_⟩
    rintro b ⟨hb, e⟩; exact spacing_unique hb (abs_pos.mpr ne) (e.symm.trans eq')

end Topology.RealChabauty
