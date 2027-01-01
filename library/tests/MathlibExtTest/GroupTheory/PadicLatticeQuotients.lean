/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PadicLatticeQuotients

/-!
# Rescaling the lattice of $2$-adic integers

For $n=-2$ and $r=3$, multiplication by $4$ identifies
$(\tfrac14\mathbb Z_2)/(2\mathbb Z_2)$ with $\mathbb Z_2/(8\mathbb Z_2)$.
-/

open Submodule
open scoped Pointwise

namespace PadicLatticeQuotientsTest

local notation "L" => (1 : Submodule ℤ_[2] ℚ_[2])
local notation "π" => (2 : ℚ_[2])

private theorem full : HasFullPadicBasis L := by
  apply (isFullLattice_iff_hasFullPadicBasis L).mp
  have lattice : IsLattice ℚ_[2] L := IsLattice.of_fg _ (by
    rw [one_eq_span]
    exact fg_span_singleton _)
  constructor
  apply top_unique
  intro x _
  simpa using (span ℚ_[2] (L : Set ℚ_[2])).smul_mem x (subset_span (one_le.mp le_rfl))

private noncomputable def quarter : ↥(π ^ (-2 : ℤ) • L) :=
  ⟨1 / 4, ⟨1, one_le.mp le_rfl, by norm_num [smul_eq_mul]⟩⟩

-- The target class in the formula is nonzero: no $2$-adic integer $a$ satisfies $8a=1$.
private theorem one_class_ne_zero :
    Submodule.Quotient.mk (p := (π ^ 3 • L).submoduleOf L) (⟨1, one_le.mp le_rfl⟩ : L) ≠ 0 := by
  intro heq
  obtain ⟨y, hy, hmul⟩ := (Submodule.Quotient.mk_eq_zero _).mp heq
  obtain ⟨a, rfl⟩ := mem_one.mp hy
  change π ^ 3 * (a : ℚ_[2]) = 1 at hmul
  have hnorm := congrArg norm hmul
  rw [norm_mul, norm_pow, show ‖π‖ = (2 : ℝ)⁻¹ from Padic.norm_p (p := 2),
    PadicInt.norm_coe, norm_one] at hnorm
  linarith [PadicInt.norm_le_one a]

/-- **Rescaling quotients of a $p$-adic lattice.** For $L=\mathbb Z_2\subset\mathbb Q_2$, the
rescaling bijection $(\tfrac14L)/(2L)\to L/(8L)$ sends the class of $1/4$ to the nonzero class
of $1$. -/
public theorem quarter_maps_to_one :
    ∃ (hL : HasFullPadicBasis L) (x : ↥(π ^ (-2 : ℤ) • L)),
      (x : ℚ_[2]) = 1 / 4 ∧ hL.rescaleQuotient (-2) 3 (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk (⟨1, one_le.mp le_rfl⟩ : L) ∧
        hL.rescaleQuotient (-2) 3 (Submodule.Quotient.mk x) ≠ 0 ∧
        Function.Bijective (hL.rescaleQuotient (-2) 3) := by
  refine ⟨full, quarter, rfl, ?_⟩
  have hvalue : full.rescaleQuotient (-2) 3 (Submodule.Quotient.mk quarter) =
      Submodule.Quotient.mk (⟨1, one_le.mp le_rfl⟩ : L) := by
    rw [HasFullPadicBasis.rescaleQuotient_mk]
    apply congrArg (Submodule.Quotient.mk (p := (π ^ 3 • L).submoduleOf L))
    apply Subtype.ext
    norm_num [quarter, smul_eq_mul]
  exact ⟨hvalue, hvalue ▸ one_class_ne_zero, (full.rescaleQuotient (-2) 3).bijective⟩

end PadicLatticeQuotientsTest
