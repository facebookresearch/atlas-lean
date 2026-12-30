/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.HeckeBranches
import Mathlib.Tactic

/-!
# Nonzero branches at the second cusp

For prime `p` and `0 < j < p`, choose integers with `j*d - b*p = 1`.
First translate by `-d/p`, then act by the matrix with rows `(j,b)`
and `(p,d)`. The square roots in the level-`p²` eta quotient cancel
up to a constant. For a level-`p` function with finite limit at infinity,
the branch still has a finite limit after twisting by any natural
power of the quotient and making the Fricke substitution.
-/

open Complex hiding eta
open UpperHalfPlane hiding I
open ModularForm Filter CongruenceSubgroup Function
open scoped MatrixGroups Real Topology

namespace MathlibExt.PartitionCongruences

variable {p j : ℕ} {b d : ℤ}

private theorem translate_limit (t : ℝ) :
    Tendsto (fun z : ℍ ↦ t +ᵥ z) atImInfty atImInfty := by
  intro U hU
  obtain ⟨a, ha⟩ := (atImInfty_mem U).mp hU
  exact (atImInfty_mem _).mpr ⟨a, fun z hz ↦ ha _ (by simpa using hz)⟩

private theorem eta_ratio (t : ℝ) :
    ∃ c : ℂ, Tendsto (fun z : ℍ ↦ eta z / eta (t +ᵥ z : ℍ)) atImInfty (𝓝 c) := by
  have he : Tendsto euler atImInfty (𝓝 1) := by simpa [euler_lead] using euler_expansion.limit
  have h := he.div (he.comp (translate_limit t)) one_ne_zero
  refine ⟨_, (h.const_mul (Periodic.qParam 24 t)⁻¹).congr' (Eventually.of_forall fun z ↦ ?_)⟩
  have ht : Periodic.qParam 24 (t +ᵥ z : ℍ) =
      Periodic.qParam 24 t * Periodic.qParam 24 z := by
    rw [coe_vadd, Periodic.qParam, Periodic.qParam, Periodic.qParam, ← exp_add]
    congr 1
    ring
  change _ = Periodic.qParam 24 z * euler z /
    (Periodic.qParam 24 (t +ᵥ z : ℍ) * euler (t +ᵥ z))
  rw [ht, mul_div_mul_comm]
  have heq : Periodic.qParam 24 z / (Periodic.qParam 24 t * Periodic.qParam 24 z) =
      (Periodic.qParam 24 t)⁻¹ := by
    have hz := Periodic.qParam_ne_zero (h := 24) z
    rw [div_mul_eq_div_div_swap, div_self hz, one_div]
  rw [heq]
  rfl

private def matrix (hd : (j : ℤ) * d - b * p = 1) : SL(2, ℤ) :=
  ⟨!![(j : ℤ), b; p, d], by rw [Matrix.det_fin_two_of]; exact hd⟩

private theorem branch_eq (hp : p ≠ 0) (hd : (j : ℤ) * d - b * p = 1) (z : ℍ) :
    (heckeUpperMatrix p j • frickeArg p z : ℍ) =
      matrix hd •
        ((-(d : ℝ) / p) +ᵥ z) := by
  apply UpperHalfPlane.ext
  rw [coe_heckeUpperMatrix_smul hp, fricke_matrix hp, coe_frickeGL_smul,
    coe_specialLinearGroup_apply, coe_vadd]
  simp only [matrix, algebraMap_int_eq, Fin.isValue, eq_intCast, Complex.ofReal_intCast,
    Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Int.cast_natCast,
    Complex.ofReal_natCast, Matrix.cons_val_one, ofReal_div, ofReal_neg]
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have ht := congrArg (Int.cast : ℤ → ℂ) hd
  push_cast at ht
  rw [show (p : ℂ) * (-(d : ℂ) / p + z) + d = p * (z : ℂ) by field_simp; ring]
  have hz := z.ne_zero
  field_simp
  linear_combination ht

private theorem eta_branch (hp : p ≠ 0) (hd : (j : ℤ) * d - b * p = 1) :
    ∃ c : ℂ, ∀ z : ℍ,
      Eta.quotient (p ^ 2) (heckeUpperMatrix p j • frickeArg p z) =
        c * (eta z / eta ((-(d : ℝ) / p) +ᵥ z : ℍ)) := by
  let k := Eta.index (p + 1) j b p d
  refine ⟨Eta.phase ((p : ℤ) * j) * (sqrt I)⁻¹ / (Eta.phase k * sqrt p), fun z ↦ ?_⟩
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  let w := ((-(d : ℝ) / p) +ᵥ z)
  have hw : (p : ℂ) * w + d = p * (z : ℂ) := by
    dsimp [w]
    push_cast
    field_simp
    ring
  have ha : (↑(p ^ 2) : ℂ) * ((heckeUpperMatrix p j • frickeArg p z : ℍ) : ℂ) =
      -1 / (z : ℂ) + ↑((p : ℤ) * j) := by
    rw [coe_heckeUpperMatrix_smul hp, fricke_matrix hp, coe_frickeGL_smul]
    push_cast
    field_simp
  have hh : eta (heckeUpperMatrix p j • frickeArg p z : ℍ) =
      Eta.phase k * (sqrt (p * (z : ℂ)) * eta w) := by
    rw [branch_eq hp hd, coe_specialLinearGroup_apply]
    have ht := Eta.transform (p + 1) j b p d hd (by omega) (by omega) (by omega) w.2
    push_cast at ht
    conv_rhs at ht => rw [hw]
    simpa only [matrix, algebraMap_int_eq, Fin.isValue, eq_intCast, Complex.ofReal_intCast,
      Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Int.cast_natCast,
      Complex.ofReal_natCast, Matrix.cons_val_one] using! ht
  have hs := Eta.sqrt_level p z
  have hi : eta (-1 / (z : ℂ)) = (sqrt I)⁻¹ * (sqrt (z : ℂ) * eta z) :=
    eta_comp_eq_csqrt_I_inv (show (z : ℂ) ∈ {u : ℂ | 0 < u.im} from z.2)
  rw [Eta.quotient, ha, Eta.translate, hi, hh, hs]
  have hz : sqrt (z : ℂ) ≠ 0 := by simp [Complex.sqrt, z.ne_zero]
  change _ = _ * (eta z / eta w)
  rw [show Eta.phase ((p : ℤ) * j) * ((sqrt I)⁻¹ * (sqrt (z : ℂ) * eta z)) =
    sqrt (z : ℂ) * (Eta.phase ((p : ℤ) * j) * (sqrt I)⁻¹ * eta z) by ring,
    show Eta.phase k * (sqrt p * sqrt (z : ℂ) * eta w) =
      sqrt (z : ℂ) * (Eta.phase k * sqrt p * eta w) by ring,
    mul_div_mul_left _ _ hz, mul_div_mul_comm]

/-- At prime level `p`, a level function with a finite limit at
infinity, multiplied by any natural power of the level-`p²` eta
quotient, has a finite limit along every branch `0 < j < p` after
the Fricke substitution. -/
public theorem nonzero_branch [Fact p.Prime] {f : ℍ → ℂ} {a : ℂ} (hl : Level p f)
    (hi : Tendsto f atImInfty (𝓝 a)) (hj : 0 < j) (hj' : j < p) (e : ℕ) :
    ∃ c : ℂ, Tendsto (fun z ↦ (Eta.quotient (p ^ 2) ^ e * f)
      (heckeUpperMatrix p j • frickeArg p z)) atImInfty (𝓝 c) := by
  have hp := Fact.out (p := p.Prime)
  have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hj')
  obtain ⟨d, u, hu⟩ := hcop.symm.isCoprime
  have hd : (j : ℤ) * d - -u * p = 1 := by linear_combination hu
  obtain ⟨c, hc⟩ := eta_branch hp.ne_zero hd
  obtain ⟨r, hr⟩ := eta_ratio (-(d : ℝ) / p)
  have hg : matrix hd ∈ Gamma0 p := by rw [Gamma0_mem]; simp [matrix]
  refine ⟨_, (((hr.const_mul c).pow e).mul
    (hi.comp (translate_limit (-(d : ℝ) / p)))).congr' (Eventually.of_forall fun z ↦ ?_)⟩
  simp only [Pi.mul_apply, Pi.pow_apply, hc, comp_apply]
  rw [branch_eq hp.ne_zero hd, hl.invariant _ hg]

end MathlibExt.PartitionCongruences
