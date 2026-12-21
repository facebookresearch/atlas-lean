/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The integral multiplier of the cyclotomic Stickelberger element -/

namespace MetaMathlibExt
open MonoidAlgebra

/-- **The coefficients of a Stickelberger multiplier count integral quotients.**
For a positive integer $m$ (the conductor), index the cyclotomic group ring over $\mathbb Q$ by
the units modulo $m$. In the Stickelberger element $\theta$, the coefficient at $a^{-1}$ is $a/m$,
using the representative of $a$ in $[0, m)$. For an integer $b$ prime to $m$, with $\sigma_b$ the
unit given by $b$ modulo $m$, the coefficient of $(b-\sigma_b)\theta$ at $a^{-1}$ is
$\lfloor ba/m\rfloor$. Thus all coefficients are integral.

Source: F. Lemmermeyer, [*Reciprocity Laws: From Euler to Eisenstein*, Chapter 11](https://web.archive.org/web/20170922233407id_/http://www.rzuser.uni-heidelberg.de/%7Ehb3/RL11.pdf),
§11.4, p. 373, the coefficient formula immediately before Lemma 11.13, written here with
floors. -/
public theorem stickelberger_integral_multiplier_coefficients (m : ℕ) [NeZero m]
    (b : ℤ) (hc : IsCoprime b (m : ℤ)) :
    let G := (ZMod m)ˣ
    let θ : MonoidAlgebra ℚ G := ofCoeff (Finsupp.equivFunOnFinite.symm
      (fun g : G ↦ (((g⁻¹ : G) : ZMod m).val : ℚ) / m))
    let η := (single 1 (b : ℚ) - single (ZMod.unitOfIsCoprime b hc) 1) * θ
    ∀ a : G, η.coeff a⁻¹ = ((⌊(b : ℚ) * (a : ZMod m).val / m⌋ : ℤ) : ℚ) := by
  dsimp only
  intro a
  rw [sub_mul, coeff_sub, Finsupp.sub_apply, coeff_single_one_mul, coeff_single_mul_apply]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, inv_inv, mul_inv_rev, one_mul,
    Units.val_mul, ZMod.coe_unitOfIsCoprime]
  set n := (a : ZMod m).val
  have hv : ((((a : ZMod m) * (b : ZMod m)).val : ℤ) : ℚ) = ((b * n % m : ℤ) : ℚ) := by
    rw [show (a : ZMod m) * (b : ZMod m) = ((b * n : ℤ) : ZMod m) by
      push_cast
      rw [ZMod.natCast_zmod_val, mul_comm]]
    rw [ZMod.val_intCast]
  have H : ((b * n % m : ℤ) : ℚ) + (m : ℚ) * ((b * n / m : ℤ) : ℚ) = b * n := by
    exact_mod_cast Int.emod_add_mul_ediv (b * n) m
  rw [show (b : ℚ) * (n : ℚ) / m = ((b * n : ℤ) : ℚ) / ((m : ℕ) : ℚ) by push_cast; rfl,
    Rat.floor_intCast_div_natCast]
  rw [Int.cast_natCast] at hv
  rw [hv]
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp
  linarith

end MetaMathlibExt
