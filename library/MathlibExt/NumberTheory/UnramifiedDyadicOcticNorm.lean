/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-!
# Sixteen is not a norm from the unramified dyadic field of degree eight

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VIII, Example 2.2.
-/

namespace Padic

/-- **Sixteen is not a norm from the unramified dyadic extension of degree eight.**
Let $L/\mathbb Q_2$ have degree eight, with $\mathbb Z_2$ acting on $L$ through $\mathbb Q_2$,
and let $O$ be the integral closure of $\mathbb Z_2$ in $L$. Assume that $O$ is a discrete
valuation ring with fraction field $L$ and that $2$ is irreducible in $O$, that is, $L$ is
unramified. Then every nonzero $x \in L$ can be written $x = u\,2^t$ with $u$ a unit of $O$ and
$t \in \mathbb Z$, and the norm of $x$ from $L$ to $\mathbb Q_2$ has $2$-adic valuation $8t$.
Consequently $16$ is not the norm of any nonzero element of $L$.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), v4.03, Chapter VIII, Example 2.2, pp. 231–232, part (iii), stated on p. 231 and proved on p. 232. -/
public theorem unramified_dyadic_octic_excludes_norm_sixteen (L : Type*) [Field L]
    [Algebra ℚ_[2] L] [Algebra ℤ_[2] L] [IsScalarTower ℤ_[2] ℚ_[2] L]
    (hd : Module.finrank ℚ_[2] L = 8) :
    let O := integralClosure ℤ_[2] L
    ∀ [IsDiscreteValuationRing O] [IsFractionRing O L], Irreducible (2 : O) →
      (∀ x : Lˣ, ∃ (t : ℤ) (u : Oˣ), (x : L) = ((u : O) : L) * (2 : L)^t ∧
        (Algebra.norm ℚ_[2] (x : L)).valuation = 8*t) ∧
        ¬ ∃ x : Lˣ, Algebra.norm ℚ_[2] (x : L) = 16 := by
  intro O inst frac hπ
  let : FiniteDimensional ℚ_[2] L := FiniteDimensional.of_finrank_pos (by omega)
  let N : L →*₀ ℚ_[2] := { Algebra.norm ℚ_[2] (S := L) with map_zero' := Algebra.norm_zero }
  have normInts (a : O) : 0≤(N (a : L)).valuation := by
    have H : IsIntegral ℤ_[2] (N (a:L)) := Algebra.isIntegral_norm ℚ_[2] a.2
    obtain ⟨b,hb⟩ := (isIntegrallyClosed_iff ℚ_[2]).mp
      (inferInstance : IsIntegrallyClosed ℤ_[2]) H
    rw [←hb]; exact (norm_le_one_iff_val_nonneg _).mp b.2
  have normU (u : Oˣ) : (N ((u:O):L)).valuation=0 := by
    have H := normInts u.val; have J := normInts (↑u⁻¹ : O)
    have prod : N ((u:O):L)*N ((↑u⁻¹:O):L)=1 := by
      rw [←map_mul]; change N (((u*u⁻¹ : Oˣ) : O) : L)=1; simp
    have nu : N ((u:O):L)≠0 := left_ne_zero_of_mul_eq_one prod
    have nv : N ((↑u⁻¹:O):L)≠0 := right_ne_zero_of_mul_eq_one prod
    have v := congrArg Padic.valuation prod; rw [valuation_mul nu nv,valuation_one] at v; omega
  have c2 : N (2:L) = 2^8 := by
    have H := Algebra.norm_algebraMap (S := L) (2:ℚ_[2]); simpa [N,map_ofNat,hd] using H
  have v2 : (2:ℚ_[2]).valuation = 1 := valuation_p
  have core (x : Lˣ) : ∃ (t : ℤ) (u : Oˣ), (x : L) = ((u : O) : L) * (2 : L)^t ∧
      (N (x : L)).valuation = 8*t := by
    obtain ⟨t,u,he⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ x.ne_zero
    have eqn : (x:L) = ((u:O):L)*(2:L)^t := by
      change (x:L) = ((u:O):L) * (O.val (2:O))^t at he
      simpa only [map_ofNat] using he
    have nonz : ((u:O):L) ≠ 0 := fun e => u.ne_zero (Subtype.ext e)
    have un : N ((u:O):L) ≠ 0 := Algebra.norm_ne_zero_iff.mpr nonz
    have pz : ((2 : ℚ_[2])^8)^t ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ (by norm_num))
    refine ⟨t,u,eqn,?_⟩; rw [eqn,map_mul,map_zpow₀,c2,valuation_mul un pz,
      normU,zero_add,valuation_zpow,valuation_pow,v2]; ring
  refine ⟨core,?_⟩; rintro ⟨x,hx⟩; obtain ⟨t,_,_,hh⟩ := core x
  change N (x:L)=16 at hx; rw [hx,show (16:ℚ_[2])=2^4 by norm_num,valuation_pow,v2] at hh; omega

end Padic
