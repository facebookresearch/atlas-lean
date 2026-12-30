/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.FieldTheory.Galois.ProEllAbelianByCentral

/-!
# Two-step nilpotent pro-ℓ quotients: tests

The pairing of two classes is the image of the commutator of representatives; it vanishes on
the diagonal and its values commute. The projection $\mathcal{G}_F^c \to \mathcal{G}_F^a$ sends
a class modulo $\mathcal{G}_F^{(3)}$ to its class modulo $\mathcal{G}_F^{(2)}$, the isomorphism
$\mathcal{G}_F^{(2)} / \mathcal{G}_F^{(3)} \cong \Delta_F$ sends a class to the class of the
same element, and $\Delta_F$ is the kernel of the projection, so its elements map to $1$. Every
open normal subgroup of $\ell$-power index contains the kernel of the maximal pro-$\ell$
quotient. For $\ell = 1$ that quotient is trivial.
-/

namespace MathlibExtTest.FieldTheory.Galois.ProEllAbelianByCentral

open Field MathlibExt.FieldTheory.ProEllAbelianByCentral
open scoped commutatorElement

variable (F : Type*) [Field F] (ℓ : ℕ)

-- The pairing of two classes is the image of the commutator of representatives in `𝒢_F^c`.
example (a b : ProEllGaloisGroup F ℓ) :
    ((commutatorPairing F ℓ (QuotientGroup.mk a) (QuotientGroup.mk b) :
        twoStepCentralSubgroup F ℓ) : ProEllTwoStepQuotient F ℓ) =
      QuotientGroup.mk ⁅a, b⁆ :=
  coe_commutatorPairing_mk F ℓ a b

-- The pairing vanishes on the diagonal.
example (x : ProEllAbelianQuotient F ℓ) : commutatorPairing F ℓ x x = 1 :=
  commutatorPairing_self F ℓ x

-- Any two values of the pairing commute, since `Δ_F` is central.
example (x y z w : ProEllAbelianQuotient F ℓ) :
    commutatorPairing F ℓ x y * commutatorPairing F ℓ z w =
      commutatorPairing F ℓ z w * commutatorPairing F ℓ x y :=
  Subtype.ext (Subgroup.mem_center_iff.mp
    (twoStepCentralSubgroup_le_center F ℓ (commutatorPairing F ℓ z w).2) _)

-- `[x y, x] = [y, x]`, by multiplicativity and the vanishing on the diagonal.
example (x y : ProEllAbelianQuotient F ℓ) :
    commutatorPairing F ℓ (x * y) x = commutatorPairing F ℓ y x := by
  rw [commutatorPairing_mul_left, commutatorPairing_self, one_mul]

-- The projection sends a class modulo `𝒢_F^(3)` to its class modulo `𝒢_F^(2)`.
example (a : ProEllGaloisGroup F ℓ) :
    twoStepToAbelian F ℓ (QuotientGroup.mk a) = (QuotientGroup.mk a : ProEllAbelianQuotient F ℓ) :=
  twoStepToAbelian_mk F ℓ a

-- The isomorphism `𝒢_F^(2) / 𝒢_F^(3) ≃ Δ_F` sends a class to the class of the same element.
example (v : lowerCentralTwo F ℓ) :
    ((twoStepCentralSubgroupEquiv F ℓ (QuotientGroup.mk v) : twoStepCentralSubgroup F ℓ) :
      ProEllTwoStepQuotient F ℓ) = QuotientGroup.mk (v : ProEllGaloisGroup F ℓ) :=
  coe_twoStepCentralSubgroupEquiv_mk F ℓ v

-- Elements of `Δ_F` map to `1` under the projection.
example (d : twoStepCentralSubgroup F ℓ) : twoStepToAbelian F ℓ d = 1 := by
  rw [← MonoidHom.mem_ker, ker_twoStepToAbelian]
  exact d.2

-- `𝒢_F^(3)` lies in `𝒢_F^(2)`.
example : lowerCentralThree F ℓ ≤ lowerCentralTwo F ℓ :=
  lowerCentralThree_le F ℓ

-- Every open normal subgroup of index a power of `ℓ` contains the kernel.
example (N : OpenNormalSubgroup (absoluteGaloisGroup F)) (k : ℕ)
    (hN : N.toOpenSubgroup.toSubgroup.index = ℓ ^ k) :
    proEllKernel F ℓ ≤ N.toOpenSubgroup.toSubgroup :=
  fun _ hg => (mem_proEllKernel F ℓ).mp hg N ⟨k, hN⟩

-- For `ℓ = 1` only the whole group has index a power of `ℓ`, so the quotient is trivial.
example : Subsingleton (ProEllGaloisGroup F 1) := by
  have hK : proEllKernel F 1 = ⊤ := by
    refine eq_top_iff.mpr fun g _ => (mem_proEllKernel F 1).mpr fun N ⟨k, hk⟩ => ?_
    rw [one_pow, Subgroup.index_eq_one] at hk
    rw [hk]
    exact Subgroup.mem_top g
  refine ⟨fun x y => ?_⟩
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      refine QuotientGroup.eq.mpr ?_
      rw [hK]
      exact Subgroup.mem_top _

end MathlibExtTest.FieldTheory.Galois.ProEllAbelianByCentral
