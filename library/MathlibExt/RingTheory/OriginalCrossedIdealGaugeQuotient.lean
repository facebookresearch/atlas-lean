/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalCrossedKernelUnitGauge
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The actual quotient by principal coefficients detects original kernel-unit gauge classes

Original crossed coefficients modulo the range of the actual principal map form
native additive quotient classes. Those classes detect exactly which original
quotient lifts are conjugate by an original invisible kernel unit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR

namespace MathlibExt.UnitGroupLiftReconstruction

open MathlibExt.SquareZeroBoundary

variable {G : Type uG} [Group G] {R : Type uR} [Ring R]

/-- **Original crossed coefficients give their actual native gauge quotient class.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\), and
\(v:G\to R^\times\). Let \(Z_v\) be the actual crossed subgroup and
\(d_v:I\to^+Z_v\) the original principal map. The native class map is
\[\pi_v:Z_v\to^+Z_v/\operatorname{range}(d_v).\]
Both the quotient and its addition are the original native additive-group quotient.

Source: derived here.
-/
def originalCrossedIdealGaugeClassMap (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    originalCrossedIdealCoefficientAddSubgroup I v →+
      originalCrossedIdealCoefficientAddSubgroup I v ⧸
        (principalCrossedIdealCoefficientAddMap I v).range :=
  QuotientAddGroup.mk' (principalCrossedIdealCoefficientAddMap I v).range

/-- **The actual principal coefficient is zero in the original gauge quotient.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation.

Source: derived here.
-/
theorem originalCrossedIdealGaugeClassMap_principal (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (b : I) :
    originalCrossedIdealGaugeClassMap I v (principalCrossedIdealCoefficientAddMap I v b) =
      0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddMonoidHom.mem_range.mpr ⟨b, rfl⟩

/-- **Native gauge quotient equality is the original principal difference criterion.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation.

Source: derived here.
-/
theorem originalCrossedIdealGaugeClassMap_eq_iff (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (a c : originalCrossedIdealCoefficientAddSubgroup I v) :
    originalCrossedIdealGaugeClassMap I v c = originalCrossedIdealGaugeClassMap I v a ↔
      ∃ b : I, ∀ x : G, c.val x = a.val x +
        (principalCrossedIdealCoefficientAddMap I v b).val x := by
  constructor
  · intro h
    have hr : c - a ∈ (principalCrossedIdealCoefficientAddMap I v).range :=
      QuotientAddGroup.eq_iff_sub_mem.mp h
    obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.mp hr
    refine ⟨b, ?_⟩
    intro x
    have hx := congrArg (fun z : originalCrossedIdealCoefficientAddSubgroup I v => z.val x) hb
    change (principalCrossedIdealCoefficientAddMap I v b).val x = c.val x - a.val x at hx
    simpa only [add_comm] using (sub_eq_iff_eq_add.mp hx.symm)
  · rintro ⟨b, hb⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    apply AddMonoidHom.mem_range.mpr
    refine ⟨b, ?_⟩
    apply Subtype.ext
    funext x
    change (principalCrossedIdealCoefficientAddMap I v b).val x = c.val x - a.val x
    rw [hb x]
    abel

/-- **An original quotient lift has its actual recovered-coefficient gauge class.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.
Define
\[[m]_v=\pi_v(a_{m,v})\in Z_v/\operatorname{range}(d_v).\]
The original recovered coefficient supplies the actual crossed laws.

Source: derived here.
-/
def originalUnitLiftGaugeClass (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (m v : G →* Rˣ)
    (hm : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x)) :
    originalCrossedIdealCoefficientAddSubgroup I v ⧸
      (principalCrossedIdealCoefficientAddMap I v).range :=
  originalCrossedIdealGaugeClassMap I v
    ⟨actualUnitLiftIdealCoefficient I hI m v hm,
      actualUnitLiftIdealCoefficient_one I hI m v hm,
      actualUnitLiftIdealCoefficient_crossed I hI m v hm⟩

/-- **Original invisible kernel-unit conjugacy is exactly equality of gauge classes.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation. Assume every pair of elements of \(I\)
has zero product.
For the original gauges \(\Gamma_b(m)(x)=(1+b)m(x)(1+b)^{-1}\),
\[\exists b\in I,\ \Gamma_b(m)=n\iff[n]_v=[m]_v.\]
The forward implication uses the derived gauge-coefficient formula. The reverse
implication reconstructs the actual original lift from its recovered coefficients.

Source: derived here.
-/
theorem originalUnitGroupKernelGauge_exists_iff_class_eq (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (m n v : G →* Rˣ)
    (hm : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x))
    (hn : ∀ x : G, idealUnitReduction I (n x) = idealUnitReduction I (v x)) :
    (∃ b : I, originalUnitGroupKernelGauge I hI b m = n) ↔
      originalUnitLiftGaugeClass I hI n v hn = originalUnitLiftGaugeClass I hI m v hm := by
  let a : originalCrossedIdealCoefficientAddSubgroup I v :=
    ⟨actualUnitLiftIdealCoefficient I hI m v hm,
      actualUnitLiftIdealCoefficient_one I hI m v hm,
      actualUnitLiftIdealCoefficient_crossed I hI m v hm⟩
  let c : originalCrossedIdealCoefficientAddSubgroup I v :=
    ⟨actualUnitLiftIdealCoefficient I hI n v hn,
      actualUnitLiftIdealCoefficient_one I hI n v hn,
      actualUnitLiftIdealCoefficient_crossed I hI n v hn⟩
  change (∃ b : I, originalUnitGroupKernelGauge I hI b m = n) ↔
    originalCrossedIdealGaugeClassMap I v c = originalCrossedIdealGaugeClassMap I v a
  rw [originalCrossedIdealGaugeClassMap_eq_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro x
    have hx := actualUnitLiftIdealCoefficient_kernelGauge I hI b m v hm x
    rw [hb] at hx
    exact hx
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    apply actualUnitLiftIdealCoefficient_detects_equality I hI
      (originalUnitGroupKernelGauge I hI b m) n v
      (originalUnitGroupKernelGauge_reduction I hI b m v hm) hn
    intro x
    rw [actualUnitLiftIdealCoefficient_kernelGauge]
    exact (hb x).symm

end MathlibExt.UnitGroupLiftReconstruction
