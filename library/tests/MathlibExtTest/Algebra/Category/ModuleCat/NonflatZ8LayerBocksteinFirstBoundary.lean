/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatZ8LayerBocksteinData

/-!
# The actual nonzero first graded-layer Bockstein over ℤ/8

The original primary operator is multiplication by two on regular Hom maps
into the genuinely nonflat integer module ℤ/8. The original right value four
is killed by the secondary scalar two. Its middle lift is the original value
two, whose scalar image is the actual left-kernel value four.

The native coordinate boundary therefore sends the right value to a nonzero
left quotient class. All representatives and kernel/quotient maps are actual
objects of the original graded-layer short exact sequence.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.EndHom MathlibExt.EndHomLayerBockstein
open MathlibExtTest.NonflatZ8LayerBocksteinData

namespace MathlibExtTest.NonflatZ8LayerBocksteinFirstBoundary

/-- **The original four value in the primary first kernel.**
The actual regular Hom probe \(h_4\) lies in \(K_1\), since \(P_p(h_4)=0\).

Source: derived here. -/
def fourFirstKernel : (postOperator U (primary ^ 1)).ker :=
  ⟨probe 4, by simpa only [pow_one] using primary_probe_values.2.2⟩

/-- **The original four value in the zeroth left graded kernel layer.**
The class \(a_0=[h_4]\) lies in the actual quotient \(K_1/K_0\).

Source: derived here. -/
def leftFour : (kernelLayerRangeSequence U primary 0).X₁ :=
  Submodule.Quotient.mk fourFirstKernel

/-- **The actual original left value is nonzero.**
One has \(a_0\ne0\), since \(K_0\) is the identity-operator kernel
and the original regular four probe is nonzero.

**Context.** The native quotient-zero criterion retains the original
kernel membership; no nonzero left quotient outcome is assumed.

Source: derived here. -/
theorem leftFour_nonzero : leftFour ≠ 0 := by
  intro h
  have hk := Submodule.Quotient.mk_eq_zero.mp h
  change postOperator U (primary ^ 0) (probe 4) = 0 at hk
  rw [pow_zero, postOperator_one] at hk
  exact probe_four_nonzero hk

/-- **The original middle lift is the regular two probe in the identity range.**
The value \(m_0=h_2\) lies in the actual original range \(I_0\).

Source: derived here. -/
def middleTwo : (kernelLayerRangeSequence U primary 0).X₂ :=
  ⟨probe 2, probe 2, by simp only [pow_zero, postOperator_one, LinearMap.id_apply]⟩

/-- **The actual original right-kernel value is the regular four probe.**
The value \(y_0=h_4\in I_1\) is killed by the secondary scalar two.

**Context.** Its original primary-range witness is \(h_2\). Both
range membership and scalar-kernel membership use the proved actual probe equations.

Source: derived here. -/
def rightFour : (layerScalarEndomorphism U primary 0 (2 : ℤ)).τ₃.hom.ker :=
  ⟨⟨probe 4, probe 2, by simpa only [pow_one] using primary_probe_values.2.1⟩, by
    apply Subtype.ext
    change (2 : ℤ) • probe 4 = 0
    exact (post_primary (probe 4)).symm.trans primary_probe_values.2.2⟩

/-- **The original middle lift maps to the actual right value.**
The equation is \(g_0(m_0)=y_0\) in the original next range.

Source: derived here. -/
theorem middleTwo_maps_rightFour :
    (kernelLayerRangeSequence U primary 0).g middleTwo = (rightFour : _) := by
  apply Subtype.ext
  change postOperator U primary (probe 2) = probe 4
  exact primary_probe_values.2.1

/-- **The original left value maps to the secondary image of the middle lift.**
The equation is \(f_0(a_0)=2m_0\).

**Context.** The layer map retains the original identity-power value
\(h_4\), while original doubling sends \(h_2\) to that same value.

Source: derived here. -/
theorem leftFour_maps_double_middleTwo :
    (kernelLayerRangeSequence U primary 0).f leftFour =
      (layerScalarEndomorphism U primary 0 (2 : ℤ)).τ₂ middleTwo := by
  apply Subtype.ext
  change postOperator U (primary ^ 0) (probe 4) = (2 : ℤ) • probe 2
  rw [pow_zero, postOperator_one, LinearMap.id_apply]
  exact primary_probe_values.2.1.symm.trans (post_primary (probe 2))

/-- **The actual first coordinate Bockstein has its original nonzero quotient value.**
The equation is \(\partial_{0,2}(y_0)=[a_0]\).

**Context.** Both original lift equations are proved. The native snake
coordinate reader derives the boundary value, rather than taking it as an outcome premise.

Source: derived here. -/
theorem first_boundary_value :
    connectingCoordinates U primary 0 (2 : ℤ) rightFour = Submodule.Quotient.mk leftFour :=
  connectingCoordinates_apply_of_lift primary 0 2 rightFour middleTwo leftFour
    middleTwo_maps_rightFour leftFour_maps_double_middleTwo

/-- **The actual first coordinate connecting map is nonzero.**
The native map is nonzero because its original right value maps to
the nonzero actual left scalar-range quotient class of \(a_0\).

Source: derived here. -/
theorem first_coordinate_boundary_nonzero : connectingCoordinates U primary 0 (2 : ℤ) ≠ 0 := by
  intro h
  have hy := congrArg (fun f => f rightFour) h
  exact leftScalarTwo_quotient_nonzero 0 leftFour leftFour_nonzero
    (first_boundary_value.symm.trans hy)

/-- **The original first native connecting map itself is nonzero.**
The actual native boundary \(\delta_{0,2}\), not merely its chart, is nonzero.

**Context.** Both module coordinate charts are actual isomorphisms,
so the proved coordinate nonzero value reflects the original native map.

Source: derived here. -/
theorem first_native_boundary_nonzero : nativeConnecting U primary 0 (2 : ℤ) ≠ 0 := by
  intro h
  exact first_coordinate_boundary_nonzero
    ((connectingCoordinates_zero_iff primary 0 (2 : ℤ)).mpr h)

end MathlibExtTest.NonflatZ8LayerBocksteinFirstBoundary
