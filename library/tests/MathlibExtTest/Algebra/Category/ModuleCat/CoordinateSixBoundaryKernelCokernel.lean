/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeadingImageBoundaryComparisonCoefficients
public import MathlibExt.CategoryTheory.Abelian.LeadingImageBoundaryComparisonDuality
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Distinct scalar actions on a nonzero boundary kernel and grade over ZMod 6

Let \(R=\mathbb Z/6\), \(M=R\), and \(N=R^2\). The split exact pair
\(i(x)=(x,0)\), \(\alpha(y,z)=z\) and the second exact pair
\(b(y,z)=(y,2z)\), \(j(y,z)=3z\) give an actual boundary
\(\beta=q_\alpha\circ b\) and leading comparison \(\lambda\).
The boundary, raw kernel inclusion and leading comparison are nonzero.
The leading comparison is epic and fails to be monic.

Scalar three induces zero on the raw kernel and the identity on the actual
grade. Scalar two induces a nonzero raw-kernel map and zero on the grade.
All maps arise from the original scalar short-complex and full-object squares.
Restriction of scalars along \(\mathbb Z\to R\) gives actual native kernel
and boundary-cokernel comparison isomorphisms and an exact mapped pair.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.CoordinateSixBoundaryKernelCokernel

/-- **The six-element coefficient ring.** The ring is
\(R=\mathbb Z/6\), with its actual multiplication and scalar actions.

Source: derived here. -/
abbrev R := ZMod 6

/-- **The coefficient category.** Let \(C=\operatorname{Mod}_R\) with
carriers in the smallest universe and \(R=\mathbb Z/6\).

Source: derived here. -/
abbrev C := ModuleCat.{0} R

/-- **The rank-one free module.** The module \(M=R\) is the actual regular
module over the six-element coefficient ring.

Source: derived here. -/
abbrev M : C := ModuleCat.of R R

/-- **The rank-two free module.** The module \(N=R^2\) has its coordinatewise
action and addition over \(R=\mathbb Z/6\).

Source: derived here. -/
abbrev N : C := ModuleCat.of R (R × R)

/-- **The first coordinate inclusion.** The actual linear map is
\(i:M\to N\), \(i(x)=(x,0)\).

Source: derived here. -/
def inclusion : M ⟶ N := ModuleCat.ofHom
  { toFun := fun x => (x, 0)
    map_add' := by intro x y; apply Prod.ext <;> simp
    map_smul' := by intro r x; apply Prod.ext <;> simp }

/-- **The second coordinate projection.** The actual linear map is
\(\alpha:N\to M\), \(\alpha(y,z)=z\).

Source: derived here. -/
def projection : N ⟶ M := ModuleCat.ofHom
  { toFun := Prod.snd
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

private theorem inclusion_projection_zero : inclusion ≫ projection = 0 := by
  ext x
  rfl

/-- **The split coordinate short complex.** The actual short complex is
\(S=(M\xrightarrow iN\xrightarrow\alpha M)\), with
\(\alpha\circ i=0\).

Source: derived here. -/
def S : ShortComplex C :=
  ShortComplex.mk inclusion projection inclusion_projection_zero

private theorem S_exact : S.Exact := by
  apply S.moduleCat_exact_iff.mpr
  intro x hx
  change x.2 = 0 at hx
  refine ⟨x.1, ?_⟩
  change (x.1, 0) = x
  exact Prod.ext rfl hx.symm

/-- **The original rank-two boundary.** The actual linear map
\(b:N\to N\) is \(b(y,z)=(y,2z)\).

Source: derived here. -/
def boundary : N ⟶ N := ModuleCat.ofHom
  { toFun := fun x => (x.1, (2 : R) * x.2)
    map_add' := by
      intro x y
      apply Prod.ext
      · rfl
      · exact mul_add _ _ _
    map_smul' := by
      intro r x
      apply Prod.ext
      · rfl
      · change (2 : R) * (r * x.2) = r * ((2 : R) * x.2)
        rw [← mul_assoc, mul_comm (2 : R) r, mul_assoc] }

/-- **The original full-object map.** The actual linear map
\(j:N\to M\) is \(j(y,z)=3z\).

Source: derived here. -/
def full : N ⟶ M := ModuleCat.ofHom
  { toFun := fun x => (3 : R) * x.2
    map_add' := by intro x y; exact mul_add _ _ _
    map_smul' := by
      intro r x
      change (3 : R) * (r * x.2) = r * ((3 : R) * x.2)
      rw [← mul_assoc, mul_comm (3 : R) r, mul_assoc] }

private theorem boundary_full_zero : boundary ≫ full = 0 := by
  ext x
  change (3 : R) * ((2 : R) * x.2) = 0
  rw [← mul_assoc, show (3 : R) * (2 : R) = 0 by decide, zero_mul]

private theorem boundary_full_exact :
    (ShortComplex.mk boundary full boundary_full_zero).Exact := by
  apply (ShortComplex.mk boundary full boundary_full_zero).moduleCat_exact_iff.mpr
  intro x hx
  change (3 : R) * x.2 = 0 at hx
  have half : ∀ z : R, (3 : R) * z = 0 → ∃ t : R, (2 : R) * t = z := by decide
  obtain ⟨t, ht⟩ := half x.2 hx
  refine ⟨(x.1, t), ?_⟩
  change (x.1, (2 : R) * t) = x
  exact Prod.ext rfl ht

/-- **The actual leading boundary arrow.** For the displayed coordinate
short complex, this is \(\beta=q_\alpha\circ b:N\to\operatorname{im}\alpha\).

Source: derived here. -/
abbrev beta : N ⟶ image S.g := leadingImageBoundaryArrow S boundary

/-- **The actual image-filtration grade.** For the coordinate maps,
\(G=\operatorname{coker}(\operatorname{im}(j\circ i)\to\operatorname{im}j)\).

Source: derived here. -/
abbrev Grade : C := imageFiltrationGrade S.f full

/-- **The original leading comparison.** The exact coordinate pair gives
\(\lambda:\operatorname{im}\alpha\to G\), with its original projection law.

Source: derived here. -/
abbrev leading : image S.g ⟶ Grade := leadingImageToFiltrationGrade S S_exact full

/-- **The natural scalar action on an actual module.** For \(k\in\mathbb N\)
and an \(R\)-module \(A\), this is the original map \(x\mapsto kx\).

Source: derived here. -/
abbrev scalar (k : ℕ) (A : C) : A ⟶ A := k • 𝟙 A

private theorem scalar_comm (k : ℕ) {A B : C} (f : A ⟶ B) :
    scalar k A ≫ f = f ≫ scalar k B := by
  simp only [scalar, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id]

/-- **The original scalar map of the coordinate short complex.** For
\(k\in\mathbb N\), scalar multiplication on each of \(M,N,M\) gives an actual
short-complex map \(S\to S\), with both original commuting squares.

Source: derived here. -/
def scalarPair (k : ℕ) : S ⟶ S where
  τ₁ := scalar k M
  τ₂ := scalar k N
  τ₃ := scalar k M
  comm₁₂ := scalar_comm k inclusion
  comm₂₃ := scalar_comm k projection

/-- **The actual scalar map on the raw kernel.** The original scalar
short-complex and full-object square gives
\(\kappa_k:\ker\lambda\to\ker\lambda\).

Source: derived here. -/
abbrev kernelScalar (k : ℕ) : kernel leading ⟶ kernel leading :=
  leadingFiltrationKernelTransport S_exact S_exact (scalarPair k) full full
    (scalar k M) (scalar_comm k full)

/-- **The actual scalar map on the grade.** The same original square gives
\(g_k:G\to G\), retaining the image-filtration quotient.

Source: derived here. -/
abbrev gradeScalar (k : ℕ) : Grade ⟶ Grade :=
  imageFiltrationGradeTransport (scalarPair k) full full (scalar k M) (scalar_comm k full)

private theorem boundary_arrow_inclusion : beta ≫ image.ι S.g = boundary ≫ projection := by
  rw [beta, leadingImageBoundaryArrow, Category.assoc, image.fac]
  rfl

private theorem projection_scalar_ne_zero (k : ℕ) (hk : (k : R) ≠ 0) :
    projection ≫ scalar k M ≠ 0 := by
  intro h
  have hx := congrArg (fun f : N ⟶ M => f.hom ((0 : R), (1 : R))) h
  change (k : ℕ) • (1 : R) = 0 at hx
  rw [nsmul_eq_mul, mul_one] at hx
  exact hk hx

private theorem scalar_regular_ne_zero (k : ℕ) (hk : (k : R) ≠ 0) :
    scalar k M ≠ 0 := by
  intro h
  have hx := congrArg (fun f : M ⟶ M => f.hom (1 : R)) h
  change (k : ℕ) • (1 : R) = 0 at hx
  rw [nsmul_eq_mul, mul_one] at hx
  exact hk hx

private theorem scalar_regular_ne_id (k : ℕ) (hk : (k : R) ≠ 1) :
    scalar k M ≠ 𝟙 M := by
  intro h
  have hx := congrArg (fun f : M ⟶ M => f.hom (1 : R)) h
  change (k : ℕ) • (1 : R) = 1 at hx
  rw [nsmul_eq_mul, mul_one] at hx
  exact hk hx

/-- **Both original scalar components are nonzero and nonidentity.**
On the actual rank-one free \(R\)-module, multiplication by two and by three
are nonzero and differ from the identity. The element \(1\in R=\mathbb Z/6\)
provides all four witnesses for the original coefficient maps.

Source: derived here. -/
theorem scalar_components_nontrivial :
    (scalar 2 M ≠ 0 ∧ scalar 2 M ≠ 𝟙 M) ∧
      (scalar 3 M ≠ 0 ∧ scalar 3 M ≠ 𝟙 M) :=
  ⟨⟨scalar_regular_ne_zero 2 (by decide), scalar_regular_ne_id 2 (by decide)⟩,
    ⟨scalar_regular_ne_zero 3 (by decide), scalar_regular_ne_id 3 (by decide)⟩⟩

private theorem boundary_projection_scalar_three_zero :
    (boundary ≫ projection) ≫ scalar 3 M = 0 := by
  ext x
  change (3 : ℕ) • ((2 : R) * x.2) = 0
  rw [nsmul_eq_mul, ← mul_assoc, show (3 : R) * (2 : R) = 0 by decide, zero_mul]

private theorem beta_post_scalar_three_zero :
    beta ≫ image.ι S.g ≫ scalar 3 M = 0 := by
  rw [← Category.assoc, boundary_arrow_inclusion, boundary_projection_scalar_three_zero]

/-- **The actual boundary arrow is nonzero.** In the coordinate diagram
over \(\mathbb Z/6\), evaluating \(b\) followed by \(\alpha\) at \((0,1)\)
gives \(2\ne0\). The categorical leading boundary therefore is nonzero.

Source: derived here. -/
theorem beta_ne_zero : beta ≠ 0 := by
  intro h
  have hp : boundary ≫ projection = 0 := by
    rw [← boundary_arrow_inclusion, h, zero_comp]
  have hx := congrArg (fun f : N ⟶ M => f.hom ((0 : R), (1 : R))) hp
  change (2 : R) * 1 = 0 at hx
  rw [mul_one] at hx
  exact (by decide : (2 : R) ≠ 0) hx

/-- **The actual boundary is not epic.** The nonzero map
\(3\circ\iota_\alpha:\operatorname{im}\alpha\to M\) kills \(\beta\).
Its nonzero value is witnessed after \(q_\alpha\) at the vector \((0,1)\).

Source: derived here. -/
theorem beta_not_epi : ¬ Epi beta := by
  intro h
  letI := h
  have hnonzero : image.ι S.g ≫ scalar 3 M ≠ 0 := by
    intro hi
    apply projection_scalar_ne_zero 3 (by decide)
    change S.g ≫ scalar 3 M = 0
    rw [← image.fac S.g, Category.assoc, hi, comp_zero]
  apply hnonzero
  apply (cancel_epi beta).mp
  rw [beta_post_scalar_three_zero, comp_zero]

/-- **The raw kernel inclusion is nonzero.** For the two actual exact
coordinate pairs, \(\iota_\lambda:\ker\lambda\to\operatorname{im}\alpha\)
is nonzero because the nonzero \(\beta\) factors through it.

Source: derived here. -/
theorem kernel_inclusion_ne_zero : kernel.ι leading ≠ 0 := by
  intro h
  apply beta_ne_zero
  rw [← leadingBoundaryKernelProjection_ι S S_exact boundary full boundary_full_zero,
    h, comp_zero]

/-- **The leading comparison and its actual grade are nonzero.** The
coordinate leading map \(\lambda\) is nonzero: if it vanished, exactness
would make the original \(\beta\) epic, contradicting its scalar-three witness.

Source: derived here. -/
theorem leading_ne_zero : leading ≠ 0 := by
  intro h
  exact beta_not_epi ((leadingImageToFiltrationGrade_zero_iff S S_exact boundary full
    boundary_full_zero boundary_full_exact).mp h)

/-- **The leading comparison fails monicity.** The original coordinate
\(\beta\ne0\) supplies the obstruction to monicity of the actual epic \(\lambda\).

Source: derived here. -/
theorem leading_not_mono : ¬ Mono leading := by
  intro h
  exact beta_ne_zero ((leadingImageToFiltrationGrade_mono_iff S S_exact boundary full
    boundary_full_zero boundary_full_exact).mp h)

/-- **The original epic leading comparison is not an isomorphism.**
For the two exact coordinate pairs over \(\mathbb Z/6\), the nonzero actual
boundary obstructs monicity and hence invertibility of \(\lambda\).

Source: derived here. -/
theorem leading_not_isIso : ¬ IsIso leading := by
  intro h
  letI := h
  exact leading_not_mono inferInstance

/-- **Scalar three kills the actual raw kernel map.** Its original
short-complex map has \(L_3\circ\beta=0\), since \(3\cdot2=0\) in \(R\).
The epic actual boundary projection detects \(\kappa_3=0\).

Source: derived here. -/
theorem kernelScalar_three_zero : kernelScalar 3 = 0 := by
  apply (leadingFiltrationKernelTransport_zero_iff S_exact S_exact (scalarPair 3)
    boundary full boundary_full_zero boundary_full_exact full (scalar 3 M)
    (scalar_comm 3 full)).mpr
  apply (cancel_mono (image.ι S.g)).mp
  simpa only [Category.assoc, leadingImageTransport_ι, zero_comp] using
    beta_post_scalar_three_zero

/-- **Scalar two does not kill the actual raw kernel map.** If
\(\kappa_2=0\), the boundary criterion gives \(L_2\circ\beta=0\).
After the original image inclusion its value at \((0,1)\) is \(4\ne0\).

Source: derived here. -/
theorem kernelScalar_two_ne_zero : kernelScalar 2 ≠ 0 := by
  intro h
  have hbeta := (leadingFiltrationKernelTransport_zero_iff S_exact S_exact (scalarPair 2)
    boundary full boundary_full_zero boundary_full_exact full (scalar 2 M)
    (scalar_comm 2 full)).mp h
  have hp := congrArg (fun m : N ⟶ image S.g => m ≫ image.ι S.g) hbeta
  rw [Category.assoc, leadingImageTransport_ι, ← Category.assoc,
    boundary_arrow_inclusion, zero_comp] at hp
  have hx := congrArg (fun f : N ⟶ M => f.hom ((0 : R), (1 : R))) hp
  change (2 : ℕ) • ((2 : R) * 1) = 0 at hx
  rw [nsmul_eq_mul, mul_one] at hx
  exact (by decide : (2 : R) * 2 ≠ 0) hx

private theorem scalar_two_image_projection :
    scalar 2 N ≫ factorThruImage S.g = beta := by
  apply (cancel_mono (image.ι S.g)).mp
  rw [Category.assoc, image.fac, boundary_arrow_inclusion]
  change scalar 2 N ≫ projection = boundary ≫ projection
  ext x
  change (2 : ℕ) • x.2 = (2 : R) * x.2
  exact nsmul_eq_mul _ _

/-- **Scalar two kills the actual grade map.** The original map
\(2\circ q_\alpha\) equals \(\beta\). Since \(\lambda\circ\beta=0\),
the original epic grade projection detects \(g_2=0\).

Source: derived here. -/
theorem gradeScalar_two_zero : gradeScalar 2 = 0 := by
  apply (cancel_epi (imageFiltrationGradeProjection S.f full)).mp
  rw [imageFiltrationGradeProjection_transport]
  change scalar 2 N ≫ imageFiltrationGradeProjection S.f full =
    imageFiltrationGradeProjection S.f full ≫ 0
  rw [← leadingImageToFiltrationGrade_projection S S_exact full, ← Category.assoc,
    scalar_two_image_projection,
    boundary_comp_leadingImageToFiltrationGrade_zero S S_exact full boundary boundary_full_zero,
    comp_zero]

/-- **Scalar three is the identity on the actual nonzero grade.** The
original equality \(3=1+2\), together with \(g_2=0\), gives
\(g_3=1_G\). The native quotient projection proves this equality of maps.

Source: derived here. -/
theorem gradeScalar_three_id : gradeScalar 3 = 𝟙 Grade := by
  have h3 : scalar 3 N = 𝟙 N + scalar 2 N := by
    change (3 : ℕ) • (𝟙 N) = 𝟙 N + (2 : ℕ) • (𝟙 N)
    rw [show (3 : ℕ) = 1 + 2 by decide, add_nsmul, one_nsmul]
  have h2 : scalar 2 N ≫ imageFiltrationGradeProjection S.f full = 0 := by
    rw [← imageFiltrationGradeProjection_transport (scalarPair 2) full full (scalar 2 M)
      (scalar_comm 2 full), gradeScalar_two_zero, comp_zero]
  apply (cancel_epi (imageFiltrationGradeProjection S.f full)).mp
  rw [imageFiltrationGradeProjection_transport]
  change scalar 3 N ≫ imageFiltrationGradeProjection S.f full =
    imageFiltrationGradeProjection S.f full ≫ 𝟙 Grade
  rw [h3, Preadditive.add_comp, Category.id_comp, h2, add_zero, Category.comp_id]

/-- **The two nonidentity coefficient profiles are distinct.** On the
actual nonzero raw kernel and grade over \(\mathbb Z/6\), scalar three kills
the kernel and fixes the grade, while scalar two is nonzero on the kernel
and zero on the grade.

Source: derived here. -/
theorem scalar_kernel_grade_profiles :
    kernel.ι leading ≠ 0 ∧ leading ≠ 0 ∧
    kernelScalar 3 = 0 ∧ kernelScalar 2 ≠ 0 ∧
    gradeScalar 2 = 0 ∧ gradeScalar 3 = 𝟙 Grade :=
  ⟨kernel_inclusion_ne_zero, leading_ne_zero, kernelScalar_three_zero,
    kernelScalar_two_ne_zero, gradeScalar_two_zero, gradeScalar_three_id⟩

/-- **The actual integer coefficient functor.** Restriction of scalars
along \(\mathbb Z\to\mathbb Z/6\) sends the displayed original modules and
maps to integer modules. Its native finite limit and colimit preservation
provides the individual kernel and cokernel preservation used below.

Source: derived here. -/
abbrev integerCoefficients : C ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom R)

/-- **The original raw kernel has its genuine integer comparison.**
The native restriction functor gives
\(F(\ker\lambda)\cong\ker(F\lambda)\) for the displayed actual \(\lambda\).
This is the preserved-kernel comparison, with its original forward map.

Source: derived here. -/
def integerKernelIso :
    integerCoefficients.obj (kernel leading) ≅ kernel (integerCoefficients.map leading) :=
  leadingMappedKernelIso S S_exact full integerCoefficients

/-- **The original boundary cokernel has its genuine integer grade comparison.**
Native restriction of scalars preserves the actual cokernel of \(\beta\).
It gives \(\operatorname{coker}(F\beta)\cong F(G)\), retaining the original
leading comparison and the two computed exact coordinate pairs.

Source: derived here. -/
def integerBoundaryGradeIso :
    cokernel (integerCoefficients.map beta) ≅ integerCoefficients.obj Grade :=
  leadingMappedBoundaryGradeIso S S_exact boundary full boundary_full_zero
    boundary_full_exact integerCoefficients

/-- **The integer comparisons preserve the original kernel and quotient arrows.**
For the displayed \(F,\lambda,\beta\), their forward maps compose with the
native kernel inclusion and cokernel projection to \(F(\iota_\lambda)\)
and \(F\lambda\), respectively.

Source: derived here. -/
theorem integer_comparison_projections :
    integerKernelIso.hom ≫ kernel.ι (integerCoefficients.map leading) =
      integerCoefficients.map (kernel.ι leading) ∧
    cokernel.π (integerCoefficients.map beta) ≫ integerBoundaryGradeIso.hom =
      integerCoefficients.map leading := by
  constructor
  · change (leadingMappedKernelIso S S_exact full integerCoefficients).hom ≫
        kernel.ι (integerCoefficients.map leading) =
      integerCoefficients.map (kernel.ι leading)
    rw [leadingMappedKernelIso_hom]
    exact leadingMappedKernelComparison_ι S S_exact full integerCoefficients
  · exact leadingMappedBoundaryGradeComparison_projection S S_exact boundary full
      boundary_full_zero boundary_full_exact integerCoefficients

/-- **The integer mapped boundary pair is actually exact.** Native
restriction of scalars preserves the displayed boundary cokernel. The earned
comparison therefore proves exactness of \((F\beta,F\lambda)\) on these
original coordinate maps, without an exactness hypothesis on this mapped pair.

Source: derived here. -/
theorem integer_boundary_pair_exact :
    (ShortComplex.mk (integerCoefficients.map beta) (integerCoefficients.map leading)
      (by rw [← integerCoefficients.map_comp,
        boundary_comp_leadingImageToFiltrationGrade_zero S S_exact full boundary boundary_full_zero,
        integerCoefficients.map_zero])).Exact :=
  leadingMappedBoundarySequence_exact S S_exact boundary full boundary_full_zero
    boundary_full_exact integerCoefficients

end MathlibExtTest.CoordinateSixBoundaryKernelCokernel
