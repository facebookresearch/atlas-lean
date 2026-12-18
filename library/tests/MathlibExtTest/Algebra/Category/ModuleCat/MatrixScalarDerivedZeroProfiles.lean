/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.FiniteProjectiveVanishing
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactVanishing
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Precomposition
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CoefficientAdditivity
public import MathlibExt.CategoryTheory.FunctorFamily.FiniteProjectiveCoefficientCancellation
public import MathlibExt.CategoryTheory.FunctorFamily.FiniteProjectiveObjectSupport
public import MathlibExt.CategoryTheory.FunctorFamily.FiniteProjectiveJointCoefficientBounds
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.NatInt

/-!
# Actual derived scalar maps over a noncommutative matrix ring over ℤ/6

Let \(R=M_2(\mathbb Z/6)\). The elementary matrices \(E_{12},E_{21}\)
have unequal products, while multiplication by the central natural scalars
two and three gives two nonzero natural coefficient maps with zero composites.

The coefficients in degree \(n\) are their actual native right-derived
transformations of the identity functor, not a piecewise replacement family.
Native injective-resolution exactness proves positive derived objects are zero.
The earned canonical zeroth identity comparison preserves the nonzero scalar
maps and their cancellation witnesses. Both finite-projective map supports
are \(\{0\}\), including at the common small regular generator.

No injectivity of the coefficient module, prescribed comparison outcome, or
noncommutative scalar-linear functor structure is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorFamily

namespace MathlibExtTest.MatrixScalarDerivedZeroProfiles

/-- **The noncommutative coefficient ring.** The actual ring is
\(R=M_2(\mathbb Z/6)\), with row and column index \(\operatorname{Fin}2\).

Source: derived here. -/
abbrev R := Matrix (Fin 2) (Fin 2) (ZMod 6)

/-- **The actual coefficient category.** Objects are left \(R\)-modules
with carriers in universe zero.

Source: derived here. -/
abbrev C := ModuleCat.{0} R

/-- **The original additive functor.** The coefficient functor is the
identity \(U=1_C\), with its native finite-limit preservation.

Source: derived here. -/
abbrev U : C ⥤ C := 𝟭 C

/-- **The elementary upper matrix.** The only nonzero entry of
\(E_{12}\) is one at row zero and column one.

Source: derived here. -/
def e12 : R := fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- **The elementary lower matrix.** The only nonzero entry of
\(E_{21}\) is one at row one and column zero.

Source: derived here. -/
def e21 : R := fun i j => if i = 1 ∧ j = 0 then 1 else 0

/-- **The ring is genuinely noncommutative.** The actual matrices satisfy
\(E_{12}E_{21}\ne E_{21}E_{12}\).

**Hypotheses.** The coefficient ring is the displayed two-by-two matrix
ring over \(\mathbb Z/6\); no abstract noncommutativity premise is supplied.

Source: derived here. -/
theorem elementary_products_ne : e12 * e21 ≠ e21 * e12 := by
  decide

/-- **The original two natural scalar maps.** The transformations are
\(\sigma_2=2\,1_U\) and \(\sigma_3=3\,1_U\), with their ordinary additive
natural-scalar actions.

**Hypotheses.** All objects are actual left \(R\)-modules. These natural
integer-scalar maps do not posit an \(R\)-linear functor over noncommutative \(R\).

Source: derived here. -/
abbrev scalarTwo : U ⟶ U := (2 : ℕ) • 𝟙 U

/-- **The second actual scalar transformation.** This is
\(\sigma_3=3\,1_U\) on the same identity functor.

Source: derived here. -/
abbrev scalarThree : U ⟶ U := (3 : ℕ) • 𝟙 U

/-- **Both original scalar choices are retained.** False selects scalar
three and true selects scalar two.

Source: derived here. -/
abbrev scalar (b : Bool) : U ⟶ U := if b then scalarTwo else scalarThree

/-- **The actual rank-one coefficient witness.** The module is \(R\) over
itself, hence finitely generated and projective.

Source: derived here. -/
abbrev rankOne : C := ModuleCat.of R R

/-- **Actual native derived coefficient transformations.** Degree \(n\)
uses \(R^n\sigma_b:R^nU\Rightarrow R^nU\), without replacing positive degrees.

Source: derived here. -/
abbrev derivedCoefficients (b : Bool) (n : ℕ) : U.rightDerived n ⟶ U.rightDerived n :=
  NatTrans.rightDerived (scalar b) n

/-- **The actual identity resolution has zero positive homology.** For an
arbitrary coefficient module \(M\), the native object \(R^{n+1}U(M)\) is zero.

**Hypotheses.** \(U\) is the actual identity functor on the displayed module
category. The whole public exact-functor vanishing interface is reused with
the identity functor's earned native exactness; no injectivity or projectivity
of \(M\) is assumed.

Source: derived here. -/
private theorem nativeIdentityDerived_obj_succ_isZero (M : C) (n : ℕ) :
    IsZero ((U.rightDerived (n + 1)).obj M) := by
  exact Functor.rightDerived_vanishesAbove_zero_of_exact U
    (n + 1) (Nat.succ_pos n) M

/-- **Integer coefficients act through the actual native derived identity.**
For \(z\in\mathbb Z\), \((R^n(z1_U))_M=z1_{R^nU(M)}\).

**Hypotheses.** The globally integer-scalar natural transformation is used.
The actual derived-coefficient additive homomorphism supplies its ordinary
integer-scalar law, and the native derived identity law fixes its value on
\(1_U\). No ring-scalar linear functor over noncommutative \(R\) is assumed.

Source: derived here. -/
theorem derived_integer_scalar_app (z : ℤ) (n : ℕ) (M : C) :
    (NatTrans.rightDerived (z • 𝟙 U) n).app M = z • 𝟙 ((U.rightDerived n).obj M) := by
  have h := (MathlibExt.DerivedCoefficient.nativeRightDerivedAddMonoidHom U U n).map_zsmul
    (𝟙 U) z
  have hx := NatTrans.congr_app h M
  simpa only [MathlibExt.DerivedCoefficient.nativeRightDerivedAddMonoidHom_apply,
    NatTrans.rightDerived_id] using hx

/-- **A nonzero natural scalar has a nonzero original rank-one map.** If
\((m:R)\ne0\), then \((m1_U)_R\ne0\), witnessed at the identity matrix.

**Hypotheses.** \(m\) is a natural number and \(R=M_2(\mathbb Z/6)\). The
rank-one coefficient is the actual regular left module.

Source: derived here. -/
private theorem original_scalar_rankOne_ne_zero (m : ℕ) (hm : (m : R) ≠ 0) :
    ((m • 𝟙 U) : U ⟶ U).app rankOne ≠ 0 := by
  intro h
  have hx := congrArg (fun f : rankOne ⟶ rankOne => f.hom (1 : R)) h
  change (m : ℕ) • (1 : R) = 0 at hx
  rw [nsmul_eq_mul, mul_one] at hx
  exact hm hx

/-- **The earned native zeroth chart retains scalar nonvanishing.** A
nonzero \((m:R)\) gives \((R^0(m1_U))_R\ne0\).

**Hypotheses.** The canonical coefficient square is used, and the canonical
\(R^0U(R)\cong R\) is earned from the identity functor's finite-limit
preservation. No arbitrary coefficient-map comparison outcome is assumed.

Source: derived here. -/
private theorem native_derived_scalar_rankOne_ne_zero (m : ℕ) (hm : (m : R) ≠ 0) :
    (NatTrans.rightDerived (m • 𝟙 U) 0).app rankOne ≠ 0 := by
  intro h
  let e0 : (U.rightDerived 0).obj rankOne ≅ rankOne := U.rightDerivedZeroIsoSelf.app rankOne
  have hSquare : (NatTrans.rightDerived (m • 𝟙 U) 0).app rankOne ≫ e0.hom =
      e0.hom ≫ ((m • 𝟙 U) : U ⟶ U).app rankOne := by
    exact NatTrans.rightDerived_zeroIsoSelf (m • 𝟙 U) rankOne
  have hR : ((m • 𝟙 U) : U ⟶ U).app rankOne = 0 := by
    apply (cancel_epi e0.hom).mp
    rw [← hSquare, h, zero_comp, comp_zero]
  exact original_scalar_rankOne_ne_zero m hm hR

local instance derivedFamilyAdditive : ∀ n, (U.rightDerived n).Additive :=
  fun _ => inferInstance

local instance jointDerivedFamilyAdditive : ∀ n (_ : Bool), (U.rightDerived n).Additive :=
  fun _ _ => inferInstance

/-- **Both actual derived degree-zero scalar maps are nonzero.** On the
rank-one witness, \((R^0\sigma_2)_R\ne0\) and \((R^0\sigma_3)_R\ne0\).

**Hypotheses.** \(R=M_2(\mathbb Z/6)\). The native zeroth comparison for
the identity functor is earned from its finite-limit preservation; no
outcome isomorphism is supplied as a hypothesis.

Source: derived here. -/
theorem derived_scalar_rankOne_ne_zero :
    (NatTrans.rightDerived scalarTwo 0).app rankOne ≠ 0 ∧
      (NatTrans.rightDerived scalarThree 0).app rankOne ≠ 0 := by
  exact ⟨native_derived_scalar_rankOne_ne_zero 2 (by decide),
    native_derived_scalar_rankOne_ne_zero 3 (by decide)⟩

/-- **Positive native derived objects vanish on every coefficient module.**
For every \(M\) and \(n\), \(R^{n+1}U(M)\) is a zero object.

**Hypotheses.** \(U\) is the actual identity functor. The proof reuses the
whole public exact-functor vanishing theorem with the identity functor's native
exactness, rather than assuming that a projective coefficient is injective.

Source: derived here. -/
theorem positive_derived_objects_isZero (M : C) (n : ℕ) :
    IsZero ((U.rightDerived (n + 1)).obj M) :=
  nativeIdentityDerived_obj_succ_isZero M n

/-- **Positive actual derived scalar maps vanish.** Both scalar choices
have zero native degree-\(n+1\) coefficient components on every module.

**Hypotheses.** The family remains \(R^n\sigma_b\) in all degrees. Vanishing
comes from the proved zero native objects, not a piecewise zero replacement.

Source: derived here. -/
theorem positive_derived_coefficients_zero (b : Bool) (M : C) (n : ℕ) :
    (derivedCoefficients b (n + 1)).app M = 0 := by
  exact (positive_derived_objects_isZero M n).eq_of_src _ _

/-- **The original scalar compositions vanish in both orders.** The actual
natural transformations satisfy \(\sigma_2\sigma_3=0\) and
\(\sigma_3\sigma_2=0\) on all left modules over the noncommutative ring.

**Hypotheses.** The scalars are the central natural numbers two and three
in \(M_2(\mathbb Z/6)\). Nonzero factors are retained.

Source: derived here. -/
theorem original_scalar_composites_zero :
    scalarTwo ≫ scalarThree = 0 ∧ scalarThree ≫ scalarTwo = 0 := by
  constructor
  · apply NatTrans.ext'
    funext M
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (3 : ℕ) • ((2 : ℕ) • (x : M)) = 0
    simp only [← Nat.cast_smul_eq_nsmul (R := R), smul_smul,
      show (3 : R) * (2 : R) = 0 by decide, zero_smul]
  · apply NatTrans.ext'
    funext M
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (2 : ℕ) • ((3 : ℕ) • (x : M)) = 0
    simp only [← Nat.cast_smul_eq_nsmul (R := R), smul_smul,
      show (2 : R) * (3 : R) = 0 by decide, zero_smul]

/-- **The actual derived compositions vanish in every degree.** Both
orders \(R^n\sigma_2\gg R^n\sigma_3\) and its reverse are zero.

**Hypotheses.** The native coefficient factory is used. Its original
composition law and the actual scalar-chain comparison give zero; no
arbitrary generator-zero-to-derived-zero implication is invoked.

Source: derived here. -/
theorem derived_scalar_composites_zero (n : ℕ) :
    NatTrans.rightDerived scalarTwo n ≫ NatTrans.rightDerived scalarThree n = 0 ∧
      NatTrans.rightDerived scalarThree n ≫ NatTrans.rightDerived scalarTwo n = 0 := by
  have hzero : NatTrans.rightDerived (0 : U ⟶ U) n = 0 := by
    simpa only [MathlibExt.DerivedCoefficient.nativeRightDerivedAddMonoidHom_apply] using
      (MathlibExt.DerivedCoefficient.nativeRightDerivedAddMonoidHom U U n).map_zero
  constructor
  · rw [← NatTrans.rightDerived_comp, original_scalar_composites_zero.1, hzero]
  · rw [← NatTrans.rightDerived_comp, original_scalar_composites_zero.2, hzero]

/-- **Both derived degree-zero maps fail mono and epi on the actual witness.**
For scalar two and scalar three, the rank-one derived component is neither
a monomorphism nor an epimorphism.

**Hypotheses.** The factors are the proved nonzero native degree-zero maps,
and their two actual compositions vanish. Both failures use categorical
cancellation on the original derived object.

Source: derived here. -/
theorem derived_scalar_rankOne_mono_epi_failures (b : Bool) :
    ¬ Mono ((derivedCoefficients b 0).app rankOne) ∧
      ¬ Epi ((derivedCoefficients b 0).app rankOne) := by
  have h23 := NatTrans.congr_app (derived_scalar_composites_zero 0).1 rankOne
  have h32 := NatTrans.congr_app (derived_scalar_composites_zero 0).2 rankOne
  change (NatTrans.rightDerived scalarTwo 0).app rankOne ≫
    (NatTrans.rightDerived scalarThree 0).app rankOne = 0 at h23
  change (NatTrans.rightDerived scalarThree 0).app rankOne ≫
    (NatTrans.rightDerived scalarTwo 0).app rankOne = 0 at h32
  cases b
  · change ¬ Mono ((NatTrans.rightDerived scalarThree 0).app rankOne) ∧
      ¬ Epi ((NatTrans.rightDerived scalarThree 0).app rankOne)
    constructor
    · intro h
      letI : Mono ((NatTrans.rightDerived scalarThree 0).app rankOne) := h
      apply derived_scalar_rankOne_ne_zero.1
      apply (cancel_mono ((NatTrans.rightDerived scalarThree 0).app rankOne)).mp
      rw [h23, zero_comp]
    · intro h
      letI : Epi ((NatTrans.rightDerived scalarThree 0).app rankOne) := h
      apply derived_scalar_rankOne_ne_zero.1
      apply (cancel_epi ((NatTrans.rightDerived scalarThree 0).app rankOne)).mp
      rw [h32, comp_zero]
  · change ¬ Mono ((NatTrans.rightDerived scalarTwo 0).app rankOne) ∧
      ¬ Epi ((NatTrans.rightDerived scalarTwo 0).app rankOne)
    constructor
    · intro h
      letI : Mono ((NatTrans.rightDerived scalarTwo 0).app rankOne) := h
      apply derived_scalar_rankOne_ne_zero.2
      apply (cancel_mono ((NatTrans.rightDerived scalarTwo 0).app rankOne)).mp
      rw [h32, zero_comp]
    · intro h
      letI : Epi ((NatTrans.rightDerived scalarTwo 0).app rankOne) := h
      apply derived_scalar_rankOne_ne_zero.2
      apply (cancel_epi ((NatTrans.rightDerived scalarTwo 0).app rankOne)).mp
      rw [h23, comp_zero]

/-- **Actual finite-projective coefficient support is exactly zero.** For
each scalar choice, the complete native derived family has support \(\{0\}\).

**Hypotheses.** The rank-one module is an actual finite projective witness
with nonzero degree-zero map. All positive native derived coefficients were
proved zero on every module, preserving the original family in all degrees.

Source: derived here. -/
theorem derived_finiteProjective_support (b : Bool) :
    finiteProjectiveCoefficientNonzeroSupport (fun n => U.rightDerived n)
      (fun n => U.rightDerived n) (derivedCoefficients b) = {0} := by
  apply Set.ext
  intro n
  change (∃ M : C, Module.Finite R M ∧ Module.Projective R M ∧
    (derivedCoefficients b n).app M ≠ 0) ↔ n = 0
  constructor
  · rintro ⟨M, hfin, hproj, hbad⟩
    cases n with
    | zero => rfl
    | succ n => exact False.elim (hbad (positive_derived_coefficients_zero b M n))
  · intro hn
    subst n
    refine ⟨rankOne, inferInstance, inferInstance, ?_⟩
    cases b
    · exact derived_scalar_rankOne_ne_zero.2
    · exact derived_scalar_rankOne_ne_zero.1

/-- **The common small generator sees both actual nonzero derived maps.**
The degree-zero component at \(\operatorname{Shrink}R\) is nonzero for both
scalar choices.

**Hypotheses.** This is the generic finite-projective support detection
applied to the proved actual derived family. The common generator is not
replaced by an assumed coefficient object or comparison outcome.

Source: derived here. -/
theorem derived_generator_component_ne_zero (b : Bool) :
    (derivedCoefficients b 0).app (ModuleCat.of R (Shrink.{0} R)) ≠ 0 := by
  have hmem : 0 ∈ finiteProjectiveCoefficientNonzeroSupport
      (fun n => U.rightDerived n) (fun n => U.rightDerived n) (derivedCoefficients b) := by
    simp only [derived_finiteProjective_support, Set.mem_singleton_iff]
  exact (mem_finiteProjectiveCoefficientNonzeroSupport_iff
    (fun n => U.rightDerived n) (fun n => U.rightDerived n) (derivedCoefficients b) 0).mp hmem

/-- **Every natural number is an actual strict upper bound.** The native
derived coefficient family vanishes on all finite projective modules for
\(n>d\), for every \(d\in\mathbb N\).

**Hypotheses.** Positive-degree vanishing was earned from the actual
identity injective resolution; no global bound is assumed as an input.

Source: derived here. -/
theorem derived_finiteProjective_holdsAbove (b : Bool) (d : ℕ) :
    ∀ n : ℕ, d < n → ∀ M : C,
      Module.Finite R M → Module.Projective R M → (derivedCoefficients b n).app M = 0 := by
  intro n hn M _ _
  cases n with
  | zero => exact False.elim ((Nat.not_lt_zero d) hn)
  | succ n => exact positive_derived_coefficients_zero b M n

/-- **The actual exact generator degree is zero.** The canonical
objectwise Arrow exact degree of the native derived family is \(d\) if
and only if \(d=0\).

**Hypotheses.** Both actual scalar choices and the proved support \(\{0\}\)
are retained. The generator degree includes a genuine nonzero boundary,
distinguishing it from an everywhere-good family with upper bound zero.

Source: derived here. -/
theorem derived_generator_hasDimension_iff_zero (b : Bool) (d : ℕ) :
    ArrowFailure.HasDimensionAt (fun {X Y : C} (f : X ⟶ Y) => f = 0)
      (fun n => (derivedCoefficients b n).coefficientArrowDiagram)
      (ModuleCat.of R (Shrink.{0} R)) d ↔ d = 0 := by
  rw [← finiteProjectiveCoefficient_hasDimension_iff
    (fun n => U.rightDerived n) (fun n => U.rightDerived n) (derivedCoefficients b) d]
  constructor
  · intro hd
    have hmem := hd.2
    rw [derived_finiteProjective_support b] at hmem
    exact hmem
  · intro hd
    refine ⟨derived_finiteProjective_holdsAbove b d, ?_⟩
    simpa only [derived_finiteProjective_support, Set.mem_singleton_iff] using hd

/-- **The two native derived families share the actual generator support.**
The joint discrete generator diagram for both scalar choices has support
\(\{0\}\), with one common small regular module and both actual nonzero maps.

**Hypotheses.** The two displayed native right-derived transformations are
retained. This uses the generic finite-projective joint detection, not an
assumed common nonzero object or a separate replacement diagram.

Source: derived here. -/
theorem joint_derived_generator_support :
    arrowFailureSupport (fun {X Y : C} (f : X ⟶ Y) => f = 0)
      (finiteProjectiveJointGeneratorArrows
        (fun n (_ : Bool) => U.rightDerived n) (fun n (_ : Bool) => U.rightDerived n)
        (fun n b => derivedCoefficients b n)) = {0} := by
  rw [← finiteProjectiveJointCoefficientSupport_eq_generatorSupport]
  apply Set.ext
  intro n
  change (∃ b : Bool, n ∈ finiteProjectiveCoefficientNonzeroSupport
    (fun n => U.rightDerived n) (fun n => U.rightDerived n) (derivedCoefficients b)) ↔ n = 0
  constructor
  · rintro ⟨b, hb⟩
    rw [derived_finiteProjective_support b] at hb
    exact hb
  · intro hn
    refine ⟨true, ?_⟩
    simpa only [derived_finiteProjective_support, Set.mem_singleton_iff] using hn

/-- **Both local zero bounds give the explicit finite joint maximum.**
The native joint diagram has upper bound \(\sup_{b\in\mathrm{Bool}}0\).

**Hypotheses.** Actual positive-degree derived coefficients were proved
zero on all modules. The finite bound is computed from these two local
generator bounds, rather than assumed uniformly in advance.

Source: derived here. -/
theorem joint_derived_generator_explicit_bound :
    ArrowFailure.HoldsAbove (fun {X Y : C} (f : X ⟶ Y) => f = 0)
      (finiteProjectiveJointGeneratorArrows
        (fun n (_ : Bool) => U.rightDerived n) (fun n (_ : Bool) => U.rightDerived n)
        (fun n b => derivedCoefficients b n)) (Finset.univ.sup (fun _ : Bool => 0)) := by
  apply finiteProjectiveJointGenerator_holdsAbove_sup
  intro b n hn
  cases n with
  | zero => exact False.elim ((Nat.not_lt_zero 0) hn)
  | succ n => exact positive_derived_coefficients_zero b _ n

/-- **The actual joint exact degree is zero.** The two native scalar
families together have canonical exact degree \(d\) precisely for \(d=0\).

**Hypotheses.** Both original derived maps and the actual common-generator
support \(\{0\}\) are retained. A failure-free family would have no exact
degree and is not confused with this nonzero boundary.

Source: derived here. -/
theorem joint_derived_generator_hasDimension_iff_zero (d : ℕ) :
    ArrowFailure.HasDimension (fun {X Y : C} (f : X ⟶ Y) => f = 0)
      (finiteProjectiveJointGeneratorArrows
        (fun n (_ : Bool) => U.rightDerived n) (fun n (_ : Bool) => U.rightDerived n)
        (fun n b => derivedCoefficients b n)) d ↔ d = 0 := by
  exact ArrowFailure.hasDimension_iff_of_support_eq_singleton
    (fun {X Y : C} (f : X ⟶ Y) => f = 0) _ 0 d joint_derived_generator_support

/-- **The native zeroth readout preserves the actual coefficient support.**
Postcomposing both degree-zero derived scalar maps with the canonical
\(R^0U\to U\) readout retains their finite-projective support.

**Hypotheses.** The readout is the earned native identity-functor
isomorphism. Its generator component is mono, so the existing
finite-product criterion supplies cancellation on every finite projective
module. No assumed comparison factory or scalar-linear functor is used.

Source: derived here. -/
theorem native_zeroth_readout_preserves_support :
    finiteProjectiveCoefficientNonzeroSupport
      (fun _ : Bool => U.rightDerived 0) (fun _ : Bool => U)
      (fun b => derivedCoefficients b 0 ≫ U.rightDerivedZeroIsoSelf.hom) =
    finiteProjectiveCoefficientNonzeroSupport
      (fun _ : Bool => U.rightDerived 0) (fun _ : Bool => U.rightDerived 0)
      (fun b => derivedCoefficients b 0) := by
  letI : ∀ _ : Bool, (U.rightDerived 0).Additive := fun _ => inferInstance
  letI : ∀ _ : Bool, U.Additive := fun _ => inferInstance
  letI : ∀ _ : Bool,
      Mono (U.rightDerivedZeroIsoSelf.hom.app (ModuleCat.of R (Shrink.{0} R))) :=
    fun _ => inferInstance
  exact finiteProjectiveCoefficientSupport_comp_eq_of_generator_mono
    (fun _ : Bool => U.rightDerived 0) (fun _ : Bool => U.rightDerived 0)
    (fun _ : Bool => U) (fun b => derivedCoefficients b 0)
    (fun _ => U.rightDerivedZeroIsoSelf.hom)

end MathlibExtTest.MatrixScalarDerivedZeroProfiles
