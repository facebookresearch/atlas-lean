/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientCentralizers
public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveHomDetection
public import MathlibExt.CategoryTheory.FunctorFamily.FiniteProjectiveCoefficientZeroProfiles

/-!
# Detecting coefficient commutation on finite projective modules

The actual generator commutator kernel detects the commutation of additive
coefficient maps on every finite projective module. This kernel need not
detect their commutation on arbitrary source modules; global centralizer
membership is a sufficient stronger condition. The distinction retains the
original finite-projective quantifiers and avoids a false full-faithfulness
claim for evaluation at a single module.

The existing coefficient nonzero-support API applies directly to commutator
families, so strict bounds and exact boundary degrees are actual Hom tests
of commutation failures. No new support or desired-dimension factory is added.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM uE vE

namespace MathlibExt.CoefficientHom

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {F : ModuleCat.{vM} R ⥤ E} [F.Additive]

/-- **The actual generator commutator kernel.**
For \(e:F\Rightarrow F\), the submodule is
\(\{a\mid a_R e_R-e_R a_R=0\}\), with \(R\) represented by its
small regular-generator module \(\operatorname{Shrink}R\).

**Context.** \(R\) is an arbitrary small ring and \(F\) is additive
into a preadditive target. The scalar ring of the kernel is \(\mathbb Z\).

Source: derived here. -/
def finiteProjectiveCentralizer (e : F ⟶ F) : Submodule ℤ (F ⟶ F) :=
  ((evaluationLinear F F (ModuleCat.of R (Shrink.{vM} R))).comp
    (commutatorLinear e)).ker

/-- **The kernel is precisely generator component commutation.**
One has \(a\in Z_{\mathrm{fp}}(e)\) if and only if
\(a_R\gg e_R=e_R\gg a_R\) at the small regular generator.

**Context.** Both maps use the original additive coefficient functor;
the equation is native hom-group subtraction followed by component evaluation.

Source: derived here. -/
theorem mem_finiteProjectiveCentralizer_iff_generator (e a : F ⟶ F) :
    a ∈ finiteProjectiveCentralizer e ↔
      a.app (ModuleCat.of R (Shrink.{vM} R)) ≫ e.app (ModuleCat.of R (Shrink.{vM} R)) =
        e.app (ModuleCat.of R (Shrink.{vM} R)) ≫ a.app (ModuleCat.of R (Shrink.{vM} R)) := by
  change a.app (ModuleCat.of R (Shrink.{vM} R)) ≫ e.app (ModuleCat.of R (Shrink.{vM} R)) -
    e.app (ModuleCat.of R (Shrink.{vM} R)) ≫ a.app (ModuleCat.of R (Shrink.{vM} R)) = 0 ↔ _
  exact sub_eq_zero

/-- **The generator kernel detects all finite-projective component commutation.**
The condition \(a\in Z_{\mathrm{fp}}(e)\) is equivalent to
\(a_M\gg e_M=e_M\gg a_M\) for every finite projective \(M\).

**Context.** The actual finite-free retract criterion is applied to the
coefficient commutator; no assertion about nonprojective modules is added.

Source: derived here. -/
theorem mem_finiteProjectiveCentralizer_iff (e a : F ⟶ F) :
    a ∈ finiteProjectiveCentralizer e ↔
      ∀ M : ModuleCat.{vM} R, Module.Finite R M → Module.Projective R M →
        a.app M ≫ e.app M = e.app M ≫ a.app M := by
  change (commutatorLinear e a).app (ModuleCat.of R (Shrink.{vM} R)) = 0 ↔ _
  rw [← NatTrans.zero_app_on_finite_projectives_iff F F (commutatorLinear e a)]
  constructor
  · intro h M hfin hproj
    exact sub_eq_zero.mp (h M hfin hproj)
  · intro h M hfin hproj
    exact sub_eq_zero.mpr (h M hfin hproj)

/-- **Global coefficient commutation implies the finite-projective condition.**
The global kernel \(Z(e)\) is contained in \(Z_{\mathrm{fp}}(e)\).

**Context.** The inclusion uses the original generator component and does
not claim equality of the kernels or faithfulness of single-object evaluation.

Source: derived here. -/
theorem coefficientCentralizer_le_finiteProjectiveCentralizer (e : F ⟶ F) :
    coefficientCentralizer e ≤ finiteProjectiveCentralizer e := by
  intro a ha
  apply (mem_finiteProjectiveCentralizer_iff_generator e a).mpr
  exact component_commutes_of_mem_coefficientCentralizer e a ha
    (ModuleCat.of R (Shrink.{vM} R))

/-- **Finite-projective commutation is closed under ordered composition.**
If \(a,b\in Z_{\mathrm{fp}}(e)\), then \(a\gg b\in Z_{\mathrm{fp}}(e)\).

**Context.** The proof uses the actual generator component commutation
equations and preserves categorical composition order over an arbitrary ring.

Source: derived here. -/
theorem comp_mem_finiteProjectiveCentralizer (e a b : F ⟶ F)
    (ha : a ∈ finiteProjectiveCentralizer e) (hb : b ∈ finiteProjectiveCentralizer e) :
    (a ≫ b) ∈ finiteProjectiveCentralizer e := by
  rw [mem_finiteProjectiveCentralizer_iff_generator] at ha hb ⊢
  change (a.app _ ≫ b.app _) ≫ e.app _ = e.app _ ≫ (a.app _ ≫ b.app _)
  rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc]

/-- **Full finite-projective Hom tests detect generator centralizer membership.**
The condition is exactly \(f\gg a_M\gg e_M=f\gg e_M\gg a_M\)
for all finite projective \(M\), all \(U\), and all \(f:U\to F(M)\).

**Context.** Test objects need no flatness condition. The actual identity
probe and the earned generator criterion give both implications.

Source: derived here. -/
theorem mem_finiteProjectiveCentralizer_iff_source_tests (e a : F ⟶ F) :
    a ∈ finiteProjectiveCentralizer e ↔
      ∀ M : ModuleCat.{vM} R, Module.Finite R M → Module.Projective R M →
        ∀ (U : E) (f : U ⟶ F.obj M),
          f ≫ (a.app M ≫ e.app M) = f ≫ (e.app M ≫ a.app M) := by
  rw [mem_finiteProjectiveCentralizer_iff]
  constructor
  · intro h M hfin hproj
    exact (component_commutes_iff_source_tests e a M).mp (h M hfin hproj)
  · intro h M hfin hproj
    exact (component_commutes_iff_source_tests e a M).mpr (h M hfin hproj)

/-- **A commutator support boundary is exactly a generator commutation failure.**
For coefficient families \(e_i,a_i:F_i\Rightarrow F_i\), the original
finite-projective commutator support contains \(i\) exactly when
\(a_{i,R}\gg e_{i,R}\ne e_{i,R}\gg a_{i,R}\).

**Context.** Every \(F_i\) is additive and the index universe is
independent. The existing nonzero coefficient-support definition is reused.

Source: derived here. -/
theorem mem_finiteProjective_commutator_support_iff {ι : Type*}
    (H : ι → ModuleCat.{vM} R ⥤ E) [instH : ∀ i, (H i).Additive]
    (e a : ∀ i, H i ⟶ H i) (i : ι) :
    i ∈ CategoryTheory.FunctorFamily.finiteProjectiveCoefficientNonzeroSupport H H
      (fun i => commutatorLinear (e i) (a i)) ↔
      (a i).app (ModuleCat.of R (Shrink.{vM} R)) ≫
        (e i).app (ModuleCat.of R (Shrink.{vM} R)) ≠
      (e i).app (ModuleCat.of R (Shrink.{vM} R)) ≫
        (a i).app (ModuleCat.of R (Shrink.{vM} R)) := by
  rw [CategoryTheory.FunctorFamily.mem_finiteProjectiveCoefficientNonzeroSupport_iff]
  change ¬ (_ - _ = 0) ↔ ¬ (_ = _)
  rw [sub_eq_zero]

end MathlibExt.CoefficientHom
