/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientHomProbes
public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveZeroCoefficients

/-!
# Finite-projective coefficient detection by native Hom tests

The small regular generator detects coefficient maps on every finite
projective module. Passing to Hom groups does not introduce a chosen
resolution, a scalar action over a noncommutative ring, or a flat test object.
Identity probes prove that the full tests are equivalent to the actual
coefficient equation. Integer linear combinations use the original maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM uE vE

namespace MathlibExt.CoefficientHom

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {F G : ModuleCat.{vM} R ⥤ E} [F.Additive] [G.Additive]

/-- **A generator coefficient zero kills every finite-projective Hom probe.**
If \(\alpha_{\operatorname{Shrink}R}=0\), then
\(f\gg\alpha_M=0\) for every finite projective \(M\), arbitrary \(U\),
and \(f:U\to F(M)\).

**Context.** \(R\) is an arbitrary ring small in the module-carrier
universe, \(E\) is preadditive, and \(F,G\) are additive.

Source: derived here. -/
theorem source_probe_zero_of_finite_projective
    (α : F ⟶ G) (M : ModuleCat.{vM} R)
    [Module.Finite R M] [Module.Projective R M]
    (hR : α.app (ModuleCat.of R (Shrink.{vM} R)) = 0)
    (U : E) (f : U ⟶ F.obj M) : sourceProbeLinear M U f α = 0 := by
  exact (app_eq_zero_iff_source_probes M α).mp
    (NatTrans.zero_app_of_finite_projective F G α M hR) U f

/-- **Full finite-projective source probes are a generator test.**
The equations \(f\gg\alpha_M=0\) for all finite projective \(M\),
all \(U\), and all \(f:U\to F(M)\) are equivalent to
\(\alpha_{\operatorname{Shrink}R}=0\).

**Context.** The ring and module universes remain independent; additivity
earns the finite-free retract reduction, while the Hom tests use identities.

Source: derived here. -/
theorem finite_projective_source_probes_zero_iff (α : F ⟶ G) :
    (∀ (M : ModuleCat.{vM} R), Module.Finite R M → Module.Projective R M →
      ∀ (U : E) (f : U ⟶ F.obj M), sourceProbeLinear M U f α = 0) ↔
        α.app (ModuleCat.of R (Shrink.{vM} R)) = 0 := by
  rw [← NatTrans.zero_app_on_finite_projectives_iff F G α]
  constructor
  · intro h M hfin hproj
    exact (app_eq_zero_iff_source_probes M α).mpr (h M hfin hproj)
  · intro h M hfin hproj
    exact (app_eq_zero_iff_source_probes M α).mp (h M hfin hproj)

/-- **Full target probes give the same finite-projective criterion.**
Vanishing of every \(\alpha_M\gg g\), with \(g:G(M)\to V\), is
equivalent to zero of the small regular-generator component.

**Context.** The test targets \(V\) are arbitrary preadditive objects;
flatness, finite generation, or injectivity of \(V\) is not assumed.

Source: derived here. -/
theorem finite_projective_target_probes_zero_iff (α : F ⟶ G) :
    (∀ (M : ModuleCat.{vM} R), Module.Finite R M → Module.Projective R M →
      ∀ (V : E) (g : G.obj M ⟶ V), targetProbeLinear M V g α = 0) ↔
        α.app (ModuleCat.of R (Shrink.{vM} R)) = 0 := by
  rw [← NatTrans.zero_app_on_finite_projectives_iff F G α]
  constructor
  · intro h M hfin hproj
    exact (app_eq_zero_iff_target_probes M α).mpr (h M hfin hproj)
  · intro h M hfin hproj
    exact (app_eq_zero_iff_target_probes M α).mp (h M hfin hproj)

/-- **Generator equality gives equality in all finite-projective Hom probes.**
If \(\alpha_{\operatorname{Shrink}R}=\beta_{\operatorname{Shrink}R}\),
then \(f\gg\alpha_M=f\gg\beta_M\) for every finite projective \(M\).

**Context.** Both coefficient functors are additive and the arbitrary
source test map \(f:U\to F(M)\) retains its original target.

Source: derived here. -/
theorem source_probe_eq_of_finite_projective (α β : F ⟶ G)
    (M : ModuleCat.{vM} R) [Module.Finite R M] [Module.Projective R M]
    (hR : α.app (ModuleCat.of R (Shrink.{vM} R)) =
      β.app (ModuleCat.of R (Shrink.{vM} R))) (U : E) (f : U ⟶ F.obj M) :
    sourceProbeLinear M U f α = sourceProbeLinear M U f β := by
  exact (app_eq_iff_source_probes M α β).mp
    (NatTrans.eq_app_of_finite_projective F G α β M hR) U f

/-- **Integer coefficient relations propagate to actual Hom probes.**
For integers \(a,b\), a generator relation
\(a\alpha_{\operatorname{Shrink}R}=b\beta_{\operatorname{Shrink}R}\)
implies \(aP_f(\alpha)=bP_f(\beta)\) on every finite projective \(M\).

**Context.** Only the canonical integer hom-group action is used; \(R\)
may be noncommutative, and the test object need not be flat.

Source: derived here. -/
theorem source_probe_integer_relation (α β : F ⟶ G) (a b : ℤ)
    (M : ModuleCat.{vM} R) [Module.Finite R M] [Module.Projective R M]
    (hR : a • α.app (ModuleCat.of R (Shrink.{vM} R)) =
      b • β.app (ModuleCat.of R (Shrink.{vM} R))) (U : E) (f : U ⟶ F.obj M) :
    a • sourceProbeLinear M U f α = b • sourceProbeLinear M U f β := by
  have h := source_probe_eq_of_finite_projective (a • α) (b • β) M hR U f
  simpa only [map_smul] using h

/-- **Integer annihilation is detected at the generator.**
For \(a\in\mathbb Z\), all finite-projective Hom probes satisfy
\(aP_f(\alpha)=0\) if and only if \(a\alpha_{\operatorname{Shrink}R}=0\).

**Context.** The coefficient functors are additive; zero rank is included,
and no invertibility or regularity of \(a\) is required.

Source: derived here. -/
theorem finite_projective_source_probes_integer_zero_iff (α : F ⟶ G) (a : ℤ) :
    (∀ (M : ModuleCat.{vM} R), Module.Finite R M → Module.Projective R M →
      ∀ (U : E) (f : U ⟶ F.obj M), a • sourceProbeLinear M U f α = 0) ↔
        a • α.app (ModuleCat.of R (Shrink.{vM} R)) = 0 := by
  simpa only [map_smul, NatTrans.app_zsmul] using
    finite_projective_source_probes_zero_iff (a • α)

end MathlibExt.CoefficientHom
