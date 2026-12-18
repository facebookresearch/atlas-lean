/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveHomDetection
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Coefficient detection in whole target diagrams

An additive coefficient functor may take values in an arbitrary functor
category. Finite-projective generator detection then concerns its entire
natural-transformation component, not just one vertex. Evaluation and Hom
probes at every vertex recover that same equation, with identity witnesses.

The diagram category has its native preadditive hom groups. No finiteness of
the vertex category, exact diagram functor, or restricted ring universe is
required. Reindexing uses the original component maps and naturality.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM uJ vJ uE vE

namespace MathlibExt.CoefficientHom

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {J : Type uJ} [Category.{vJ} J]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {F G : ModuleCat.{vM} R ⥤ J ⥤ E} [F.Additive] [G.Additive]

/-- **A vertex Hom probe is linear in the whole coefficient transformation.**
For \(f:U\to F(M)(j)\), the map is
\(\alpha\mapsto f\gg(\alpha_M)_j\).

**Context.** \(J\) is any category, \(E\) is preadditive, and \(M\)
is any module. The probe evaluates the original full diagram component twice.

Source: derived here. -/
def diagramSourceProbe (M : ModuleCat.{vM} R) (j : J) (U : E)
    (f : U ⟶ (F.obj M).obj j) : (F ⟶ G) →ₗ[ℤ] (U ⟶ (G.obj M).obj j) :=
  (sourceProbeLinear j U f).comp (evaluationLinear F G M)

/-- **The diagram probe retains its actual vertex composite.**
The value is \(f\gg(\alpha_M)_j\), with \(\alpha\) a natural
transformation between the stated additive diagram-valued functors.

Source: derived here. -/
@[simp] theorem diagramSourceProbe_apply (M : ModuleCat.{vM} R) (j : J)
    (U : E) (f : U ⟶ (F.obj M).obj j) (α : F ⟶ G) :
    diagramSourceProbe M j U f α = f ≫ (α.app M).app j := rfl

/-- **Vertex source Hom tests detect a whole diagram component.**
One has \(\alpha_M=0\) if and only if
\(f\gg(\alpha_M)_j=0\) for every vertex \(j\), object \(U\),
and test map \(f:U\to F(M)(j)\).

**Context.** The vertex set may be infinite. Native natural-transformation
extensionality and the identity at each actual vertex prove the converse.

Source: derived here. -/
theorem diagram_app_zero_iff_source_probes (M : ModuleCat.{vM} R) (α : F ⟶ G) :
    α.app M = 0 ↔ ∀ (j : J) (U : E) (f : U ⟶ (F.obj M).obj j),
      diagramSourceProbe M j U f α = 0 := by
  constructor
  · intro h j U f
    change f ≫ (α.app M).app j = 0
    rw [h]
    exact comp_zero
  · intro h
    apply NatTrans.ext'
    funext j
    exact (app_eq_zero_iff_source_probes j (α.app M)).mpr (h j)

/-- **Finite-projective full diagram detection is a generator test.**
The vanishing of every vertex Hom probe on every finite projective module
is equivalent to \(\alpha_{\operatorname{Shrink}R}=0\) as a whole
natural transformation of target diagrams.

**Context.** Both diagram-valued functors are additive; the arbitrary ring
is small in the independent carrier universe. No finite-vertex premise is added.

Source: derived here. -/
theorem finite_projective_diagram_source_probes_zero_iff (α : F ⟶ G) :
    (∀ (M : ModuleCat.{vM} R), Module.Finite R M → Module.Projective R M →
      ∀ (j : J) (U : E) (f : U ⟶ (F.obj M).obj j),
        diagramSourceProbe M j U f α = 0) ↔
      α.app (ModuleCat.of R (Shrink.{vM} R)) = 0 := by
  rw [← NatTrans.zero_app_on_finite_projectives_iff F G α]
  constructor
  · intro h M hfin hproj
    exact (diagram_app_zero_iff_source_probes M α).mpr (h M hfin hproj)
  · intro h M hfin hproj
    exact (diagram_app_zero_iff_source_probes M α).mp (h M hfin hproj)

/-- **Generator diagram equality gives every finite-projective vertex equality.**
If \(\alpha_{\operatorname{Shrink}R}=\beta_{\operatorname{Shrink}R}\),
then \(f\gg(\alpha_M)_j=f\gg(\beta_M)_j\) for every finite projective \(M\).

**Context.** \(j\), \(U\), and \(f\) are arbitrary, and the premise is
an equality of whole generator diagrams, not an isolated vertex assumption.

Source: derived here. -/
theorem diagram_source_probe_eq_of_generator (α β : F ⟶ G)
    (M : ModuleCat.{vM} R) [Module.Finite R M] [Module.Projective R M]
    (hR : α.app (ModuleCat.of R (Shrink.{vM} R)) =
      β.app (ModuleCat.of R (Shrink.{vM} R))) (j : J) (U : E)
    (f : U ⟶ (F.obj M).obj j) :
    diagramSourceProbe M j U f α = diagramSourceProbe M j U f β := by
  change f ≫ (α.app M).app j = f ≫ (β.app M).app j
  rw [NatTrans.eq_app_of_finite_projective F G α β M hR]

/-- **The vertex probe respects the actual diagram arrows.**
For \(q:j\to k\), the relation is
\(f\gg F(M)(q)\gg(\alpha_M)_k=f\gg(\alpha_M)_j\gg G(M)(q)\).

**Context.** The original diagram naturality square is used, and the
test map \(f:U\to F(M)(j)\) keeps its given source and target.

Source: derived here. -/
theorem diagram_source_probe_naturality (M : ModuleCat.{vM} R)
    {j k : J} (q : j ⟶ k) (U : E) (f : U ⟶ (F.obj M).obj j) (α : F ⟶ G) :
    diagramSourceProbe M k U (f ≫ (F.obj M).map q) α =
      diagramSourceProbe M j U f α ≫ (G.obj M).map q := by
  exact source_probe_naturality q U f (α.app M)

/-- **An empty vertex category is handled by whole-diagram extensionality.**
If \(J\) is empty, then every actual component \(\alpha_M\) is zero.

**Context.** \(E\) is preadditive and the same diagram-valued additive
functors are used. No rank or finite-projectivity condition is needed on \(M\).

Source: derived here. -/
theorem diagram_app_zero_of_isEmpty [IsEmpty J] (M : ModuleCat.{vM} R) (α : F ⟶ G) :
    α.app M = 0 := by
  apply NatTrans.ext'
  funext j
  exact isEmptyElim j

end MathlibExt.CoefficientHom
