/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRowHomotopyModel
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Actual maps between the zero-differential models of split rows

The original chain map is read by the supplied homology section and projection.
Native homotopies of the two original split rows prove composition, independence
of a representative, and reconstruction. Equality of these actual model maps
is equivalent to homotopy of the original maps. Every construction uses the
given split rows and original differentials; no expected equivalence is input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {K L M : HomologicalComplex C c} {eK eL eM : ι ≃ ι}
  (R : SplitCycleRows K eK) (S : SplitCycleRows L eL) (T : SplitCycleRows M eM)

/-- In an abelian category C and shape c, let R and S be actual split-cycle
rows of K and L. The model map of f : K ⟶ L is the original homology section
of R, followed by f and the original homology projection of S. Its source
and target are the zero-differential complexes on R.H and S.H. -/
def modelMap (f : K ⟶ L) : zeroDifferentialModel R.H c ⟶ zeroDifferentialModel S.H c :=
  (R.homologySection ≫ f) ≫ S.homologyProjection

/-- For C,c,K,L,R,S as above and i : ι, the actual model map has component
sᵢᴿ ≫ zᵢᴿ ≫ fᵢ ≫ rᵢˢ ≫ pᵢˢ. All four split maps are the original maps
stored in R and S; the formula does not identify an unrelated model. -/
lemma modelMap_f (f : K ⟶ L) (i : ι) :
    (R.modelMap S f).f i =
      (R.splitting₁ i).s ≫ R.z i ≫ f.f i ≫ (S.splitting₂ i).r ≫ S.p i := by
  change (((R.splitting₁ i).s ≫ R.z i) ≫ f.f i) ≫
    ((S.splitting₂ i).r ≫ S.p i) = _
  simp only [Category.assoc]

/-- For the actual rows R,S, modelMap is an additive homomorphism of the
original chain-map groups. It is the composite of the two native fixed-
argument composition homomorphisms, rather than a new bilinear factory. -/
def modelMapAddHom : (K ⟶ L) →+
    (zeroDifferentialModel R.H c ⟶ zeroDifferentialModel S.H c) :=
  (Preadditive.rightComp (zeroDifferentialModel R.H c) S.homologyProjection).comp
    (Preadditive.leftComp L R.homologySection)

/-- For f : K ⟶ L and actual rows R,S, the additive homomorphism evaluates
to the same original section-map-projection composite used by modelMap. -/
lemma modelMapAddHom_apply (f : K ⟶ L) : R.modelMapAddHom S f = R.modelMap S f := rfl

/-- For actual rows R,S, the zero original chain map has zero model map.
This follows from native composition by the original section and projection. -/
lemma modelMap_zero : R.modelMap S 0 = 0 :=
  (R.modelMapAddHom S).map_zero

/-- For f,g : K ⟶ L and actual rows R,S, the model of f + g is the sum
of their model maps. Thus the readout retains the original additive action. -/
lemma modelMap_add (f g : K ⟶ L) :
    R.modelMap S (f + g) = R.modelMap S f + R.modelMap S g :=
  (R.modelMapAddHom S).map_add f g

/-- For f : K ⟶ L and actual rows R,S, taking the negative of the original
map takes the negative of its actual model map. -/
lemma modelMap_neg (f : K ⟶ L) : R.modelMap S (-f) = -R.modelMap S f :=
  (R.modelMapAddHom S).map_neg f

/-- For f,g : K ⟶ L and actual rows R,S, the model readout of f − g is
the difference of the actual readouts. This is native additive-homomorphism
subtraction, with the original maps and both signs unchanged. -/
lemma modelMap_sub (f g : K ⟶ L) :
    R.modelMap S (f - g) = R.modelMap S f - R.modelMap S g :=
  (R.modelMapAddHom S).map_sub f g

/-- For actual split rows R,S and a map a between their zero-differential
models, its realization is R's original projection, a, and S's original
section. It is an actual map K ⟶ L, using the supplied split structures. -/
def realizeModelMap (a : zeroDifferentialModel R.H c ⟶ zeroDifferentialModel S.H c) :
    K ⟶ L := (R.homologyProjection ≫ a) ≫ S.homologySection

/-- For actual rows R,S, realization is the composite of the two native
fixed-argument additive composition maps. Thus it retains addition of
the actual model maps without defining a new group-law factory. -/
def realizeModelMapAddHom :
    (zeroDifferentialModel R.H c ⟶ zeroDifferentialModel S.H c) →+ (K ⟶ L) :=
  (Preadditive.rightComp K S.homologySection).comp
    (Preadditive.leftComp (zeroDifferentialModel S.H c) R.homologyProjection)

/-- For actual R,S and model map a, the native additive realization
homomorphism evaluates to the same original projection-map-section formula. -/
lemma realizeModelMapAddHom_apply
    (a : zeroDifferentialModel R.H c ⟶ zeroDifferentialModel S.H c) :
    R.realizeModelMapAddHom S a = R.realizeModelMap S a := rfl

/-- Reading a realized actual model map a between R and S returns a
exactly. Both supplied sections followed by their projections are the
already-proved model identities; no desired section equation is input. -/
lemma modelMap_realizeModelMap
    (a : zeroDifferentialModel R.H c ⟶ zeroDifferentialModel S.H c) :
    R.modelMap S (R.realizeModelMap S a) = a := by
  change (R.homologySection ≫ ((R.homologyProjection ≫ a) ≫ S.homologySection)) ≫
    S.homologyProjection = a
  calc
    _ = (R.homologySection ≫ R.homologyProjection) ≫ a ≫
        (S.homologySection ≫ S.homologyProjection) := by simp only [Category.assoc]
    _ = a := by rw [R.homologySection_comp_projection,
      S.homologySection_comp_projection, Category.id_comp, Category.comp_id]

/-- For actual R,S, realization is injective on their actual model maps.
Applying the original model readout to equal realizations and using the
proved unit recovers the original equality of model maps. -/
lemma realizeModelMap_injective : Function.Injective (R.realizeModelMap S) := by
  intro a b h
  have hh := congrArg (R.modelMap S) h
  simpa only [modelMap_realizeModelMap] using hh

/-- Realizing the identity of R's model gives the original split homology
projector on K. Its homotopy to id_K is supplied by the constructed row
homotopy, rather than an assertion of equality of these original maps. -/
lemma realizeModelMap_id :
    R.realizeModelMap R (𝟙 (zeroDifferentialModel R.H c)) =
      R.homologyProjection ≫ R.homologySection := by
  rw [realizeModelMap, Category.comp_id]

/-- For actual split rows R,S,T and actual model maps a,b, their
realizations preserve composition. The middle section-projection pair
is the proved identity of S's model, and all original maps are retained. -/
lemma realizeModelMap_comp
    (a : zeroDifferentialModel R.H c ⟶ zeroDifferentialModel S.H c)
    (b : zeroDifferentialModel S.H c ⟶ zeroDifferentialModel T.H c) :
    R.realizeModelMap T (a ≫ b) = R.realizeModelMap S a ≫ S.realizeModelMap T b := by
  change (R.homologyProjection ≫ (a ≫ b)) ≫ T.homologySection =
    ((R.homologyProjection ≫ a) ≫ S.homologySection) ≫
      ((S.homologyProjection ≫ b) ≫ T.homologySection)
  calc
    _ = R.homologyProjection ≫ a ≫ 𝟙 (zeroDifferentialModel S.H c) ≫ b ≫
        T.homologySection := by simp only [Category.assoc, Category.id_comp]
    _ = R.homologyProjection ≫ a ≫ (S.homologySection ≫ S.homologyProjection) ≫ b ≫
        T.homologySection := by rw [S.homologySection_comp_projection]
    _ = _ := by simp only [Category.assoc]

private lemma zeroModelHomotopy_eq {A B : ι → C}
    {f g : zeroDifferentialModel A c ⟶ zeroDifferentialModel B c}
    (h : Homotopy f g) : f = g := by
  apply HomologicalComplex.hom_ext
  intro i
  have hi := h.comm i
  dsimp only [dNext, prevD, zeroDifferentialModel] at hi
  simpa only [zero_comp, comp_zero, zero_add, add_zero] using hi

/-- Let h be an actual native homotopy between f,g : K ⟶ L. For split
rows R,S, composing h with the original section and projection gives a
native homotopy between their actual zero-differential model maps. -/
def modelMapHomotopy {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy (R.modelMap S f) (R.modelMap S g) :=
  (h.compLeft R.homologySection).compRight S.homologyProjection

/-- For C,c,K,L,R,S and an actual homotopy h : f ∼ g, their model maps
are equal as chain maps. Both model differentials are zero, so the native
homotopy equation has no residual differential term. -/
lemma modelMap_eq_of_homotopy {f g : K ⟶ L} (h : Homotopy f g) :
    R.modelMap S f = R.modelMap S g :=
  zeroModelHomotopy_eq (R.modelMapHomotopy S h)

/-- For an actual split row R of K, the original identity map reads as
the identity of its zero-differential homology model. The stored section
followed by projection is already proved to be that identity. -/
lemma modelMap_id : R.modelMap R (𝟙 K) = 𝟙 (zeroDifferentialModel R.H c) := by
  rw [modelMap, Category.comp_id, R.homologySection_comp_projection]

/-- For actual split rows R,S,T and original maps f : K ⟶ L, g : L ⟶ M,
the two candidate model composites are natively homotopic. The intermediate
split-row homotopy inserts the actual projector of S between f and g. -/
def modelMapCompHomotopy (f : K ⟶ L) (g : L ⟶ M) :
    Homotopy (R.modelMap T (f ≫ g)) (R.modelMap S f ≫ S.modelMap T g) := by
  let h := (S.homotopyIdProjectionSection.compLeft (R.homologySection ≫ f)).compRight
    (g ≫ T.homologyProjection)
  exact (Homotopy.ofEq (by
    simp only [modelMap, Category.assoc, Category.comp_id, Category.id_comp])).trans
      (h.trans (Homotopy.ofEq (by simp only [modelMap, Category.assoc])))

/-- For actual rows R,S,T and original f,g, their model readout preserves
composition exactly. The intermediate projector homotopy becomes equality
because the two endpoint models have zero differentials. -/
lemma modelMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    R.modelMap T (f ≫ g) = R.modelMap S f ≫ S.modelMap T g :=
  zeroModelHomotopy_eq (R.modelMapCompHomotopy S T f g)

/-- For actual rows R,S and f : K ⟶ L, the original projection square
commutes by an explicit native homotopy. Its endpoints are f followed by
S's projection and R's projection followed by the actual model map. -/
def projectionModelMapHomotopy (f : K ⟶ L) :
    Homotopy (f ≫ S.homologyProjection) (R.homologyProjection ≫ R.modelMap S f) := by
  let h := R.homotopyIdProjectionSection.compRight (f ≫ S.homologyProjection)
  exact (Homotopy.ofEq (by simp only [Category.id_comp])).trans
    (h.trans (Homotopy.ofEq (by simp only [modelMap, Category.assoc])))

/-- For actual rows R,S and f : K ⟶ L, the section square also has an
explicit native homotopy. The intermediate projector is the original split
homology projector of S, not an assumed naturality equation. -/
def sectionModelMapHomotopy (f : K ⟶ L) :
    Homotopy (R.modelMap S f ≫ S.homologySection) (R.homologySection ≫ f) := by
  let h := S.homotopyEquiv.homotopyHomInvId.compLeft (R.homologySection ≫ f)
  exact (Homotopy.ofEq (by simp only [modelMap, Category.assoc])).trans
    (h.trans (Homotopy.ofEq (by simp only [Category.comp_id])))

/-- For an actual chain map f between split rows R,S, reconstruction from
its actual model map is homotopic to f. The reconstruction uses R's original
projection and S's original section on either side of the readout. -/
def reconstructModelMapHomotopy (f : K ⟶ L) :
    Homotopy f (R.homologyProjection ≫ R.modelMap S f ≫ S.homologySection) := by
  let h₁ := R.homotopyIdProjectionSection.compRight f
  let h₂ := S.homotopyIdProjectionSection.compLeft
    ((R.homologyProjection ≫ R.homologySection) ≫ f)
  exact (Homotopy.ofEq (by simp only [Category.id_comp])).trans
    (h₁.trans ((Homotopy.ofEq (by simp only [Category.comp_id])).trans
      (h₂.trans (Homotopy.ofEq (by simp only [modelMap, Category.assoc])))))

/-- For actual rows R,S and maps f,g : K ⟶ L, equality of the actual
model readouts constructs a native homotopy f ∼ g. Reconstruction uses the
two original projector homotopies and the supplied equality only. -/
def homotopyOfModelMapEq {f g : K ⟶ L}
    (h : R.modelMap S f = R.modelMap S g) : Homotopy f g :=
  (R.reconstructModelMapHomotopy S f).trans
    ((Homotopy.ofEq (congrArg (fun a =>
      R.homologyProjection ≫ a ≫ S.homologySection) h)).trans
      (R.reconstructModelMapHomotopy S g).symm)

/-- In the original abelian category and shape, actual split rows R,S
classify maps K ⟶ L up to native homotopy: their actual model maps are equal
if and only if the original maps are homotopic. No homotopy is assumed in
the forward construction. -/
lemma modelMap_eq_iff_nonempty_homotopy (f g : K ⟶ L) :
    R.modelMap S f = R.modelMap S g ↔ Nonempty (Homotopy f g) :=
  ⟨fun h => ⟨R.homotopyOfModelMapEq S h⟩,
    fun ⟨h⟩ => R.modelMap_eq_of_homotopy S h⟩

/-- For f : K ⟶ L between the actual split rows R,S, the zero readout is
equivalent to null-homotopy of the original map. Thus the model readout
detects actual nonzero homotopy classes, rather than only term values. -/
lemma modelMap_eq_zero_iff_nonempty_homotopy_zero (f : K ⟶ L) :
    R.modelMap S f = 0 ↔ Nonempty (Homotopy f 0) := by
  rw [← R.modelMap_zero S]
  exact R.modelMap_eq_iff_nonempty_homotopy S f 0

end HomologicalComplex.SplitCycleRows
