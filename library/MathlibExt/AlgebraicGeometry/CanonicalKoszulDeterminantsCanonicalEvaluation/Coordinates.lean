/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.BaseChange
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.ZeroTerms

/-!
# Determinant coordinates on a chart overlap

For composable ring maps, fix the intermediate, iterated and direct scalar presentations, their
normalized determinant data, and projective determinant sources on the charts. If the chart
transition carries the intermediate top basis wedges to the direct ones, the signed determinant
coordinates of every original vector agree after scalar extension.
-/

set_option autoImplicit false
@[expose] public noncomputable section

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open CategoryTheory MathlibExt.AlgebraicGeometry BoundedProjectiveDeterminants
    CanonicalKoszulDeterminants
open BoundedScalarDeterminants ProjectiveDeterminantModules DeterminantScalarTensorModels
open scoped TensorProduct

variable {R A S : CommRingCat.{0}} (h : R ⟶ A) (g : A ⟶ S)

/-- The original vectors span the target of a map with the scalar-extension universal property. -/
theorem span_extension {M : ModuleCat.{0} R} {N : ModuleCat.{0} A} (u : M →ₛₗ[h.hom] N)
    (hu : IsScalarExtension h.hom u) : Submodule.span A (Set.range u) = ⊤ := by
  let K := Submodule.span A (Set.range u)
  have eq : K.mkQ = 0 := by
    apply (hu (ModuleCat.of A (N ⧸ K))).injective
    ext1 x
    exact (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.subset_span (Set.mem_range_self x))
  exact top_unique fun x _ ↦ (Submodule.Quotient.mk_eq_zero K).mp (DFunLike.congr_fun eq x)

/-- Compatibility of coordinates on original generators also controls evaluations on frame
vectors. -/
theorem frame_eval_natural {M : ModuleCat.{0} R} {N : ModuleCat.{0} A} {P : ModuleCat.{0} S}
    (u : M →ₛₗ[h.hom] N) (v : M →ₛₗ[(h ≫ g).hom] P) (hu : IsScalarExtension h.hom u)
    (a : Frame N) (b : Frame P) (hab : ∀ x, b.coord (v x) = g.hom (a.coord (u x)))
    (f : Module.Dual A N) (k : Module.Dual S P) (hfk : ∀ x, k (v x) = g.hom (f (u x))) :
    k b.vec = g.hom (f a.vec) := by
  have hm : a.vec ∈ Submodule.span A (Set.range u) := span_extension h u hu ▸ Submodule.mem_top
  have prop : ∀ (y : N), y ∈ Submodule.span A (Set.range u) → g.hom (a.coord y) * k b.vec = g.hom
      (f y) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      rw [← hab]
      simpa using (congrArg k (b.gen (v x))).trans (hfk x)
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, add_mul, hx, hy]
    | smul r x _ hx => simp [map_mul, mul_assoc, hx]
  simpa [a.one] using prop a.vec hm

variable {C : BoundedProjectiveDeterminants.Complex R} (D : ScalarPresentation h C)
  (F : ScalarPresentation (h ≫ g) C) (E : ScalarPresentation g D.target)
  (U : TermSources h C D) (V : TermSources (h ≫ g) C F)

private theorem exterior_square (i : ℤ) (x : determinantModule R (C.cochain.X i)) :
    ((V.determinant i).map x).val = ExteriorAlgebra.mapₛₗ g.hom (bridge h g D F E i)
      ((U.determinant i).map x).val := by
  rw [(U.determinant i).normalization, (V.determinant i).normalization]
  exact ExteriorAlgebra.mapₛₗ_eq_comp _ _ _ (fun _ ↦ rfl) (fun m ↦ (bridge_unit h g D F E i
    m).symm) _

/-- The chart transition carries each intermediate top basis wedge to its direct-chart
counterpart. -/
def wedgeRelated (B : FreeBases A D.target) (B' : FreeBases S F.target) : Prop :=
  ∀ i, ExteriorAlgebra.mapₛₗ g.hom (bridge h g D F E i) (ExteriorAlgebra.ιMulti A (B.rank i)
    (B.basis i)) =
    ExteriorAlgebra.ιMulti S (B'.rank i) (B'.basis i)

/-- Pushing the term bases forward gives a wedge-related pair of bases. -/
theorem push_wedge (B : FreeBases A D.target) : wedgeRelated h g D F E B (pushFree h g D F E
    B) := by
  intro i
  rw [ExteriorAlgebra.mapₛₗ_ιMulti]
  exact congrArg (ExteriorAlgebra.ιMulti S (B.rank i)) (funext fun j ↦ (pushFree_apply h g D
    F E B i j).symm)

variable [ProjectiveSources A] [ProjectiveSources S] (B : FreeBases A D.target)
    (B' : FreeBases S F.target)
  (W : wedgeRelated h g D F E B B')

include W in
/-- The unsigned determinant coordinate on an original vector commutes with a chart transition
carrying the basis wedge. -/
theorem det_coord_square (i : ℤ) (x : determinantModule R (C.cochain.X i)) :
    (atDegree F.target B' i).coord ((V.determinant i).map x) =
      g.hom ((atDegree D.target B i).coord ((U.determinant i).map x)) := by
  let a := atDegree D.target B i
  let b := atDegree F.target B' i
  let t := a.coord ((U.determinant i).map x)
  have eq : (V.determinant i).map x = g.hom t • b.vec := by
    apply Subtype.ext
    rw [exterior_square h g D F E U V, ← a.gen ((U.determinant i).map x)]
    change ExteriorAlgebra.mapₛₗ _ _ (t • a.vec.val) = g.hom t • b.vec.val
    rw [ExteriorAlgebra.mapₛₗ_smul, show ExteriorAlgebra.mapₛₗ g.hom (bridge h g D F E i)
      a.vec.val = b.vec.val from W i]
  change b.coord _ = g.hom t
  rw [eq, map_smul, b.one, smul_eq_mul, mul_one]

include W in
/-- Evaluation of an extended dual functional on the frame generator commutes with a
wedge-preserving chart transition. -/
theorem det_dual_square (i : ℤ) (l : Module.Dual R (determinantModule R (C.cochain.X i))) :
    (V.dual i l) (atDegree F.target B' i).vec = g.hom ((U.dual i l) (atDegree D.target B
      i).vec) := by
  refine frame_eval_natural h g (M := detLine (C.cochain.X i)) (N := detLine (D.target.cochain.X i))
    (P := detLine (F.target.cochain.X i)) (U.determinant i).map (V.determinant i).map
    (U.determinant i).scalarExtension _ _ (det_coord_square h g D F E U V B B' W i) (U.dual i l)
      (V.dual i l) ?_
  intro x
  rw [U.dual_normalized, V.dual_normalized]
  rfl

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open CategoryTheory MathlibExt.AlgebraicGeometry BoundedProjectiveDeterminants
    CanonicalKoszulDeterminants
open BoundedScalarDeterminants ProjectiveDeterminantModules DeterminantScalarTensorModels
    DeterminantZeroUnits
open scoped TensorProduct ChangeOfRings

variable {R A S : CommRingCat.{0}}
private def recSemi (h : R ⟶ A) {M M' : ModuleCat.{0} R} {N N' : ModuleCat.{0} A}
    (a : M = M') (b : N = N') (f : M' →ₛₗ[h.hom] N') : M →ₛₗ[h.hom] N := by rw [a, b]; exact f

private theorem coordCast (h : R ⟶ A) {M M' : ModuleCat.{0} R} {N N' : ModuleCat.{0} A}
    (a : M = M') (b : N = N') (f : M' →ₛₗ[h.hom] N') (l : Module.Dual A N') (x : M) :
    (cast (congrArg (fun X : ModuleCat.{0} A ↦ Module.Dual A X) b.symm) l) (recSemi h a b f x) =
      l (f ((eqToIso a).hom x)) := by subst a; subst b; rfl

variable (h : R ⟶ A) (g : A ⟶ S) {C : BoundedProjectiveDeterminants.Complex R}
    (D : ScalarPresentation h C)
  (F : ScalarPresentation (h ≫ g) C) (E : ScalarPresentation g D.target) (U : TermSources h C D)
  (V : TermSources (h ≫ g) C F) [ProjectiveSources A] [ProjectiveSources S]
  (B : FreeBases A D.target) (B' : FreeBases S F.target) (W : wedgeRelated h g D F E B B')

include W in
/-- The signed term coordinate on an original term vector commutes with further scalar extension.
-/
theorem term_coord_square (i : ℤ) (x : term R C i) :
    termCoordinate S F.target B' i (termMap (h ≫ g) C F V i x) =
      g.hom (termCoordinate A D.target B i (termMap h C D U i x)) := by
  classical
  by_cases hi : Even i
  · have a : term R C i = detLine (C.cochain.X i) := by simp [term, hi, detLine]
    have b : term A D.target i = detLine (D.target.cochain.X i) := by simp [term, hi, detLine]
    have c : term S F.target i = detLine (F.target.cochain.X i) := by simp [term, hi, detLine]
    simp only [termMap, termCoordinate, dite_eq_left hi]
    exact (coordCast (h ≫ g) a c (V.determinant i).map (atDegree F.target B' i).coord x).trans
      ((det_coord_square h g D F E U V B B' W i _).trans
        (congrArg g.hom (coordCast h a b (U.determinant i).map (atDegree D.target B i).coord
          x)).symm)
  · have a : term R C i = dualLine (detLine (C.cochain.X i)) := by simp [term, hi, dualLine,
    detLine]
    have b : term A D.target i = dualLine (detLine (D.target.cochain.X i)) := by simp
        [term, hi, dualLine, detLine]
    have c : term S F.target i = dualLine (detLine (F.target.cochain.X i)) := by simp
        [term, hi, dualLine, detLine]
    simp only [termMap, termCoordinate, dite_eq_right hi]
    exact (coordCast (h ≫ g) a c (V.dual i) (atDegree F.target B' i).dual.coord x).trans
      ((det_dual_square h g D F E U V B B' W i _).trans
        (congrArg g.hom (coordCast h a b (U.dual i) (atDegree D.target B i).dual.coord x)).symm)

include W in
/-- The ordered tensor coordinate on the untrimmed scalar image commutes with further scalar
extension. -/
theorem tensor_coord_square (ds : List ℤ) (x : tensorTerms R C ds) :
    tensorCoordinate S F.target B' ds (tensorMap (h ≫ g) C F V ds x) =
      g.hom (tensorCoordinate A D.target B ds (tensorMap h C D U ds x)) := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    let L := (tensorCoordinate S F.target B' (i::ds)).comp (tensorMap (h ≫ g) C F V (i::ds))
    let P := (tensorCoordinate A D.target B (i::ds)).comp (tensorMap h C D U (i::ds))
    suffices ∀ y : term R C i ⊗[R] tensorTerms R C ds, L y = g.hom (P y) from this x
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul v w =>
      exact (congrArg₂ (· * ·) (term_coord_square h g D F E U V B B' W i v) (ih w)).trans
        (g.hom.map_mul _ _).symm
    | add x y hx hy => exact (L.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans
        ((g.hom.map_add _ _).symm.trans (congrArg g.hom (P.map_add x y).symm)))

private theorem trim_coord {K : Type} [CommRing K] [ProjectiveSources K]
    (C : BoundedProjectiveDeterminants.Complex K) (B : FreeBases K C) (ds : List ℤ)
      (y : tensorTerms K C ds)
    (hv : (removeZeroTerms K C ds).hom (tensorVector K C B ds) = tensorVector K C B
      (nonzeroDegrees K C ds)) :
    tensorCoordinate K C B (nonzeroDegrees K C ds) ((removeZeroTerms K C ds).hom y) =
      tensorCoordinate K C B ds y := by
  let a := tensorFrame C B ds
  let b := tensorFrame C B (nonzeroDegrees K C ds)
  have hw : (removeZeroTerms K C ds).hom a.vec = b.vec := by simpa only [a, b, tensor_vec] using hv
  have eq := Frame.coord_unique a (b.coord.comp (removeZeroTerms K C ds).hom.hom) (by
    change b.coord ((removeZeroTerms K C ds).hom a.vec) = 1
    rw [hw, b.one])
  simpa only [a, b, tensor_coord, LinearMap.comp_apply] using DFunLike.congr_fun eq y

private theorem coordinate_eqToIso {K : Type} [CommRing K]
    (C : BoundedProjectiveDeterminants.Complex K)
    (B : FreeBases K C) {ds es : List ℤ} (h : ds = es) (x : tensorTerms K C ds) :
    tensorCoordinate K C B es ((eqToIso (congrArg (tensorTerms K C) h)).hom x) = tensorCoordinate
      K C B ds x := by
  subst h
  rfl

/-- Transport the target determinant frame back to the extension of the original determinant line.
-/
def originalFrame (H : ScalarComparison h C D U) : Frame ((ModuleCat.extendScalars h.hom).obj
    (determinantObject R C)) :=
  (tensorFrame D.target B (degrees A D.target)).map H.comparison.symm

omit [ProjectiveSources S] in
/-- The transported determinant coordinate can be evaluated on the full original degree list
before deleting zero terms. -/
theorem original_coord (H : ScalarComparison h C D U) (x : determinantObject R C) :
    (originalFrame h D U B H).coord (vector h _ x) = tensorCoordinate A D.target B (degrees R C)
      (tensorMap h C D U (degrees R C) x) := by
  change (tensorFrame D.target B _).coord (H.comparison.hom (((ModuleCat.extendRestrictScalarsAdj
    h.hom).unit.app _) x)) = _
  rw [tensor_coord, H.normalized]
  change tensorCoordinate A D.target B _ ((eqToIso (congrArg (tensorTerms A D.target)
    D.support)).hom _) = _
  rw [coordinate_eqToIso D.target B D.support]
  exact trim_coord D.target B _ _ (trim_vec D.target B _)

omit [ProjectiveSources A] [ProjectiveSources S] in
/-- Compatibility of normalized coordinates on original vectors implies compatibility on the whole
scalar-extended module. -/
theorem frame_square {M : ModuleCat.{0} R}
    (a : Frame ((ModuleCat.extendScalars h.hom).obj M)) (b : Frame ((ModuleCat.extendScalars
      (h ≫ g).hom).obj M))
    (H : ∀ x, b.coord (vector (h ≫ g) M x) = g.hom (a.coord (vector h M x))) :
    ∀ x, b.coord (towerMap h g M x) = g.hom (a.coord x) := by
  intro y
  let alg := h.hom.toAlgebra
  refine (TensorProduct.isBaseChange R M A).inductionOn y ?_ ?_ ?_
  · intro x
    exact (congrArg b.coord (towerMap_unit h g M x)).trans (H x)
  · intro s v hv
    change (ModuleCat.extendScalars h.hom).obj M at v
    change b.coord (towerMap h g M (s • v)) = g.hom (a.coord (s • v))
    simp only [map_smulₛₗ, RingHom.id_apply, smul_eq_mul, map_mul, hv]
  · intro v w hv hw
    change (ModuleCat.extendScalars h.hom).obj M at v w
    change b.coord (towerMap h g M (v + w)) = g.hom (a.coord (v + w))
    simp only [map_add, hv, hw]

omit [ProjectiveSources A] [ProjectiveSources S] in
/-- A scalar transition compatible with the two frame coordinates carries the first generator to
the second. -/
theorem frame_square_vec {M : ModuleCat.{0} R}
    (a : Frame ((ModuleCat.extendScalars h.hom).obj M)) (b : Frame ((ModuleCat.extendScalars
      (h ≫ g).hom).obj M))
    (H : ∀ x, b.coord (vector (h ≫ g) M x) = g.hom (a.coord (vector h M x))) :
    towerMap h g M a.vec = b.vec := by
  have t := b.gen (towerMap h g M a.vec)
  rw [frame_square h g a b H, a.one, map_one, one_smul] at t
  exact t.symm

include W in
/-- The scalar comparison pulled back to the original determinant preserves frame coordinates
along a wedge-related chart transition. -/
theorem original_square (H : ScalarComparison h C D U) (H' : ScalarComparison (h ≫ g) C F V)
    (x : determinantObject R C) :
    (originalFrame (h ≫ g) F V B' H').coord (vector _ _ x) = g.hom ((originalFrame h D U B H).coord
      (vector _ _ x)) := by
  rw [original_coord, original_coord]
  exact tensor_coord_square h g D F E U V B B' W _ x

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end
