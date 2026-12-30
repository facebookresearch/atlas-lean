/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HiggsSmoothRealizationModels

/-!
# Finite presentations and the underlying complex bundle

Choose the columns of each transition by expressing the source frame in the destination
frame. This fixes the order of the two indices throughout the construction. We also record
how to test a morphism out of the smooth scalar extension on original sections.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HiggsPresentationFrames

open CategoryTheory TopologicalSpace Opposite
open KahlerClassGeometry SmoothHarmonicBundleGeometry
open HarmonicHorizontalSheaves HarmonicReconstructionInterfaces HarmonicHolomorphicModuleModels
open HarmonicHolomorphicFrameModels HolomorphicCotangentModuleModels HolomorphicSheafHiggsModels
open HiggsSmoothRealizationModels HolomorphicSmoothScalarModels
open HarmonicHolomorphicSectionKernels HolomorphicCoefficientSheaves ManifoldDifferentialForms
open scoped Manifold ContDiff Matrix

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]

variable {r : ℕ} {E : HolomorphicModules (n := n) (M := M)}

/-- A finite open cover of the base with a chosen frame of the holomorphic module `E` of rank
`r` on each open and a choice of open at each point. -/
structure Frames (E : HolomorphicModules (n := n) (M := M)) (r : ℕ) where
  count : ℕ
  domain : Fin count → Opens M
  index : M → Fin count
  mem : ∀ x, x ∈ domain (index x)
  frame : ∀ i, LocalFreePresentation E (domain i) r

namespace Frames

/-- Choose a finite family of rank-`r` presentations of a locally free `E` on a compact base
using `IsCompact.elim_finite_subcover`. -/
def ofLocallyFree [CompactSpace M] (h : IsLocallyFreeRank E r) : Frames E r := by
  apply Classical.choice
  choose U hu b using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set M))
    (fun x ↦ (U x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hu x⟩)
  let e := (Fintype.equivFin s).symm
  have hcover (x : M) : ∃ i, x ∈ U (e i) := by
    obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨e.symm ⟨y, hy⟩, by rw [e.apply_symm_apply]; exact h⟩
  exact ⟨⟨_, fun i ↦ U (e i), fun x ↦ (hcover x).choose,
    fun x ↦ (hcover x).choose_spec, fun i ↦ (b (e i)).some⟩⟩

variable (F : Frames E r) (i : Fin F.count) {U V : Opens M}

/-- The `k`-th frame section of frame `i` on a subopen `U`. -/
def col (a : U ≤ F.domain i) (k : Fin r) : E.val.obj (op U) :=
  ((F.frame i).coordinates U a).symm (Pi.single k 1)

/-- The coordinates of the `k`-th frame section on any subopen are its standard unit vector by
`LinearEquiv.apply_symm_apply`. -/
lemma coords_col (a : U ≤ F.domain i) (k : Fin r) :
    (F.frame i).coordinates U a (F.col i a k) = Pi.single k 1 :=
  LinearEquiv.apply_symm_apply _ _

/-- The frame sections of `i` on `U` restrict to the frame sections on each smaller open `V`. -/
lemma col_res (a : U ≤ F.domain i) (h : V ≤ U) (k : Fin r) :
    (E.val.map (homOfLE h).op).hom (F.col i a k) = F.col i (h.trans a) k := by
  apply ((F.frame i).coordinates V (h.trans a)).injective
  rw [coords_col]
  funext j
  rw [LocalFreePresentation.restriction _ U V a, coords_col]
  simp only [Pi.single_apply]
  split <;> rfl

/-- Expand a section in the frame columns using `Module.Basis.sum_equivFun`. -/
lemma expansion (a : U ≤ F.domain i) (s : E.val.obj (op U)) :
    ∑ k, (F.frame i).coordinates U a s k • F.col i a k = s := by
  simpa only [Module.Basis.equivFun_ofEquivFun, Module.Basis.coe_ofEquivFun, col] using
    (Module.Basis.ofEquivFun ((F.frame i).coordinates U a)).sum_equivFun s

/-- Evaluate all coordinates of a section over a subopen of frame `i` at a point of that open.
-/
def vec (a : U ≤ F.domain i) (s : E.val.obj (op U)) (x : U) : FiberCoordinates r :=
  fun l ↦ ((F.frame i).coordinates U a s l).val x

/-- At every point of a subopen of frame `i`, the evaluated `k`-th frame section has the
standard coordinates. -/
lemma vec_col (a : U ≤ F.domain i) (k : Fin r) (x : U) :
    F.vec i a (F.col i a k) x = Pi.single k 1 := by
  funext j
  simp only [vec, coords_col, Pi.single_apply]
  split <;> rfl

/-- Evaluating a restricted section in frame `i` gives the original coordinates at the same
point. -/
lemma vec_res (a : U ≤ F.domain i) (h : V ≤ U) (s : E.val.obj (op U)) (x : V) :
    F.vec i (h.trans a) ((E.val.map (homOfLE h).op).hom s) x =
      F.vec i a s ⟨x.val, h x.property⟩ := by
  funext j
  unfold vec
  rw [LocalFreePresentation.restriction _ U V a]
  rfl

variable (j : Fin F.count)

/-- The change from `i` coordinates to `j` coordinates, extended by zero outside their overlap.
-/
def changeMatrix (x : M) : Matrices r := by
  classical
  exact if h : x ∈ F.domain i ⊓ F.domain j then
    Matrix.of fun l k ↦ F.vec j inf_le_right (F.col i inf_le_left k)
      (⟨x, h⟩ : ↥(F.domain i ⊓ F.domain j)) l
  else 0

/-- On any open inside frames `i` and `j`, column `k` of the change from `i` to `j` consists of
the `j` coordinates of the `k`-th section of `i`. -/
lemma entry (a : U ≤ F.domain i) (b : U ≤ F.domain j) (x : U) (l k : Fin r) :
    F.changeMatrix i j x.val l k = F.vec j b (F.col i a k) x l := by
  let h : U ≤ F.domain i ⊓ F.domain j := le_inf a b
  rw [changeMatrix, dite_eq_left (h x.property)]
  have eq := F.vec_res j (U := F.domain i ⊓ F.domain j) inf_le_right h
    (F.col i inf_le_left k) x
  rw [col_res] at eq
  exact congrFun eq.symm l

/-- For a section on a subopen of the overlap the change from `i` to `j` carries its evaluated
`i` coordinates to its evaluated `j` coordinates. -/
lemma transfer (a : U ≤ F.domain i) (b : U ≤ F.domain j) (s : E.val.obj (op U)) (x : U) :
    F.changeMatrix i j x.val *ᵥ F.vec i a s x = F.vec j b s x := by
  funext l
  rw [Matrix.mulVec, dotProduct]
  conv_rhs => rw [← F.expansion i a s]
  let ev : HolomorphicScalars (n := n) U →+* ℂ :=
    (Pi.evalRingHom (fun _ : U ↦ ℂ) x).comp (holomorphicAlgebra (Coordinates n) M U).val.toRingHom
  change _ = ev ((F.frame j).coordinates U b (∑ k,
    (F.frame i).coordinates U a s k • F.col i a k) l)
  rw [map_sum, Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [F.entry i j a b x, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm]
  rfl

/-- The change from a frame to itself is the identity at every point in that frame. -/
lemma matrix_refl (x : M) (hx : x ∈ F.domain i) : F.changeMatrix i i x = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro k
  have h := F.transfer i i le_rfl le_rfl (F.col i le_rfl k) ⟨x, hx⟩
  rw [vec_col] at h
  rw [Matrix.one_mulVec]
  exact h

/-- At any point in three frames, changing from `i` to `j` and then to `k` is the change from
`i` to `k`. -/
lemma matrix_comp (k : Fin F.count) (x : M)
    (hi : x ∈ F.domain i) (hj : x ∈ F.domain j) (hk : x ∈ F.domain k) :
    F.changeMatrix j k x * F.changeMatrix i j x = F.changeMatrix i k x := by
  let U := F.domain i ⊓ F.domain j ⊓ F.domain k
  let y : U := ⟨x, ⟨hi, hj⟩, hk⟩
  have a : U ≤ F.domain i := inf_le_left.trans inf_le_left
  have b : U ≤ F.domain j := inf_le_left.trans inf_le_right
  have c : U ≤ F.domain k := inf_le_right
  apply Matrix.ext_of_mulVec_single
  intro l
  rw [← Matrix.mulVec_mulVec, ← F.vec_col i a l y, F.transfer i j a b _ y,
    F.transfer j k b c _ y, F.transfer i k a c _ y]

/-- The change from `i` to `j` is invertible at each point in both frames. -/
lemma unit_matrix (x : M) (hi : x ∈ F.domain i) (hj : x ∈ F.domain j) :
    IsUnit (F.changeMatrix i j x) := by
  exact ⟨⟨_, F.changeMatrix j i x,
    (F.matrix_comp j i j x hj hi hj).trans (F.matrix_refl j x hj),
    (F.matrix_comp i j i x hi hj hi).trans (F.matrix_refl i x hi)⟩, rfl⟩

open scoped Topology

omit [IsManifold 𝓘(ℂ, Coordinates n) ∞ M] [SheafCondition (Coordinates n) M] in
/-- A complex function whose restriction to the open `U` is holomorphic in charts is smooth on
`U` over both the complex and real fields. -/
lemma holomorphic_on (f : M → ℂ)
    (hf : IsHolomorphic (Coordinates n) M (fun x : U ↦ f x.val)) :
    ContMDiffOn 𝓘(ℂ, Coordinates n) 𝓘(ℂ, ℂ) ∞ f U ∧
    ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞ f U := by
  have h (x : M) (hx : x ∈ U) :
      ContMDiffAt 𝓘(ℂ, Coordinates n) 𝓘(ℂ, ℂ) ∞ f x ∧
        ContMDiffAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞ f x := by
    let e := extChartAt 𝓘(ℂ, Coordinates n) x
    have hn : chartDomain ℂ (Coordinates n) M U x ∈ 𝓝 (e x) := by
      refine Filter.inter_mem (extChartAt_target_mem_nhds x) ?_
      apply (continuousAt_extChartAt_symm'' (mem_extChartAt_target x)).preimage_mem_nhds
      apply U.isOpen.mem_nhds
      rw [(extChartAt 𝓘(ℂ, Coordinates n) x).left_inv (mem_extChartAt_source x)]
      exact hx
    have hd : ContDiffAt ℂ ∞ (f ∘ e.symm) (e x) := by
      refine ((hf x).contDiffAt hn).congr_of_eventuallyEq ?_
      refine Filter.eventuallyEq_of_mem hn fun z hz ↦ ?_
      rw [chartFunction, dite_eq_left hz]
      rfl
    have he : f =ᶠ[𝓝 x] (f ∘ e.symm) ∘ e :=
      Filter.eventuallyEq_of_mem (extChartAt_source_mem_nhds x) fun z hz ↦
        congrArg f (e.left_inv hz).symm
    constructor
    · exact (hd.contMDiffAt.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq he
    · have ht : ContMDiffAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) ∞ e x :=
        contMDiffAt_extChartAt (I := 𝓘(ℝ, Coordinates n))
      exact ((hd.restrict_scalars ℝ).contMDiffAt.comp x ht).congr_of_eventuallyEq he
  exact ⟨fun x hx ↦ (h x hx).1.contMDiffWithinAt, fun x hx ↦ (h x hx).2.contMDiffWithinAt⟩

/-- The continuous complex-linear map from arrays of size `r` by `r` to operators on the
rank-`r` coordinate space. -/
def matrixMap (r : ℕ) :
    (Fin r → Fin r → ℂ) →L[ℂ] (FiberCoordinates r →L[ℂ] FiberCoordinates r) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.ofLinearEquiv ℂ ≪≫ₗ Matrix.toLin' ≪≫ₗ LinearMap.toContinuousLinearMap).toLinearMap)

/-- The operator changing frame `i` to frame `j`, zero outside the overlap. -/
def change (x : M) : FiberCoordinates r →L[ℂ] FiberCoordinates r :=
  matrixMap r (fun l k ↦ F.changeMatrix i j x l k)

/-- The frame operator acts by matrix multiplication on every coordinate vector. -/
lemma change_apply (x : M) (v : FiberCoordinates r) :
    F.change i j x v = F.changeMatrix i j x *ᵥ v := rfl

/-- On the overlap, the frame change is smooth over both the complex and real fields. -/
lemma change_smooth :
    ContMDiffOn 𝓘(ℂ, Coordinates n) 𝓘(ℂ, FiberCoordinates r →L[ℂ] FiberCoordinates r) ∞
      (F.change i j) (F.domain i ⊓ F.domain j : Opens M) ∧
    ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, FiberCoordinates r →L[ℂ] FiberCoordinates r) ∞
      (F.change i j) (F.domain i ⊓ F.domain j : Opens M) := by
  let V := F.domain i ⊓ F.domain j
  have h (l k : Fin r) := holomorphic_on (U := V) (fun x ↦ F.changeMatrix i j x l k)
    (by
      have he : (fun x : V ↦ F.changeMatrix i j x.val l k) =
          ((F.frame j).coordinates V inf_le_right (F.col i inf_le_left k) l).val :=
        funext fun x ↦ F.entry i j inf_le_left inf_le_right x l k
      rw [he]
      exact Subtype.property _)
  let f := fun x l k ↦ F.changeMatrix i j x l k
  constructor
  · have hc : ContMDiffOn 𝓘(ℂ, Coordinates n) 𝓘(ℂ, Fin r → Fin r → ℂ) ∞ f V :=
      contMDiffOn_pi_module_iff.mpr fun l ↦ contMDiffOn_pi_module_iff.mpr fun k ↦ (h l k).1
    exact (matrixMap r).contMDiff.comp_contMDiffOn hc
  · have hc : ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Fin r → Fin r → ℂ) ∞ f V :=
      contMDiffOn_pi_module_iff.mpr fun l ↦ contMDiffOn_pi_module_iff.mpr fun k ↦ (h l k).2
    exact ((matrixMap r).restrictScalars ℝ).contMDiff.comp_contMDiffOn hc

/-- The smooth complex bundle of rank `r` with core given by the finite presentations `F`. -/
def bundle : SmoothComplexBundle n M r where
  count := F.count
  core := {
    baseSet := fun i ↦ F.domain i
    isOpen_baseSet := fun i ↦ (F.domain i).isOpen
    indexAt := F.index
    mem_baseSet_at := F.mem
    coordChange := F.change
    coordChange_self := by
      intro i x hx v
      rw [change_apply, F.matrix_refl i x hx, Matrix.one_mulVec]
    continuousOn_coordChange := fun i j ↦ (F.change_smooth i j).1.continuousOn
    coordChange_comp := by
      intro i j k x hx v
      rw [change_apply, change_apply, change_apply, Matrix.mulVec_mulVec,
        F.matrix_comp i j k x hx.1.1 hx.1.2 hx.2] }
  smooth := fun i j ↦ (F.change_smooth i j).2

/-- The transition from `j` to `i` recovers the change matrix by
`LinearMap.toMatrix_eq_toMatrix'` and `LinearMap.toMatrix'_toLin'`. -/
lemma transition (x : M) :
    transitionMatrix F.bundle i j x = F.changeMatrix j i x := by
  unfold transitionMatrix
  rw [LinearMap.toMatrix_eq_toMatrix']
  exact LinearMap.toMatrix'_toLin' (F.changeMatrix j i x)

end Frames

variable [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

variable (S : HolomorphicSmoothInclusionSource (n := n) (M := M))
  (E : HolomorphicModules (n := n) (M := M))
  (N : SheafOfModules.{0} (smoothStructureRing (n := n) (M := M)))

/-- For a holomorphic module `E`, smooth module `N` and inclusion `S`, transpose a morphism out
of the smooth extension through the pullback and sheafification adjunctions. -/
def extensionEquiv : ((smoothScalarExtension S).obj E ⟶ N) ≃
    (E.val ⟶ (PresheafOfModules.pushforward (scalarPresheafMap S)).obj N.val) := by
  let P := PresheafOfModules.pullbackPushforwardAdjunction (scalarPresheafMap S)
  let Q := PresheafOfModules.sheafificationAdjunction
    (𝟙 (smoothStructureRing (n := n) (M := M)).obj)
  exact (P.comp Q).homEquiv E.val N

/-- On every open, the transpose of a smooth morphism takes each original section to the image
of its scalar-extension unit. -/
lemma extensionEquiv_apply (f : (smoothScalarExtension S).obj E ⟶ N)
    (U : Opens M) (s : E.val.obj (op U)) :
    ((extensionEquiv S E N f).app (op U)).hom s =
      (f.val.app (op U)).hom (smoothExtensionSection S E U s) := by
  rfl

end MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
