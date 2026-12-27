/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.BipartiteTreeSegments
public import MathlibExt.Topology.Homotopy.MarkedSphereIncidences
public import MathlibExt.Topology.Homotopy.CollapseContractible
public import MathlibExt.Topology.Homotopy.DiskCylinderRetraction
public import MathlibExt.Topology.Sphere.DiskBoundaryQuotient
public import MathlibExt.Topology.Category.TopCat.QuotientPushout
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Tactic

/-! # Collapsing a spanning tree in a marked bipartite graph of two-spheres -/
public noncomputable section

open Set Function Topology Metric CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace MarkedSphereGraph
local notation "I" => unitInterval
local notation "S" => Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1
section Attachment
variable {K : Type} (d : K → Type) [∀ i, TopologicalSpace (d i)] (s : ∀ i, Set (d i))
  {B : Type} [TopologicalSpace B] (a : ∀ i, C(s i, B))

private def outer : TopCat.of (Σ i, s i) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun p ↦ a p.1 p.2, continuous_sigma (fun i ↦ (a i).continuous)⟩

private def border : TopCat.of (Σ i, s i) ⟶ TopCat.of (Σ i, d i) :=
  TopCat.ofHom
    ⟨fun p ↦ ⟨p.1, p.2.val⟩,
      continuous_sigma (fun _ ↦ continuous_sigmaMk.comp continuous_subtype_val)⟩

private abbrev Box :=
  pushout (outer d s a) (border d s)

private def core : C(B, Box d s a) :=
  (pushout.inl (outer d s a) (border d s)).hom

private def tile (i : K) : C(d i, Box d s a) :=
  (pushout.inr (outer d s a) (border d s)).hom.comp ⟨Sigma.mk i, continuous_sigmaMk⟩

private lemma identify (i : K) (x : s i) : tile d s a i x.val = core d s a (a i x) :=
  (ConcreteCategory.congr_hom (pushout.condition (f := outer d s a) (g := border d s))
      ⟨i, x⟩).symm

private lemma box_cases (y : Box d s a) :
    (∃ b, core d s a b = y) ∨ ∃ i x, tile d s a i x = y := by
  have sq := (IsPushout.of_hasPushout (outer d s a) (border d s)).map (forget TopCat)
  rcases Types.eq_or_eq_of_isPushout sq y with ⟨b, h⟩ | ⟨⟨i, x⟩, h⟩
  · exact .inl ⟨b, h⟩
  · exact .inr ⟨i, x, h⟩

variable {Z : Type} [TopologicalSpace Z] (b : C(B, Z)) (f : ∀ i, C(d i, Z))
  (w : ∀ i (x : s i), b (a i x) = f i x.val)

private def packed : C(Σ i, d i, Z) :=
  ⟨fun x ↦ f x.1 x.2, continuous_sigma (fun i ↦ (f i).continuous)⟩

include w in
private lemma compat :
    outer d s a ≫ TopCat.ofHom b = border d s ≫ TopCat.ofHom (packed d f) := by
  apply TopCat.ext; rintro ⟨i, x⟩; exact w i x

private def desc : C(Box d s a, Z) :=
  (pushout.desc (TopCat.ofHom b) (TopCat.ofHom (packed d f)) (compat d s a b f w)).hom

private lemma desc_core (x : B) : desc d s a b f w (core d s a x) = b x :=
  ConcreteCategory.congr_hom
    (pushout.inl_desc (TopCat.ofHom b) (TopCat.ofHom (packed d f)) (compat d s a b f w))
    x

private lemma desc_tile (i : K) (x : d i) : desc d s a b f w (tile d s a i x) = f i x :=
  ConcreteCategory.congr_hom
    (pushout.inr_desc (TopCat.ofHom b) (TopCat.ofHom (packed d f)) (compat d s a b f w))
    ⟨i, x⟩

-- Extend a motion of the core over each tile, then paste into the space of paths.
private lemma core_ext (hep : ∀ i, (s i).HasHomotopyExtensionProperty.{0, 0}) :
    (range (core d s a)).HasHomotopyExtensionProperty.{0, 0} := by
  intro Z _ f H eq; let C := range (core d s a)
  let j : C(B, C) :=
    ⟨fun b ↦ ⟨core d s a b, mem_range_self b⟩, (core d s a).continuous.subtype_mk _⟩
  let hB : C(I × B, Z) :=
    H.comp
      ⟨fun p ↦ (p.1, j p.2), continuous_fst.prodMk (j.continuous.comp continuous_snd)⟩
  let onR (i : K) : C(I × (s i), Z) :=
    hB.comp
      ⟨fun p ↦ (p.1, a i p.2),
        continuous_fst.prodMk ((a i).continuous.comp continuous_snd)⟩
  have hz (i : K) (z : s i) : onR i (0, z) = f (tile d s a i z.val) :=
    (eq (j (a i z))).trans (congrArg f (identify d s a i z).symm)
  choose h h0 hs using fun i ↦ hep i Z (f.comp (tile d s a i)) (onR i) (hz i)
  let bc : C(B, C(I, Z)) := (hB.comp ContinuousMap.prodSwap).curry
  let pc (i : K) : C(d i, C(I, Z)) := ((h i).comp ContinuousMap.prodSwap).curry
  have wa (i : K) (x : s i) : bc (a i x) = pc i x.val := by
    apply ContinuousMap.ext
    intro t; exact (hs i t x).symm
  let G := desc d s a bc pc wa; refine ⟨G.uncurry.comp ContinuousMap.prodSwap, ?_, ?_⟩
  · intro x; rcases box_cases d s a x with ⟨b, rfl⟩ | ⟨i, y, rfl⟩
    · exact (DFunLike.congr_fun (desc_core d s a bc pc wa b) 0).trans (eq (j b))
    · exact (DFunLike.congr_fun (desc_tile d s a bc pc wa i y) 0).trans (h0 i y)
  · rintro t ⟨_, b, rfl⟩; exact DFunLike.congr_fun (desc_core d s a bc pc wa b) t

end Attachment

section Collapse
variable {K : Type} (d : K → Type) [∀ i, TopologicalSpace (d i)] (s : ∀ i, Set (d i))
  {B : Type} [TopologicalSpace B] (a : ∀ i, C(s i, B))

private def fixedAt (i : K) : C(s i, Unit) :=
  ContinuousMap.const _ ()

private def downCore : C(B, Box d s (fixedAt d s)) :=
  ContinuousMap.const _ (core d s _ ())

private lemma downCompat (i : K) (x : s i) :
    downCore d s (a i x) = tile d s (fixedAt d s) i x.val :=
  (identify d s (fixedAt d s) i x).symm

private def downMap : C(Box d s a, Box d s (fixedAt d s)) :=
  desc d s a (downCore d s) (tile d s (fixedAt d s)) (downCompat d s a)

private lemma down_core (x : B) :
    downMap d s a (core d s a x) = core d s (fixedAt d s) () :=
  desc_core d s a _ _ _ x

private lemma down_cell (i : K) (x : d i) :
    downMap d s a (tile d s a i x) = tile d s (fixedAt d s) i x :=
  desc_tile d s a _ _ _ i x

private lemma core_embedding [ContractibleSpace B]
    (hep : ∀ i, (s i).HasHomotopyExtensionProperty.{0, 0}) : IsEmbedding (core d s a) := by
  obtain ⟨r, ⟨H⟩⟩ := id_nullhomotopic B
  let track (i : K) : C(I × s i, B) :=
    H.symm.toContinuousMap.comp
      ⟨fun p ↦ (p.1, a i p.2),
        continuous_fst.prodMk ((a i).continuous.comp continuous_snd)⟩
  choose h h0 hA using fun i ↦
    hep i B (ContinuousMap.const _ r) (track i) (fun x ↦ H.symm.map_zero_left (a i x))
  let f (i : K) : C(d i, B) :=
    (h i).comp ⟨fun x ↦ (1, x), continuous_const.prodMk continuous_id⟩
  have w (i : K) (x : s i) : (ContinuousMap.id B) (a i x) = f i x.val :=
    ((hA i 1 x).trans (H.symm.map_one_left (a i x))).symm
  let g := desc d s a (ContinuousMap.id B) f w
  have inv : LeftInverse g (core d s a) := desc_core d s a _ _ _
  exact inv.isEmbedding g.continuous (core d s a).continuous

private def key {Y : Type} (D : Set Y) (y : Y) : Option Y := by
  classical exact if y ∈ D then none else some y

private lemma key_eq {Y : Type} (D : Set Y) (x y : Y) :
    key D x = key D y ↔ x = y ∨ x ∈ D ∧ y ∈ D := by
  classical by_cases h : x ∈ D <;> by_cases k : y ∈ D <;> simp_all [key] <;> aesop

private abbrev Qtype :=
  Quotient (Setoid.ker (key (range (core d s a))))

private def quotientMap : C(Box d s a, Qtype d s a) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

private lemma quo_eq (x y : Box d s a) :
    quotientMap d s a x = quotientMap d s a y ↔
      x = y ∨ x ∈ range (core d s a) ∧ y ∈ range (core d s a) :=
  Quotient.eq.trans (key_eq ..)

-- Collapsing the old core changes the attaching maps to the unique maps to one point.
private def quotientHomeo (r : B) : Qtype d s a ≃ₜ Box d s (fixedAt d s) := by
  let q := quotientMap d s a; let z := core d s a r
  let qq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have fac : FactorsThrough (downMap d s a) q := by
    intro x y e
    rcases (quo_eq d s a x y).mp e with rfl | ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    · rfl
    · rw [down_core, down_core]
  let g := qq.lift (downMap d s a) fac
  have eq (x : Box d s a) : g (q x) = downMap d s a x :=
    DFunLike.congr_fun (qq.lift_comp _ fac) x
  let b : C(Unit, Qtype d s a) := ContinuousMap.const _ (q z)
  let f (i : K) := q.comp (tile d s a i)
  have w (i : K) (u : s i) : b (fixedAt d s i u) = f i u.val := by
    change q z = q (tile d s a i u.val); rw [identify]
    exact (quo_eq ..).mpr (.inr ⟨mem_range_self _, mem_range_self _⟩)
  let h := desc d s (fixedAt d s) b f w
  refine
    { toFun := g, invFun := h, continuous_toFun := g.continuous,
      continuous_invFun := h.continuous, left_inv := ?_, right_inv := ?_ }
  · intro x; obtain ⟨x, rfl⟩ := qq.surjective x; rw [eq]
    rcases box_cases d s a x with ⟨v, rfl⟩ | ⟨i, v, rfl⟩
    · rw [down_core]
      exact
        (desc_core d s _ b f w ()).trans
          ((quo_eq ..).mpr (.inr ⟨mem_range_self _, mem_range_self _⟩))
    · rw [down_cell]; exact desc_tile d s _ b f w i v
  · intro x; rcases box_cases d s (fixedAt d s) x with ⟨⟨⟩, rfl⟩ | ⟨i, v, rfl⟩
    · exact
        (congrArg g (desc_core d s _ b f w ())).trans ((eq z).trans (down_core d s a r))
    · exact
        (congrArg g (desc_tile d s _ b f w i v)).trans
          ((eq _).trans (down_cell d s a i v))

private lemma homeo_quo (r : B) (x : Box d s a) :
    quotientHomeo d s a r (quotientMap d s a x) = downMap d s a x := by
  have qq : IsQuotientMap (quotientMap d s a) := isQuotientMap_quotient_mk'
  have fac : FactorsThrough (downMap d s a) (quotientMap d s a) := by
    intro u v e; rcases (quo_eq d s a u v).mp e with rfl | ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    · rfl
    · rw [down_core, down_core]
  exact DFunLike.congr_fun (qq.lift_comp _ fac) x

open ContinuousMap in
private lemma contractCore [ContractibleSpace B] (r : B)
    (hep : ∀ i, (s i).HasHomotopyExtensionProperty.{0, 0}) :
    ∃ e : Box d s a ≃ₕ Box d s (fixedAt d s), ∀ x, e x = downMap d s a x := by
  let emb := core_embedding d s a hep
  let _ : ContractibleSpace (range (core d s a)) :=
    emb.toHomeomorph.symm.contractibleSpace
  obtain ⟨e, he⟩ :=
    (core_ext d s a hep).exists_homotopyEquiv_of_isQuotientMap (quotientMap d s a)
      isQuotientMap_quotient_mk' (quo_eq d s a)
  refine ⟨e.trans (quotientHomeo d s a r).toHomotopyEquiv, fun x ↦ ?_⟩
  change quotientHomeo d s a r (e.toFun x) = _; rw [he, homeo_quo]

end Collapse
private abbrev ballD (V : Type) [NormedAddCommGroup V] :=
  Metric.closedBall (0 : V) 1

private def rimD (V : Type) [NormedAddCommGroup V] : Set (ballD V) :=
  {x | ‖x.val‖ = 1}

section ReadDisk
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [Nontrivial U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (h : Module.finrank ℝ V = Module.finrank ℝ U + 1) (p : Metric.sphere (0 : V) 1)

private def fold : C(ballD U, Metric.sphere (0 : V) 1) :=
  ⟨fun x ↦ diskBoundaryQuotientSphere U h p (Quotient.mk _ x),
    (diskBoundaryQuotientSphere U h p).continuous.comp continuous_quotient_mk'⟩

private lemma fold_eq (x : ballD U) : fold h p x = p ↔ x ∈ rimD U :=
  diskBoundaryQuotientSphere_eq_pole_iff U h p x

private lemma fold_onto : Surjective (fold h p) :=
  (diskBoundaryQuotientSphere U h p).surjective.comp Quotient.mk_surjective

variable {Z : Type} [TopologicalSpace Z]

private lemma foldQ : IsQuotientMap (fold h p) :=
  (diskBoundaryQuotientSphere U h p).isQuotientMap.comp isQuotientMap_quotient_mk'

private lemma disk_factors (g : C(ballD U, Z)) (z : Z)
    (hs : ∀ x : rimD U, g x.val = z) : FactorsThrough g (fold h p) := by
  intro x y e
  have eq : (diskBoundarySetoid U).r x y :=
    Quotient.exact ((diskBoundaryQuotientSphere U h p).injective e)
  rcases eq with rfl | ⟨u, v⟩
  · rfl
  · exact (hs ⟨x, u⟩).trans (hs ⟨y, v⟩).symm

private def readDisk (g : C(ballD U, Z)) (z : Z) (hs : ∀ x : rimD U, g x.val = z) :
    C(Metric.sphere (0 : V) 1, Z) :=
  (foldQ h p).lift g (disk_factors h p g z hs)

private lemma read_fold (g : C(ballD U, Z)) (z : Z) (hs : ∀ x : rimD U, g x.val = z)
    (x : ballD U) : readDisk h p g z hs (fold h p x) = g x :=
  DFunLike.congr_fun ((foldQ h p).lift_comp g (disk_factors h p g z hs)) x

private lemma read_pole (g : C(ballD U, Z)) (z : Z)
    (hs : ∀ x : rimD U, g (x.val : ballD U) = z) : readDisk h p g z hs p = z := by
  obtain ⟨x, hx⟩ := fold_onto h p p
  exact
    (congrArg (readDisk h p g z hs) hx.symm).trans
      ((read_fold h p g z hs x).trans (hs ⟨x, (fold_eq h p x).mp hx⟩))

end ReadDisk
private lemma rk2 :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ ℂ + 1 := by
  simp [Complex.finrank_real_complex]

private lemma rk1 : Module.finrank ℝ ℂ = Module.finrank ℝ ℝ + 1 := by
  simp [Complex.finrank_real_complex]

private def coords : ballD ℝ ≃ₜ I :=
  (Homeomorph.setCongr
        (show Metric.closedBall (0 : ℝ) 1 = Icc (-1 : ℝ) 1 by
          rw [Real.closedBall_eq_Icc]; norm_num)).trans
    (iccHomeoI (-1 : ℝ) 1 (by norm_num))

private lemma coords_v (x : ballD ℝ) : (coords x).val = (x.val + 1) / 2 := by
  unfold coords; rw [Homeomorph.trans_apply, iccHomeoI_apply_coe]
  change (x.val - -1) / (1 - -1) = _; ring

private lemma coords_rim (x : ballD ℝ) : x ∈ rimD ℝ ↔ coords x = 0 ∨ coords x = 1 := by
  change |x.val| = 1 ↔ _; rw [abs_eq (by norm_num : 0 ≤ (1 : ℝ))]; constructor
  · rintro (u | u)
    · right; apply Subtype.ext; rw [coords_v, u]; norm_num
    · left; apply Subtype.ext; rw [coords_v, u]; norm_num
  · rintro (u | u) <;> have v := congrArg Subtype.val u <;> rw [coords_v] at v
    · right; change (x.val + 1) / 2 = 0 at v; linarith
    · left; change (x.val + 1) / 2 = 1 at v; linarith

private lemma zero_one (x : rimD ℝ) : coords x.val = 0 ∨ coords x.val = 1 :=
  (coords_rim _).mp x.property

private instance finiteRim : Finite (rimD ℝ) :=
  Finite.of_injective (fun x : rimD ℝ ↦ decide (coords x.val = 0))
    (by
      intro x y h; rcases zero_one x with a | a <;> rcases zero_one y with b | b
      · exact Subtype.ext (coords.injective (a.trans b.symm))
      · simp [a, b] at h
      · simp [a, b] at h
      · exact Subtype.ext (coords.injective (a.trans b.symm)))

private abbrev block {L C : Type} : L ⊕ C → Type
  | .inl _ => ballD ℂ
  | .inr _ => ballD ℝ

private instance bTopology {L C : Type} (k : L ⊕ C) : TopologicalSpace (block k) := by
  cases k <;> exact inferInstanceAs (TopologicalSpace (ballD _))

private def rim {L C : Type} : ∀ k : L ⊕ C, Set (block k)
  | .inl _ => rimD ℂ
  | .inr _ => rimD ℝ

private lemma extendBlock {L C : Type} (k : L ⊕ C) :
    (rim k).HasHomotopyExtensionProperty.{0, 0} := by
  cases k
  · exact Metric.UnitBallCylinder.sphere_hasHomotopyExtensionProperty ℂ
  · exact Metric.UnitBallCylinder.sphere_hasHomotopyExtensionProperty ℝ

private def endpoints {B : Type} [TopologicalSpace B] (x y : B) : C(rimD ℝ, B) :=
  ⟨fun p ↦ if coords p.val = 0 then x else y, continuous_of_discreteTopology⟩

private abbrev Chord {L J : Type} (E T : Set (L × J)) :=
  ↥(E \ T)

section Shapes
variable {L J : Type} (E T : Set (L × J))

private def attaching : ∀ k : L ⊕ Chord E T, C(rim k, SegmentGraph.carrier T)
  | .inl i => ContinuousMap.const _ (SegmentGraph.vertex T (.inl i))
  | .inr e =>
    endpoints (SegmentGraph.vertex T (.inl e.val.1))
      (SegmentGraph.vertex T (.inr e.val.2))

-- Keep the tree as core. A sheet is attached by the whole rim of a two-disk;
-- a chord by the two ends of a one-disk.
private abbrev Flat :=
  Box block rim (attaching E T)

private abbrev rootMap :=
  core block rim (attaching E T)

private abbrev tileMap :=
  tile block rim (attaching E T)

variable (p : S)

private def flatSheet (i : L) : C(S, Flat E T) :=
  readDisk rk2 p (tileMap E T (.inl i)) (rootMap E T (SegmentGraph.vertex T (.inl i)))
    (identify block rim (attaching E T) (.inl i))

private lemma sheetPole (i : L) :
    flatSheet E T p i p = rootMap E T (SegmentGraph.vertex T (.inl i)) :=
  read_pole ..

private lemma sheetDisk (i : L) (x : ballD ℂ) :
    flatSheet E T p i (fold rk2 p x) = tileMap E T (.inl i) x :=
  read_fold ..

private def flatCord (e : Chord E T) : C(I, Flat E T) :=
  (tileMap E T (.inr e)).comp ⟨coords.symm, coords.symm.continuous⟩

private lemma cordEnds (e : Chord E T) :
    (flatCord E T e 0 = rootMap E T (SegmentGraph.vertex T (.inl e.val.1))) ∧
      flatCord E T e 1 = rootMap E T (SegmentGraph.vertex T (.inr e.val.2)) := by
  have ed (t : I) (v : t = 0 ∨ t = 1) :
    flatCord E T e t =
      rootMap E T
        (if t = 0 then SegmentGraph.vertex T (.inl e.val.1)
        else SegmentGraph.vertex T (.inr e.val.2)) := by
    let x : rimD ℝ := ⟨coords.symm t, (coords_rim _).mpr (by simpa using v)⟩
    have u := identify block rim (attaching E T) (.inr e) x
    change
      flatCord E T e t = rootMap E T (if coords (coords.symm t) = 0 then _ else _) at u
    simpa only [coords.apply_symm_apply] using u
  constructor
  · simpa using ed 0 (.inl rfl)
  · simpa using ed 1 (.inr rfl)

end Shapes

section Wedge
variable (L C : Type)

/-- A bouquet of spheres and circles: a two-sphere for each element of `L` and a circle for each
element of `C`, all joined at a single point, `joint`. -/
def bouquet : TopCat :=
  Box (@block L C) rim (fixedAt block rim)

/-- The common point of the bouquet. -/
def joint : bouquet L C :=
  core (@block L C) rim _ ()

variable {L C}

private def branchDisk (k : L ⊕ C) : C(block k, bouquet L C) :=
  tile _ _ _ k

private lemma pin (k : L ⊕ C) (x : rim k) : branchDisk k x.val = joint L C :=
  identify _ _ _ k x

variable (p : S)

/-- The map of the round two-sphere onto the sphere of `i` in the bouquet, sending `p` to the
joint. -/
def sphereArm (i : L) : C(S, bouquet L C) :=
  readDisk rk2 p (branchDisk (.inl i)) (joint L C) (pin (.inl i))

/-- The map of the unit circle onto the circle of `e` in the bouquet, sending $1$ to the joint. -/
def circleArm (e : C) : C(Circle, bouquet L C) :=
  readDisk rk1 (1 : Circle) (branchDisk (.inr e)) (joint L C) (pin (.inr e))

lemma sphere_joint (i : L) : sphereArm (C := C) p i p = joint L C :=
  read_pole ..

lemma circle_joint (e : C) : circleArm (L := L) e 1 = joint L C :=
  read_pole ..

private lemma sphere_disk (i : L) (x : ballD ℂ) :
    sphereArm (C := C) p i (fold rk2 p x) = branchDisk (.inl i) x :=
  read_fold ..

private lemma circle_disk (e : C) (x : ballD ℝ) :
    circleArm (L := L) e (fold rk1 (1 : Circle) x) = branchDisk (.inr e) x :=
  read_fold ..

lemma bouquet_cover (y : bouquet L C) :
    y = joint L C ∨ (∃ i x, sphereArm p i x = y) ∨ ∃ e x, circleArm e x = y := by
  rcases box_cases block rim (fixedAt _ _) y with ⟨⟨⟩, rfl⟩ | ⟨i | e, x, rfl⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨i, _, sphere_disk p i x⟩)
  · exact .inr (.inr ⟨e, _, circle_disk e x⟩)

/-- **Maps out of a bouquet of spheres and circles are determined by their arms.**

Choose a point of the round two-sphere. Give each sheet label a map from the sphere and each
circle label a map from the circle. If they all send their chosen points (the sphere point and
the circle identity) to a specified target point, there is a unique continuous map on the
bouquet with these restrictions and this value at the joint. Empty label sets are allowed.

Source: Derived toward A. Hatcher, [Algebraic
Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, Chapter 0, Exercise 21, printed p. 19. -/
lemma bouquet_maps {Z : Type} [TopologicalSpace Z] (z : Z) (a : L → C(S, Z))
    (b : C → C(Circle, Z)) (ha : ∀ i, a i p = z) (hb : ∀ e, b e 1 = z) :
    ∃! f : C(bouquet L C, Z),
      f (joint L C) = z ∧
        (∀ i x, f (sphereArm p i x) = a i x) ∧ ∀ e x, f (circleArm e x) = b e x := by
  let s : ∀ k : L ⊕ C, C(block k, Z)
    | .inl i => (a i).comp (fold rk2 p)
    | .inr e => (b e).comp (fold rk1 (1 : Circle))
  let c := ContinuousMap.const Unit z
  have w (k : L ⊕ C) (x : rim k) : c (fixedAt block rim k x) = s k x.val := by
    cases k with
    | inl i =>
      change z = a i (fold rk2 p x.val)
      rw [(fold_eq rk2 p x.val).mpr x.property, ha]
    | inr e =>
      change z = b e (fold rk1 (1 : Circle) x.val)
      rw [(fold_eq rk1 (1 : Circle) x.val).mpr x.property, hb]
  let G := desc block rim (fixedAt block rim) c s w
  have hz : G (joint L C) = z := desc_core ..
  have hs (i : L) (x : S) : G (sphereArm p i x) = a i x := by
    obtain ⟨d, rfl⟩ := fold_onto rk2 p x; rw [sphere_disk]
    exact desc_tile _ _ _ _ _ w (.inl i) d
  have hc (e : C) (x : Circle) : G (circleArm e x) = b e x := by
    obtain ⟨d, rfl⟩ := fold_onto rk1 (1 : Circle) x; rw [circle_disk]
    exact desc_tile _ _ _ _ _ w (.inr e) d
  refine ⟨G, ⟨hz, hs, hc⟩, ?_⟩; intro f H; apply ContinuousMap.ext; intro y
  rcases bouquet_cover p y with rfl | ⟨i, x, rfl⟩ | ⟨e, x, rfl⟩
  · exact H.1.trans hz.symm
  · exact (H.2.1 i x).trans (hs i x).symm
  · exact (H.2.2 e x).trans (hc e x).symm

end Wedge
section Present
variable {L J : Type} [Finite L] [Finite J] {E T : Set (L × J)} (sub : T ⊆ E) (p : S)

private def flatEdge (e : E) : C(I, Flat E T) := by
  classical
    exact
    if h : e.val ∈ T then (rootMap E T).comp (SegmentGraph.segment T ⟨e.val, h⟩)
    else flatCord E T ⟨e.val, e.property, h⟩

omit [Finite L] [Finite J] in
private lemma flatEnds (e : E) :
    flatEdge (T := T) e 0 = flatSheet E T p e.val.1 p ∧
      flatEdge (T := T) e 1 = rootMap E T (SegmentGraph.vertex T (.inr e.val.2)) := by
  rw [sheetPole]; unfold flatEdge; split_ifs with h
  · exact
      ⟨congrArg (rootMap E T) (SegmentGraph.ends T ⟨e.val, h⟩).1,
        congrArg (rootMap E T) (SegmentGraph.ends T ⟨e.val, h⟩).2⟩
  · exact cordEnds E T _

include sub in
private lemma flatCover (y : Flat E T) :
    (∃ i x, flatSheet E T p i x = y) ∨
      (∃ j, rootMap E T (SegmentGraph.vertex T (.inr j)) = y) ∨
        ∃ e t, flatEdge e t = y := by
  classical
  rcases box_cases _ _ _ y with ⟨b, rfl⟩ | ⟨i | e, x, rfl⟩
  · rcases SegmentGraph.covers T b with ⟨i | j, rfl⟩ | ⟨e, t, rfl⟩
    · exact .inl ⟨i, p, sheetPole E T p i⟩
    · exact .inr (.inl ⟨j, rfl⟩)
    · exact .inr (.inr ⟨⟨e.val, sub e.property⟩, t, by simp [flatEdge, e.property]⟩)
  · exact .inl ⟨i, _, sheetDisk E T p i x⟩
  · exact
      .inr
        (.inr
          ⟨⟨e.val, e.property.1⟩, coords x, by simp [flatEdge, e.property.2, flatCord]⟩)

include sub in
private lemma flatPaste {Z : Type} [TopologicalSpace Z] (a : L → C(S, Z)) (j : J → Z)
    (g : E → C(I, Z)) (h : ∀ e, g e 0 = a e.val.1 p ∧ g e 1 = j e.val.2) :
    ∃ f : C(Flat E T, Z),
      (∀ i x, f (flatSheet E T p i x) = a i x) ∧
        (∀ v, f (rootMap E T (SegmentGraph.vertex T (.inr v))) = j v) ∧
          ∀ e t, f (flatEdge e t) = g e t := by
  classical
  let v : L ⊕ J → Z := Sum.elim (fun i ↦ a i p) j
  let onT (e : T) := g ⟨e.val, sub e.property⟩
  obtain ⟨b, bv, be⟩ := SegmentGraph.glue T v onT (fun e ↦ h ⟨e.val, sub e.property⟩)
  let f : ∀ k : L ⊕ Chord E T, C(block k, Z)
    | .inl i => (a i).comp (fold rk2 p)
    | .inr e => (g ⟨e.val, e.property.1⟩).comp ⟨coords, coords.continuous⟩
  have w (k : L ⊕ Chord E T) (x : rim k) : b (attaching E T k x) = f k x.val := by
    cases k with
    | inl i =>
      change b (SegmentGraph.vertex T (.inl i)) = a i (fold rk2 p x.val)
      rw [(fold_eq rk2 p x.val).mpr x.property]; exact bv _
    | inr e =>
      change b (if coords x.val = 0 then _ else _) = g _ (coords x.val)
      rcases zero_one x with u | u
      · rw [u, ite_eq_left rfl]; exact (bv _).trans (h ⟨e.val, e.property.1⟩).1.symm
      · rw [u, ite_eq_right one_ne_zero]
        exact (bv _).trans (h ⟨e.val, e.property.1⟩).2.symm
  let H := desc block rim (attaching E T) b f w
  have base (z : SegmentGraph.carrier T) : H (rootMap E T z) = b z := desc_core ..
  refine ⟨H, ?_, fun v ↦ (base _).trans (bv (.inr v)), ?_⟩
  · intro i x; obtain ⟨d, rfl⟩ := fold_onto rk2 p x; rw [sheetDisk]
    exact desc_tile _ _ _ _ _ w (.inl i) d
  · intro e t; unfold flatEdge; split_ifs with ht
    · exact (base _).trans (be ⟨e.val, ht⟩ t)
    · have u := desc_tile _ _ _ _ _ w (.inr ⟨e.val, e.property, ht⟩) (coords.symm t)
      change H (flatCord E T _ t) = g e (coords (coords.symm t)) at u; simpa using u

private def flatModel (sub : T ⊆ E) : Presentation E (fun _ ↦ p) (Flat E T) where
  sheet := flatSheet E T p
  hub v := rootMap E T (SegmentGraph.vertex T (.inr v))
  edge := flatEdge
  ends := flatEnds p
  cover := flatCover sub p
  paste _ _ a j g h := flatPaste sub p a j g h

end Present

open ContinuousMap
/-- A loop around the unit circle: a continuous surjection from the unit interval that identifies
only the two endpoints, both sent to $1$. -/
def turn : C(I, Circle) :=
  (fold rk1 (1 : Circle)).comp ⟨coords.symm, coords.symm.continuous⟩

lemma turn_pole (s : I) : turn s = 1 ↔ s = 0 ∨ s = 1 := by
  change fold rk1 (1 : Circle) (coords.symm s) = 1 ↔ _
  exact
    (fold_eq rk1 (1 : Circle) (coords.symm s)).trans
      (by rw [coords_rim, coords.apply_symm_apply])

lemma turn_onto : Surjective turn :=
  (fold_onto rk1 (1 : Circle)).comp coords.symm.surjective

lemma turn_eq (s t : I) : turn s = turn t ↔ s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  constructor
  · intro h
    have rel : (diskBoundarySetoid ℝ).r (coords.symm s) (coords.symm t) :=
      Quotient.exact ((diskBoundaryQuotientSphere ℝ rk1 (1 : Circle)).injective h)
    rcases rel with u | ⟨u, v⟩
    · exact .inl (coords.symm.injective u)
    · exact
      .inr
        ⟨(turn_pole _).mp ((fold_eq rk1 (1 : Circle) _).mpr u),
          (turn_pole _).mp ((fold_eq rk1 (1 : Circle) _).mpr v)⟩
  · rintro (rfl | ⟨u, v⟩)
    · rfl
    · exact ((turn_pole _).mpr u).trans ((turn_pole _).mpr v).symm

section Split
variable {L J : Type} {E T : Set (L × J)}

/-- The loop in the bouquet attached to an incidence `e`: constant at the joint when `e` lies in
`T`, and once around the circle of `e` (via `circleArm` and `turn`) otherwise. -/
def residual (e : E) : Path (joint L ↥(E \ T)) (joint L ↥(E \ T)) := by
  classical
  by_cases ht : e.val ∈ T
  · exact Path.refl _
  · let c : ↥(E \ T) := ⟨e.val, e.property, ht⟩
    exact
      ⟨(circleArm (L := L) c).comp turn,
        (congrArg _ ((turn_pole _).mpr (.inl rfl))).trans (circle_joint _),
        (congrArg _ ((turn_pole _).mpr (.inr rfl))).trans (circle_joint _)⟩

lemma in_tree (e : E) (h : e.val ∈ T) (t : I) :
    residual (T := T) e t = joint L ↥(E \ T) := by
  classical simp only [residual, dite_eq_left h]; rfl

lemma off_tree (e : E) (h : e.val ∉ T) (t : I) :
    residual (T := T) e t =
      circleArm (L := L) (⟨e.val, e.property, h⟩ : ↥(E \ T)) (turn t) :=
  by classical simp [residual, h]

variable [Finite L] [Finite J] (sub : T ⊆ E) (tree : (SegmentGraph.graph T).IsTree)
  (p : S)

private abbrev shrink :=
  downMap block rim (attaching E T)

omit [Finite L] [Finite J] in
private lemma shrinkSheet (i : L) (x : S) :
    shrink (E := E) (T := T) (flatSheet E T p i x) = sphereArm p i x := by
  obtain ⟨d, rfl⟩ := fold_onto rk2 p x; rw [sheetDisk, sphere_disk]; exact down_cell ..

omit [Finite L] [Finite J] in
private lemma shrinkEdge (e : E) (t : I) :
    shrink (E := E) (T := T) (flatEdge e t) = residual (T := T) e t := by
  classical
  by_cases ht : e.val ∈ T
  · rw [in_tree _ ht]; simp only [flatEdge, dite_eq_left ht, ContinuousMap.comp_apply]
    exact down_core ..
  · rw [off_tree _ ht]; simp only [flatEdge, dite_eq_right ht]
    change
      shrink (tileMap E T (.inr _) (coords.symm t)) =
        circleArm _ (fold rk1 (1 : Circle) (coords.symm t))
    rw [circle_disk]; exact down_cell ..

include tree in
private lemma flatCollapse :
    ∃ f : Flat E T ≃ₕ bouquet L ↥(E \ T), ∀ x, f x = shrink x := by
  obtain ⟨r⟩ := tree.connected.nonempty; let z := SegmentGraph.vertex T r
  obtain ⟨h⟩ := SegmentGraph.rooted_contraction T tree r
  let _ : ContractibleSpace (SegmentGraph.carrier T) :=
    (contractible_iff_id_nullhomotopic _).mpr ⟨z, ⟨h.toHomotopy⟩⟩
  exact contractCore _ _ _ z extendBlock

variable {Y : Type} [TopologicalSpace Y] {m : E → S} (P : Presentation E m Y)

include sub tree in
/-- **Tree collapse records the marked path and the residual loop of each edge.**

Choose a spanning tree in a finite marked sphere–junction graph, a common pole on the parameter
sphere, and a path from each sphere-side incidence mark to that pole. The realization is
homotopy equivalent to a bouquet with one sphere per sheet and one circle per edge outside
the tree. The forward map preserves sheet coordinates and sends every hub to the joint. On
an interval it first traverses the chosen path on the sheet, then the residual loop: constant
for a tree edge, the parametrized circle for a chord.

Source: Derived toward A. Hatcher, [Algebraic
Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, Chapter 0, Exercise 21, printed p. 19. The tree
contraction and quotient step follow Proposition 1A.1 (proof), printed p. 84, and Proposition 0.17,
printed p. 15. -/
lemma collapse_along_paths (u : ∀ e, Path (m e) p) :
    ∃ f : Y ≃ₕ bouquet L ↥(E \ T),
      (∀ i x, f (P.sheet i x) = sphereArm p i x) ∧
        (∀ j, f (P.hub j) = joint L ↥(E \ T)) ∧
          ∀ e t,
            f (P.edge e t) =
              (((u e).map (sphereArm (C := ↥(E \ T)) p e.val.1).continuous).trans
                  ((residual (T := T) e).cast (sphere_joint p e.val.1) rfl))
                t := by
  let Q := flatModel p sub; obtain ⟨a, as, aj, ae⟩ := P.change_marks Q u
  obtain ⟨b, hb⟩ := flatCollapse (E := E) tree
  refine ⟨a.trans b, ?_, ?_, ?_⟩
  · intro i x; change b (a (P.sheet i x)) = _; rw [as, hb]; exact shrinkSheet p i x
  · intro j; change b (a (P.hub j)) = _; rw [aj, hb]; exact down_core ..
  · intro e t; change b (a (P.edge e t)) = _
    rw [ae, hb, Path.trans_apply, Path.trans_apply]; split_ifs
    · exact shrinkSheet p e.val.1 _
    · exact shrinkEdge e _

include sub tree in
lemma tree_splitting :
    ∃ f : Y ≃ₕ bouquet L ↥(E \ T),
      (∀ i x, f (P.sheet i x) = sphereArm p i x) ∧
        ∀ j, f (P.hub j) = joint L ↥(E \ T) := by
  let _ : PathConnectedSpace S :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank
          (by simp : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
        _ (by norm_num))
  obtain ⟨f, s, j, _⟩ :=
    collapse_along_paths sub tree p P (fun e ↦ PathConnectedSpace.somePath (m e) p)
  exact ⟨f, s, j⟩

end Split
variable {L J : Type} [Finite L] [Finite J] {E : Set (L × J)}

/-- **A connected finite marked graph of two-spheres splits as a bouquet.**

Let a finite connected bipartite graph have a sheet class and a junction class. Attach a
two-sphere at each sheet vertex and a point at each junction vertex, with one interval for
each incidence running from a marked point of its sphere to its junction. There exists a
spanning tree and a homotopy equivalence of this realization with the bouquet of one
two-sphere per sheet and one circle per incidence outside the tree. For any chosen pole the
equivalence preserves the sheet parametrizations and sends every junction to the bouquet point.

Source: Derived toward A. Hatcher, [Algebraic
Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, Chapter 0, Exercise 21, printed p. 19. This is
the graph-of-spaces splitting; turning a given union into such a presentation is a separate
assertion. -/
lemma connected_splitting {m : E → S} {Y : Type} [TopologicalSpace Y]
    (P : Presentation E m Y) (c : (SegmentGraph.graph E).Connected) (p : S) :
    ∃ T : Set (L × J),
      T ⊆ E ∧
        (SegmentGraph.graph T).IsTree ∧
          ∃ f : Y ≃ₕ bouquet L ↥(E \ T),
            (∀ i x, f (P.sheet i x) = sphereArm p i x) ∧
              ∀ j, f (P.hub j) = joint L ↥(E \ T) := by
  obtain ⟨T, h, t⟩ := SegmentGraph.exists_spanning c
  exact ⟨T, h, t, tree_splitting h t p P⟩

end MarkedSphereGraph

namespace MarkedSphereGraph
local notation "S" => Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1
section Inclusions
variable {L C : Type} (p : S)

lemma sphere_embedding (i : L) : IsEmbedding (sphereArm (C := C) p i) := by
  classical
  let a (k : L) : C(S, S) := if k = i then .id _ else .const _ p
  obtain ⟨g, h, _⟩ :=
    bouquet_maps (C := C) p p a (fun _ ↦ .const _ p)
      (fun k ↦ by by_cases eq : k = i <;> simp [a, eq]) (fun _ ↦ rfl)
  have inv : LeftInverse g (sphereArm p i) := fun x ↦ (h.2.1 i x).trans (by simp [a])
  exact inv.isEmbedding g.continuous (sphereArm p i).continuous

lemma circle_embedding (e : C) : IsEmbedding (circleArm (L := L) e) := by
  classical
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (zero_le_one : 0 ≤ (1 : ℝ))
  let p : S := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  let a (k : C) : C(Circle, Circle) := if k = e then .id _ else .const _ 1
  obtain ⟨g, h, _⟩ :=
    bouquet_maps (L := L) p (1 : Circle) (fun _ ↦ .const _ 1) a (fun _ ↦ rfl)
      (fun k ↦ by by_cases eq : k = e <;> simp [a, eq])
  have inv : LeftInverse g (circleArm e) := fun x ↦ (h.2.2 e x).trans (by simp [a])
  exact inv.isEmbedding g.continuous (circleArm e).continuous

end Inclusions

end MarkedSphereGraph
