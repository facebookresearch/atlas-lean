/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Deformation
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Points
public import MathlibExt.Topology.Homotopy.MappingPathFibration

/-!
# Homotopy fibres of realized maps

For a map `p` of simplicial sets and a vertex `y` of the target, `FiberComparison p y` says that the
realization of the fibre of `p` over `y` is homotopy equivalent, over the realization of the source
up to homotopy, to the homotopy fibre of the realized map. This property is invariant under the
change of `y` along an edge, for realization fibrations, and under suitable changes of `p`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

namespace SSet

open BasePullback Realization modelCategoryQuillen

/-- The homotopy fibre of a continuous map `f` over the point `w`, as the subspace of the pairs of a
point of the source and a path in the target from its image to `w`. -/
abbrev pathFiber {Z W : TopCat.{u}} (f : Z ⟶ W) (w : W) :=
  {z : Z × C(unitInterval, W) | z.2 0 = f z.1 ∧ z.2 1 = w}

open scoped Simplicial

/-- The projection from the homotopy fibre of a continuous map to its source. -/
def pathFiberFst {Z W : TopCat.{u}} (f : Z ⟶ W) (w : W) : C(pathFiber f w, Z) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The point of the realization of a simplicial set given by a vertex. -/
abbrev realizedVertex {Y : SSet.{u}} (y : Y.obj (.op (.mk 0))) : toTop.obj Y :=
  TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app Y).app (.op (.mk 0)) y)

/-- Let `a : Z ⟶ Z'` be the inclusion of a strong deformation retract and `f : Z' ⟶ W` a continuous
map. The homotopy fibre of `a ≫ f` is homotopy equivalent to that of `f`, by a homotopy equivalence
which is `a` on the points of the source. -/
theorem exists_homotopyEquiv_homotopyFiber_comp {Z Z' W : TopCat.{u}} (a : Z ⟶ Z') (f : Z' ⟶ W)
    (w : W) (ha : IsStrongRetract a) :
    ∃ E : ContinuousMap.HomotopyEquiv (pathFiber (a ≫ f) w) (pathFiber f w),
      ∀ x, pathFiberFst f w (E x) = a (pathFiberFst (a ≫ f) w x) := by
  obtain ⟨r, D, hr, hD⟩ := ha
  let T := pathFiber f w
  let path : C(T, C(unitInterval, W)) :=
    ⟨fun y => y.1.2, continuous_snd.comp continuous_subtype_val⟩
  let l : C(T × unitInterval, W) :=
    ⟨fun p => f (D (p.2, p.1.1.1)), f.hom.continuous.comp (D.continuous.comp
      (continuous_snd.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))))⟩
  obtain ⟨L, L0, Ll, Lr⟩ := ContinuousMap.exists_pathEndpointLift path l (.const _ w)
    (fun y => by
      change f (D (0, y.1.1)) = y.1.2 0
      rw [D.apply_zero]; exact y.2.1.symm)
    (fun y => y.2.2.symm)
  let fwd : C(pathFiber (a ≫ f) w, T) :=
    ⟨fun x => ⟨(a x.1.1, x.1.2), x.2⟩, ((a.hom.continuous.comp (continuous_fst.comp
      continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  have mb (y : T) : (r y.1.1, L (y, 1)) ∈ pathFiber (a ≫ f) w := by
    refine ⟨(Ll y 1).trans ?_, Lr y 1⟩
    change f (D (1, y.1.1)) = _
    rw [D.apply_one]; rfl
  let bwd : C(T, pathFiber (a ≫ f) w) :=
    ⟨fun y => ⟨(r y.1.1, L (y, 1)), mb y⟩, Continuous.subtype_mk
      ((r.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (L.continuous.comp (continuous_id.prodMk continuous_const))) _⟩
  have m1 (t : unitInterval) (x : pathFiber (a ≫ f) w) :
      (x.1.1, L (fwd x, t)) ∈ pathFiber (a ≫ f) w := by
    refine ⟨(Ll _ _).trans ?_, Lr _ _⟩
    change f (D (t, a x.1.1)) = _
    rw [hD]; rfl
  have m2 (t : unitInterval) (y : T) : (D (t, y.1.1), L (y, t)) ∈ pathFiber f w :=
    ⟨Ll _ _, Lr _ _⟩
  let H1 : C(unitInterval × pathFiber (a ≫ f) w, pathFiber (a ≫ f) w) :=
    ⟨fun q => ⟨(q.2.1.1, L (fwd q.2, q.1)), m1 q.1 q.2⟩, Continuous.subtype_mk
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        (L.continuous.comp ((fwd.continuous.comp continuous_snd).prodMk continuous_fst))) _⟩
  let H2 : C(unitInterval × pathFiber f w, pathFiber f w) :=
    ⟨fun q => ⟨(D (q.1, q.2.1.1), L (q.2, q.1)), m2 q.1 q.2⟩, Continuous.subtype_mk
      ((D.continuous.comp (continuous_fst.prodMk (continuous_fst.comp
        (continuous_subtype_val.comp continuous_snd)))).prodMk
          (L.continuous.comp (continuous_snd.prodMk continuous_fst))) _⟩
  have G1 : (ContinuousMap.id (pathFiber (a ≫ f) w)).Homotopic (bwd.comp fwd) :=
    ⟨{ toContinuousMap := H1
       map_zero_left := fun x => Subtype.ext (Prod.ext rfl (L0 (fwd x)))
       map_one_left := fun x => Subtype.ext (Prod.ext (hr x.1.1).symm rfl) }⟩
  have G2 : (ContinuousMap.id (pathFiber f w)).Homotopic (fwd.comp bwd) :=
    ⟨{ toContinuousMap := H2
       map_zero_left := fun y => Subtype.ext (Prod.ext (D.apply_zero _) (L0 y))
       map_one_left := fun y => Subtype.ext (Prod.ext (D.apply_one _) rfl) }⟩
  exact ⟨⟨fwd, bwd, G1.symm, G2.symm⟩, fun x => rfl⟩

/-- The inclusion of a strong deformation retract is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_isStrongRetract {Z Z' : TopCat.{u}} {a : Z ⟶ Z'}
    (ha : IsStrongRetract a) : ∃ e : ContinuousMap.HomotopyEquiv Z Z', e.toFun = a.hom := by
  obtain ⟨r, D, hr, -⟩ := ha
  exact ⟨⟨a.hom, r.hom, by
    rw [show r.hom.comp a.hom = .id Z from ContinuousMap.ext hr], ⟨D.symm⟩⟩, rfl⟩

/-- Enlarging the target to a space of which it is a strong deformation retract does not change the
homotopy fibre. -/
private theorem exists_homotopyEquiv_pathFiber_base {Z W W' : TopCat.{u}} (f : Z ⟶ W) (b : W ⟶ W')
    (w : W) (hb : IsStrongRetract b) :
    ∃ E : ContinuousMap.HomotopyEquiv (pathFiber f w) (pathFiber (f ≫ b) (b w)),
      ∀ x, pathFiberFst (f ≫ b) (b w) (E x) = pathFiberFst f w x := by
  obtain ⟨r, D, hr, hD⟩ := hb
  let post {V V' : TopCat.{u}} (g : V ⟶ V') : C(C(unitInterval, V), C(unitInterval, V')) :=
    ⟨fun γ => g.hom.comp γ, ContinuousMap.continuous_postcomp _⟩
  have m₁ (x : pathFiber f w) : (x.1.1, post b x.1.2) ∈ pathFiber (f ≫ b) (b w) :=
    ⟨congrArg b x.2.1, congrArg b x.2.2⟩
  have m₂ (x : pathFiber (f ≫ b) (b w)) : (x.1.1, post r x.1.2) ∈ pathFiber f w :=
    ⟨(congrArg r x.2.1).trans (hr _), (congrArg r x.2.2).trans (hr _)⟩
  let fwd : C(pathFiber f w, pathFiber (f ≫ b) (b w)) := ⟨fun x => ⟨_, m₁ x⟩, Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((post b).continuous.comp (continuous_snd.comp continuous_subtype_val))) _⟩
  let bwd : C(pathFiber (f ≫ b) (b w), pathFiber f w) := ⟨fun x => ⟨_, m₂ x⟩, Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((post r).continuous.comp (continuous_snd.comp continuous_subtype_val))) _⟩
  let move : C(unitInterval × C(unitInterval, W'), C(unitInterval, W')) :=
    (⟨fun q => D (q.1.1, q.1.2 q.2), D.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (ContinuousEval.continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd)))⟩ : C((unitInterval × C(unitInterval, W')) × unitInterval, W')).curry
  have m₃ (t : unitInterval) (x : pathFiber (f ≫ b) (b w)) :
      (x.1.1, move (t, x.1.2)) ∈ pathFiber (f ≫ b) (b w) := by
    refine ⟨?_, ?_⟩
    · change D (t, x.1.2 0) = _
      rw [x.2.1]; exact hD _ _
    · change D (t, x.1.2 1) = _
      rw [x.2.2]; exact hD _ _
  let H : C(unitInterval × pathFiber (f ≫ b) (b w), pathFiber (f ≫ b) (b w)) :=
    ⟨fun q => ⟨_, m₃ q.1 q.2⟩, Continuous.subtype_mk
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        (move.continuous.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))) _⟩
  have G₁ : bwd.comp fwd = .id _ := by
    ext1 x
    exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => hr (x.1.2 s)))
  have G₂ : (ContinuousMap.id (pathFiber (f ≫ b) (b w))).Homotopic (fwd.comp bwd) :=
    ⟨{ toContinuousMap := H
       map_zero_left := fun x => Subtype.ext (Prod.ext rfl
        (ContinuousMap.ext fun s => D.apply_zero (x.1.2 s)))
       map_one_left := fun x => Subtype.ext (Prod.ext rfl
        (ContinuousMap.ext fun s => D.apply_one (x.1.2 s))) }⟩
  exact ⟨⟨fwd, bwd, by rw [G₁], G₂.symm⟩, fun x => rfl⟩

/-- Points of the source with a path to a moving end point. -/
private abbrev movingFiber {Z W : TopCat.{u}} (f : Z ⟶ W) (ε : C(unitInterval, W)) :=
  {y : Z × C(unitInterval, W) × unitInterval // y.2.1 0 = f y.1 ∧ y.2.1 1 = ε y.2.2}

open unitInterval in
private lemma exists_homotopyEquiv_movingFiber {Z W : TopCat.{u}} (f : Z ⟶ W)
    (ε : C(unitInterval, W)) (c : unitInterval) :
    ∃ E : ContinuousMap.HomotopyEquiv (pathFiber f (ε c)) (movingFiber f ε),
      (∀ x, (E x).1.1 = x.1.1) ∧ ∀ y, (E.symm y).1.1 = y.1.1 := by
  let T := movingFiber f ε
  have hv : Continuous fun y : T => y.1 := continuous_subtype_val
  have hw : Continuous fun x : pathFiber f (ε c) => x.1 := continuous_subtype_val
  let path : C(T, C(unitInterval, W)) := ⟨fun y => y.1.2.1, hv.snd.fst⟩
  let slide : C(T × unitInterval, unitInterval) :=
    ⟨fun p => Set.Icc.convexComb p.1.1.2.2 c p.2, Set.Icc.continuous_convexComb_prod.comp
      ((hv.snd.snd.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))⟩
  let l : C(T × unitInterval, W) :=
    ⟨fun p => f p.1.1.1, f.hom.continuous.comp (hv.fst.comp continuous_fst)⟩
  have s0 (y : T) : slide (y, 0) = y.1.2.2 := by simp [slide]
  have s1 (y : T) : slide (y, 1) = c := by simp [slide]
  obtain ⟨L, L0, Ll, Lr⟩ := ContinuousMap.exists_pathEndpointLift path l (ε.comp slide)
    (fun y => y.2.1.symm) (fun y => by
      change ε (slide (y, 0)) = _
      rw [s0]; exact y.2.2.symm)
  have mJ (x : pathFiber f (ε c)) : x.1.2 0 = f x.1.1 ∧ x.1.2 1 = ε c := x.2
  let J : C(pathFiber f (ε c), T) := ⟨fun x => ⟨(x.1.1, x.1.2, c), mJ x⟩,
    Continuous.subtype_mk (hw.fst.prodMk (hw.snd.prodMk continuous_const)) _⟩
  have mR (y : T) : (y.1.1, L (y, 1)) ∈ pathFiber f (ε c) := by
    refine ⟨Ll y 1, (Lr y 1).trans ?_⟩
    change ε (slide (y, 1)) = _
    rw [s1]
  let R : C(T, pathFiber f (ε c)) := ⟨fun y => ⟨_, mR y⟩, Continuous.subtype_mk
    (hv.fst.prodMk
      (L.continuous.comp (continuous_id.prodMk continuous_const))) _⟩
  have m1 (t : unitInterval) (x : pathFiber f (ε c)) :
      (x.1.1, L (J x, t)) ∈ pathFiber f (ε c) := by
    refine ⟨Ll _ _, (Lr _ _).trans ?_⟩
    change ε (Set.Icc.convexComb c c t) = _
    simp
  have m2 (t : unitInterval) (y : T) :
      L (y, t) 0 = f y.1.1 ∧ L (y, t) 1 = ε (slide (y, t)) := ⟨Ll _ _, Lr _ _⟩
  let H1 : C(unitInterval × pathFiber f (ε c), pathFiber f (ε c)) :=
    ⟨fun q => ⟨_, m1 q.1 q.2⟩, Continuous.subtype_mk
      ((hw.fst.comp continuous_snd).prodMk
        (L.continuous.comp ((J.continuous.comp continuous_snd).prodMk continuous_fst))) _⟩
  let H2 : C(unitInterval × T, T) :=
    ⟨fun q => ⟨(q.2.1.1, L (q.2, q.1), slide (q.2, q.1)), m2 q.1 q.2⟩, Continuous.subtype_mk
      ((hv.fst.comp continuous_snd).prodMk
        ((L.continuous.comp (continuous_snd.prodMk continuous_fst)).prodMk
          (slide.continuous.comp (continuous_snd.prodMk continuous_fst)))) _⟩
  have G1 : (ContinuousMap.id (pathFiber f (ε c))).Homotopic (R.comp J) :=
    ⟨{ toContinuousMap := H1
       map_zero_left := fun x => Subtype.ext (Prod.ext rfl (L0 (J x)))
       map_one_left := fun x => rfl }⟩
  have G2 : (ContinuousMap.id T).Homotopic (J.comp R) :=
    ⟨{ toContinuousMap := H2
       map_zero_left := fun y => Subtype.ext (Prod.ext rfl (Prod.ext (L0 y) (s0 y)))
       map_one_left := fun y => Subtype.ext (Prod.ext rfl (Prod.ext rfl (s1 y))) }⟩
  exact ⟨⟨J, R, G1.symm, G2.symm⟩, fun x => rfl, fun y => rfl⟩

/-- Homotopy fibres over points joined by a path agree. -/
private theorem exists_homotopyEquiv_pathFiber_basepoint {Z W : TopCat.{u}} (f : Z ⟶ W)
    (ε : C(unitInterval, W)) :
    ∃ E : ContinuousMap.HomotopyEquiv (pathFiber f (ε 0)) (pathFiber f (ε 1)),
      ∀ x, pathFiberFst f _ (E x) = pathFiberFst f _ x := by
  obtain ⟨E₀, h₀, -⟩ := exists_homotopyEquiv_movingFiber f ε 0
  obtain ⟨E₁, -, h₁⟩ := exists_homotopyEquiv_movingFiber f ε 1
  exact ⟨E₀.trans E₁.symm, fun x => (h₁ _).trans (h₀ x)⟩

/-- Let `k : K → X`, `π : H → X`, `π' : H' → X'` and `φ : F → X'` be continuous maps, and let
`a : X → X'`, `c : K → F`, `b : F → H'` and `E : H → H'` be homotopy equivalences with
`a ∘ π = π' ∘ E`, `π' ∘ b` homotopic to `φ` and `φ ∘ c` homotopic to `a ∘ k`. There is a homotopy
equivalence `e : K → H` with `π ∘ e` homotopic to `k`. -/
theorem exists_homotopyEquiv_of_comparison {K X X' F H H' : Type*}
    [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace F]
    [TopologicalSpace H] [TopologicalSpace H']
    (k : C(K, X)) (a : ContinuousMap.HomotopyEquiv X X') (c : ContinuousMap.HomotopyEquiv K F)
    (b : ContinuousMap.HomotopyEquiv F H') (E : ContinuousMap.HomotopyEquiv H H')
    (π : C(H, X)) (π' : C(H', X')) (φ : C(F, X'))
    (hπ : a.toFun.comp π = π'.comp E.toFun)
    (hb : (π'.comp b.toFun).Homotopic φ) (hc : (φ.comp c.toFun).Homotopic (a.toFun.comp k)) :
    ∃ e : ContinuousMap.HomotopyEquiv K H, (π.comp e.toFun).Homotopic k := by
  refine ⟨(c.trans b).trans E.symm, ?_⟩
  have h1 : (a.toFun.comp (π.comp ((c.trans b).trans E.symm).toFun)).Homotopic
      (a.toFun.comp k) := by
    have e1 : a.toFun.comp (π.comp ((c.trans b).trans E.symm).toFun) =
        (π'.comp (E.toFun.comp E.invFun)).comp (b.toFun.comp c.toFun) := by
      rw [← ContinuousMap.comp_assoc, hπ]; rfl
    rw [e1]
    refine .trans (.comp (.comp (.refl π') E.right_inv) (.refl _)) ?_
    rw [ContinuousMap.comp_id, ← ContinuousMap.comp_assoc]
    exact .trans (.comp hb (.refl c.toFun)) hc
  have cancel : ∀ g : C(K, X), (a.invFun.comp (a.toFun.comp g)).Homotopic g := fun g => by
    simpa [ContinuousMap.comp_assoc] using
      ContinuousMap.Homotopic.comp a.left_inv (ContinuousMap.Homotopic.refl g)
  exact ((cancel _).symm.trans (.comp (.refl a.invFun) h1)).trans (cancel _)

/-- The spaces `K` and `H` over `Z` are homotopy equivalent over `Z` up to homotopy: there is a
homotopy equivalence from `K` to `H` whose composite with `π : H → Z` is homotopic to
`k : K → Z`. -/
def OverEquiv {K H Z : Type*} [TopologicalSpace K] [TopologicalSpace H] [TopologicalSpace Z]
    (k : C(K, Z)) (π : C(H, Z)) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv K H, (π.comp e.toFun).Homotopic k

namespace OverEquiv

variable {K H L Z Z' : Type*} [TopologicalSpace K] [TopologicalSpace H] [TopologicalSpace L]
  [TopologicalSpace Z] [TopologicalSpace Z'] {k : C(K, Z)} {π : C(H, Z)} {l : C(L, Z)}

private lemma symm (h : OverEquiv k π) : OverEquiv π k := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  refine (ContinuousMap.Homotopic.comp he.symm (.refl e.invFun)).trans ?_
  rw [ContinuousMap.comp_assoc]
  simpa using ContinuousMap.Homotopic.comp (.refl π) e.right_inv

private lemma trans (h : OverEquiv k π) (h' : OverEquiv π l) : OverEquiv k l := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', (ContinuousMap.Homotopic.comp he' (.refl e.toFun)).trans he⟩

private lemma map (h : OverEquiv k π) (a : C(Z, Z')) : OverEquiv (a.comp k) (a.comp π) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, by rw [ContinuousMap.comp_assoc]; exact .comp (.refl a) he⟩

private lemma of_map (a : ContinuousMap.HomotopyEquiv Z Z')
    (h : OverEquiv (a.toFun.comp k) (a.toFun.comp π)) : OverEquiv k π := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, ?_⟩
  have cancel : ∀ g : C(K, Z), (a.invFun.comp (a.toFun.comp g)).Homotopic g := fun g => by
    simpa [ContinuousMap.comp_assoc] using
      ContinuousMap.Homotopic.comp a.left_inv (ContinuousMap.Homotopic.refl g)
  rw [ContinuousMap.comp_assoc] at he
  exact ((cancel _).symm.trans (.comp (.refl a.invFun) he)).trans (cancel _)

/-- The spaces `K` and `H` over `Z` are homotopy equivalent over `Z` up to homotopy if the composite
of some homotopy equivalence from `K` to `H` with `π : H → Z` is equal to `k : K → Z`. -/
lemma of_eq (e : ContinuousMap.HomotopyEquiv K H) (h : π.comp e.toFun = k) : OverEquiv k π :=
  ⟨e, by rw [h]⟩

end OverEquiv

/-- The realization of the fibre of `p : X ⟶ Y` over the vertex `y` is homotopy equivalent to the
homotopy fibre of the realization of `p` over the corresponding point, by a homotopy equivalence
compatible up to homotopy with the maps to the realization of `X`. -/
def FiberComparison {X Y : SSet.{u}} (p : X ⟶ Y) (y : Y _⦋0⦌) : Prop :=
  OverEquiv (toTop.map (pullback.fst p (yonedaEquiv.symm y))).hom
    (pathFiberFst (toTop.map p) (realizedVertex y))

private lemma realizedVertex_map {Y Y' : SSet.{u}} (β : Y ⟶ Y') (y : Y _⦋0⦌) :
    toTop.map β (realizedVertex y) = realizedVertex (β.app _ y) := by
  have h : (sSetTopAdj.unit.app Y').app _ (β.app _ y) =
      (TopCat.toSSet.map (toTop.map β)).app _ ((sSetTopAdj.unit.app Y).app _ y) :=
    congr(($(sSetTopAdj.unit.naturality β)).app _ y)
  unfold realizedVertex
  rw [h]
  rfl

/-- The point of the realization given by a vertex is the only point of this simplex. -/
lemma realizedVertex_eq_point {Y : SSet.{u}} (y : Y _⦋0⦌) :
    realizedVertex y = point y default := rfl

/-- An edge of the base gives a path between the points of its ends. -/
private lemma exists_edgePath {Y : SSet.{u}} (e : Δ[1] ⟶ Y) : ∃ ε : C(unitInterval, toTop.obj Y),
    ε 0 = realizedVertex (e.app _ (stdSimplex.obj₀Equiv.symm 0)) ∧
    ε 1 = realizedVertex (e.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  have key (c : Fin 2) : point (yonedaEquiv e) (Convexity.StdSimplex.single c) =
      realizedVertex (e.app _ (stdSimplex.obj₀Equiv.symm c)) := by
    let θ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ c
    have h1 : e.app _ (stdSimplex.obj₀Equiv.symm c) = Y.map θ.op (yonedaEquiv e) := by
      rw [yonedaEquiv_naturality, yonedaEquiv_comp]
      congr 1
    rw [realizedVertex_eq_point, h1, point_map]
    congr 1
    rw [Subsingleton.elim (default : Convexity.StdSimplex ℝ (Fin 1))
      (Convexity.StdSimplex.single 0), Convexity.StdSimplex.map_single]
    rfl
  refine ⟨⟨fun t => point (yonedaEquiv e) (Convexity.StdSimplex.homeomorphI.symm t),
    (point _).continuous.comp Convexity.StdSimplex.homeomorphI.symm.continuous⟩, ?_, ?_⟩
  · rw [← key]
    exact congrArg (point (yonedaEquiv e)) Convexity.StdSimplex.homeomorphI_symm_zero
  · rw [← key]
    exact congrArg (point (yonedaEquiv e)) Convexity.StdSimplex.homeomorphI_symm_one

/-- **Change of the base vertex.** Let `q : X ⟶ Y` be a realization fibration and `e` an edge of `Y`
from `y₀` to `y₁`. The property `FiberComparison` holds for `q` and `y₀` if and only if it holds for
`q` and `y₁`. -/
theorem fiberComparison_iff_of_edge {X Y : SSet.{u}} (q : X ⟶ Y) (hq : IsRealizationFibration q)
    (e : Δ[1] ⟶ Y) {y₀ y₁ : Y _⦋0⦌}
    (h₀ : yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0) ≫ e = yonedaEquiv.symm y₀)
    (h₁ : yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1) ≫ e = yonedaEquiv.symm y₁) :
    FiberComparison q y₀ ↔ FiberComparison q y₁ := by
  have key (c : Fin 2) (y : Y _⦋0⦌)
      (h : yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm c) ≫ e = yonedaEquiv.symm y) :
      OverEquiv (toTop.map (pullback.fst q (yonedaEquiv.symm y))).hom
        (toTop.map (pullback.fst q e)).hom := by
    rw [← h]
    obtain ⟨a, ha⟩ := hq 1 e (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm c))
    refine .of_eq a ?_
    rw [ha, ← TopCat.hom_comp, ← Functor.map_comp, pullback.lift_fst, Category.comp_id]
  have hp : OverEquiv (pathFiberFst (toTop.map q) (realizedVertex y₀))
      (pathFiberFst (toTop.map q) (realizedVertex y₁)) := by
    rw [yonedaEquiv_symm_comp] at h₀ h₁
    obtain ⟨ε, ε₀, ε₁⟩ := exists_edgePath e
    obtain ⟨E, hE⟩ := exists_homotopyEquiv_pathFiber_basepoint (toTop.map q) ε
    have h : OverEquiv (pathFiberFst (toTop.map q) (ε 0)) (pathFiberFst (toTop.map q) (ε 1)) :=
      .of_eq E (ContinuousMap.ext hE)
    rwa [ε₀, ε₁, yonedaEquiv.symm.injective h₀, yonedaEquiv.symm.injective h₁] at h
  have hk := (key 0 y₀ h₀).trans (key 1 y₁ h₁).symm
  exact ⟨fun h => (hk.symm.trans h).trans hp, fun h => (hk.trans h).trans hp.symm⟩

/-- **Comparison of homotopy fibres along strong deformation retracts.** Let `α ≫ q = q' ≫ β` be a
commutative square of simplicial sets in which `α` and `β` have the left lifting property against
the singular simplicial maps of all Hurewicz fibrations, and let `y` be a vertex of the target of
`q'` such that the map induced on fibres over `y` realizes to a homotopy equivalence. The property
`FiberComparison` holds for `q'` and `y` if and only if it holds for `q` and the image of `y`. -/
theorem fiberComparison_iff_of_square {X Y X' Y' : SSet.{u}} {q' : X' ⟶ Y'} {q : X ⟶ Y}
    {α : X' ⟶ X} {β : Y' ⟶ Y} (w : α ≫ q = q' ≫ β) (hα : hurewiczSing.llp α)
    (hβ : hurewiczSing.llp β) (y : Y' _⦋0⦌)
    (hf : RealizationEquiv (pullback.map q' (yonedaEquiv.symm y) q (yonedaEquiv.symm (β.app _ y))
      α (𝟙 _) β w.symm (by simp))) :
    FiberComparison q' y ↔ FiberComparison q (β.app _ y) := by
  have hα' := isStrongRetract_of_llp hα
  obtain ⟨a, ha⟩ := exists_homotopyEquiv_of_isStrongRetract hα'
  obtain ⟨E₁, h₁⟩ := exists_homotopyEquiv_pathFiber_base (toTop.map q') (toTop.map β)
    (realizedVertex y) (isStrongRetract_of_llp hβ)
  obtain ⟨E₂, h₂⟩ := exists_homotopyEquiv_homotopyFiber_comp (toTop.map α) (toTop.map q)
    (realizedVertex (β.app _ y)) hα'
  obtain ⟨c, hc⟩ := hf
  have hk : OverEquiv (a.toFun.comp (toTop.map (pullback.fst q' (yonedaEquiv.symm y))).hom)
      (toTop.map (pullback.fst q (yonedaEquiv.symm (β.app _ y)))).hom := by
    refine .of_eq c ?_
    rw [hc, ha, ← TopCat.hom_comp, ← TopCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp,
      pullback.lift_fst]
  have hπ : OverEquiv (a.toFun.comp (pathFiberFst (toTop.map q') (realizedVertex y)))
      (pathFiberFst (toTop.map q) (realizedVertex (β.app _ y))) := by
    have A : OverEquiv (pathFiberFst (toTop.map q') (realizedVertex y))
        (pathFiberFst (toTop.map q' ≫ toTop.map β) (toTop.map β (realizedVertex y))) :=
      .of_eq E₁ (ContinuousMap.ext h₁)
    have B : OverEquiv ((toTop.map α).hom.comp (pathFiberFst (toTop.map α ≫ toTop.map q)
        (realizedVertex (β.app _ y)))) (pathFiberFst (toTop.map q) (realizedVertex (β.app _ y))) :=
      .of_eq E₂ (ContinuousMap.ext h₂)
    rw [← Functor.map_comp, ← w, Functor.map_comp, realizedVertex_map] at A
    rw [ha]
    exact (A.map _).trans B
  constructor
  · intro h
    exact (hk.symm.trans (h.map a.toFun)).trans hπ
  · intro h
    exact .of_map a ((hk.trans h).trans hπ.symm)

end SSet
