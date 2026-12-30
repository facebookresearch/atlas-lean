/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.FiberwiseEquiv
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.HomotopyFiber

/-!
# Homotopy pullbacks of realized maps

A point of the homotopy pullback of two continuous maps with the same target consists of a point of
each source and a path in the target joining their images. Consider a map between two pairs of maps
of simplicial sets with a common target. If its three components realize to homotopy equivalences,
then the homotopy pullbacks of the realizations of the two pairs are homotopy equivalent, compatibly
up to homotopy with the maps to the realizations of the sources.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

namespace SSet.Internal

section OverEquiv

variable {K H L Z Z' : Type*} [TopologicalSpace K] [TopologicalSpace H] [TopologicalSpace L]
  [TopologicalSpace Z] [TopologicalSpace Z'] {k : C(K, Z)} {π : C(H, Z)} {l : C(L, Z)}

/-- The relation `OverEquiv` between spaces over `Z` is symmetric. -/
lemma overEquiv_symm (h : OverEquiv k π) : OverEquiv π k := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, (ContinuousMap.Homotopic.comp he.symm (.refl e.invFun)).trans ?_⟩
  rw [ContinuousMap.comp_assoc]
  simpa using ContinuousMap.Homotopic.comp (.refl π) e.right_inv

/-- The relation `OverEquiv` between spaces over `Z` is transitive. -/
lemma overEquiv_trans (h : OverEquiv k π) (h' : OverEquiv π l) : OverEquiv k l := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', (ContinuousMap.Homotopic.comp he' (.refl e.toFun)).trans he⟩

/-- Spaces over `Z` which are homotopy equivalent over `Z` up to homotopy are so over `Z'` after
composition with a map from `Z` to `Z'`. -/
lemma overEquiv_map (h : OverEquiv k π) (a : C(Z, Z')) : OverEquiv (a.comp k) (a.comp π) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, by rw [ContinuousMap.comp_assoc]; exact .comp (.refl a) he⟩

/-- Spaces over `Z` which become homotopy equivalent over `Z'` up to homotopy after composition with
a homotopy equivalence from `Z` to `Z'` are homotopy equivalent over `Z` up to homotopy. -/
private lemma overEquiv_of_map (a : ContinuousMap.HomotopyEquiv Z Z')
    (h : OverEquiv (a.toFun.comp k) (a.toFun.comp π)) : OverEquiv k π := by
  obtain ⟨e, he⟩ := h
  have cancel : ∀ g : C(K, Z), (a.invFun.comp (a.toFun.comp g)).Homotopic g := fun g => by
    simpa [ContinuousMap.comp_assoc] using
      ContinuousMap.Homotopic.comp a.left_inv (ContinuousMap.Homotopic.refl g)
  rw [ContinuousMap.comp_assoc] at he
  exact ⟨e, ((cancel _).symm.trans (.comp (.refl a.invFun) he)).trans (cancel _)⟩

end OverEquiv

/-- The homotopy pullback of the continuous maps `f : X ⟶ Z` and `g : Y ⟶ Z`, as the subspace of the
triples of a point `x` of `X`, a point `y` of `Y` and a path in `Z` from `f x` to `g y`. -/
abbrev pathPullback {X Y Z : TopCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :=
  {w : X × Y × C(unitInterval, Z) | w.2.2 0 = f w.1 ∧ w.2.2 1 = g w.2.1}

/-- The projection from the homotopy pullback of two continuous maps to the product of their
sources. -/
def pathPullbackPair {X Y Z : TopCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) : C(pathPullback f g, X × Y) :=
  ⟨fun w => (w.1.1, w.1.2.1), (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))⟩

/-- **Homotopy pullbacks along strong deformation retracts.** Let `a`, `b` and `c` be inclusions of
strong deformation retracts which form a map from the pair of maps `f` and `g` with a common target
to the pair of maps `f'` and `g'`. The homotopy pullback of `f` and `g` is homotopy equivalent to
that of `f'` and `g'`, by a homotopy equivalence given by `a` and `b` on the points of the
sources. -/
private theorem exists_homotopyEquiv_pathPullback {X Y Z X' Y' Z' : TopCat.{u}} {f : X ⟶ Z}
    {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    (hf : a ≫ f' = f ≫ c) (hg : b ≫ g' = g ≫ c) (ha : IsStrongRetract a) (hb : IsStrongRetract b)
    (hc : IsStrongRetract c) :
    ∃ E : ContinuousMap.HomotopyEquiv (pathPullback f g) (pathPullback f' g'),
      ∀ w, pathPullbackPair f' g' (E w) = (a w.1.1, b w.1.2.1) := by
  obtain ⟨r, D, hr, hD⟩ := ha
  obtain ⟨s, D', hs, hD'⟩ := hb
  obtain ⟨t, K, ht, hK⟩ := hc
  let S := pathPullback f g
  let T := pathPullback f' g'
  have hS : Continuous fun x : S => x.1 := continuous_subtype_val
  have hT : Continuous fun y : T => y.1 := continuous_subtype_val
  have hf' (x) : f' (a x) = c (f x) := ConcreteCategory.congr_hom hf x
  have hg' (x) : g' (b x) = c (g x) := ConcreteCategory.congr_hom hg x
  -- Moving the ends of the paths along the deformations of the sources.
  obtain ⟨L, L0, Ll, Lr⟩ := ContinuousMap.exists_pathEndpointLift (W := T)
    ⟨fun y => y.1.2.2, hT.snd.snd⟩
    ⟨fun p => f' (D (p.2, p.1.1.1)), f'.hom.continuous.comp (D.continuous.comp
      (continuous_snd.prodMk (hT.fst.comp continuous_fst)))⟩
    ⟨fun p => g' (D' (p.2, p.1.1.2.1)), g'.hom.continuous.comp (D'.continuous.comp
      (continuous_snd.prodMk (hT.snd.fst.comp continuous_fst)))⟩
    (fun y => by
      change f' (D (0, y.1.1)) = y.1.2.2 0
      rw [D.apply_zero]; exact y.2.1.symm)
    (fun y => by
      change g' (D' (0, y.1.2.1)) = y.1.2.2 1
      rw [D'.apply_zero]; exact y.2.2.symm)
  have Ll1 (y : T) : L (y, 1) 0 = c (f (r y.1.1)) := by
    rw [Ll]
    change f' (D (1, y.1.1)) = _
    rw [D.apply_one]; exact hf' _
  have Lr1 (y : T) : L (y, 1) 1 = c (g (s y.1.2.1)) := by
    rw [Lr]
    change g' (D' (1, y.1.2.1)) = _
    rw [D'.apply_one]; exact hg' _
  let post {V V' : TopCat.{u}} (h : V ⟶ V') : C(C(unitInterval, V), C(unitInterval, V')) :=
    ⟨fun γ => h.hom.comp γ, ContinuousMap.continuous_postcomp _⟩
  -- The two maps.
  have m₁ (x : S) : (a x.1.1, b x.1.2.1, post c x.1.2.2) ∈ pathPullback f' g' :=
    ⟨(congrArg c x.2.1).trans (hf' _).symm, (congrArg c x.2.2).trans (hg' _).symm⟩
  let fwd : C(S, T) := ⟨fun x => ⟨_, m₁ x⟩, Continuous.subtype_mk
    ((a.hom.continuous.comp hS.fst).prodMk ((b.hom.continuous.comp hS.snd.fst).prodMk
      ((post c).continuous.comp hS.snd.snd))) _⟩
  have m₂ (y : T) : (r y.1.1, s y.1.2.1, post t (L (y, 1))) ∈ pathPullback f g :=
    ⟨(congrArg t (Ll1 y)).trans (ht _), (congrArg t (Lr1 y)).trans (ht _)⟩
  have hL1 : Continuous fun y : T => L (y, 1) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  let bwd : C(T, S) := ⟨fun y => ⟨_, m₂ y⟩, Continuous.subtype_mk
    ((r.hom.continuous.comp hT.fst).prodMk ((s.hom.continuous.comp hT.snd.fst).prodMk
      ((post t).continuous.comp hL1))) _⟩
  -- The homotopies.
  have m₃ (τ : unitInterval) (x : S) :
      (x.1.1, x.1.2.1, post t (L (fwd x, τ))) ∈ pathPullback f g := by
    refine ⟨?_, ?_⟩
    · change t (L (fwd x, τ) 0) = f x.1.1
      rw [Ll]
      change t (f' (D (τ, a x.1.1))) = _
      rw [hD, hf', ht]
    · change t (L (fwd x, τ) 1) = g x.1.2.1
      rw [Lr]
      change t (g' (D' (τ, b x.1.2.1))) = _
      rw [hD', hg', ht]
  let H₁ : C(unitInterval × S, S) := ⟨fun p => ⟨_, m₃ p.1 p.2⟩, Continuous.subtype_mk
    ((hS.fst.comp continuous_snd).prodMk ((hS.snd.fst.comp continuous_snd).prodMk
      ((post t).continuous.comp (L.continuous.comp ((fwd.continuous.comp continuous_snd).prodMk
        continuous_fst))))) _⟩
  have G₁ : (ContinuousMap.id S).Homotopic (bwd.comp fwd) :=
    ⟨{ toContinuousMap := H₁
       map_zero_left := fun x => Subtype.ext (Prod.ext rfl (Prod.ext rfl
        ((congrArg (post t) (L0 (fwd x))).trans
          (ContinuousMap.ext fun τ => ht (x.1.2.2 τ)))))
       map_one_left := fun x => Subtype.ext (Prod.ext (hr x.1.1).symm
        (Prod.ext (hs x.1.2.1).symm rfl)) }⟩
  have m₄ (τ : unitInterval) (y : T) : (D (τ, y.1.1), D' (τ, y.1.2.1), L (y, τ)) ∈
      pathPullback f' g' := ⟨Ll _ _, Lr _ _⟩
  let H₂ : C(unitInterval × T, T) := ⟨fun p => ⟨_, m₄ p.1 p.2⟩, Continuous.subtype_mk
    ((D.continuous.comp (continuous_fst.prodMk (hT.fst.comp continuous_snd))).prodMk
      ((D'.continuous.comp (continuous_fst.prodMk (hT.snd.fst.comp continuous_snd))).prodMk
        (L.continuous.comp (continuous_snd.prodMk continuous_fst)))) _⟩
  let move : C(unitInterval × C(unitInterval, Z'), C(unitInterval, Z')) :=
    (⟨fun q => K (q.1.1, q.1.2 q.2), K.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (ContinuousEval.continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd)))⟩ : C((unitInterval × C(unitInterval, Z')) × unitInterval, Z')).curry
  have m₅ (τ : unitInterval) (y : T) :
      (a (r y.1.1), b (s y.1.2.1), move (τ, L (y, 1))) ∈ pathPullback f' g' := by
    refine ⟨?_, ?_⟩
    · change K (τ, L (y, 1) 0) = _
      rw [Ll1, hK]; exact (hf' _).symm
    · change K (τ, L (y, 1) 1) = _
      rw [Lr1, hK]; exact (hg' _).symm
  let H₃ : C(unitInterval × T, T) := ⟨fun p => ⟨_, m₅ p.1 p.2⟩, Continuous.subtype_mk
    ((a.hom.continuous.comp (r.hom.continuous.comp (hT.fst.comp continuous_snd))).prodMk
      ((b.hom.continuous.comp (s.hom.continuous.comp (hT.snd.fst.comp continuous_snd))).prodMk
        (move.continuous.comp (continuous_fst.prodMk (hL1.comp continuous_snd))))) _⟩
  have m₆ (y : T) : (a (r y.1.1), b (s y.1.2.1), L (y, 1)) ∈ pathPullback f' g' :=
    ⟨(Ll1 y).trans (hf' _).symm, (Lr1 y).trans (hg' _).symm⟩
  let mid : C(T, T) := ⟨fun y => ⟨_, m₆ y⟩, Continuous.subtype_mk
    ((a.hom.continuous.comp (r.hom.continuous.comp hT.fst)).prodMk
      ((b.hom.continuous.comp (s.hom.continuous.comp hT.snd.fst)).prodMk hL1)) _⟩
  have G₂ : (ContinuousMap.id T).Homotopic mid :=
    ⟨{ toContinuousMap := H₂
       map_zero_left := fun y => Subtype.ext (Prod.ext (D.apply_zero _)
        (Prod.ext (D'.apply_zero _) (L0 y)))
       map_one_left := fun y => Subtype.ext (Prod.ext (D.apply_one _)
        (Prod.ext (D'.apply_one _) rfl)) }⟩
  have G₃ : mid.Homotopic (fwd.comp bwd) :=
    ⟨{ toContinuousMap := H₃
       map_zero_left := fun y => Subtype.ext (Prod.ext rfl (Prod.ext rfl
        (ContinuousMap.ext fun τ => K.apply_zero _)))
       map_one_left := fun y => Subtype.ext (Prod.ext rfl (Prod.ext rfl
        (ContinuousMap.ext fun τ => K.apply_one _))) }⟩
  exact ⟨⟨fwd, bwd, G₁.symm, (G₂.trans G₃).symm⟩, fun x => rfl⟩

section Cofree

variable {M N : SSet.{u}}

/-- The map between the cofree simplicial sets of `M` and `N` given by a map from `M` to `N`. -/
private def cofreeMap (f : M ⟶ N) : cofree M ⟶ cofree N where
  app _ := ↾fun φ l α => (φ l α).map (f.app (.op (.mk l)))
  naturality _ _ _ := rfl

private lemma toCofree_cofreeMap (f : M ⟶ N) : toCofree M ≫ cofreeMap f = f ≫ toCofree N := by
  refine NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => ?_)
  funext l α
  exact congrArg some (NatTrans.naturality_apply f α.op x)

/-- The graph of a map to a simplicial set, in the product of this simplicial set with the cofree
simplicial set of the source. -/
private abbrev graph (f : M ⟶ N) : M ⟶ N ⊗ cofree M := lift f (toCofree M)

private lemma isStrongRetract_graph {f : M ⟶ N} (hf : RealizationEquiv f) :
    IsStrongRetract (toTop.map (graph f)) := by
  have : Mono (graph f) := by
    have : Mono (graph f ≫ snd N (cofree M)) := by rw [lift_snd]; infer_instance
    exact mono_of_mono (graph f) (snd N (cofree M))
  exact isStrongRetract_of_llp ((realizationEquiv_fst_cofree N M).of_comp_right
    (by rw [lift_fst]; exact hf)).llp

private lemma isStrongRetract_cofreeSection (N M : SSet.{u}) :
    IsStrongRetract (toTop.map (cofreeSection N M)) :=
  isStrongRetract_of_llp (llp_of_anodyne (anodyne_cofreeSection N M))

end Cofree

/-- **Homotopy invariance of the homotopy pullback.** Let `a`, `b` and `c` be maps of simplicial
sets which realize to homotopy equivalences and form a map from the pair of maps `q'` and `g'` with
a common target to the pair of maps `q` and `g`. The homotopy pullback of the realizations of `q'`
and `g'` is homotopy equivalent to that of the realizations of `q` and `g`, by a homotopy
equivalence which is compatible up to homotopy with the maps to the product of the realizations of
the sources of `q` and `g`. -/
theorem overEquiv_pathPullback {F A B F' A' B' : SSet.{u}} {q : F ⟶ B} {g : A ⟶ B} {q' : F' ⟶ B'}
    {g' : A' ⟶ B'} {a : F' ⟶ F} {b : A' ⟶ A} {c : B' ⟶ B} (hq : a ≫ q = q' ≫ c)
    (hg : b ≫ g = g' ≫ c) (ha : RealizationEquiv a) (hb : RealizationEquiv b)
    (hc : RealizationEquiv c) :
    OverEquiv (((toTop.map a).hom.prodMap (toTop.map b).hom).comp
        (pathPullbackPair (toTop.map q') (toTop.map g')))
      (pathPullbackPair (toTop.map q) (toTop.map g)) := by
  have w₁ {X Y X' Y' : SSet.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {x : X' ⟶ X} {y : Y' ⟶ Y}
      (h : x ≫ f = f' ≫ y) :
      toTop.map (graph x) ≫ toTop.map (f ⊗ₘ cofreeMap f') =
        toTop.map f' ≫ toTop.map (graph y) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [graph, graph, lift_map, h, toCofree_cofreeMap, comp_lift]
  have w₂ {X Y X' Y' : SSet.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y') :
      toTop.map (cofreeSection X X') ≫ toTop.map (f ⊗ₘ cofreeMap f') =
        toTop.map f ≫ toTop.map (cofreeSection Y Y') := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  obtain ⟨E₁, h₁⟩ := exists_homotopyEquiv_pathPullback (w₁ hq) (w₁ hg)
    (isStrongRetract_graph ha) (isStrongRetract_graph hb) (isStrongRetract_graph hc)
  obtain ⟨E₂, h₂⟩ := exists_homotopyEquiv_pathPullback (w₂ q q') (w₂ g g')
    (isStrongRetract_cofreeSection F F') (isStrongRetract_cofreeSection A A')
    (isStrongRetract_cofreeSection B B')
  let ρ := (toTop.map (fst F (cofree F'))).hom.prodMap (toTop.map (fst A (cofree A'))).hom
  have e₁ : OverEquiv (((toTop.map a).hom.prodMap (toTop.map b).hom).comp
      (pathPullbackPair (toTop.map q') (toTop.map g')))
      (ρ.comp (pathPullbackPair (toTop.map (q ⊗ₘ cofreeMap q'))
        (toTop.map (g ⊗ₘ cofreeMap g')))) := by
    refine .of_eq E₁ (ContinuousMap.ext fun w => (congrArg ρ (h₁ w)).trans (Prod.ext ?_ ?_))
    · change toTop.map (fst _ _) (toTop.map (graph a) w.1.1) = _
      rw [← toTop.map_comp_apply, lift_fst]; rfl
    · change toTop.map (fst _ _) (toTop.map (graph b) w.1.2.1) = _
      rw [← toTop.map_comp_apply, lift_fst]; rfl
  have e₂ : OverEquiv (pathPullbackPair (toTop.map q) (toTop.map g))
      (ρ.comp (pathPullbackPair (toTop.map (q ⊗ₘ cofreeMap q'))
        (toTop.map (g ⊗ₘ cofreeMap g')))) := by
    refine .of_eq E₂ (ContinuousMap.ext fun w => (congrArg ρ (h₂ w)).trans (Prod.ext ?_ ?_))
    · change toTop.map (fst _ _) (toTop.map (cofreeSection _ _) w.1.1) = w.1.1
      rw [← toTop.map_comp_apply, cofreeSection, lift_fst, CategoryTheory.Functor.map_id]; rfl
    · change toTop.map (fst _ _) (toTop.map (cofreeSection _ _) w.1.2.1) = w.1.2.1
      rw [← toTop.map_comp_apply, cofreeSection, lift_fst, CategoryTheory.Functor.map_id]; rfl
  exact overEquiv_trans e₁ (overEquiv_symm e₂)

/-- Let `a : F' ⟶ F` be a map of simplicial sets which realizes to a homotopy equivalence, and let
`q : F ⟶ B` and `g : A ⟶ B` be maps of simplicial sets. A space with maps to the realizations of
`F'` and `A` is homotopy equivalent, over the product of these realizations up to homotopy, to the
homotopy pullback of the realizations of `a ≫ q` and `g` if it is so to that of the realizations of
`q` and `g` after composition with `a`. -/
theorem overEquiv_of_left {F F' A B : SSet.{u}} {q : F ⟶ B} {q' : F' ⟶ B} {a : F' ⟶ F}
    (ha : RealizationEquiv a) (h : a ≫ q = q') {g : A ⟶ B} {K : Type*} [TopologicalSpace K]
    {k₁ : C(K, toTop.obj F')} {k₂ : C(K, toTop.obj A)}
    (hk : OverEquiv (((toTop.map a).hom.comp k₁).prodMk k₂)
      (pathPullbackPair (toTop.map q) (toTop.map g))) :
    OverEquiv (k₁.prodMk k₂) (pathPullbackPair (toTop.map q') (toTop.map g)) := by
  have e := overEquiv_pathPullback (q := q) (g := g) (q' := q') (g' := g) (a := a) (b := 𝟙 A)
    (c := 𝟙 B) (by rw [h, Category.comp_id]) (by rw [Category.id_comp, Category.comp_id]) ha
    (.of_isIso _) (.of_isIso _)
  obtain ⟨E, hE⟩ := ha
  have hE' : (E.prodCongr (.refl _)).toFun =
      (toTop.map a).hom.prodMap (toTop.map (𝟙 A)).hom := by
    rw [CategoryTheory.Functor.map_id]
    exact ContinuousMap.ext fun z => Prod.ext (DFunLike.congr_fun hE z.1) rfl
  have hk' : (E.prodCongr (.refl _)).toFun.comp (k₁.prodMk k₂) =
      ((toTop.map a).hom.comp k₁).prodMk k₂ :=
    ContinuousMap.ext fun z => Prod.ext (DFunLike.congr_fun hE (k₁ z)) rfl
  refine overEquiv_of_map (E.prodCongr (.refl _)) ?_
  rw [hk', hE']
  exact overEquiv_trans hk (overEquiv_symm e)

end SSet.Internal
