/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
public import MathlibExt.AlgebraicGeometry.DerivedPrestackEvaluation

/-!
# Kan complexes from sized homotopy limits

`sized_space_homotopy_limit_kan` extends horns in a limit by lifting constant
diagrams against the injectively fibrant replacement.
-/

@[expose] public section

open CategoryTheory Limits
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

universe u v w

section Helpers

open Convexity

variable {n : ℕ}

private abbrev Simplex (n : ℕ) := StdSimplex ℝ (Fin (n + 2))

-- Transfer the same amount from each vertex other than i to i.
private lemma projectToHorn (i : Fin (n + 2)) :
    ∃ p : C(Simplex n, Simplex n),
      (∀ x, ∃ j, j ≠ i ∧ (p x).weights j = 0) ∧
      ∀ x : Simplex n, ∀ j, j ≠ i → x.weights j = 0 → p x = x := by
  let s := Finset.univ.erase i
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, by simp [s, hj]⟩
  let m (x : Simplex n) := s.inf' hs (fun j => x.weights j)
  have hm (x : Simplex n) : 0 ≤ m x :=
    Finset.le_inf' hs (fun j => x.weights j) fun j _ => x.weights_nonneg j
  have hle (x : Simplex n) (j) (hj : j ≠ i) : m x ≤ x.weights j :=
    Finset.inf'_le (fun k => x.weights k) (by simp [s, hj] : j ∈ s)
  have cm : Continuous m :=
    Continuous.finset_inf'_apply (f := fun j (x : Simplex n) => x.weights j) hs
      (fun j _ => StdSimplex.continuous_weights_apply ℝ j)
  let w (x : Simplex n) (j : Fin (n + 2)) :=
    x.weights j - m x + if j = i then ((n + 2 : ℕ) : ℝ) * m x else 0
  have hw (x : Simplex n) : ∃ y : Simplex n, (⇑y.weights) = w x := by
    change w x ∈ Set.range (fun y : Simplex n => ⇑y.weights)
    rw [StdSimplex.range_toFun_comp_weights]
    refine ⟨Set.mem_iInter.mpr fun j => ?_, ?_⟩
    · change 0 ≤ w x j
      by_cases h : j = i
      · simp only [w, ite_eq_left h, Nat.cast_add, Nat.cast_ofNat]
        nlinarith [hm x, x.weights_nonneg j, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hm x)]
      · simpa [w, h] using sub_nonneg.mpr (hle x j h)
    · change ∑ j, w x j = 1
      simp [w, Finset.sum_add_distrib, Finset.sum_sub_distrib, StdSimplex.total_of_fintype]
  choose p hp using hw
  have he (x : Simplex n) (j) : (p x).weights j = w x j := congrFun (hp x) j
  have cp : Continuous p := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    refine continuous_pi fun j => ?_
    simp only [Function.comp_def, he, w]
    split <;> fun_prop
  refine ⟨⟨p, cp⟩, fun x => ?_, fun x j hj hx => ?_⟩
  · obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' hs (fun j => x.weights j)
    have hji := (Finset.mem_erase.mp hj).1
    refine ⟨j, hji, ?_⟩
    change (p x).weights j = 0
    simp [he, w, hji, m, h]
  · have hz := le_antisymm ((hle x j hj).trans_eq hx) (hm x)
    change p x = x
    ext k
    simp [he, w, hz]

private noncomputable def faceMap (i : Fin (n + 2)) (j : {j // j ≠ i}) :
    Δ[n + 1] ⟶ (Λ[n + 1, i] : SSet.{u}) :=
  SSet.stdSimplex.map (SimplexCategory.σ (Fin.predAbove 0 j.val)) ≫ SSet.horn.ι i j.val j.property

private lemma faceMap_face (i : Fin (n + 2)) (j : {j // j ≠ i}) :
    SSet.stdSimplex.δ j.val ≫ faceMap.{u} i j = SSet.horn.ι i j.val j.property := by
  have h : SimplexCategory.δ j.val ≫ SimplexCategory.σ (Fin.predAbove 0 j.val) = 𝟙 _ := by
    generalize j.val = k
    cases k using Fin.cases <;>
      simp only [Fin.predAbove_right_zero, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Fin.predAbove_zero_of_ne_zero, Fin.pred_succ]
    · exact SimplexCategory.δ_comp_σ_self (i := 0)
    · exact SimplexCategory.δ_comp_σ_succ
  change SSet.stdSimplex.map (SimplexCategory.δ j.val) ≫ _ = _
  rw [faceMap, ← Category.assoc, ← Functor.map_comp, h]
  exact (congrArg (· ≫ SSet.horn.ι i j.val j.property)
    (CategoryTheory.Functor.map_id SSet.stdSimplex ⦋n⦌)).trans (Category.id_comp _)

private noncomputable def faceValue (i : Fin (n + 2)) (j : {j // j ≠ i}) :
    C(Simplex n, SSet.toTop.obj (Λ[n + 1, i] : SSet.{u})) :=
  (SSet.toTop.map (faceMap i j)).hom.comp (⦋n + 1⦌.toTopHomeo.symm : C(_, _))

-- A point on two faces is represented on the simplex spanned by its support.
private lemma faceValue_eq (i : Fin (n + 2)) (j k : {j // j ≠ i}) (x : Simplex n)
    (hj : x.weights j.val = 0) (hk : x.weights k.val = 0) :
    faceValue.{u} i j x = faceValue i k x := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero x.support_weights_nonempty.card_pos.ne'
  let e := x.weights.support.orderEmbOfFin hd
  let f : ⦋d⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.mkHom e.toOrderHom
  have hr : Set.range f = (x.weights.support : Set (Fin (n + 2))) :=
    Finset.range_orderEmbOfFin _ hd
  obtain ⟨y, hy⟩ := (StdSimplex.mem_range_map_iff f x).2 (by
    rw [hr]
    simp)
  have h (l : {l // l ≠ i}) (hl : x.weights l.val = 0) :
      SSet.stdSimplex.map f ≫ faceMap.{u} i l ≫ Λ[n + 1, i].ι = SSet.stdSimplex.map f := by
    have hf := SimplexCategory.factor_δ_spec f l.val (by
      intro a ha
      have hm : l.val ∈ Set.range f := ⟨a, ha⟩
      simp [hr, hl] at hm)
    conv_lhs => rw [← hf, Functor.map_comp]
    rw [Category.assoc, ← Category.assoc (SSet.stdSimplex.map (SimplexCategory.δ l.val))]
    change _ ≫ (SSet.stdSimplex.δ l.val ≫ faceMap i l) ≫ _ = _
    rw [faceMap_face, SSet.horn.ι_ι]
    exact (SSet.stdSimplex.map_comp _ _).symm.trans (congrArg SSet.stdSimplex.map hf)
  have he : SSet.stdSimplex.map f ≫ faceMap.{u} i j = SSet.stdSimplex.map f ≫ faceMap i k := by
    rw [← cancel_mono Λ[n + 1, i].ι, Category.assoc, Category.assoc, h j hj, h k hk]
  change SSet.toTop.map (faceMap i j) (⦋n + 1⦌.toTopHomeo.symm x) =
    SSet.toTop.map (faceMap i k) (⦋n + 1⦌.toTopHomeo.symm x)
  rw [← hy, SimplexCategory.toTopHomeo_symm_naturality_apply]
  exact ConcreteCategory.congr_hom (by rw [← Functor.map_comp, ← Functor.map_comp, he] :
    SSet.toTop.map (SSet.stdSimplex.map f) ≫ SSet.toTop.map (faceMap i j) =
      SSet.toTop.map (SSet.stdSimplex.map f) ≫ SSet.toTop.map (faceMap i k)) _

private lemma hornRetraction (i : Fin (n + 2)) :
    ∃ r : SSet.toTop.obj Δ[n + 1] ⟶ SSet.toTop.obj (Λ[n + 1, i] : SSet.{u}),
      SSet.toTop.map Λ[n + 1, i].ι ≫ r = 𝟙 _ := by
  obtain ⟨p, hp, hfix⟩ := projectToHorn i
  choose j hj hz using hp
  let g (x : Simplex n) := faceValue.{u} i ⟨j x, hj x⟩ (p x)
  have hg (l : {l // l ≠ i}) (x : Simplex n) (h : (p x).weights l.val = 0) :
      g x = faceValue i l (p x) := faceValue_eq i _ l _ (hz x) h
  have cg : Continuous g := by
    let pieces (l : {l // l ≠ i}) := {x | (p x).weights l.val = 0}
    refine (locallyFinite_of_finite pieces).continuous ?_ ?_ ?_
    · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨⟨j x, hj x⟩, hz x⟩
    · exact fun l => isClosed_eq
        ((StdSimplex.continuous_weights_apply ℝ l.val).comp p.continuous) continuous_const
    · intro l
      exact ((faceValue i l).continuous.comp p.continuous).continuousOn.congr (hg l)
  let r : SSet.toTop.obj Δ[n + 1] ⟶ SSet.toTop.obj (Λ[n + 1, i] : SSet.{u}) :=
    TopCat.ofHom ((⟨g, cg⟩ : C(_, _)).comp ⟨_, ⦋n + 1⦌.toTopHomeo.continuous⟩)
  refine ⟨r, (sSetTopAdj.homEquiv _ _).injective (SSet.horn.hom_ext' ?_)⟩
  intro l hl
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left,
    ← Category.assoc, ← Functor.map_comp, SSet.horn.ι_ι, Category.comp_id]
  apply congrArg
  apply TopCat.ext
  intro x
  let y := SSet.toTop.map (SSet.stdSimplex.{u}.δ l) x
  have hy : (⦋n + 1⦌.toTopHomeo y).weights l = 0 := by
    apply (StdSimplex.mem_range_map_iff (SimplexCategory.δ l) _).mp
    · exact ⟨⦋n⦌.toTopHomeo x, (SimplexCategory.toTopHomeo_naturality_apply _ _).symm⟩
    · rintro ⟨a, ha⟩
      exact Fin.succAbove_ne l a ha
  change g (⦋n + 1⦌.toTopHomeo y) = _
  rw [hg ⟨l, hl⟩ _ (by rw [hfix _ l hl hy]; exact hy), hfix _ l hl hy]
  change SSet.toTop.map (faceMap i ⟨l, hl⟩) (⦋n + 1⦌.toTopHomeo.symm (⦋n + 1⦌.toTopHomeo y)) = _
  rw [Homeomorph.symm_apply_apply]
  exact ConcreteCategory.congr_hom (by
    rw [← Functor.map_comp]
    exact congrArg SSet.toTop.map (faceMap_face i ⟨l, hl⟩) :
    SSet.toTop.map (SSet.stdSimplex.δ l) ≫ SSet.toTop.map (faceMap i ⟨l, hl⟩) =
      SSet.toTop.map (SSet.horn.ι i l hl)) x

-- Straight-line interpolation in the simplex descends to any retract and
-- fixes the common basepoint on the entire boundary of the parameter cube.
private lemma loop_eq_of_retract {X : TopCat.{u}} (a : C(X, Simplex n))
    (b : C(Simplex n, X)) (h : Function.LeftInverse b a) (d : ℕ) (x : X)
    (f g : GenLoop (Fin d) X x) : loopClass d x f = loopClass d x g := by
  apply Quotient.sound
  change GenLoop.Homotopic f g
  refine ⟨⟨⟨⟨fun z => b (convexCombPair (R := ℝ) (unitInterval.symm z.1) z.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
    (a (f z.2)) (a (g z.2))), ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · apply b.continuous.comp
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    refine continuous_pi fun j => ?_
    simp only [Function.comp_def, unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · intro y
    simpa using h (f y)
  · intro y
    simpa using h (g y)
  · intro t y hy
    change b _ = f y
    rw [GenLoop.boundary f y hy, GenLoop.boundary g y hy, convexCombPair_same, h x]

private lemma hornWeak (i : Fin (n + 2)) : WeakEquivalence (SSet.horn.{u} (n + 1) i).ι := by
  obtain ⟨r, hr⟩ := hornRetraction.{u} i
  let e := SimplexCategory.toTopHomeo.{u} ⦋n + 1⦌
  let f := SSet.toTop.map (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  have h (x) : r (f x) = x := ConcreteCategory.congr_hom hr x
  have path (x y : SSet.toTop.obj (Δ[n + 1] : SSet.{u})) : Joined x y := by
    simpa using (PathConnectedSpace.joined (e x) (e y)).map e.symm.continuous
  refine ⟨fun y => ⟨r y, path _ _⟩, fun x y _ => ?_, fun d _ x => ⟨?_, ?_⟩⟩
  · simpa only [h] using (path (f x) (f y)).map r.hom.continuous
  · intro a
    exact ⟨GenLoop.const, loop_eq_of_retract (n := n) (e : C(_, _)) (e.symm : C(_, _))
      e.left_inv d _ _ _⟩
  · intro a b _
    exact loop_eq_of_retract (n := n) ((e : C(_, _)).comp f.hom)
      (r.hom.comp (e.symm : C(_, _))) (fun z => by
        change r (e.symm (e (f z))) = z
        rw [Homeomorph.symm_apply_apply, h]) d x a b

end Helpers

/-- The actual limit of the specified injectively fibrant space diagram is Kan. -/
public theorem sized_space_homotopy_limit_kan (J : Type v) [Category.{w} J]
    (D : J ⥤ SSet.{max u v w}) (R : SpaceDiagramReplacement.{u, v, w} D) :
  SSet.KanComplex (Limits.limit R.diagram)
    := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨a, ha⟩ := hf.exists_desc
  let t := (Functor.const J).map (SSet.horn.{max u v w} (n + 1) i).ι
  obtain ⟨g, hg⟩ := R.fibrant _ _ t (fun _ => ⟨inferInstance, hornWeak i⟩)
    ((Functor.const J).map a ≫ (limit.cone R.diagram).π)
  refine ⟨limit.lift R.diagram ⟨_, g⟩, fun j hj => ?_⟩
  rw [← ha j hj, ← SSet.horn.ι_ι i j hj, Category.assoc]
  congr 1
  apply limit.hom_ext
  intro k
  rw [Category.assoc, limit.lift_π]
  exact NatTrans.congr_app hg k
