/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CategoricalSource.NerveCocones
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Lifting cone data

Let `C` be a simplicial category and `u : y ⟶ y'` a morphism such that precomposition with `u`
induces fibrations between the mapping simplicial sets. Cone data with vertex `y` over a simplex of
the simplicial nerve of `C` lift to cone data with vertex `y'`, with a prescribed lift of the first
edge (`CategoryTheory.SimplicialNerve.exists_coneData_lift`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open CategoryTheory.Limits

universe v u

namespace SSet
open HomotopicalAlgebra modelCategoryQuillen

private lemma mem_horn_one_one_iff {n : ℕ} (e : (Δ[1] : SSet.{u}) _⦋n⦌) :
    e ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋n⦌) ↔ ∀ t, e t = 1 := by
  rw [mem_horn_iff_notMem_range]
  constructor
  · rintro ⟨a, ha, h⟩ t
    obtain rfl : a = 0 := by fin_cases a <;> simp_all
    by_contra hc
    refine h ⟨t, ?_⟩
    generalize e t = b at hc ⊢
    fin_cases b <;> simp_all
  · intro h
    refine ⟨0, by decide, ?_⟩
    rintro ⟨t, ht⟩
    exact absurd ((h t).symm.trans ht) (by decide)

private lemma exists_lift_of_contraction {P : SSet.{u}} (L : P.Subcomplex) (H : P ⊗ Δ[1] ⟶ P)
    (h₀ : ι₀ ≫ H = 𝟙 P) (h₁ : ∀ n (x : P.obj n), (ι₁ ≫ H).app n x ∈ L.obj n)
    (hL : ∀ n (x : (P ⊗ Δ[1]).obj n), x.1 ∈ L.obj n → H.app n x ∈ L.obj n)
    {E B : SSet.{u}} (p : E ⟶ B) (hp : fibrations _ p) (a : (L : SSet.{u}) ⟶ E) (b : P ⟶ B)
    (sq : a ≫ p = L.ι ≫ b) : ∃ c : P ⟶ E, L.ι ≫ c = a ∧ c ≫ p = b := by
  let U := L.unionProd (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hU : anodyneExtensions U.ι :=
    anodyneExtensions_unionProd_ι _ _ (anodyneExtensions.horn_ι _)
  have hr : Subcomplex.range (U.ι ≫ H) ≤ L := by
    rintro ⟨⟨n⟩⟩ _ ⟨⟨x, hx⟩, rfl⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).mp hx with hx | hx
    · have e : (ι₁ ≫ H).app _ x.1 = H.app _ x := by
        refine congrArg (H.app _) (Prod.ext rfl ?_)
        exact stdSimplex.ext _ _ fun t => ((mem_horn_one_one_iff x.2).mp hx t).symm
      exact e ▸ h₁ _ x.1
    · exact hL _ x hx
  have sq' : CommSq (Subcomplex.lift (U.ι ≫ H) hr ≫ a) U.ι p (H ≫ b) :=
    ⟨by rw [Category.assoc, sq, ← Category.assoc, Subcomplex.lift_ι, Category.assoc]⟩
  have := hU p hp
  refine ⟨ι₀ ≫ sq'.lift, ?_, ?_⟩
  · let j : (L : SSet.{u}) ⟶ (U : SSet.{u}) := Subcomplex.lift (L.ι ≫ ι₀) (by
      rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr x.2))
    have hj : L.ι ≫ ι₀ = j ≫ U.ι := rfl
    rw [← Category.assoc, hj, Category.assoc, sq'.fac_left, ← Category.assoc]
    have : j ≫ Subcomplex.lift (U.ι ≫ H) hr = 𝟙 _ := by
      rw [← cancel_mono L.ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, ← hj,
        Category.assoc, h₀, Category.comp_id, Category.id_comp]
    rw [this, Category.id_comp]
  · rw [Category.assoc, sq'.fac_right, ← Category.assoc, h₀, Category.id_comp]

end SSet

namespace CategoryTheory.SimplicialNerve

open CategoryTheory.SimplicialThickening (Path chainMk chainMk_obj monotone_chain)
open HomotopicalAlgebra SSet.modelCategoryQuillen MathlibExt.CategoricalSource.HornThickening

section contraction
variable {J : Type v} [LinearOrder J] {i j : J}

variable (i j) in
/- The chains of paths from `i` to `j` which all pass through a common vertex other than `i` and
`j`. -/
private def interiorPaths : (nerve (Path i j)).Subcomplex where
  obj _ := {x | ∃ k, i < k ∧ k < j ∧ k ∈ (x.obj 0).I}
  map _ x := by
    rintro ⟨k, h₁, h₂, h₄⟩
    exact ⟨k, h₁, h₂, monotone_chain x (Fin.zero_le _) h₄⟩

/- The path obtained from `p` by adding all the vertices between `i` and `j` if `b` holds. -/
private def fillPath (p : Path i j) (b : Prop) : Path i j where
  I := p.I ∪ {k | b ∧ k ∈ Set.Icc i j}
  left := .inl p.left
  right := .inl p.right
  left_le k hk := hk.elim (p.left_le k) fun h => h.2.1
  le_right k hk := hk.elim (p.le_right k) fun h => h.2.2

private lemma monotone_fillPath {d : ℕ} (x : ComposableArrows (Path i j) d)
    (e : (Δ[1] : SSet.{v}) _⦋d⦌) :
    Monotone fun t => (fillPath (x.obj t) (e t = 1)).I := fun _ _ h =>
  Set.union_subset_union (monotone_chain x h) fun _ hk =>
    ⟨le_antisymm (Fin.le_last _) (hk.1 ▸ SSet.stdSimplex.monotone_apply e h), hk.2⟩

variable (i j) in
/- The homotopy from the identity of the nerve of the poset of paths to the constant map at the
path through all the vertices. -/
private def fillHomotopy : nerve (Path i j) ⊗ Δ[1] ⟶ nerve (Path i j) where
  app n := ↾fun x => chainMk (d := n.unop.len)
    (fun t => fillPath (x.1.obj t) (DFunLike.coe (F := (Δ[1] : SSet.{v}) _⦋n.unop.len⦌) x.2 t = 1))
    (monotone_fillPath (d := n.unop.len) x.1 x.2)
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine nerve.ext_of_isThin (C := Path i j) (funext fun t => ?_)
    refine (chainMk_obj _ _ _).trans ?_
    exact (chainMk_obj (d := n.unop.len) (fun t => fillPath (x.1.obj t)
      (DFunLike.coe (F := (Δ[1] : SSet.{v}) _⦋n.unop.len⦌) x.2 t = 1)) _ (f.unop.toOrderHom t)).symm

private lemma fillHomotopy_app_obj {d : ℕ} (x : ComposableArrows (Path i j) d)
    (e : (Δ[1] : SSet.{v}) _⦋d⦌) (t : Fin (d + 1)) :
    Functor.obj (C := Fin (d + 1)) (D := Path i j) ((fillHomotopy i j).app (op ⦋d⦌) (x, e)) t =
      fillPath (x.obj t) (e t = 1) :=
  chainMk_obj _ _ _

private lemma exists_lift_interiorPaths (hij : ∃ k, i < k ∧ k < j) {E B : SSet.{v}} (p : E ⟶ B)
    (hp : fibrations _ p) (a : (interiorPaths i j : SSet.{v}) ⟶ E) (b : nerve (Path i j) ⟶ B)
    (sq : a ≫ p = (interiorPaths i j).ι ≫ b) :
    ∃ c : nerve (Path i j) ⟶ E, (interiorPaths i j).ι ≫ c = a ∧ c ≫ p = b := by
  refine SSet.exists_lift_of_contraction (interiorPaths i j) (fillHomotopy i j) ?_ ?_ ?_ p hp a b sq
  · refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine nerve.ext_of_isThin (C := Path i j) (funext fun t => ?_)
    have h : fillPath (Functor.obj (C := Fin (n + 1)) (D := Path i j) x t) ((0 : Fin 2) = 1) =
        Functor.obj (C := Fin (n + 1)) (D := Path i j) x t :=
      SimplicialThickening.Path.ext
        (Set.union_eq_self_of_subset_right fun k hk => absurd hk.1 (by decide))
    exact (fillHomotopy_app_obj x (SSet.ι₀.app (op ⦋n⦌) x).2 t).trans h
  · rintro ⟨⟨n⟩⟩ x
    obtain ⟨k, h₁, h₂⟩ := hij
    refine ⟨k, h₁, h₂, ?_⟩
    have := fillHomotopy_app_obj x (SSet.ι₁.app (op ⦋n⦌) x).2 0
    refine (congrArg (fun p : Path i j => k ∈ p.I) this).mpr (.inr ⟨rfl, h₁.le, h₂.le⟩)
  · rintro ⟨⟨n⟩⟩ ⟨x, e⟩ ⟨k, h₁, h₂, h₃⟩
    refine ⟨k, h₁, h₂, ?_⟩
    have := fillHomotopy_app_obj x e 0
    exact (congrArg (fun p : Path i j => k ∈ p.I) this).mpr (.inl h₃)

end contraction

section lift
variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

lemma whiskerRight_arr {y y' x : C} (u : y ⟶ y') {q : SimplexCategoryᵒᵖ}
    (s : (y' ⟶[SSet] x).obj q) :
    (⟨y, x, (eHomWhiskerRight SSet u x).app q s⟩ : Arr C q) = Arr.comp (homArr u q) ⟨y', x, s⟩ := by
  rw [homArr, Arr.comp_mk]
  rfl

variable {N : ℕ} {τ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (N + 1)))) C}
  {y y' : C} (G : ConeData τ y) (u : y ⟶ y')

/- The arrows of degree `q` of the simplicial thickening of `Fin (N + 1)`. -/
private abbrev FinArr (N : ℕ) (q : SimplexCategoryᵒᵖ) : Type v :=
  Arr (SimplicialThickening (ULift.{v} (Fin (N + 1)))) q

/- The index of an object of the simplicial thickening of `Fin (N + 1)`. -/
abbrev objIndex (x : SimplicialThickening (ULift.{v} (Fin (N + 1)))) : ℕ := x.as.down.val

private lemma objIndex_mono {q : SimplexCategoryᵒᵖ} (w : FinArr.{v} N q) :
    objIndex w.1 ≤ objIndex w.2.1 :=
  arr_le w

private lemma objIndex_pos_iff {x : SimplicialThickening (ULift.{v} (Fin (N + 1)))} :
    x.as ≠ ⊥ ↔ 0 < objIndex x := by
  constructor
  · intro h
    refine Nat.pos_of_ne_zero fun e => h ?_
    exact congrArg ULift.up (Fin.ext e)
  · intro h e
    have : objIndex x = 0 := congrArg (fun a : ULift.{v} (Fin (N + 1)) => a.down.val) e
    omega

private lemma objIndex_ext {x x' : SimplicialThickening (ULift.{v} (Fin (N + 1)))}
    (h : objIndex x = objIndex x') : x = x' :=
  congrArg SimplicialThickening.mk (congrArg ULift.up (Fin.ext h))

/- Values on the arrows with source `0` and target of index at most `m`, which are compatible with
the simplicial operators and with composition, and whose composites with `u` are the values given by
`G`. -/
private structure IsPartialLift (m : ℕ) (g : ∀ q, FinArr.{v} N q → Arr C q) : Prop where
  fst : ∀ q w, w.1.as = ⊥ → w.2.1.as ≠ ⊥ → objIndex w.2.1 ≤ m → (g q w).1 = y'
  snd : ∀ q w, w.1.as = ⊥ → w.2.1.as ≠ ⊥ → objIndex w.2.1 ≤ m → (g q w).2.1 = τ.obj w.2.1
  map : ∀ {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') w, w.1.as = ⊥ → w.2.1.as ≠ ⊥ →
    objIndex w.2.1 ≤ m → g q' (w.map θ) = (g q w).map θ
  comp : ∀ q a b, a.2.1 = b.1 → a.1.as = ⊥ → a.2.1.as ≠ ⊥ → objIndex b.2.1 ≤ m →
    g q (Arr.comp a b) = Arr.comp (g q a) (arrMap τ b)
  rel : ∀ q w, w.1.as = ⊥ → w.2.1.as ≠ ⊥ → objIndex w.2.1 ≤ m →
    Arr.comp (homArr u q) (g q w) = G.g q w

variable {G u}

private lemma IsPartialLift.comp_unique {m : ℕ} {g : ∀ q, FinArr.{v} N q → Arr C q}
    (hg : IsPartialLift G u m g) {q : SimplexCategoryᵒᵖ} {a b a' b' : FinArr.{v} N q}
    (hab : a.2.1 = b.1) (hab' : a'.2.1 = b'.1) (h : Arr.comp a b = Arr.comp a' b')
    (ha : a.1.as = ⊥) (hak : a.2.1.as ≠ ⊥) (ha' : a'.1.as = ⊥) (hak' : a'.2.1.as ≠ ⊥)
    (ham : objIndex a.2.1 ≤ m) (ham' : objIndex a'.2.1 ≤ m) :
    Arr.comp (g q a) (arrMap τ b) = Arr.comp (g q a') (arrMap τ b') := by
  have key {a b a' b' : FinArr.{v} N q} (hab : a.2.1 = b.1) (hab' : a'.2.1 = b'.1)
      (h : Arr.comp a b = Arr.comp a' b') (ha : a.1.as = ⊥) (hak : a.2.1.as ≠ ⊥)
      (ham' : objIndex a'.2.1 ≤ m) (hle : a.2.1.as ≤ a'.2.1.as) :
      Arr.comp (g q a) (arrMap τ b) = Arr.comp (g q a') (arrMap τ b') := by
    obtain ⟨d, h₁, h₂, rfl, rfl⟩ := exists_comp_eq_comp hab hab' h hle
    have hd : objIndex d.2.1 ≤ m := by rw [Arr.comp_snd h₁] at ham'; exact ham'
    have hda : objIndex a.2.1 ≤ m :=
      ((le_of_eq (congrArg objIndex h₁)).trans (objIndex_mono d)).trans hd
    rw [hg.comp q a d h₁ ha hak hd, arrMap_comp τ h₂, Arr.assoc]
    · exact (hg.snd q a ha hak hda).trans (congrArg τ.obj h₁)
    · exact congrArg τ.obj h₂
  rcases le_total a.2.1.as a'.2.1.as with hle | hle
  · exact key hab hab' h ha hak ham' hle
  · exact (key hab' hab h.symm ha' hak' ham hle).symm

private lemma IsPartialLift.eq_src {m : ℕ} {g : ∀ q, FinArr.{v} N q → Arr C q}
    (hg : IsPartialLift G u m g) {q : SimplexCategoryᵒᵖ} {a b : FinArr.{v} N q}
    (hab : a.2.1 = b.1) (ha : a.1.as = ⊥) (hak : a.2.1.as ≠ ⊥) (ham : objIndex a.2.1 ≤ m) :
    (g q a).2.1 = (arrMap τ b).1 :=
  (hg.snd q a ha hak ham).trans (congrArg τ.obj hab)

private lemma IsPartialLift.step (hu : ∀ x : C, fibrations _ (eHomWhiskerRight SSet u x)) {m : ℕ}
    (hm : 1 ≤ m) {g : ∀ q, FinArr.{v} N q → Arr C q} (hg : IsPartialLift G u m g) :
    ∃ g' : ∀ q, FinArr.{v} N q → Arr C q,
      IsPartialLift G u (m + 1) g' ∧ ∀ q w, objIndex w.2.1 ≤ m → g' q w = g q w := by
  by_cases hN : m + 1 < N + 1
  swap
  · have hb (x : SimplicialThickening (ULift.{v} (Fin (N + 1)))) : objIndex x ≤ m := by
      have := x.as.down.is_lt
      change x.as.down.val ≤ m
      omega
    exact ⟨g, ⟨fun q w h h' _ => hg.fst q w h h' (hb _), fun q w h h' _ => hg.snd q w h h' (hb _),
      fun θ w h h' _ => hg.map θ w h h' (hb _),
      fun q a b h h' h'' _ => hg.comp q a b h h' h'' (hb _),
      fun q w h h' _ => hg.rel q w h h' (hb _)⟩, fun _ _ _ => rfl⟩
  let j : ULift.{v} (Fin (N + 1)) := ⟨⟨m + 1, hN⟩⟩
  have hj : j ≠ ⊥ := fun e => by
    have : m + 1 = 0 := congrArg (fun a : ULift.{v} (Fin (N + 1)) => a.down.val) e
    omega
  have hdec (q : SimplexCategoryᵒᵖ) (x : (interiorPaths ⊥ j : SSet.{v}).obj q) :
      ∃ a b : FinArr.{v} N q, a.2.1 = b.1 ∧ a.1.as = ⊥ ∧ a.2.1.as ≠ ⊥ ∧ objIndex a.2.1 ≤ m ∧
        Arr.comp a b = ⟨⟨⊥⟩, ⟨j⟩, x.1⟩ := by
    obtain ⟨x, k, h₁, h₂, h₃⟩ := x
    obtain ⟨a, b, hab, hk, h⟩ := exists_comp_eq (J := ULift.{v} (Fin (N + 1))) (q := q)
      (⟨⟨⊥⟩, ⟨j⟩, x⟩ : FinArr.{v} N q) (k := k) fun t => monotone_chain x (Fin.zero_le t) h₃
    refine ⟨a, b, hab, ?_, hk ▸ h₁.ne', ?_, h⟩
    · exact (congrArg SimplicialThickening.as (Arr.comp_fst hab)).symm.trans
        (congrArg (fun w => w.1.as) h)
    · have h₄ : k.down.val < m + 1 := h₂
      have h₅ : objIndex a.2.1 = k.down.val :=
        congrArg (fun a : ULift.{v} (Fin (N + 1)) => a.down.val) hk
      omega
  choose A B hAB hA₁ hA₂ hA₃ hc using hdec
  let bb : SimplicialThickening (ULift.{v} (Fin (N + 1))) := ⟨⊥⟩
  let jj : SimplicialThickening (ULift.{v} (Fin (N + 1))) := ⟨j⟩
  let val (q : SimplexCategoryᵒᵖ) (x : (interiorPaths ⊥ j : SSet.{v}).obj q) : Arr C q :=
    Arr.comp (g q (A q x)) (arrMap τ (B q x))
  have he (q x) : (g q (A q x)).2.1 = (arrMap τ (B q x)).1 :=
    hg.eq_src (hAB q x) (hA₁ q x) (hA₂ q x) (hA₃ q x)
  have hv₁ (q x) : (val q x).1 = y' :=
    (Arr.comp_fst (he q x)).trans (hg.fst q _ (hA₁ q x) (hA₂ q x) (hA₃ q x))
  have hv₂ (q x) : (val q x).2.1 = τ.obj jj := (Arr.comp_snd (he q x)).trans
    (congrArg τ.obj ((Arr.comp_snd (hAB q x)).symm.trans (congrArg (fun w => w.2.1) (hc q x))))
  have hval {q} (x : (interiorPaths ⊥ j : SSet.{v}).obj q) {a b : FinArr.{v} N q}
      (hab : a.2.1 = b.1) (ha : a.1.as = ⊥) (hak : a.2.1.as ≠ ⊥) (ham : objIndex a.2.1 ≤ m)
      (h : Arr.comp a b = ⟨bb, jj, x.1⟩) :
      Arr.comp (g q a) (arrMap τ b) = val q x :=
    hg.comp_unique hab (hAB q x) (h.trans (hc q x).symm) ha hak (hA₁ q x) (hA₂ q x) ham (hA₃ q x)
  let φ : (interiorPaths ⊥ j : SSet.{v}) ⟶ (y' ⟶[SSet] τ.obj jj) :=
    { app q := ↾fun x => (val q x).hom (hv₁ q x) (hv₂ q x)
      naturality q q' θ := by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        apply Arr.mk_injective (a := y') (b := τ.obj jj)
        refine (Arr.mk_hom _ _ _).trans
          (Eq.trans ?_ (congrArg (Arr.map θ) (Arr.mk_hom _ (hv₁ q x) (hv₂ q x)).symm))
        refine Eq.trans ?_ (Arr.map_comp θ (he q x)).symm
        rw [← hg.map θ _ (hA₁ q x) (hA₂ q x) (hA₃ q x), ← arrMap_map]
        refine (hval _ (a := (A q x).map θ) (b := (B q x).map θ) (hAB q x) (hA₁ q x)
          (hA₂ q x) (hA₃ q x) ?_).symm
        exact (Arr.map_comp θ (hAB q x)).symm.trans (congrArg (Arr.map θ) (hc q x)) }
  have hφ {q} (x) : (⟨y', τ.obj jj, φ.app q x⟩ : Arr C q) = val q x := Arr.mk_hom _ _ _
  let b : nerve (SimplicialThickening.Path ⊥ j) ⟶ (y ⟶[SSet] τ.obj jj) :=
    { app q := ↾fun x =>
        (G.g q ⟨bb, jj, x⟩).hom (G.fst q ⟨bb, jj, x⟩ rfl hj) (G.snd q ⟨bb, jj, x⟩ rfl hj)
      naturality q q' θ := by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        apply Arr.mk_injective (a := y) (b := τ.obj jj)
        refine (Arr.mk_hom _ _ _).trans (Eq.trans ?_ (congrArg (Arr.map θ)
          (Arr.mk_hom _ (G.fst q ⟨bb, jj, x⟩ rfl hj) (G.snd q ⟨bb, jj, x⟩ rfl hj)).symm))
        exact G.map θ ⟨bb, jj, x⟩ rfl hj }
  have hb {q} (x) : (⟨y, τ.obj jj, b.app q x⟩ : Arr C q) = G.g q ⟨bb, jj, x⟩ := Arr.mk_hom _ _ _
  have sq : φ ≫ eHomWhiskerRight SSet u (τ.obj jj) = (interiorPaths ⊥ j).ι ≫ b := by
    refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun x => ?_)
    apply Arr.mk_injective (a := y) (b := τ.obj jj)
    refine (whiskerRight_arr u _).trans ?_
    refine (congrArg _ (hφ x)).trans (Eq.trans ?_ (hb x.1).symm)
    rw [← hc q x, G.comp q _ _ (hAB q x) (hA₁ q x) (hA₂ q x),
      ← hg.rel q _ (hA₁ q x) (hA₂ q x) (hA₃ q x)]
    exact (Arr.assoc (hg.fst q _ (hA₁ q x) (hA₂ q x) (hA₃ q x)).symm (he q x)).symm
  have hj' : ∃ k : ULift.{v} (Fin (N + 1)), ⊥ < k ∧ k < j := by
    refine ⟨⟨⟨1, by omega⟩⟩, ?_, ?_⟩
    · change (0 : ℕ) < 1; omega
    · change 1 < m + 1; omega
  obtain ⟨c, hc₁, hc₂⟩ := exists_lift_interiorPaths hj' _ (hu (τ.obj jj)) φ b sq
  classical
  let g' : ∀ q, FinArr.{v} N q → Arr C q := fun q w =>
    if h : w.1 = bb ∧ w.2.1 = jj then ⟨y', τ.obj jj, c.app q (w.hom h.1 h.2)⟩ else g q w
  have hg'₁ {q} (x : (bb ⟶[SSet] jj).obj q) : g' q ⟨bb, jj, x⟩ = ⟨y', τ.obj jj, c.app q x⟩ :=
    dite_eq_left (⟨rfl, rfl⟩ : bb = bb ∧ jj = jj)
  have hg'₂ {q} (w : FinArr.{v} N q) (h : objIndex w.2.1 ≤ m) : g' q w = g q w :=
    dite_eq_right fun h' => by
      have : objIndex w.2.1 = m + 1 := congrArg objIndex h'.2
      omega
  have cases' {q} (w : FinArr.{v} N q) (h : w.1.as = ⊥) (h' : objIndex w.2.1 ≤ m + 1) :
      objIndex w.2.1 ≤ m ∨ ∃ x : (bb ⟶[SSet] jj).obj q, w = ⟨bb, jj, x⟩ := by
    by_cases hw : objIndex w.2.1 ≤ m
    · exact .inl hw
    · right
      obtain ⟨w₁, w₂, x⟩ := w
      obtain rfl : w₁ = bb := congrArg SimplicialThickening.mk h
      obtain rfl : w₂ = jj := objIndex_ext (by
        change objIndex w₂ = m + 1
        change objIndex w₂ ≤ m + 1 at h'
        change ¬ objIndex w₂ ≤ m at hw
        omega)
      exact ⟨x, rfl⟩
  refine ⟨g', ⟨?_, ?_, ?_, ?_, ?_⟩, fun q w h => hg'₂ w h⟩
  · intro q w h h' hm'
    obtain hw | ⟨x, rfl⟩ := cases' w h hm'
    · rw [hg'₂ w hw, hg.fst q w h h' hw]
    · rw [hg'₁]
  · intro q w h h' hm'
    obtain hw | ⟨x, rfl⟩ := cases' w h hm'
    · rw [hg'₂ w hw, hg.snd q w h h' hw]
    · rw [hg'₁]
  · intro q q' θ w h h' hm'
    obtain hw | ⟨x, rfl⟩ := cases' w h hm'
    · rw [hg'₂ w hw, hg'₂ (w.map θ) hw, hg.map θ w h h' hw]
    · rw [hg'₁]
      refine (hg'₁ ((bb ⟶[SSet] jj).map θ x)).trans ?_
      exact congrArg (fun z => (⟨y', τ.obj jj, z⟩ : Arr C q')) (NatTrans.naturality_apply c θ x)
  · intro q a₁ a₂ hab h h' hm'
    have hs := Arr.comp_snd hab
    have hf := Arr.comp_fst hab
    have hle : objIndex a₁.2.1 ≤ objIndex a₂.2.1 :=
      (le_of_eq (congrArg objIndex hab)).trans (objIndex_mono a₂)
    obtain hw | ⟨x, hx⟩ := cases' (Arr.comp a₁ a₂) ((congrArg SimplicialThickening.as hf).trans h)
      ((le_of_eq (congrArg objIndex hs)).trans hm')
    · have hw' : objIndex a₂.2.1 ≤ m := (le_of_eq (congrArg objIndex hs).symm).trans hw
      rw [hg'₂ _ hw, hg'₂ a₁ (hle.trans hw'), hg.comp q a₁ a₂ hab h h' hw']
    · by_cases ha : objIndex a₁.2.1 ≤ m
      · rw [hx, hg'₁, hg'₂ a₁ ha]
        have hmem : x ∈ (interiorPaths (⊥ : ULift.{v} (Fin (N + 1))) j).obj q := by
          refine ⟨a₁.2.1.as, bot_lt_iff_ne_bot.mpr h', ?_, ?_⟩
          · change a₁.2.1.as.down.val < m + 1
            exact Nat.lt_succ_of_le ha
          · have h₃ := paths_comp hab 0
            rw [hx] at h₃
            change a₁.2.1.as ∈ paths (⟨bb, jj, x⟩ : Arr _ q) 0
            rw [h₃]
            exact .inl (snd_mem_paths a₁ 0)
        have h₁ : c.app q x = φ.app q ⟨x, hmem⟩ := by rw [← hc₁]; rfl
        rw [h₁, hφ]
        exact (hval ⟨x, hmem⟩ hab h h' ha hx).symm
      · have h₂ : a₂.2.1 = jj := hs.symm.trans (congrArg (fun w => w.2.1) hx)
        have h₁ : a₁.2.1 = jj := objIndex_ext (by
          have : objIndex a₂.2.1 = m + 1 := congrArg objIndex h₂
          change objIndex a₁.2.1 = m + 1
          omega)
        have h₀ : a₂ = Arr.id _ jj q := by rw [eq_id (hab.symm.trans (h₁.trans h₂.symm)), ← hab, h₁]
        have h₃ : a₁.1 = bb := congrArg SimplicialThickening.mk h
        rw [h₀, Arr.comp_id h₁, arrMap_id, Arr.comp_id]
        obtain ⟨w₁, w₂, z⟩ := a₁
        obtain rfl : w₁ = bb := h₃
        obtain rfl : w₂ = jj := h₁
        rw [hg'₁]
  · intro q w h h' hm'
    obtain hw | ⟨x, rfl⟩ := cases' w h hm'
    · rw [hg'₂ w hw, hg.rel q w h h' hw]
    · rw [hg'₁, ← whiskerRight_arr, ← hb]
      exact congrArg (fun f : nerve (SimplicialThickening.Path ⊥ j) ⟶ (y ⟶[SSet] τ.obj jj) =>
        (⟨y, τ.obj jj, f.app q x⟩ : Arr C q)) hc₂

/- Let `u : y ⟶ y'` be a morphism of `C` such that `eHomWhiskerRight SSet u x` is a fibration for
every object `x`. Let `G` be cone data over `τ` with vertex `y` whose value on the arrows from `0`
to `1` is `u ≫ e`. Then there are cone data `G'` over `τ` with vertex `y'` whose value on the arrows
from `0` to `1` is `e`, and whose composite with `u` is `G`. -/
theorem exists_coneData_lift (hu : ∀ x : C, fibrations _ (eHomWhiskerRight SSet u x))
    (hN : 1 < N + 1) (e : y' ⟶ τ.obj ⟨⟨⟨1, hN⟩⟩⟩)
    (he : ∀ q w, w.1.as = ⊥ → objIndex w.2.1 = 1 → G.g q w = homArr (u ≫ e) q) :
    ∃ G' : ConeData τ y',
      (∀ q w, w.1.as = ⊥ → w.2.1.as ≠ ⊥ → Arr.comp (homArr u q) (G'.g q w) = G.g q w) ∧
        ∀ q w, w.1.as = ⊥ → objIndex w.2.1 = 1 → G'.g q w = homArr e q := by
  have key (m : ℕ) : ∃ g, IsPartialLift G u (m + 1) g ∧
      ∀ q w, w.1.as = ⊥ → objIndex w.2.1 = 1 → g q w = homArr e q := by
    induction m with
    | zero =>
      have h1 {x : SimplicialThickening (ULift.{v} (Fin (N + 1)))} (h : x.as ≠ ⊥)
          (h' : objIndex x ≤ 0 + 1) : objIndex x = 1 := by
        have := objIndex_pos_iff.mp h
        omega
      have h2 {x : SimplicialThickening (ULift.{v} (Fin (N + 1)))} (h : objIndex x = 1) :
          x = ⟨⟨⟨1, hN⟩⟩⟩ := objIndex_ext h
      refine ⟨fun q _ => homArr e q, ⟨fun _ _ _ _ _ => rfl, fun q w _ h' hm => ?_,
        fun θ _ _ _ _ => (homArr_map e θ).symm, fun q a b hab h h' hm => ?_,
        fun q w h h' hm => ?_⟩, fun _ _ _ _ => rfl⟩
      · exact congrArg τ.obj (h2 (h1 h' hm)).symm
      · have hle : objIndex a.2.1 ≤ objIndex b.2.1 :=
          (le_of_eq (congrArg objIndex hab)).trans (objIndex_mono b)
        have ha := h2 (h1 h' (hle.trans hm))
        have hb := h2 (h1 (objIndex_pos_iff.mpr ((objIndex_pos_iff.mp h').trans_le hle)) hm)
        rw [arrMap_of_eq τ ((hab.symm.trans ha).trans hb.symm), Arr.comp_id]
        exact congrArg τ.obj (hab.symm.trans ha).symm
      · rw [he q w h (h1 h' hm), homArr_comp]
    | succ m ih =>
      obtain ⟨g, hg, hg'⟩ := ih
      obtain ⟨g', h₁, h₂⟩ := hg.step hu (by omega)
      exact ⟨g', h₁, fun q w h h' => (h₂ q w (by omega)).trans (hg' q w h h')⟩
  obtain ⟨g, hg, hg'⟩ := key N
  have hb (x : SimplicialThickening (ULift.{v} (Fin (N + 1)))) : objIndex x ≤ N + 1 :=
    x.as.down.is_lt.le
  exact ⟨⟨g, fun q w h h' => hg.fst q w h h' (hb _), fun q w h h' => hg.snd q w h h' (hb _),
    fun θ w h h' => hg.map θ w h h' (hb _), fun q a b hab h h' => hg.comp q a b hab h h' (hb _)⟩,
    fun q w h h' => hg.rel q w h h' (hb _), hg'⟩

end lift

end CategoryTheory.SimplicialNerve
