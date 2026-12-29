/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Deformation

/-!
# A connection for Kan fibrations over the simplices of the base

Let `q : F ⟶ B` be a Kan fibration. For every simplex `σ` of `B`, the points of `F` over `σ` are
moved to the points over any other point of `σ`, compatibly with the simplicial operators and
without moving a point which already lies over the given point of `σ`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra

namespace SSet

open BasePullback modelCategoryQuillen

namespace Connection

variable {F B : SSet.{u}} (q : F ⟶ B) (c : Fin 2)

/-- For a map `q : F ⟶ B` and an end `c` of the interval, the simplicial set of the simplices of `F`
with a homotopy in `B` whose value at the end `c` is their image under `q`. -/
def paths : SSet.{u} where
  obj k := {z : F.obj k × ((stdSimplex.obj k.unop ⊗ Δ[1] : SSet.{u}) ⟶ B) //
    ![ι₀, ι₁] c ≫ z.2 = yonedaEquiv.symm (q.app k z.1)}
  map {k l} θ := ↾fun z => ⟨(F.map θ z.1.1, SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ z.1.2), by
    have h1 := yonedaEquiv_symm_naturality_left θ.unop (q.app k z.1.1)
    rw [← Category.assoc, ← comp_ends, Category.assoc, z.2, h1]
    congr 1
    exact (NatTrans.naturality_apply q θ z.1.1).symm⟩
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun z =>
      Subtype.ext (Prod.ext (F.map_id_apply _ z.1.1) ?_)
    change SSet.stdSimplex.map (𝟙 k.unop) ▷ Δ[1] ≫ z.1.2 = z.1.2
    rw [CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp]
  map_comp {k l m} θ φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Prod.ext
      (Functor.map_comp_apply F θ φ z.1.1) ?_)
    change SSet.stdSimplex.map (φ.unop ≫ θ.unop) ▷ Δ[1] ≫ z.1.2 =
      SSet.stdSimplex.map φ.unop ▷ Δ[1] ≫ SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ z.1.2
    rw [Functor.map_comp, comp_whiskerRight, Category.assoc]

/-- The map from `F` to `paths q c` sending a simplex to itself with the constant homotopy at its
image. -/
def cst : F ⟶ paths q c where
  app k := ↾fun x => ⟨(x, fst _ _ ≫ yonedaEquiv.symm (q.app k x)), by
    rw [← Category.assoc, ends_fst, Category.id_comp]⟩
  naturality {k l} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply Subtype.ext
    apply Prod.ext
    · rfl
    change fst _ _ ≫ yonedaEquiv.symm (q.app l (F.map θ x)) =
      SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ fst _ _ ≫ yonedaEquiv.symm (q.app k x)
    rw [whiskerRight_fst_assoc, yonedaEquiv_symm_naturality_left]
    congr 2
    exact NatTrans.naturality_apply q θ x

/-- The map from `paths q c` to `F` forgetting the homotopy. -/
private def start : paths q c ⟶ F where
  app _ := ↾fun z => z.1.1
  naturality _ _ _ := rfl

/-- The map from `paths q c` to `B` sending a simplex with a homotopy to the value of the homotopy
at the end other than `c`. -/
def stop : paths q c ⟶ B where
  app k := ↾fun z => yonedaEquiv (![ι₀, ι₁] (1 - c) ≫ z.1.2)
  naturality {k l} θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change yonedaEquiv (![ι₀, ι₁] (1 - c) ≫ SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ z.1.2) =
      B.map θ (yonedaEquiv (![ι₀, ι₁] (1 - c) ≫ z.1.2))
    rw [← Category.assoc, ← comp_ends, Category.assoc]
    exact (yonedaEquiv_naturality θ.unop _).symm

private lemma cst_stop : cst q c ≫ stop q c = q := by
  apply NatTrans.ext
  funext k
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  change yonedaEquiv (![ι₀, ι₁] (1 - c) ≫ fst _ _ ≫ yonedaEquiv.symm (q.app k x)) = q.app k x
  rw [← Category.assoc, ends_fst, Category.id_comp, Equiv.apply_symm_apply]

private lemma cst_start : cst q c ≫ start q c = 𝟙 F := rfl

/-- The operation contracting the interval to the end `c`: the identity at one end of the parameter,
constant at the other. -/
private def contract : Fin 2 × Fin 2 →o Fin 2 where
  toFun p := if c = 0 then min p.1 p.2 else max p.1 p.2
  monotone' := by revert c; decide

private lemma contract_id (s : Fin 2) : contract c (s, 1 - c) = s := by revert c s; decide

private lemma contract_const (s : Fin 2) : contract c (s, c) = c := by revert c s; decide

private lemma contract_end (t : Fin 2) : contract c (c, t) = c := by revert c t; decide

/-- The self-map of a cylinder contracting the interval by a parameter on the base. -/
private def shrink {X : SSet.{u}} (t : X ⟶ Δ[1]) : X ⊗ Δ[1] ⟶ X ⊗ Δ[1] :=
  lift (fst _ _) (lift (snd _ _) (fst _ _ ≫ t) ≫ mapOrder (n := 1) (k := 1) (N := 1) (contract c))

private lemma shrink_snd {X : SSet.{u}} (t : X ⟶ Δ[1]) {m : ℕ} (x : (X ⊗ Δ[1] : SSet.{u}) _⦋m⦌)
    (l : Fin (m + 1)) : ((shrink c t).app _ x).2 l = contract c (x.2 l, (t.app _ x.1) l) := rfl

private lemma ends_shrink {X : SSet.{u}} (t : X ⟶ Δ[1]) :
    ![ι₀, ι₁] c ≫ shrink c t = ![ι₀, ι₁] c := by
  rw [ends_eq]
  apply hom_ext_deg
  intro m x
  exact Prod.ext rfl (stdSimplex.ext _ _ fun l => contract_end c _)

private lemma whisker_shrink {X X' : SSet.{u}} (f : X' ⟶ X) (t : X ⟶ Δ[1]) :
    f ▷ Δ[1] ≫ shrink c t = shrink c (f ≫ t) ≫ f ▷ Δ[1] := rfl

private lemma shrink_id {X : SSet.{u}} (t : X ⟶ Δ[1])
    (h : ∀ {m : ℕ} (x : X _⦋m⦌) (l : Fin (m + 1)), (t.app _ x) l = 1 - c) :
    shrink c t = 𝟙 _ := by
  apply hom_ext_deg
  intro m x
  refine Prod.ext rfl (stdSimplex.ext _ _ fun l => ?_)
  rw [shrink_snd, h]
  exact contract_id c _

private lemma shrink_const {X : SSet.{u}} (t : X ⟶ Δ[1])
    (h : ∀ {m : ℕ} (x : X _⦋m⦌) (l : Fin (m + 1)), (t.app _ x) l = c) :
    shrink c t = fst _ _ ≫ ![ι₀, ι₁] c := by
  rw [ends_eq]
  apply hom_ext_deg
  intro m x
  refine Prod.ext rfl (stdSimplex.ext _ _ fun l => ?_)
  rw [shrink_snd, h]
  exact contract_const c _

/-- The contraction of paths to constant paths. -/
private def contraction : paths q c ⊗ Δ[1] ⟶ paths q c where
  app k := ↾fun z => ⟨(z.1.1.1, shrink c (yonedaEquiv.symm z.2) ≫ z.1.1.2), by
    rw [← Category.assoc, ends_shrink]; exact z.1.2⟩
  naturality {k l} θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    apply Subtype.ext
    apply Prod.ext
    · rfl
    change shrink c (yonedaEquiv.symm ((Δ[1] : SSet.{u}).map θ z.2)) ≫
        SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ z.1.1.2 =
      SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ shrink c (yonedaEquiv.symm z.2) ≫ z.1.1.2
    rw [← Category.assoc, ← Category.assoc, whisker_shrink, yonedaEquiv_symm_naturality_left]
    rfl

private lemma anodyne_cst : anodyneExtensions (cst q c) := by
  refine anodyne_of_deformation (cst q c) (start q c) (contraction q c) (cst_start q c) ?_
    (1 - c) c ?_ ?_
  · apply hom_ext_deg
    intro k z
    apply Subtype.ext
    exact Prod.ext rfl rfl
  · rw [ends_eq]
    apply hom_ext_deg
    intro k z
    apply Subtype.ext
    apply Prod.ext
    · rfl
    refine (congrArg (· ≫ z.1.2) (shrink_id c _ fun x l => ?_)).trans (Category.id_comp _)
    exact (congrArg (fun w : (Δ[1] : SSet.{u}) _⦋_⦌ => w l) (yonedaEquiv_symm_app _ x)).trans rfl
  · rw [ends_eq]
    apply hom_ext_deg
    intro k z
    apply Subtype.ext
    apply Prod.ext
    · rfl
    refine (congrArg (· ≫ z.1.2) (shrink_const c _ fun x l => ?_)).trans
      ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) z.2))
    exact (congrArg (fun w : (Δ[1] : SSet.{u}) _⦋_⦌ => w l) (yonedaEquiv_symm_app _ x)).trans rfl

variable [Fibration q]

/-- Let `q : F ⟶ B` be a Kan fibration. There is a map from `paths q c` to `F` whose composite with
`q` is the value of the homotopies at the end other than `c`, and which sends every simplex with a
constant homotopy to this simplex. -/
lemma exists_lifting : ∃ ν : paths q c ⟶ F, cst q c ≫ ν = 𝟙 F ∧ ν ≫ q = stop q c := by
  have := anodyne_cst q c q ((HomotopicalAlgebra.fibration_iff q).mp inferInstance)
  have sq : CommSq (𝟙 F) (cst q c) q (stop q c) := ⟨by rw [cst_stop, Category.id_comp]⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- A chosen lifting function for a Kan fibration `q : F ⟶ B`: a map from `paths q c` to `F` over
the value of the homotopies at the end other than `c`, which sends every simplex with a constant
homotopy to this simplex. -/
def lifting : paths q c ⟶ F := (exists_lifting q c).choose

private lemma cst_lifting : cst q c ≫ lifting q c = 𝟙 F := (exists_lifting q c).choose_spec.1

private lemma lifting_comp : lifting q c ≫ q = stop q c := (exists_lifting q c).choose_spec.2

variable {q c}

omit [Fibration q] in
/-- The map from `T` to `paths q c` given by a map `e : T ⟶ F` and a homotopy `g` in `B` whose value
at the end `c` is `e ≫ q`. -/
def toPaths {T : SSet.{u}} (e : T ⟶ F) (g : T ⊗ Δ[1] ⟶ B) (h : ![ι₀, ι₁] c ≫ g = e ≫ q) :
    T ⟶ paths q c where
  app k := ↾fun x => ⟨(e.app k x, (yonedaEquiv (X := T)).symm x ▷ Δ[1] ≫ g), by
    rw [← Category.assoc, ← comp_ends, Category.assoc, h, yonedaEquiv_symm_comp]
    rfl⟩
  naturality {k l} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply Subtype.ext
    apply Prod.ext
    · exact NatTrans.naturality_apply e θ x
    change yonedaEquiv.symm (T.map θ x) ▷ Δ[1] ≫ g =
      SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ yonedaEquiv.symm x ▷ Δ[1] ≫ g
    rw [← Category.assoc, ← comp_whiskerRight, yonedaEquiv_symm_naturality_left]
    rfl

/-- Let `q : F ⟶ B` be a Kan fibration, `e : T ⟶ F` a map and `g` a homotopy in `B` whose value at
the end `c` is `e ≫ q`. The map from `T` to `F`, over the value of `g` at the other end, given by
the chosen lifting function. -/
def transport {T : SSet.{u}} (c : Fin 2) (e : T ⟶ F) (g : T ⊗ Δ[1] ⟶ B)
    (h : ![ι₀, ι₁] c ≫ g = e ≫ q) : T ⟶ F := toPaths e g h ≫ lifting q c

private lemma transport_comp {T : SSet.{u}} (e : T ⟶ F) (g : T ⊗ Δ[1] ⟶ B)
    (h : ![ι₀, ι₁] c ≫ g = e ≫ q) : transport c e g h ≫ q = ![ι₀, ι₁] (1 - c) ≫ g := by
  rw [transport, Category.assoc, lifting_comp]
  apply hom_ext_deg
  intro k x
  change yonedaEquiv (![ι₀, ι₁] (1 - c) ≫ yonedaEquiv.symm x ▷ Δ[1] ≫ g) =
    (![ι₀, ι₁] (1 - c) ≫ g).app _ x
  rw [← Category.assoc, ← comp_ends, Category.assoc, yonedaEquiv_symm_comp,
    Equiv.apply_symm_apply]

private lemma transport_const {T : SSet.{u}} (e : T ⟶ F) (g : T ⊗ Δ[1] ⟶ B)
    (h : ![ι₀, ι₁] c ≫ g = e ≫ q) (hg : g = fst _ _ ≫ e ≫ q) : transport c e g h = e := by
  have : toPaths e g h = e ≫ cst q c := by
    apply hom_ext_deg
    intro k x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    change yonedaEquiv.symm x ▷ Δ[1] ≫ g = fst _ _ ≫ yonedaEquiv.symm (q.app _ (e.app _ x))
    rw [hg, whiskerRight_fst_assoc, yonedaEquiv_symm_comp]
    rfl
  rw [transport, this, Category.assoc, cst_lifting, Category.comp_id]

private lemma transport_natural {T T' : SSet.{u}} (f : T' ⟶ T) (e : T ⟶ F) (g : T ⊗ Δ[1] ⟶ B)
    (h : ![ι₀, ι₁] c ≫ g = e ≫ q) (h' : ![ι₀, ι₁] c ≫ f ▷ Δ[1] ≫ g = (f ≫ e) ≫ q) :
    f ≫ transport c e g h = transport c (f ≫ e) (f ▷ Δ[1] ≫ g) h' := by
  rw [transport, transport, ← Category.assoc]
  congr 1
  apply hom_ext_deg
  intro k x
  apply Subtype.ext
  apply Prod.ext
  · rfl
  change yonedaEquiv.symm (f.app _ x) ▷ Δ[1] ≫ g = yonedaEquiv.symm x ▷ Δ[1] ≫ f ▷ Δ[1] ≫ g
  rw [← yonedaEquiv_symm_comp, comp_whiskerRight, Category.assoc]

omit [Fibration q] in
/-- The map from a simplicial set to `Δ[n]` given by monotone sequences of vertices of `Δ[n]`, one
for every simplex, compatible with the simplicial operators. -/
def toSimplex {X : SSet.{u}} {n : ℕ} (φ : ∀ {k : ℕ}, X _⦋k⦌ → Fin (k + 1) → Fin (n + 1))
    (hφ : ∀ {k : ℕ} (x : X _⦋k⦌), Monotone (φ x))
    (nat : ∀ {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (x : X _⦋k⦌) (j), φ (X.map θ.op x) j = φ x (θ j)) :
    X ⟶ Δ[n] where
  app k := ↾fun x => stdSimplex.objMk (n := ⦋n⦌) (m := k)
    ⟨φ (k := k.unop.len) x, hφ (k := k.unop.len) x⟩
  naturality k l θ := by
    obtain ⟨⟨k⟩⟩ := k
    obtain ⟨⟨l⟩⟩ := l
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact stdSimplex.ext _ _ fun j => nat θ.unop x j

/-- The vertex of `Δ[n]` which is the image of a vertex of a simplex of `T`, for a map
`s : T ⟶ Δ[n]`. -/
abbrev vert {T : SSet.{u}} {n : ℕ} (s : T ⟶ Δ[n]) {k : ℕ} (x : T _⦋k⦌) (j : Fin (k + 1)) :
    Fin (n + 1) := (show (Δ[n] : SSet.{u}) _⦋k⦌ from s.app _ x) j

/-- Let `s : T ⟶ Δ[n]` be a map of simplicial sets and `θ` a simplicial operator. The image in
`Δ[n]` of the vertex `j` of the simplex `T.map θ.op x` is that of the vertex `θ j` of `x`. This is a
corollary of `CategoryTheory.NatTrans.naturality_apply`. -/
lemma vert_map {T : SSet.{u}} {n : ℕ} (s : T ⟶ Δ[n]) {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (x : T _⦋k⦌)
    (j : Fin (l + 1)) : vert s (T.map θ.op x) j = vert s x (θ j) := by
  have h : s.app _ (T.map θ.op x) = (Δ[n] : SSet.{u}).map θ.op (s.app _ x) :=
    NatTrans.naturality_apply s θ.op x
  exact congrArg (fun z : (Δ[n] : SSet.{u}) _⦋l⦌ => z j) h

/-- The images in `Δ[n]` of the vertices of a simplex of `T` form a monotone sequence. This is a
corollary of `SSet.stdSimplex.monotone_apply`. -/
lemma vert_mono {T : SSet.{u}} {n : ℕ} (s : T ⟶ Δ[n]) {k : ℕ} (x : T _⦋k⦌) :
    Monotone (vert s x) := stdSimplex.monotone_apply _

/-- Let `s`, `t` and `r` be maps from `T` to `Δ[n]` such that, on the vertices of all simplices, `r`
is at least the minimum of `s` and `t`. The homotopy from the minimum of `s` and `t` to `r`. -/
def fromMin {T : SSet.{u}} {n : ℕ} (s t r : T ⟶ Δ[n])
    (hr : ∀ {k : ℕ} (x : T _⦋k⦌) j, min (vert s x j) (vert t x j) ≤ vert r x j) :
    T ⊗ Δ[1] ⟶ Δ[n] :=
  toSimplex (fun x j => if x.2 j = 0 then min (vert s x.1 j) (vert t x.1 j) else vert r x.1 j) (by
      intro k x i j hij
      have h0 : x.2 i ≤ x.2 j := stdSimplex.monotone_apply x.2 hij
      have h1 : min (vert s x.1 i) (vert t x.1 i) ≤ min (vert s x.1 j) (vert t x.1 j) :=
        min_le_min (vert_mono s x.1 hij) (vert_mono t x.1 hij)
      change (if x.2 i = 0 then _ else _) ≤ if x.2 j = 0 then _ else _
      split_ifs with h2 h3 h3
      · exact h1
      · exact h1.trans (hr x.1 j)
      · exact absurd (Fin.le_zero_iff.mp (h3 ▸ h0)) h2
      · exact vert_mono r x.1 hij)
    (by
      intro k l θ x j
      change (if x.2 (θ j) = 0 then min (vert s (T.map θ.op x.1) j) (vert t (T.map θ.op x.1) j)
        else vert r (T.map θ.op x.1) j) = _
      rw [vert_map, vert_map, vert_map])

private lemma fromMin_one {T : SSet.{u}} {n : ℕ} (s t r : T ⟶ Δ[n]) (hr) :
    ![ι₀, ι₁] 1 ≫ fromMin s t r hr = r := by
  apply hom_ext_deg
  intro k x
  exact stdSimplex.ext _ _ fun j => rfl

private lemma fromMin_self {T : SSet.{u}} {n : ℕ} (s : T ⟶ Δ[n]) (hr) :
    fromMin s s s hr = fst _ _ ≫ s := by
  apply hom_ext_deg
  intro k x
  refine stdSimplex.ext _ _ fun j => ?_
  change (if x.2 j = 0 then min (vert s x.1 j) (vert s x.1 j) else vert s x.1 j) = vert s x.1 j
  rw [min_self]
  split_ifs <;> rfl

private lemma fromMin_natural {T T' : SSet.{u}} {m n : ℕ} (f : T' ⟶ T) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    {s t r : T ⟶ Δ[n]} {s' t' r' : T' ⟶ Δ[m]} (hs : f ≫ s = s' ≫ SSet.stdSimplex.map θ)
    (ht : f ≫ t = t' ≫ SSet.stdSimplex.map θ) (hr : f ≫ r = r' ≫ SSet.stdSimplex.map θ) (h) (h') :
    f ▷ Δ[1] ≫ fromMin s t r h = fromMin s' t' r' h' ≫ SSet.stdSimplex.map θ := by
  apply hom_ext_deg
  intro k x
  refine stdSimplex.ext _ _ fun j => ?_
  have key {a : T ⟶ Δ[n]} {a' : T' ⟶ Δ[m]} (ha : f ≫ a = a' ≫ SSet.stdSimplex.map θ) :
      vert a (f.app _ x.1) j = θ (vert a' x.1 j) :=
    congrArg (fun z : (Δ[n] : SSet.{u}) _⦋k⦌ => z j) congr($ha |>.app _ x.1)
  change (if x.2 j = 0 then min (vert s (f.app _ x.1) j) (vert t (f.app _ x.1) j)
      else vert r (f.app _ x.1) j) =
    θ (if x.2 j = 0 then min (vert s' x.1 j) (vert t' x.1 j) else vert r' x.1 j)
  rw [key hs, key ht, key hr]
  split_ifs
  · exact (θ.toOrderHom.monotone.map_min).symm
  · rfl

private lemma transport_congr {T : SSet.{u}} {e e' : T ⟶ F} {g g' : T ⊗ Δ[1] ⟶ B} (he : e = e')
    (hg : g = g') (h : ![ι₀, ι₁] c ≫ g = e ≫ q) (h' : ![ι₀, ι₁] c ≫ g' = e' ≫ q) :
    transport c e g h = transport c e' g' h' := by
  subst he hg; rfl

section Conn

variable {T : SSet.{u}} {n : ℕ} (e : T ⟶ F) (s : T ⟶ Δ[n]) (σ : Δ[n] ⟶ B) (h : e ≫ q = s ≫ σ)

omit [Fibration q] in
include h in
/-- Let `e : T ⟶ F`, `s : T ⟶ Δ[n]` and `σ : Δ[n] ⟶ B` be maps with `e ≫ q = s ≫ σ`. On `T ⊗ Δ[n]`,
the homotopy from the minimum of `s` and the second projection to `s`, followed by `σ`, takes at the
end one the value given by the first projection followed by `e ≫ q`. -/
lemma conn_aux₁ : ![ι₀, ι₁] 1 ≫ fromMin (fst _ _ ≫ s) (snd T Δ[n]) (fst _ _ ≫ s)
    (fun _ _ => min_le_left _ _) ≫ σ = (fst _ _ ≫ e) ≫ q := by
  rw [← Category.assoc, fromMin_one, Category.assoc, Category.assoc, h]

/-- Let `q : F ⟶ B` be a Kan fibration and `e : T ⟶ F`, `s : T ⟶ Δ[n]` and `σ : Δ[n] ⟶ B` maps with
`e ≫ q = s ≫ σ`. On `T ⊗ Δ[n]`, the homotopy from the minimum of `s` and the second projection to
the second projection, followed by `σ`, takes at the end zero the value given by the transport of
`e` along the homotopy of `conn_aux₁` followed by `q`. -/
lemma conn_aux₂ : ![ι₀, ι₁] 0 ≫ fromMin (fst _ _ ≫ s) (snd T Δ[n]) (snd T Δ[n])
    (fun _ _ => min_le_right _ _) ≫ σ =
      transport 1 (fst _ _ ≫ e) _ (conn_aux₁ e s σ h) ≫ q := by
  rw [transport_comp, ← Category.assoc, ← Category.assoc]
  congr 1

/-- **The connection.** Let `q : F ⟶ B` be a Kan fibration, `σ : Δ[n] ⟶ B` a simplex and `e : T ⟶ F`
a map with `e ≫ q = s ≫ σ` for some `s : T ⟶ Δ[n]`. The map from `T ⊗ Δ[n]` to `F` which moves the
points of `T`, seen in `F` over `σ`, to every other point of `σ`: its composite with `q` is the
second projection followed by `σ`, and its restriction to the graph of `s` is `e`. -/
def conn : T ⊗ Δ[n] ⟶ F := transport 0 _ _ (conn_aux₂ e s σ h)

/-- Let `q : F ⟶ B` be a Kan fibration and `e : T ⟶ F`, `s : T ⟶ Δ[n]` and `σ : Δ[n] ⟶ B` maps with
`e ≫ q = s ≫ σ`. The composite of the connection with `q` is the second projection followed by `σ`.
-/
lemma conn_comp : conn e s σ h ≫ q = snd _ _ ≫ σ := by
  rw [conn, transport_comp, ← Category.assoc]
  congr 1
  exact fromMin_one _ _ _ _

/-- The connection is natural with respect to maps of the source and to simplicial operators acting
on the simplex of the base. -/
lemma conn_natural {T' : SSet.{u}} {m : ℕ} (f : T' ⟶ T) (θ : ⦋m⦌ ⟶ ⦋n⦌) (s' : T' ⟶ Δ[m])
    (hs : f ≫ s = s' ≫ SSet.stdSimplex.map θ) :
    (f ⊗ₘ SSet.stdSimplex.map θ) ≫ conn e s σ h =
      conn (q := q) (f ≫ e) s' (SSet.stdSimplex.map θ ≫ σ)
        (by rw [Category.assoc, h, reassoc_of% hs]) := by
  have h' : (f ≫ e) ≫ q = s' ≫ SSet.stdSimplex.map θ ≫ σ := by
    rw [Category.assoc, h, reassoc_of% hs]
  let φ := f ⊗ₘ SSet.stdSimplex.map θ
  have hf : φ ≫ fst T Δ[n] = fst T' Δ[m] ≫ f := tensorHom_fst _ _
  have hs' : φ ≫ fst T Δ[n] ≫ s = (fst T' Δ[m] ≫ s') ≫ SSet.stdSimplex.map θ := by
    rw [← Category.assoc, hf, Category.assoc, hs, Category.assoc]
  have ht : φ ≫ snd T Δ[n] = snd T' Δ[m] ≫ SSet.stdSimplex.map θ := tensorHom_snd _ _
  have hg₁ := fromMin_natural φ θ hs' ht hs' (fun _ _ => min_le_left _ _)
    (fun _ _ => min_le_left _ _)
  have hg₂ := fromMin_natural φ θ hs' ht ht (fun _ _ => min_le_right _ _)
    (fun _ _ => min_le_right _ _)
  have he : φ ≫ fst T Δ[n] ≫ e = fst T' Δ[m] ≫ f ≫ e := by
    rw [← Category.assoc, hf, Category.assoc]
  have step : φ ≫ transport 1 (fst _ _ ≫ e) _ (conn_aux₁ e s σ h) =
      transport 1 (fst _ _ ≫ f ≫ e) _ (conn_aux₁ (f ≫ e) s' _ h') := by
    have h₁ : ![ι₀, ι₁] 1 ≫ φ ▷ Δ[1] ≫ fromMin (fst _ _ ≫ s) (snd T Δ[n]) (fst _ _ ≫ s)
        (fun _ _ => min_le_left _ _) ≫ σ = (φ ≫ fst _ _ ≫ e) ≫ q := by
      rw [← Category.assoc, ← comp_ends, Category.assoc, conn_aux₁ e s σ h]
      simp only [Category.assoc]
    rw [transport_natural φ _ _ (conn_aux₁ e s σ h) h₁]
    exact transport_congr he (by rw [reassoc_of% hg₁]) _ _
  have h₂ : ![ι₀, ι₁] 0 ≫ φ ▷ Δ[1] ≫ fromMin (fst _ _ ≫ s) (snd T Δ[n]) (snd T Δ[n])
      (fun _ _ => min_le_right _ _) ≫ σ =
        (φ ≫ transport 1 (fst _ _ ≫ e) _ (conn_aux₁ e s σ h)) ≫ q := by
    rw [← Category.assoc, ← comp_ends, Category.assoc, conn_aux₂ e s σ h, Category.assoc]
  change φ ≫ transport 0 _ _ (conn_aux₂ e s σ h) = _
  rw [transport_natural φ _ _ (conn_aux₂ e s σ h) h₂]
  exact transport_congr step (by rw [reassoc_of% hg₂]) _ _

/-- The restriction of the connection to the graph of `s` is the given map `e`. -/
lemma conn_diag : lift (𝟙 T) s ≫ conn e s σ h = e := by
  let φ := lift (𝟙 T) s
  have hc (r : T ⊗ Δ[n] ⟶ Δ[n]) (hr) (hφ : φ ≫ r = s) :
      φ ▷ Δ[1] ≫ fromMin (fst _ _ ≫ s) (snd T Δ[n]) r hr ≫ σ = fst _ _ ≫ e ≫ q := by
    have h1 : φ ▷ Δ[1] ≫ fromMin (fst _ _ ≫ s) (snd T Δ[n]) r hr =
        fromMin s s (φ ≫ r) (fun _ _ => by rw [hφ]; exact min_le_left _ _) := rfl
    rw [reassoc_of% h1, h]
    simp only [hφ]
    rw [fromMin_self, Category.assoc]
  have step : φ ≫ transport 1 (fst _ _ ≫ e) _ (conn_aux₁ e s σ h) = e := by
    have h₁ : ![ι₀, ι₁] 1 ≫ φ ▷ Δ[1] ≫ fromMin (fst _ _ ≫ s) (snd T Δ[n]) (fst _ _ ≫ s)
        (fun _ _ => min_le_left _ _) ≫ σ = (φ ≫ fst _ _ ≫ e) ≫ q := by
      rw [← Category.assoc, ← comp_ends, Category.assoc, conn_aux₁ e s σ h]
      simp only [Category.assoc]
    rw [transport_natural φ _ _ (conn_aux₁ e s σ h) h₁]
    exact transport_const _ _ _ (hc _ _ rfl)
  have h₂ : ![ι₀, ι₁] 0 ≫ φ ▷ Δ[1] ≫ fromMin (fst _ _ ≫ s) (snd T Δ[n]) (snd T Δ[n])
      (fun _ _ => min_le_right _ _) ≫ σ =
        (φ ≫ transport 1 (fst _ _ ≫ e) _ (conn_aux₁ e s σ h)) ≫ q := by
    rw [← Category.assoc, ← comp_ends, Category.assoc, conn_aux₂ e s σ h, Category.assoc]
  change φ ≫ transport 0 _ _ (conn_aux₂ e s σ h) = _
  rw [transport_natural φ _ _ (conn_aux₂ e s σ h) h₂]
  refine (transport_const _ _ _ ?_).trans step
  rw [step]
  exact hc _ _ rfl

end Conn

end Connection

end SSet
