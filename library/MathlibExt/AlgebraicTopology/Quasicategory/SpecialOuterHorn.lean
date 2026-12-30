/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.QuasicategoricalModels
public import Mathlib.AlgebraicTopology.Quasicategory.CompStruct
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Lifting outer horns whose first edge is an equivalence

Let `p : U ⟶ V` be an inner fibration of quasicategories. Every lifting problem of the outer horn
inclusion `Λ[n + 2, 0] ⟶ Δ[n + 2]` against `p` has a solution if the first edge of the horn is sent
to an equivalence of `U` (`SSet.exists_outerHorn_lift`).

Horns and lifting problems are described by the faces of the horn: `SSet.HornCompat` is the
compatibility of a family of faces, and `SSet.HornLift` is the lifting property, which is
equivalent to the usual one by `SSet.hornLift_iff`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

/- The simplicial identities between the faces `x j`, `j ≠ i`, of a horn of dimension `n + 1` with
missing face `i`. -/
@[expose]
def HornCompat {U : SSet.{u}} {n : ℕ} {i : Fin (n + 2)} (x : ∀ j : Fin (n + 2), j ≠ i → U _⦋n⦌) :
    Prop :=
  match n, i, x with
  | 0, _, _ => True
  | n + 1, i, x => ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      U.δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        U.δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk)

/- The right lifting property of `p` against the horn inclusion `Λ[n + 1, i] ⟶ Δ[n + 1]`, stated on
the faces of the horn. -/
@[expose]
def HornLift {U V : SSet.{u}} (p : U ⟶ V) (n : ℕ) (i : Fin (n + 2)) : Prop :=
  ∀ (x : ∀ j : Fin (n + 2), j ≠ i → U _⦋n⦌) (y : V _⦋n + 1⦌), HornCompat x →
    (∀ j hj, p.app _ (x j hj) = V.δ j y) →
    ∃ z : U _⦋n + 1⦌, (∀ j hj, U.δ j z = x j hj) ∧ p.app _ z = y

lemma hornCompat_iff {U : SSet.{u}} {n : ℕ} {i : Fin (n + 2)} (f : ∀ j : Fin (n + 2), j ≠ i →
    (Δ[n] ⟶ U)) :
    HornCompat (fun j hj => yonedaEquiv (f j hj)) ↔ horn.IsCompatible f := by
  obtain _ | n := n
  · exact Iff.rfl
  · rw [horn.isCompatible_iff]
    refine forall_congr' fun j => forall_congr' fun k => forall_congr' fun hj =>
      forall_congr' fun hk => forall_congr' fun hjk => ?_
    rw [← yonedaEquiv.injective.eq_iff, stdSimplex.yonedaEquiv_δ_comp,
      stdSimplex.yonedaEquiv_δ_comp]

lemma exists_horn_lift_of_faces {U V : SSet.{u}} {p : U ⟶ V} {n : ℕ} {i : Fin (n + 2)}
    {u : (Λ[n + 1, i] : SSet.{u}) ⟶ U} {v : Δ[n + 1] ⟶ V}
    (h : ∃ z : U _⦋n + 1⦌, (∀ j hj, U.δ j z = yonedaEquiv (horn.ι i j hj ≫ u)) ∧
      p.app _ z = yonedaEquiv v) :
    ∃ l : Δ[n + 1] ⟶ U, Λ[n + 1, i].ι ≫ l = u ∧ l ≫ p = v := by
  obtain ⟨z, h₁, h₂⟩ := h
  refine ⟨yonedaEquiv.symm z, horn.hom_ext' fun j hj => ?_, ?_⟩
  · apply yonedaEquiv.injective
    rw [← h₁, horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, h₂]

lemma app_yonedaEquiv_ι_comp {U V : SSet.{u}} {p : U ⟶ V} {n : ℕ} {i : Fin (n + 2)}
    {u : (Λ[n + 1, i] : SSet.{u}) ⟶ U} {v : Δ[n + 1] ⟶ V} (sq : u ≫ p = Λ[n + 1, i].ι ≫ v)
    (j : Fin (n + 2)) (hj : j ≠ i) :
    p.app _ (yonedaEquiv (horn.ι i j hj ≫ u)) = V.δ j (yonedaEquiv v) := by
  rw [← yonedaEquiv_comp, Category.assoc, sq, horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]

lemma hornLift_iff {U V : SSet.{u}} (p : U ⟶ V) (n : ℕ) (i : Fin (n + 2)) :
    HornLift p n i ↔ HasLiftingProperty (Λ[n + 1, i].ι : _ ⟶ Δ[n + 1]) p := by
  constructor
  · intro h
    refine ⟨fun {u v} sq => ?_⟩
    obtain ⟨l, h₁, h₂⟩ := exists_horn_lift_of_faces (h _ _
      ((hornCompat_iff _).mpr (horn.IsCompatible.of_hom u)) (app_yonedaEquiv_ι_comp sq.w))
    exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩
  · intro h x y hx hy
    have hc : horn.IsCompatible (fun j hj => yonedaEquiv.symm (x j hj)) := by
      rw [← hornCompat_iff]; simpa using hx
    have sq : CommSq hc.desc Λ[n + 1, i].ι p (yonedaEquiv.symm y) := ⟨horn.hom_ext' fun j hj => by
      apply yonedaEquiv.injective
      rw [hc.ι_desc_assoc, yonedaEquiv_comp, Equiv.apply_symm_apply, hy, horn.ι_ι_assoc,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]⟩
    refine ⟨yonedaEquiv sq.lift, fun j hj => ?_, ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc i j hj, sq.fac_left, hc.ι_desc,
        Equiv.apply_symm_apply]
    · rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

private lemma innerFibration_iff_hornLift {U V : SSet.{u}} (p : U ⟶ V) :
    InnerFibration p ↔
      ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last _ → HornLift p (n + 1) i := by
  constructor
  · intro h n i h0 h1
    rw [hornLift_iff]
    exact h.mem _ (.intro i h0 h1)
  · intro h
    refine ⟨?_⟩
    rintro _ _ _ ⟨i, h0, h1⟩
    exact (hornLift_iff _ _ _).mp (h _ i h0 h1)

/- Right fibrations: the right lifting property against the horns with a missing face of positive
index. -/
private def RightFib {U V : SSet.{u}} (p : U ⟶ V) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i → HornLift p n i

private lemma RightFib.inner {U V : SSet.{u}} {p : U ⟶ V} (h : RightFib p) : InnerFibration p :=
  (innerFibration_iff_hornLift p).mpr fun _ i h0 _ => h _ i h0

private lemma RightFib.comp {U V X : SSet.{u}} {p : U ⟶ V} {q : V ⟶ X} (h : RightFib p)
    (h' : RightFib q) : RightFib (p ≫ q) := by
  intro n i hi
  rw [hornLift_iff]
  have := (hornLift_iff _ _ _).mp (h n i hi)
  have := (hornLift_iff _ _ _).mp (h' n i hi)
  infer_instance

/-! ### Décalage at the last vertex -/

/- Adjoin a last vertex. -/
private def lastShift {n m : SimplexCategory} (f : n ⟶ m) :
    SimplexCategory.mk (n.len + 1) ⟶ SimplexCategory.mk (m.len + 1) :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (Fin.last _) (fun j => (f.toOrderHom j).castSucc)
      monotone' := by
        intro i j hij
        induction j using Fin.lastCases with
        | last => simp [Fin.le_last]
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (by simp)
          | cast i => simpa using f.toOrderHom.monotone (by simpa using hij) }

/- The functor adjoining a last vertex. -/
private def lastShiftFunctor : SimplexCategory ⥤ SimplexCategory where
  obj n := SimplexCategory.mk (n.len + 1)
  map f := lastShift f
  map_id n := by ext i; induction i using Fin.lastCases <;> simp [lastShift]
  map_comp f g := by ext i; induction i using Fin.lastCases <;> simp [lastShift]

/- The inclusion missing the last vertex. -/
private def castSuccMap (n : SimplexCategory) : n ⟶ SimplexCategory.mk (n.len + 1) :=
  SimplexCategory.Hom.mk { toFun := Fin.castSucc, monotone' := fun _ _ h => h }

private lemma castSuccMap_naturality {n m : SimplexCategory} (f : n ⟶ m) :
    castSuccMap n ≫ lastShift f = f ≫ castSuccMap m := by
  ext i
  change ((Fin.lastCases (Fin.last _) (fun j => (f.toOrderHom j).castSucc) i.castSucc :
    Fin _) : ℕ) = _
  rw [Fin.lastCases_castSucc]; rfl

private lemma castSuccMap_mk (n : ℕ) : castSuccMap ⦋n⦌ = SimplexCategory.δ (Fin.last (n + 1)) := by
  ext i
  change (i.castSucc : ℕ) = ((Fin.last (n + 1)).succAbove i : ℕ)
  rw [Fin.succAbove_last]

private lemma lastShift_δ {n : ℕ} (j : Fin (n + 2)) :
    lastShift (SimplexCategory.δ j) = SimplexCategory.δ j.castSucc := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [lastShift, SimplexCategory.δ]
  | cast i => simp [lastShift, SimplexCategory.δ, Fin.castSucc_succAbove_castSucc]

/- The décalage forgetting the last vertex. -/
private def dec (U : SSet.{u}) : SSet.{u} := lastShiftFunctor.op ⋙ U

private lemma dec_δ (U : SSet.{u}) {n : ℕ} (j : Fin (n + 2)) (x : (dec U) _⦋n + 1⦌) :
    (dec U).δ j x = U.δ j.castSucc x := by
  change U.map (lastShift (SimplexCategory.δ j)).op x = _
  rw [lastShift_δ]; rfl

variable {U V : SSet.{u}}

/- Simplices of `U` with an extension by one vertex in `V`. -/
private def decRel (p : U ⟶ V) : SSet.{u} where
  obj n := {a : V.obj (op ⦋n.unop.len + 1⦌) × U.obj n //
    V.map (castSuccMap n.unop).op a.1 = p.app _ a.2}
  map {n m} f := ↾fun a => ⟨(V.map (lastShift f.unop).op a.1.1, U.map f a.1.2), by
    have e : (castSuccMap n.unop).op ≫ f = (lastShift f.unop).op ≫ (castSuccMap m.unop).op :=
      Quiver.Hom.unop_inj (castSuccMap_naturality f.unop).symm
    have h := congrArg (V.map f) a.2
    rw [← Functor.map_comp_apply, e, Functor.map_comp_apply] at h
    exact h.trans (NatTrans.naturality_apply p f a.1.2).symm⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (Prod.ext (Functor.map_id_apply (lastShiftFunctor.op ⋙ V) n a.1.1)
      (Functor.map_id_apply U n a.1.2))
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (Prod.ext (Functor.map_comp_apply (lastShiftFunctor.op ⋙ V) f g a.1.1)
      (Functor.map_comp_apply U f g a.1.2))

/- The family of faces obtained from `x` by adding `u` as the last face. -/
private def snocFamily {n : ℕ} {i : Fin (n + 2)} (x : ∀ j : Fin (n + 2), j ≠ i → U _⦋n + 1⦌)
    (u : U _⦋n + 1⦌) : ∀ j : Fin (n + 3), j ≠ i.castSucc → U _⦋n + 1⦌ :=
  Fin.lastCases (fun _ => u) (fun j hj => x j fun h => hj (h ▸ rfl))

@[simp] private lemma snocFamily_last {n : ℕ} {i : Fin (n + 2)}
    (x : ∀ j : Fin (n + 2), j ≠ i → U _⦋n + 1⦌) (u : U _⦋n + 1⦌) (h) :
    snocFamily x u (Fin.last _) h = u := by
  simp [snocFamily]

@[simp] private lemma snocFamily_castSucc {n : ℕ} {i : Fin (n + 2)}
    (x : ∀ j : Fin (n + 2), j ≠ i → U _⦋n + 1⦌) (u : U _⦋n + 1⦌) (j : Fin (n + 2)) (h) :
    snocFamily x u j.castSucc h = x j (fun h' => h (h' ▸ rfl)) := by
  simp [snocFamily]

private lemma snocFamily_compat {n : ℕ} {i : Fin (n + 2)}
    {x : ∀ j : Fin (n + 2), j ≠ i → U _⦋n + 1⦌} {u : U _⦋n + 1⦌} (hx : HornCompat (U := dec U) x)
    (hu : ∀ j hj, U.δ (Fin.last _) (x j hj) = U.δ j u) : HornCompat (snocFamily x u) := by
  intro j k hj hk hjk
  induction j using Fin.lastCases with
  | last => exact absurd hjk (by simp [Fin.le_last])
  | cast j =>
    induction k using Fin.lastCases with
    | last =>
      rw [snocFamily_last, snocFamily_castSucc]
      exact hu j _
    | cast k =>
      rw [snocFamily_castSucc, snocFamily_castSucc]
      have hjk' : j < k := by simpa using hjk
      obtain _ | n := n
      · exfalso
        have h1 : j ≠ i := fun h' => hj (h' ▸ rfl)
        have h2 : k ≠ i := fun h' => hk (h' ▸ rfl)
        omega
      · have h := hx j k (fun h' => hj (h' ▸ rfl)) (fun h' => hk (h' ▸ rfl)) hjk'
        exact (dec_δ U (k.pred (Fin.ne_zero_of_lt hjk')) _).symm.trans
          (h.trans (dec_δ U (j.castPred (Fin.ne_last_of_lt hjk')) _))

private lemma HornCompat.map {n : ℕ} {i : Fin (n + 2)} {x : ∀ j : Fin (n + 2), j ≠ i → U _⦋n⦌}
    (hx : HornCompat x) (f : U ⟶ V) : HornCompat (fun j hj => f.app _ (x j hj)) := by
  obtain _ | n := n
  · trivial
  · intro j k hj hk hjk
    exact (δ_naturality_apply f _ _).symm.trans
      ((congrArg (fun a => f.app _ a) (hx j k hj hk hjk)).trans (δ_naturality_apply f _ _))

/- The map from the décalage of `U` to the relative décalage of `p`. -/
private def decTo (p : U ⟶ V) : dec U ⟶ decRel p where
  app n := ↾fun x => ⟨(p.app _ x, U.map (castSuccMap n.unop).op x),
    (NatTrans.naturality_apply p _ x).symm⟩
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro x
    have e : (castSuccMap n.unop).op ≫ f = (lastShift f.unop).op ≫ (castSuccMap m.unop).op :=
      Quiver.Hom.unop_inj (castSuccMap_naturality f.unop).symm
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change p.app _ (U.map (lastShift f.unop).op x) = V.map (lastShift f.unop).op (p.app _ x)
      exact NatTrans.naturality_apply p (lastShift f.unop).op x
    change U.map (castSuccMap m.unop).op (U.map (lastShift f.unop).op x) =
      U.map f (U.map (castSuccMap n.unop).op x)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, e]

/- The projection forgetting the added vertex. -/
private def decProj (p : U ⟶ V) : decRel p ⟶ U where
  app _ := ↾fun a => a.1.2
  naturality _ _ _ := rfl

/- The projection to the décalage of the base. -/
private def decFst (p : U ⟶ V) : decRel p ⟶ dec V where
  app _ := ↾fun a => a.1.1
  naturality _ _ _ := rfl

private lemma decProj_decTo (p : U ⟶ V) {n : ℕ} (x : (dec U) _⦋n⦌) :
    (decProj p).app _ ((decTo p).app _ x) = U.δ (Fin.last (n + 1)) x :=
  congrArg (fun f => U.map (Quiver.Hom.op f) x) (castSuccMap_mk n)

private lemma decRel_prop (p : U ⟶ V) {n : ℕ} (a : (decRel p) _⦋n⦌) :
    V.δ (Fin.last (n + 1)) a.1.1 = p.app _ a.1.2 :=
  (congrArg (fun f => V.map (Quiver.Hom.op f) a.1.1) (castSuccMap_mk n)).symm.trans a.2

/- Construct a simplex of the relative décalage. -/
private def decRelMk (p : U ⟶ V) {n : ℕ} (y : V _⦋n + 1⦌) (u : U _⦋n⦌)
    (h : V.δ (Fin.last (n + 1)) y = p.app _ u) : (decRel p) _⦋n⦌ :=
  ⟨(y, u), (congrArg (fun f => V.map (Quiver.Hom.op f) y) (castSuccMap_mk n)).trans h⟩

private lemma decTo_rightFib (p : U ⟶ V) [hp : InnerFibration p] : RightFib (decTo p) := by
  intro n i hi x y hx hy
  have h₁ : ∀ j hj, p.app _ (x j hj) = V.δ j.castSucc y.1.1 := fun j hj =>
    (congrArg (fun a => (decFst p).app _ a) (hy j hj)).trans (dec_δ V j _)
  have h₂ : ∀ j hj, U.δ (Fin.last _) (x j hj) = U.δ j y.1.2 := fun j hj =>
    (decProj_decTo p _).symm.trans (congrArg (fun a => (decProj p).app _ a) (hy j hj))
  obtain ⟨z, hz, hz'⟩ := (innerFibration_iff_hornLift p).mp hp n i.castSucc (by simpa using hi)
    (Fin.castSucc_lt_last i) (snocFamily x y.1.2) y.1.1 (snocFamily_compat hx h₂) (by
      intro j hj
      induction j using Fin.lastCases with
      | last => rw [snocFamily_last]; exact (decRel_prop p y).symm
      | cast j => rw [snocFamily_castSucc]; exact h₁ _ _)
  refine ⟨z, fun j hj => ?_, ?_⟩
  · refine (dec_δ U j _).trans ((hz j.castSucc fun h => hj (Fin.castSucc_injective _ h)).trans ?_)
    rw [snocFamily_castSucc]
  · refine Subtype.ext (Prod.ext hz' ?_)
    refine (decProj_decTo p z).trans ((hz _ (Fin.castSucc_lt_last i).ne').trans ?_)
    rw [snocFamily_last]

private lemma quasicategory_fill [Quasicategory V] {n : ℕ} (i : Fin (n + 3)) (h0 : 0 < i)
    (h1 : i < Fin.last _) (x : ∀ j : Fin (n + 3), j ≠ i → V _⦋n + 1⦌) (hx : HornCompat x) :
    ∃ z : V _⦋n + 2⦌, ∀ j hj, V.δ j z = x j hj := by
  have h := (quasicategory_iff_of_isTerminal (CartesianMonoidalCategory.toUnit V)
    CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  obtain ⟨z, hz, -⟩ := (innerFibration_iff_hornLift _).mp h _ i h0 h1 x PUnit.unit hx
    (fun _ _ => rfl)
  exact ⟨z, hz⟩

private lemma decProj_rightFib (p : U ⟶ V) [Quasicategory V] : RightFib (decProj p) := by
  intro n i hi x y hx hy
  obtain ⟨z, hz⟩ := quasicategory_fill i.castSucc (by simpa using hi) (Fin.castSucc_lt_last i)
    (snocFamily (U := V) (fun j hj => (x j hj).1.1) (p.app _ y))
    (snocFamily_compat (hx.map (decFst p)) (by
      intro j hj
      refine (decRel_prop p (x j hj)).trans ((congrArg _ (hy j hj)).trans ?_)
      exact δ_naturality_apply p j y))
  refine ⟨decRelMk p z y ?_, fun j hj => ?_, rfl⟩
  · rw [hz _ (Fin.castSucc_lt_last i).ne', snocFamily_last]
  · refine Subtype.ext (Prod.ext ?_ (hy j hj).symm)
    refine (dec_δ V j z).trans ((hz j.castSucc fun h => hj (Fin.castSucc_injective _ h)).trans ?_)
    rw [snocFamily_castSucc]

open MathlibExt.AlgebraicTopology.QuasicategoricalModels

private lemma quasicategory_of_rightFib {p : U ⟶ V} (hp : RightFib p) [Quasicategory V] :
    Quasicategory U :=
  haveI := hp.inner
  quasicategory_of_innerFibration p

section simplicialIdentities
variable (X : SSet.{u})

lemma δ_one_δ_two (b : X _⦋2⦌) : X.δ 1 (X.δ 2 b) = X.δ 1 (X.δ 1 b) :=
  δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl b

lemma δ_zero_δ_two (b : X _⦋2⦌) : X.δ 0 (X.δ 2 b) = X.δ 1 (X.δ 0 b) :=
  δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) b

lemma δ_zero_δ_one (b : X _⦋2⦌) : X.δ 0 (X.δ 1 b) = X.δ 0 (X.δ 0 b) :=
  δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl b

end simplicialIdentities

private lemma RightFib.fill_two {p : U ⟶ V} (hp : RightFib p) (a b : U _⦋1⦌) (c : V _⦋2⦌)
    (h : U.δ 0 a = U.δ 0 b) (ha : p.app _ a = V.δ 0 c) (hb : p.app _ b = V.δ 1 c) :
    ∃ z : U _⦋2⦌, U.δ 0 z = a ∧ U.δ 1 z = b ∧ p.app _ z = c := by
  obtain ⟨z, hz, hz'⟩ := hp 1 2 (by decide) (fun j _ => if j = 0 then a else b) c (by
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ :=
      (by decide : ∀ j k : Fin 3, j ≠ 2 → k ≠ 2 → j < k → j = 0 ∧ k = 1) j k hj hk hjk
    simpa using h) (by
    intro j hj
    obtain rfl | rfl := (by decide : ∀ j : Fin 3, j ≠ 2 → j = 0 ∨ j = 1) j hj
    · simpa using ha
    · simpa using hb)
  exact ⟨z, by simpa using hz 0 (by decide), by simpa using hz 1 (by decide), hz'⟩

private lemma RightFib.fill_one {p : U ⟶ V} (hp : RightFib p) (u : U _⦋0⦌) (e : V _⦋1⦌)
    (h : p.app _ u = V.δ 0 e) : ∃ g : U _⦋1⦌, U.δ 0 g = u ∧ p.app _ g = e := by
  obtain ⟨z, hz, hz'⟩ := hp 0 1 (by decide) (fun _ _ => u) e trivial (by
    intro j hj
    obtain rfl := (by decide : ∀ j : Fin 2, j ≠ 1 → j = 0) j hj
    exact h)
  exact ⟨z, hz 0 (by decide), hz'⟩

private lemma RightFib.lift_equivalence {p : U ⟶ V} (hp : RightFib p) (u : U _⦋0⦌) {e : V _⦋1⦌}
    (he : IsEquivalenceEdge V e) (h : p.app _ u = V.δ 1 e) :
    ∃ e' : U _⦋1⦌, U.δ 1 e' = u ∧ p.app _ e' = e := by
  obtain ⟨g, a, -, ha₂, ha₀, ha₁, -⟩ := he
  obtain ⟨g', hg, hg'⟩ := hp.fill_one u g (by
    rw [h, ← ha₀, ← δ_zero_δ_one, ha₁]
    exact (δ_comp_σ_self_apply (S := V) (0 : Fin 1) _).symm)
  obtain ⟨z, -, hz₁, hz⟩ := hp.fill_two g' (U.σ 0 u) a
    (hg.trans (δ_comp_σ_self_apply (S := U) (0 : Fin 1) _).symm) (hg'.trans ha₀.symm) (by
      rw [ha₁, ← h]; exact σ_naturality_apply p (0 : Fin 1) u)
  refine ⟨U.δ 2 z, ?_, ?_⟩
  · rw [δ_one_δ_two, hz₁]; exact δ_comp_σ_succ_apply (S := U) (0 : Fin 1) u
  · rw [← ha₂, ← hz]; exact δ_naturality_apply p (2 : Fin 3) z

private lemma exists_inverse_of_isEquivalenceEdge {e : V _⦋1⦌} (he : IsEquivalenceEdge V e) :
    ∃ (g : V _⦋1⦌) (b : V _⦋2⦌), IsEquivalenceEdge V g ∧ V.δ 2 b = g ∧ V.δ 0 b = e ∧
      V.δ 1 b = V.σ 0 (V.δ 0 e) := by
  obtain ⟨g, a, b, ha₂, ha₀, ha₁, hb₂, hb₀, hb₁⟩ := he
  refine ⟨g, b, ⟨e, b, a, hb₂, hb₀, ?_, ha₂, ha₀, ?_⟩, hb₂, hb₀, hb₁⟩
  · rw [hb₁, ← hb₂, δ_one_δ_two, hb₁]
    exact congrArg (V.σ 0) (δ_comp_σ_succ_apply (S := V) (0 : Fin 1) _).symm
  · rw [ha₁, ← ha₀, ← δ_zero_δ_one, ha₁]
    exact congrArg (V.σ 0) (δ_comp_σ_self_apply (S := V) (0 : Fin 1) _).symm

private lemma RightFib.exists_rightInverse {p : U ⟶ V} (hp : RightFib p) {e : U _⦋1⦌}
    (he : IsEquivalenceEdge V (p.app _ e)) :
    ∃ (g : U _⦋1⦌) (b : U _⦋2⦌), IsEquivalenceEdge V (p.app _ g) ∧ U.δ 2 b = g ∧ U.δ 0 b = e ∧
      U.δ 1 b = U.σ 0 (U.δ 0 e) := by
  obtain ⟨g, b, hg, hb₂, hb₀, hb₁⟩ := exists_inverse_of_isEquivalenceEdge he
  obtain ⟨z, hz₀, hz₁, hz⟩ := hp.fill_two e (U.σ 0 (U.δ 0 e)) b
    (δ_comp_σ_self_apply (S := U) (0 : Fin 1) _).symm hb₀.symm (by
      rw [hb₁, ← δ_naturality_apply]; exact σ_naturality_apply p (0 : Fin 1) _)
  refine ⟨U.δ 2 z, z, ?_, rfl, hz₀, hz₁⟩
  have : p.app _ (U.δ 2 z) = g := by
    rw [← hb₂, ← hz]; exact δ_naturality_apply p (2 : Fin 3) z
  rwa [this]

private lemma RightFib.isEquivalenceEdge_of_map {p : U ⟶ V} (hp : RightFib p) [Quasicategory U]
    {e : U _⦋1⦌} (he : IsEquivalenceEdge V (p.app _ e)) : IsEquivalenceEdge U e := by
  obtain ⟨g, b, hg, hb₂, hb₀, hb₁⟩ := hp.exists_rightInverse he
  obtain ⟨g', b', -, hb'₂, hb'₀, hb'₁⟩ := hp.exists_rightInverse hg
  have h0 : U.δ 0 g = U.δ 1 e := by rw [← hb₂, ← hb₀, δ_zero_δ_two]
  have h1 : U.δ 1 g = U.δ 0 e := by
    rw [← hb₂, δ_one_δ_two, hb₁]; exact δ_comp_σ_succ_apply (S := U) (0 : Fin 1) _
  have h2 : U.δ 0 g' = U.δ 0 e := by rw [← hb'₂, ← h1, ← hb'₀, δ_zero_δ_two]
  have h3 : U.δ 1 g' = U.δ 1 e := by
    rw [← hb'₂, δ_one_δ_two, hb'₁, ← h0]; exact δ_comp_σ_succ_apply (S := U) (0 : Fin 1) _
  let E : Edge (U.δ 1 e) (U.δ 0 e) := .mk e
  let G : Edge (U.δ 0 e) (U.δ 1 e) := .mk g h1 h0
  let G' : Edge (U.δ 1 e) (U.δ 0 e) := .mk g' h3 h2
  let B : Edge.CompStruct G E (.id _) := .mk b hb₂ hb₀ hb₁
  let B' : Edge.CompStruct G' G (.id _) := .mk b' hb'₂ hb'₀ (by rw [hb'₁, h0]; rfl)
  have H : Edge.HomotopyR E G' := Edge.assoc B' B (.compId G')
  have K : Edge.HomotopyR (E.comp G) (.id _) := Edge.assoc' H (E.compStruct G) B'
  let A : Edge.CompStruct E G (.id _) := (E.compStruct G).unique' K.homotopyL
  exact ⟨g, A.simplex, b, A.d₂, A.d₀, A.d₁, hb₂, hb₀, hb₁⟩

/- The edge from the vertex `0` to the vertex `1` of the standard simplex of dimension `n + 1`. -/
@[expose]
def firstEdge (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 1⦌ := edgeInclusion (n := ⦋n + 1⦌) 0 1 (Fin.zero_le _)

lemma firstEdge_zero : firstEdge 0 = 𝟙 _ := by
  ext i; fin_cases i <;> rfl

lemma firstEdge_comp_δ (n : ℕ) (j : Fin (n + 3)) (hj : 2 ≤ j.val) :
    firstEdge n ≫ SimplexCategory.δ j = firstEdge (n + 1) := by
  ext i
  change (Fin.succAbove j (if i = 0 then 0 else 1) : ℕ) =
    ((if i = 0 then 0 else 1 : Fin (n + 3)) : ℕ)
  have hj' : ∀ k : Fin (n + 2), k.val ≤ 1 → (Fin.succAbove j k : ℕ) = k := fun k hk => by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)]; simp
  split
  · rw [hj' _ (by simp)]; simp
  · rw [hj' _ (by simp)]; simp

private lemma lastShift_firstEdge (n : ℕ) :
    castSuccMap ⦋1⦌ ≫ lastShift (firstEdge n) = firstEdge n ≫ SimplexCategory.δ (Fin.last _) := by
  rw [castSuccMap_naturality, castSuccMap_mk]

/- Let `p : U ⟶ V` be an inner fibration of quasicategories. Let `x j`, for `j ≠ 0`, be a
compatible family of faces in `U` of a simplex of dimension `n + 2`, lying over the faces of a
simplex `y` of `V`. If the edge from the vertex `0` to the vertex `1` in this family is an
equivalence of `U`, then the family consists of the faces of a simplex `z` of `U` over `y`. -/
theorem exists_outerHorn_lift (n : ℕ) {U V : SSet.{u}} (p : U ⟶ V) [InnerFibration p]
    [Quasicategory V] (x : ∀ j : Fin (n + 3), j ≠ 0 → U _⦋n + 1⦌) (y : V _⦋n + 2⦌)
    (hx : HornCompat x) (hy : ∀ j hj, p.app _ (x j hj) = V.δ j y)
    (h : IsEquivalenceEdge U (U.map (firstEdge n).op (x (Fin.last _) (Fin.last_pos.ne')))) :
    ∃ z : U _⦋n + 2⦌, (∀ j hj, U.δ j z = x j hj) ∧ p.app _ z = y := by
  induction n generalizing U V with
  | zero =>
    have : Quasicategory U := quasicategory_of_innerFibration p
    rw [firstEdge_zero, op_id, Functor.map_id_apply] at h
    have := quasicategory_of_rightFib (decProj_rightFib p)
    let e : (decRel p) _⦋1⦌ := decRelMk p y (x (Fin.last _) (Fin.last_pos.ne')) (hy _ _).symm
    have he : IsEquivalenceEdge _ e := (decProj_rightFib p).isEquivalenceEdge_of_map h
    obtain ⟨z, hz, hz'⟩ := (decTo_rightFib p).lift_equivalence (x 1 (by decide)) he
      (Subtype.ext (Prod.ext ((hy _ _).trans (dec_δ V 1 _).symm)
        ((decProj_decTo p _).trans (hx 1 (Fin.last _) (by decide) (by decide) (by decide)))))
    refine ⟨z, ?_, congrArg (fun a => (decFst p).app _ a) hz'⟩
    intro j hj
    obtain rfl | rfl := (by decide : ∀ j : Fin 3, j ≠ 0 → j = 1 ∨ j = 2) j hj
    · exact (dec_δ U 1 z).symm.trans hz
    · exact (decProj_decTo p z).symm.trans (congrArg (fun a => (decProj p).app _ a) hz')
  | succ n ih =>
    have hU : Quasicategory U := quasicategory_of_innerFibration p
    have := quasicategory_of_rightFib (decProj_rightFib p)
    have := quasicategory_of_rightFib (decTo_rightFib p)
    have := (decTo_rightFib p).inner
    obtain ⟨z, hz, hz'⟩ := ih (decTo p)
      (fun j hj => x j.castSucc fun h => hj (Fin.castSucc_injective _ h))
      (decRelMk p y (x (Fin.last _) (Fin.last_pos.ne')) (hy _ _).symm) (by
        intro j k hj hk hjk
        refine (dec_δ U _ _).trans (Eq.trans ?_ (dec_δ U _ _).symm)
        exact hx j.castSucc k.castSucc _ _ (by simpa using hjk)) (by
        intro j hj
        refine Subtype.ext (Prod.ext ((hy _ _).trans (dec_δ V j _).symm) ?_)
        exact (decProj_decTo p _).trans
          (hx j.castSucc (Fin.last _) _ _ (Fin.castSucc_lt_last j))) (by
        refine ((decTo_rightFib p).comp (decProj_rightFib p)).isEquivalenceEdge_of_map ?_
        have key : U.δ (Fin.last (n + 2)) (x (Fin.last (n + 2)).castSucc (by simp [Fin.ext_iff])) =
            U.δ (Fin.last (n + 2)) (x (Fin.last (n + 3)) (Fin.last_pos.ne')) :=
          hx _ (Fin.last _) _ _ (Fin.castSucc_lt_last _)
        have e₁ : ∀ a : U _⦋n + 2⦌,
            U.map (castSuccMap ⦋1⦌).op (U.map (lastShift (firstEdge n)).op a) =
              U.map (firstEdge n).op (U.δ (Fin.last _) a) := fun a => by
          change _ = U.map _ (U.map _ a)
          rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
            lastShift_firstEdge]
        have e₂ : ∀ a : U _⦋n + 2⦌, U.map (firstEdge n).op (U.δ (Fin.last _) a) =
            U.map (firstEdge (n + 1)).op a := fun a => by
          change U.map _ (U.map _ a) = _
          rw [← Functor.map_comp_apply, ← op_comp, firstEdge_comp_δ _ _ (by simp)]
        change IsEquivalenceEdge U
          (U.map (castSuccMap ⦋1⦌).op (U.map (lastShift (firstEdge n)).op _))
        rw [e₁, key, e₂]
        exact h)
    refine ⟨z, ?_, congrArg (fun a => (decFst p).app _ a) hz'⟩
    intro j hj
    induction j using Fin.lastCases with
    | last => exact (decProj_decTo p z).symm.trans (congrArg (fun a => (decProj p).app _ a) hz')
    | cast j => exact (dec_δ U j z).symm.trans (hz j fun h => hj (by rw [h]; rfl))

end SSet
