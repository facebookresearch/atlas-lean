/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.WaldhausenFlagLifting
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Mixing

/-!
# The extensions of a flag by the last vertex

Let `F` be an exact functor between abelian categories which sends the objects of `P` to objects of
`Q` and satisfies `IsArtinReesLocalization P Q F`, and let `x` be a flag over an exact flag `W` with
objects in `Q`. The simplicial set of the extensions of `x` by vertices over the last vertex of `W`
has contractible realization.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WaldhausenExactFlags

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorMix Opposite Simplicial
open MathlibExt.ArtinRees SSet.OrdinalSum
open MathlibExt.AlgebraicTopology.StableInfinityMultiSConstruction (interval_eq_of_endpoints)

universe u v w

variable {C D : Type u} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]
  {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} {m : ℕ} {W : SLevel Q m}

section MixWith

variable (hiso : ∀ {X Y : C}, (X ≅ Y) → P X → P Y) {k : SimplexCategory} (s : FlagPart P F W k)
  (A' : SLevel P k.len) (ζ : s.flag.obj ≅ A'.obj) (χ : Arrow (Fin (k.len + 1)) → Fin 2)
  (hχ : ∀ {a b}, (a ⟶ b) → χ a ≤ χ b)

include hiso in
/-- The flag over `W` whose objects are those of the flag `s` where `χ` is zero and those of an
isomorphic exact flag `A'` where `χ` is one, for a function `χ` to `{0, 1}` which does not decrease
along maps of intervals. -/
private def FlagPart.mixWith : FlagPart P F W k :=
  have := isIso_fromSource ζ.hom χ hχ fun _ _ => inferInstance
  { vertex := s.vertex
    flag := ⟨mix ζ.hom χ hχ, s.isSFlag.of_iso hiso (asIso (fromSource ζ.hom χ hχ))⟩
    iso := Functor.isoWhiskerRight (asIso (fromSource ζ.hom χ hχ)).symm F ≪≫ s.iso }

private lemma FlagPart.fromSource_mixWith (a : Arrow (Fin (k.len + 1))) :
    F.map ((fromSource ζ.hom χ hχ).app a) ≫ (s.mixWith hiso A' ζ χ hχ).iso.hom.app a =
      s.iso.hom.app a := by
  have := isIso_fromSource ζ.hom χ hχ fun _ _ => inferInstance
  change _ ≫ F.map ((asIso (fromSource ζ.hom χ hχ)).inv.app a) ≫ s.iso.hom.app a = _
  rw [← Category.assoc, ← F.map_comp, ← NatTrans.comp_app]
  have h : fromSource ζ.hom χ hχ ≫ (asIso (fromSource ζ.hom χ hχ)).inv = 𝟙 _ :=
    (asIso (fromSource ζ.hom χ hχ)).hom_inv_id
  rw [h]
  exact (congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _)

private lemma FlagPart.mixWith_congr {ζ' : s.flag.obj ≅ A'.obj} (hζ : ζ = ζ')
    {χ' : Arrow (Fin (k.len + 1)) → Fin 2} (h : ∀ a, χ a = χ' a)
    (hχ' : ∀ {a b}, (a ⟶ b) → χ' a ≤ χ' b) :
    s.mixWith hiso A' ζ χ hχ = s.mixWith hiso A' ζ' χ' hχ' := by
  obtain rfl : χ = χ' := funext h
  subst hζ
  rfl

private lemma FlagPart.mixWith_res {l : SimplexCategory} (θ : l ⟶ k) :
    (s.mixWith hiso A' ζ χ hχ).res θ = (s.res θ).mixWith hiso
      ((restrictFunctor P θ.toOrderHom).obj A')
      (Functor.isoWhiskerLeft (orderFunctor θ.toOrderHom).mapArrow ζ)
      (fun a => χ ((orderFunctor θ.toOrderHom).mapArrow.obj a))
      (fun f => hχ ((orderFunctor θ.toOrderHom).mapArrow.map f)) := by
  refine FlagPart.mk_ext (s.vertex.comp θ.toOrderHom) (𝟙 _) (fun a => rfl) (fun a => rfl)
    fun a => ?_
  let a' := (orderFunctor θ.toOrderHom).mapArrow.obj a
  have := isIso_fromSource ζ.hom χ hχ fun _ _ => inferInstance
  have h1 : IsIso ((fromSource ζ.hom χ hχ).app a') := inferInstance
  rw [← cancel_epi (F.map ((fromSource ζ.hom χ hχ).app a'))]
  refine Eq.trans ?_ (s.fromSource_mixWith hiso A' ζ χ hχ a').symm
  have h2 := (s.res θ).fromSource_mixWith hiso ((restrictFunctor P θ.toOrderHom).obj A')
    (Functor.isoWhiskerLeft (orderFunctor θ.toOrderHom).mapArrow ζ)
    (fun a => χ ((orderFunctor θ.toOrderHom).mapArrow.obj a))
    (fun f => hχ ((orderFunctor θ.toOrderHom).mapArrow.map f)) a
  refine Eq.trans (congrArg (_ ≫ ·) ?_) h2
  exact (congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _)

end MixWith

section SameRow

variable {n k : ℕ} {x : FlagPart P F W ⦋n⦌}

/-- The map from an interval of an extension to the interval up to the last vertex. -/
private def extToLast (z : (flagExtensions x) _⦋k⦌) (j : Fin (n + 1 + k + 1)) :
    (orderFunctor (extFlag z).vertex).mapArrow.obj ((rowInc _).obj j) ⟶
      interval (x.vertex 0) (Fin.last m) (Fin.le_last _) :=
  Arrow.homMk (homOfLE (ext_vertex_inl z 0).le) (homOfLE (Fin.le_last _))

private lemma mono_extToLast (z : (flagExtensions x) _⦋k⦌) (j : Fin (n + 1 + k + 1)) :
    Mono (W.obj.map (extToLast z j)) := mono_map_of_left W _ (ext_vertex_inl z 0)

variable {z z' : (flagExtensions x) _⦋k⦌} (h : total z = total z')

include h

private lemma row_obj_eq (j : Fin (n + 1 + k + 1)) :
    (extFlag z).row.obj j = (extFlag z').row.obj j := by
  rcases sum_cases j with ⟨i, rfl⟩ | ⟨b, rfl⟩
  · exact (ext_row_inl z i).symm.trans (ext_row_inl z' i)
  · exact congrArg (fun T => (T.obj b).obj) h

private lemma row_map_eq {i j : Fin (n + 1 + k + 1)} (f : i ⟶ j) :
    (extFlag z).row.map f ≫ eqToHom (row_obj_eq h j) =
      eqToHom (row_obj_eq h i) ≫ (extFlag z').row.map f := by
  have h₀ {i j : Fin (n + 1)} (f : (inl n k i : Fin (n + 1 + k + 1)) ⟶ inl n k j) :
      (extFlag z).row.map f ≫ eqToHom (row_obj_eq h _) =
        eqToHom (row_obj_eq h _) ≫ (extFlag z').row.map f := by
    let g : i ⟶ j := homOfLE f.le
    rw [← cancel_epi (eqToHom (ext_row_inl z i)), ← Category.assoc, ← ext_row_map z g f,
      Category.assoc, eqToHom_trans, ← Category.assoc, eqToHom_trans, ext_row_map z' g f]
  have h₁ (b : Fin (k + 1)) : (extFlag z).row.map (toBack n b) ≫ eqToHom (row_obj_eq h _) =
      eqToHom (row_obj_eq h _) ≫ (extFlag z').row.map (toBack n b) := by
    have key {A B : ObjectExtension P F (lastMapHom x)} (e : A = B) :
        A.inc ≫ eqToHom (congrArg ObjectExtension.obj e) = B.inc := by subst e; simp
    have h1 := key (congrArg (fun T => T.obj b) h)
    rw [← cancel_epi (eqToHom (ext_row_inl z (Fin.last n)))]
    refine (Category.assoc _ _ _).symm.trans (h1.trans ?_)
    rw [← Category.assoc, eqToHom_trans]
    rfl
  rcases sum_cases i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases sum_cases j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact h₀ f
  · have e : f = (homOfLE ((inl n k).toOrderHom.monotone (Fin.le_last a)) :
        (inl n k a : Fin (n + 1 + k + 1)) ⟶ inl n k (Fin.last n)) ≫ toBack n b :=
      Subsingleton.elim _ _
    rw [e, Functor.map_comp, Functor.map_comp, Category.assoc, h₁, ← Category.assoc, h₀,
      Category.assoc]
  · exact absurd f.le (not_le.mpr (inl_lt_inr b a))
  · have key {A B : Fin (k + 1) ⥤ ObjectExtension P F (lastMapHom x)} (e : A = B) {a b}
        (g : a ⟶ b) :
        (A.map g).hom ≫ eqToHom (congrArg (fun T => (T.obj b).obj) e) =
          eqToHom (congrArg (fun T => (T.obj a).obj) e) ≫ (B.map g).hom := by subst e; simp
    exact key h (homOfLE (Nat.le_of_add_le_add_right f.le) : a ⟶ b)

private lemma row_iso_eq (j : Fin (n + 1 + k + 1)) :
    F.map (eqToHom (row_obj_eq h j)) ≫ (extFlag z').iso.hom.app ((rowInc _).obj j) ≫
        W.obj.map (extToLast z' j) =
      (extFlag z).iso.hom.app ((rowInc _).obj j) ≫ W.obj.map (extToLast z j) := by
  rcases sum_cases j with ⟨i, rfl⟩ | ⟨b, rfl⟩
  · have key (z : (flagExtensions x) _⦋k⦌) : F.map (eqToHom (ext_row_inl z i)) ≫
        (extFlag z).iso.hom.app ((rowInc _).obj (inl n k i)) ≫
          W.obj.map (extToLast z (inl n k i)) =
        x.iso.hom.app ((rowInc n).obj i) ≫ W.obj.map (rowToLast x i) := by
      rw [← Category.assoc, ext_iso, Category.assoc, ← W.obj.map_comp]
      exact congrArg (_ ≫ W.obj.map ·) (Subsingleton.elim _ _)
    rw [← cancel_epi (F.map (eqToHom (ext_row_inl z i))), key z, ← key z', ← Category.assoc,
      ← F.map_comp, eqToHom_trans]
  · have key {A B : ObjectExtension P F (lastMapHom x)} (e : A = B) :
        F.map (eqToHom (congrArg ObjectExtension.obj e)) ≫ B.iso.hom = A.iso.hom := by
      subst e; simp
    exact key (congrArg (fun T => T.obj b) h)

/-- The isomorphism between two flags with the same row. -/
private def rowIso : (extFlag z).flag.obj ≅ (extFlag z').flag.obj :=
  extendRowIso (extFlag z).isSFlag (extFlag z').isSFlag
    (NatIso.ofComponents (fun j => eqToIso (row_obj_eq h j)) fun f => row_map_eq h f)

private lemma rowIso_row (j : Fin (n + 1 + k + 1)) :
    (rowIso h).hom.app ((rowInc _).obj j) = eqToHom (row_obj_eq h j) :=
  extendRow_row (extFlag z).isSFlag (extFlag z').isSFlag _ j

omit h in
private lemma front_obj_eq (a : Arrow (Fin (n + 1))) :
    (extFlag z).flag.obj.obj ((opFunctor (inl n k)).mapArrow.obj a) =
      (extFlag z').flag.obj.obj ((opFunctor (inl n k)).mapArrow.obj a) :=
  congrArg (fun s => s.flag.obj.obj a) ((ext_front z).trans (ext_front z').symm)

private lemma rowIso_front (a : Arrow (Fin (n + 1))) :
    (rowIso h).hom.app ((opFunctor (inl n k)).mapArrow.obj a) =
      eqToHom (front_obj_eq (z := z) (z' := z') a) := by
  have h1 := (ext_front z).trans (ext_front z').symm
  have h2 : ((extFlag z).res (inl n k)).flag.obj =
      ((extFlag z').res (inl n k)).flag.obj :=
    congrArg (fun s => s.flag.obj) h1
  have h3 : Functor.whiskerLeft (opFunctor (inl n k)).mapArrow (rowIso h).hom =
      eqToHom h2 := by
    refine flag_hom_ext ((extFlag z).res (inl n k)).isSFlag fun b => ?_
    rw [eqToHom_app]
    exact rowIso_row h (inl n k b)
  exact (congr(NatTrans.app $h3 a)).trans (eqToHom_app _ _)

end SameRow

section Mixing

variable {n k : ℕ}

/-- The index deciding which of two flags is used on an interval: the first one on the front. -/
private def backIndex (n : ℕ) {k : ℕ} (χ : (Δ[1] : SSet.{w}) _⦋k⦌)
    (a : Arrow (Fin (n + 1 + k + 1))) : Fin 2 :=
  min (frontBack n k a.right) (χ (collapseFront n k a.right))

private lemma backIndex_mono (χ : (Δ[1] : SSet.{w}) _⦋k⦌) {a b : Arrow (Fin (n + 1 + k + 1))}
    (f : a ⟶ b) : backIndex n χ a ≤ backIndex n χ b :=
  min_le_min ((frontBack n k).toOrderHom.monotone (leOfHom f.right))
    (SSet.stdSimplex.monotone_apply χ ((collapseFront n k).toOrderHom.monotone (leOfHom f.right)))

private lemma backIndex_front (χ : (Δ[1] : SSet.{w}) _⦋k⦌) (a : Arrow (Fin (n + 1))) :
    backIndex n χ ((opFunctor (inl n k)).mapArrow.obj a) = 0 := by
  have h : frontBack n k (inl n k a.right) = 0 := frontBack_inl a.right
  exact (congrArg (min · _) h).trans (min_eq_left (Fin.zero_le _))

private lemma backIndex_back (χ : (Δ[1] : SSet.{w}) _⦋k⦌) {a : Arrow (Fin (n + 1 + k + 1))}
    {b : Fin (k + 1)} (hb : a.right = inr n k b) : backIndex n χ a = χ b := by
  have h : frontBack n k (inr n k b) = 1 := frontBack_inr b
  have h' : collapseFront n k (inr n k b) = b := collapseFront_inr b
  change min (frontBack n k a.right) (χ (collapseFront n k a.right)) = _
  rw [hb, h, h']
  exact min_eq_right (Fin.le_last _)

private lemma backIndex_shift {l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (χ : (Δ[1] : SSet.{w}) _⦋k⦌)
    (a : Arrow (Fin (n + 1 + l + 1))) :
    backIndex n χ ((orderFunctor (shift n θ).toOrderHom).mapArrow.obj a) =
      backIndex n ((Δ[1] : SSet.{w}).map θ.op χ) a := by
  rcases sum_cases a.right with ⟨i, hi⟩ | ⟨b, hb⟩
  · have h1 : ((orderFunctor (shift n θ).toOrderHom).mapArrow.obj a).right =
        inl n k i := (congrArg (shift n θ) hi).trans (shift_inl n θ i)
    have h {k : ℕ} (χ : (Δ[1] : SSet.{w}) _⦋k⦌) {a : Arrow (Fin (n + 1 + k + 1))}
        (h : a.right = inl n k i) : backIndex n χ a = 0 := by
      have h' : frontBack n k a.right = 0 := by rw [h]; exact frontBack_inl i
      exact (congrArg (min · _) h').trans (min_eq_left (Fin.zero_le _))
    rw [h _ h1, h _ hi]
  · have h1 : ((orderFunctor (shift n θ).toOrderHom).mapArrow.obj a).right =
        inr n k (θ b) := (congrArg (shift n θ) hb).trans (shift_inr n θ b)
    rw [backIndex_back _ h1, backIndex_back _ hb]
    rfl

variable {x : FlagPart P F W ⦋n⦌}

/-- The total objects of two flags agree if there is a map which is the identity on the rows. -/
private lemma total_eq_of_hom {z y : (flagExtensions x) _⦋k⦌}
    (u : (extFlag z).flag.obj ⟶ (extFlag y).flag.obj)
    (hobj : ∀ j, (extFlag z).row.obj j = (extFlag y).row.obj j)
    (hu : ∀ j, u.app ((rowInc _).obj j) = eqToHom (hobj j))
    (hiso : ∀ j, F.map (u.app ((rowInc _).obj j)) ≫ (extFlag y).iso.hom.app ((rowInc _).obj j) ≫
        W.obj.map (extToLast y j) =
      (extFlag z).iso.hom.app ((rowInc _).obj j) ≫ W.obj.map (extToLast z j)) :
    total z = total y := by
  have hn {i j : Fin (n + 1 + k + 1)} (f : i ⟶ j) : (extFlag z).row.map f ≫ eqToHom (hobj j) =
      eqToHom (hobj i) ≫ (extFlag y).row.map f := by
    rw [← hu, ← hu]; exact u.naturality _
  refine ObjectExtension.functor_ext (fun b => ObjectExtension.ext_of_eq (hobj _) ?_ ?_)
    fun {b b'} f => hn _
  · change (eqToHom _ ≫ (extFlag z).row.map _) ≫ _ = eqToHom _ ≫ (extFlag y).row.map _
    rw [Category.assoc, hn, eqToHom_trans_assoc]
  · have h1 := hiso (inr n k b)
    rw [hu] at h1
    exact h1

variable (hiso : ∀ {X Y : C}, (X ≅ Y) → P X → P Y)

section

variable {z z' : (flagExtensions x) _⦋k⦌} (h : total z = total z') (χ : (Δ[1] : SSet.{w}) _⦋k⦌)

/-- The flag mixing two flags with the same row. -/
private def mixFlag : FlagPart P F W ⦋n + 1 + k⦌ :=
  (extFlag z).mixWith hiso (extFlag z').flag (rowIso h) (backIndex n χ) (backIndex_mono χ)

/-- The map from the first flag to the mixed flag. -/
private def toMixFlag : (extFlag z).flag.obj ⟶ (mixFlag hiso h χ).flag.obj :=
  fromSource (rowIso h).hom (backIndex n χ) (backIndex_mono χ)

private lemma toMixFlag_of_zero {a : Arrow (Fin (n + 1 + k + 1))} (ha : backIndex n χ a = 0) :
    ∃ e : (extFlag z).flag.obj.obj a = (mixFlag hiso h χ).flag.obj.obj a,
      (toMixFlag hiso h χ).app a = eqToHom e :=
  ⟨(pick_of_eq_zero ha _ _).symm, fromSource_app_zero _ _ _ ha _⟩

private lemma toMixFlag_row (j : Fin (n + 1 + k + 1)) :
    ∃ e : (extFlag z).row.obj j = (mixFlag hiso h χ).row.obj j,
      (toMixFlag hiso h χ).app ((rowInc _).obj j) = eqToHom e := by
  have h01 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  rcases h01 (backIndex n χ ((rowInc _).obj j)) with h' | h'
  · exact toMixFlag_of_zero hiso h χ h'
  · have e : (extFlag z').row.obj j = (mixFlag hiso h χ).row.obj j := (pick_of_eq_one h' _ _).symm
    refine ⟨(row_obj_eq h j).trans e, ?_⟩
    refine (fromSource_app_one (rowIso h).hom _ (backIndex_mono χ) h' e).trans ?_
    exact (congrArg (· ≫ _) (rowIso_row h j)).trans (eqToHom_trans _ _)

private lemma toMixFlag_iso (a : Arrow (Fin (n + 1 + k + 1))) :
    F.map ((toMixFlag hiso h χ).app a) ≫ (mixFlag hiso h χ).iso.hom.app a =
      (extFlag z).iso.hom.app a := FlagPart.fromSource_mixWith _ _ _ _ _ _ a

private lemma mixFlag_front : (mixFlag hiso h χ).res (inl n k) = x := by
  refine Eq.trans ?_ (ext_front z)
  symm
  refine FlagPart.mk_ext ((extFlag z).vertex.comp (inl n k).toOrderHom)
    (Functor.whiskerLeft (opFunctor (inl n k)).mapArrow (toMixFlag hiso h χ))
    (fun a => (toMixFlag_of_zero hiso h χ (backIndex_front χ a)).choose)
    (fun a => (toMixFlag_of_zero hiso h χ (backIndex_front χ a)).choose_spec)
    fun a => toMixFlag_iso hiso h χ _

/-- The mixture of two extensions with the same total objects. -/
private def mixExt : (flagExtensions x) _⦋k⦌ := ⟨mixFlag hiso h χ, mixFlag_front hiso h χ, z.2.2⟩

private lemma total_mixExt : total (mixExt hiso h χ) = total z := by
  symm
  refine total_eq_of_hom (toMixFlag hiso h χ) (fun j => (toMixFlag_row hiso h χ j).choose)
    (fun j => (toMixFlag_row hiso h χ j).choose_spec) fun j => ?_
  rw [← Category.assoc]
  exact congrArg (· ≫ _) (toMixFlag_iso hiso h χ _)

private lemma mixExt_zero (hχ : ∀ i, χ i = 0) : mixExt hiso h χ = z := by
  have h0 (a) : backIndex n χ a = 0 :=
    (congrArg (min _ ·) (hχ _)).trans (min_eq_right (Fin.zero_le _))
  refine Subtype.ext ?_
  symm
  exact FlagPart.mk_ext (extFlag z).vertex (toMixFlag hiso h χ)
    (fun a => (toMixFlag_of_zero hiso h χ (h0 a)).choose)
    (fun a => (toMixFlag_of_zero hiso h χ (h0 a)).choose_spec)
    fun a => toMixFlag_iso hiso h χ a

/-- The map from the mixed flag to the second flag. -/
private def ofMixFlag : (mixFlag hiso h χ).flag.obj ⟶ (extFlag z').flag.obj :=
  toTarget (rowIso h).hom (backIndex n χ) (backIndex_mono χ)

private lemma toMixFlag_ofMixFlag : toMixFlag hiso h χ ≫ ofMixFlag hiso h χ = (rowIso h).hom :=
  fromSource_toTarget _ _ _

private lemma ofMixFlag_of_one (hχ : ∀ i, χ i = 1) (a : Arrow (Fin (n + 1 + k + 1))) :
    ∃ e : (mixFlag hiso h χ).flag.obj.obj a = (extFlag z').flag.obj.obj a,
      (ofMixFlag hiso h χ).app a = eqToHom e := by
  rcases sum_cases a.right with ⟨i, hi⟩ | ⟨b, hb⟩
  · obtain ⟨a₀, rfl⟩ : ∃ a₀, (opFunctor (inl n k)).mapArrow.obj a₀ = a := by
      have h1 : a.left ≤ inl n k i := hi ▸ leOfHom a.hom
      rcases sum_cases a.left with ⟨i', hi'⟩ | ⟨b, hb⟩
      · rw [hi'] at h1
        exact ⟨interval i' i h1, interval_eq_of_endpoints _ (leOfHom a.hom) hi'.symm hi.symm⟩
      · rw [hb] at h1
        exact absurd h1 (not_le.mpr (inl_lt_inr i b))
    have h' := backIndex_front (n := n) χ a₀
    have e : (mixFlag hiso h χ).flag.obj.obj ((opFunctor (inl n k)).mapArrow.obj a₀) =
      (extFlag z).flag.obj.obj ((opFunctor (inl n k)).mapArrow.obj a₀) :=
        pick_of_eq_zero h' _ _
    refine ⟨e.trans (front_obj_eq (z := z) (z' := z') a₀), ?_⟩
    refine (toTarget_app_zero (rowIso h).hom _ (backIndex_mono χ) h' e).trans ?_
    exact (congrArg (_ ≫ ·) (rowIso_front h a₀)).trans (eqToHom_trans _ _)
  · have h' : backIndex n χ a = 1 := (backIndex_back χ hb).trans (hχ b)
    exact ⟨pick_of_eq_one h' _ _, toTarget_app_one _ _ _ h' _⟩

include hiso in
private lemma mixExt_one (hF : ∀ X, P X → Q (F.obj X)) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (hχ : ∀ i, χ i = 1) : mixExt hiso h χ = z' := by
  have hv : (extFlag z).vertex = (extFlag z').vertex := by
    refine OrderHom.ext _ _ (funext fun j => ?_)
    rcases sum_cases j with ⟨i, rfl⟩ | ⟨b, rfl⟩
    · exact (ext_vertex_inl z i).trans (ext_vertex_inl z' i).symm
    · exact (ext_vertex_inr z b).trans (ext_vertex_inr z' b).symm
  refine Subtype.ext ?_
  refine FlagPart.ext_row hF (s := mixFlag hiso h χ) hv (ofMixFlag hiso h χ)
    (fun a => (ofMixFlag_of_one hiso h χ hχ a).choose)
    (fun a => (ofMixFlag_of_one hiso h χ hχ a).choose_spec) (fun b => extToLast z b)
    (fun b => extToLast z' b) (mono_extToLast z') fun b => ?_
  have h1 := isIso_fromSource (rowIso h).hom (backIndex n χ) (backIndex_mono χ)
    fun _ _ => inferInstance
  have h2 : IsIso ((toMixFlag hiso h χ).app ((rowInc _).obj b)) := by
    change IsIso ((fromSource (rowIso h).hom (backIndex n χ) (backIndex_mono χ)).app _)
    infer_instance
  rw [← cancel_epi (F.map ((toMixFlag hiso h χ).app ((rowInc _).obj b))), ← Category.assoc,
    ← F.map_comp, ← NatTrans.comp_app, toMixFlag_ofMixFlag, rowIso_row, row_iso_eq h b,
    ← Category.assoc]
  exact congrArg (· ≫ _) (toMixFlag_iso hiso h χ _).symm

end

private lemma rowIso_shift {l : ℕ} {z z' : (flagExtensions x) _⦋k⦌} (h : total z = total z')
    (θ : ⦋l⦌ ⟶ ⦋k⦌)
    (h' : total ((flagExtensions x).map θ.op z) = total ((flagExtensions x).map θ.op z')) :
    Functor.isoWhiskerLeft (orderFunctor (shift n θ).toOrderHom).mapArrow (rowIso h) =
      rowIso h' := by
  refine Iso.ext (flag_hom_ext (extFlag ((flagExtensions x).map θ.op z)).isSFlag fun b => ?_)
  refine Eq.trans ?_ (rowIso_row h' b).symm
  have key {a : Arrow (Fin (n + 1 + k + 1))} {j} (e : a = (rowInc _).obj j) (e') :
      (rowIso h).hom.app a = eqToHom e' := by subst e; exact rowIso_row h j
  exact key (interval_eq_of_endpoints _ _ (shift_zero θ) rfl) _

private lemma mixExt_map {l : ℕ} {z z' : (flagExtensions x) _⦋k⦌} (h : total z = total z')
    (θ : ⦋l⦌ ⟶ ⦋k⦌)
    (h' : total ((flagExtensions x).map θ.op z) = total ((flagExtensions x).map θ.op z'))
    (χ : (Δ[1] : SSet.{w}) _⦋k⦌) :
    (flagExtensions x).map θ.op (mixExt hiso h χ) =
      mixExt hiso h' ((Δ[1] : SSet.{w}).map θ.op χ) := by
  refine Subtype.ext ?_
  change (mixFlag hiso h χ).res (shift n θ) = mixFlag hiso h' _
  refine (FlagPart.mixWith_res hiso _ _ _ _ _ _).trans ?_
  exact FlagPart.mixWith_congr hiso _ _ _ _ _ (rowIso_shift h θ h')
    (fun a => backIndex_shift θ χ a) _

end Mixing

section Contraction

variable {n : ℕ} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (hF : ∀ X, P X → Q (F.obj X)) (h : IsArtinReesLocalization P Q F) (x : FlagPart P F W ⦋n⦌)

include hF h

/-- The chain of total objects determines an extension up to a contractible choice. -/
private theorem realizationEquiv_totalMap : SSet.RealizationEquiv (totalMap x) :=
  SSet.realizationEquiv_of_mixing (totalMap x)
    (fun τ => exists_lift hF x h.iso h.cokernel τ)
    (fun _ _ h' χ => mixExt h.iso h' χ)
    (fun _ _ h' χ => total_mixExt h.iso h' χ)
    (fun _ _ h' χ hχ => mixExt_zero h.iso h' χ hχ)
    (fun _ _ h' χ hχ => mixExt_one h.iso h' χ hF hχ)
    fun θ _ _ h' h'' χ => mixExt_map h.iso h' θ h'' χ

/-- **Extensions of a flag by the last vertex.** Let `F` be an exact functor between abelian
categories which sends the objects of `P` to objects of `Q` and satisfies
`IsArtinReesLocalization P Q F`, and let `x` be a flag over an exact flag `W` with objects in `Q`.
The simplicial set of the extensions of `x` by vertices over the last vertex of `W` has contractible
realization. -/
theorem contractibleSpace_flagExtensions :
    ContractibleSpace (SSet.toTop.obj (flagExtensions x)) := by
  have := ObjectExtension.isCofiltered (v := lastMapHom x) h (x.isSFlag.1 _) (W.property.1 _)
  have := SSet.contractibleSpace_nerve (ObjectExtension P F (lastMapHom x))
  exact (realizationEquiv_totalMap hF h x).contractibleSpace

end Contraction

end MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
