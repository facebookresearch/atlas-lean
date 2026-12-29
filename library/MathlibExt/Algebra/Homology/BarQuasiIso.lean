/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.BarFunctor
public import MathlibExt.Algebra.Homology.TriangularSum
import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeModuleCat

/-!
# Quasi-isomorphisms and the direct-sum bar

In an abelian category with enough injectives, apply the triangular
acyclicity criterion to the cone of a map preserving each summand
of a decomposition indexed by natural numbers. For bar resolutions
the resulting test involves only the vertical maps in each length.
-/

@[expose] public noncomputable section

namespace CategoryTheory.TriangularSum

open Limits Preadditive CochainComplex

variable {C : Type*} [Category* C] [Abelian C]
  {X Y : CochainComplex C ℤ} {P Q : ℕ → CochainComplex C ℤ}
  (f : X ⟶ Y) (g : ∀ n, P n ⟶ Q n)
  (j : ∀ n i, (P n).X i ⟶ X.X i) (k : ∀ n i, (Q n).X i ⟶ Y.X i)

/-- Map from degree `i` of the cone of `g n` to degree `i` of the cone of `f`,
using `j n (i + 1)` on the shifted source and `k n i` on the target. -/
def coneLeg (n : ℕ) (i : ℤ) : (mappingCone (g n)).X i ⟶ (mappingCone f).X i :=
  (mappingCone.fst (g n)).1.v i (i + 1) rfl ≫ j n (i + 1) ≫
    (mappingCone.inl f).v (i + 1) i (by simp) +
  (mappingCone.snd (g n)).v i i (add_zero i) ≫ k n i ≫ (mappingCone.inr f).f i

/-- The source part of `coneLeg` acts by the given map in degree `i + 1`,
by `mappingCone.inl_v_fst_v` and `mappingCone.inl_v_snd_v`. -/
@[reassoc (attr := simp)]
lemma inl_coneLeg (n : ℕ) (i : ℤ) :
    (mappingCone.inl (g n)).v (i + 1) i (by simp) ≫ coneLeg f g j k n i =
      j n (i + 1) ≫ (mappingCone.inl f).v (i + 1) i (by simp) := by
  simp [coneLeg, comp_add]

/-- The target part of `coneLeg` acts by the given map in degree `i`,
by `mappingCone.inr_f_fst_v` and `mappingCone.inr_f_snd_v`. -/
@[reassoc (attr := simp)]
lemma inr_coneLeg (n : ℕ) (i : ℤ) :
    (mappingCone.inr (g n)).f i ≫ coneLeg f g j k n i =
      k n i ≫ (mappingCone.inr f).f i := by
  simp [coneLeg, comp_add]

/-- Two termwise coproduct decompositions give the termwise coproduct
decomposition of the cone, using `mappingCone.ext_from` for uniqueness. -/
def coneSum
    (sj : ∀ i, IsColimit (Cofan.mk (X.X i) (fun n => j n i) : Cofan (fun n => (P n).X i)))
    (sk : ∀ i, IsColimit (Cofan.mk (Y.X i) (fun n => k n i) : Cofan (fun n => (Q n).X i)))
    (i : ℤ) :
    IsColimit (Cofan.mk ((mappingCone f).X i) (fun n => coneLeg f g j k n i) :
      Cofan (fun n => (mappingCone (g n)).X i)) := by
  let a (s : Cofan (fun n => (mappingCone (g n)).X i)) : X.X (i + 1) ⟶ s.pt :=
    Cofan.IsColimit.desc (sj (i + 1))
      (fun n => (mappingCone.inl (g n)).v (i + 1) i (by simp) ≫ s.inj n)
  let b (s : Cofan (fun n => (mappingCone (g n)).X i)) : Y.X i ⟶ s.pt :=
    Cofan.IsColimit.desc (sk i) (fun n => (mappingCone.inr (g n)).f i ≫ s.inj n)
  refine Cofan.IsColimit.mk _ (fun s =>
    (mappingCone.fst f).1.v i (i + 1) rfl ≫ a s +
      (mappingCone.snd f).v i i (add_zero i) ≫ b s) ?_ ?_
  · intro s n
    apply mappingCone.ext_from (g n) (i + 1) i rfl
    · change _ ≫ coneLeg f g j k n i ≫ _ = _
      simp only [inl_coneLeg_assoc, comp_add, mappingCone.inl_v_fst_v_assoc,
        mappingCone.inl_v_snd_v_assoc, zero_comp, comp_zero, add_zero]
      exact Cofan.IsColimit.fac (sj (i + 1)) _ n
    · change _ ≫ coneLeg f g j k n i ≫ _ = _
      simp only [inr_coneLeg_assoc, comp_add, mappingCone.inr_f_fst_v_assoc,
        mappingCone.inr_f_snd_v_assoc, zero_comp, comp_zero, zero_add]
      exact Cofan.IsColimit.fac (sk i) _ n
  · intro s l hl
    change ∀ n, coneLeg f g j k n i ≫ l = s.inj n at hl
    apply mappingCone.ext_from f (i + 1) i rfl
    · simp only [comp_add, mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc,
        zero_comp, add_zero]
      apply Cofan.IsColimit.hom_ext (sj (i + 1))
      intro n
      change j n (i + 1) ≫ _ = _
      rw [← inl_coneLeg_assoc f g j k, hl]
      exact (Cofan.IsColimit.fac (sj (i + 1))
        (fun l => (mappingCone.inl (g l)).v (i + 1) i (by simp) ≫ s.inj l) n).symm
    · simp only [comp_add, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
        zero_comp, zero_add]
      apply Cofan.IsColimit.hom_ext (sk i)
      intro n
      change k n i ≫ _ = _
      rw [← inr_coneLeg_assoc f g j k, hl]
      exact (Cofan.IsColimit.fac (sk i) (fun l => (mappingCone.inr (g l)).f i ≫ s.inj l) n).symm

/-- A map respecting two triangular decompositions termwise has triangular
cone, with diagonal the cones of the component maps. -/
lemma cone_triangular (tj : IsTriangular X P j) (tk : IsTriangular Y Q k)
    (comm : ∀ n i, j n i ≫ f.f i = (g n).f i ≫ k n i) :
    IsTriangular (mappingCone f) (fun n => mappingCone (g n)) (coneLeg f g j k) := by
  intro n i A z hz
  have h₁ (m : ℕ) (hm : m < n) :
      j m (i + 1 + 1) ≫ (mappingCone.inl f).v (i + 1 + 1) (i + 1) (by simp) ≫ z = 0 := by
    rw [← inl_coneLeg_assoc f g j k, hz m hm, comp_zero]
  have h₂ (m : ℕ) (hm : m < n) : k m (i + 1) ≫ (mappingCone.inr f).f (i + 1) ≫ z = 0 := by
    rw [← inr_coneLeg_assoc f g j k, hz m hm, comp_zero]
  apply mappingCone.ext_from (g n) (i + 1) i rfl
  · rw [inl_coneLeg_assoc, mappingCone.inl_v_d_assoc _ _ _ (i + 1 + 1) _ (by simp),
      mappingCone.inl_v_d_assoc _ _ _ (i + 1 + 1) _ (by simp)]
    simp only [sub_comp, Category.assoc, comp_sub, inl_coneLeg_assoc, inr_coneLeg_assoc]
    rw [tj n _ _ _ h₁, ← Category.assoc (j n _) (f.f _), comm, Category.assoc]
  · rw [inr_coneLeg_assoc, mappingCone.inr_f_d_assoc, mappingCone.inr_f_d_assoc,
      inr_coneLeg_assoc, tk n _ _ _ h₂]

/-- For cochain complexes in an abelian category with enough injectives, a map
respecting triangular decompositions indexed by the natural numbers and inducing
a quasi-isomorphism on each diagonal summand is a quasi-isomorphism. -/
theorem quasiIso [EnoughInjectives C]
    (sj : ∀ i, IsColimit (Cofan.mk (X.X i) (fun n => j n i) : Cofan (fun n => (P n).X i)))
    (sk : ∀ i, IsColimit (Cofan.mk (Y.X i) (fun n => k n i) : Cofan (fun n => (Q n).X i)))
    (tj : IsTriangular X P j) (tk : IsTriangular Y Q k)
    (comm : ∀ n i, j n i ≫ f.f i = (g n).f i ≫ k n i)
    (hg : ∀ n, QuasiIso (g n)) : QuasiIso f := by
  rw [CochainComplex.quasiIso_iff_acyclic_mappingCone]
  exact acyclic _ _ _ (coneSum f g j k sj sk) (cone_triangular f g j k tj tk comm)
    (fun n => (CochainComplex.quasiIso_iff_acyclic_mappingCone _).mp (hg n))

end CategoryTheory.TriangularSum

namespace CategoryTheory.BarTotal

open Limits Preadditive

variable {C : Type*} [Category* C] [Preadditive C] (G : C ⥤ C) [G.Additive]
  (X : CochainComplex C ℤ)

/-- The length-`n` column of the augmented bar, with its signed vertical differential. -/
abbrev column : ℕ → CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  Nat.rec (𝟭 _) fun _ V => V ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    shiftFunctor (CochainComplex C ℤ) (1 : ℤ)

/-- Each shifted column has precisely the terms of the corresponding word length. -/
def termIso : ∀ (n : ℕ) (i : ℤ), ((column G n).obj X).X i ≅ word G X n i
  | 0, _ => Iso.refl _
  | n + 1, i => G.mapIso (termIso n (i + 1))

private lemma column_d (n : ℕ) (i : ℤ) :
    ((column G (n + 1)).obj X).d i (i + 1) =
      -G.map (((column G n).obj X).d (i + 1) (i + 1 + 1)) := by
  change (1 : ℤ).negOnePow • G.map (((column G n).obj X).d (i + 1) (i + 1 + 1)) = _
  simp

variable [HasColimitsOfShape (Discrete ℕ) C] [PreservesColimitsOfShape (Discrete ℕ) G]

/-- Inclusion of one vertically shifted column into the augmented total. -/
def leg (n : ℕ) (i : ℤ) : ((column G n).obj X).X i ⟶ total G X i :=
  (termIso G X n i).hom ≫ inc G X i n

/-- Adding a free layer to a column prepends a letter to the included word. -/
lemma leg_succ (n : ℕ) (i : ℤ) :
    leg G X (n + 1) i = G.map (leg G X n (i + 1)) ≫ cons G X i := by
  unfold leg
  rw [termIso, G.map_comp, Category.assoc, inc_cons]
  rfl

omit [PreservesColimitsOfShape (Discrete ℕ) G] in
/-- The shifted columns form a coproduct by `Sigma.ι_comp_desc` and
`Sigma.hom_ext`, transporting the terms along `termIso`. -/
def legSum (i : ℤ) :
    IsColimit (Cofan.mk (total G X i) (fun n => leg G X n i) :
      Cofan (fun n => ((column G n).obj X).X i)) := by
  refine Cofan.IsColimit.mk _ (fun s =>
    Sigma.desc (fun n => (termIso G X n i).inv ≫ s.inj n)) ?_ ?_
  · intro s n
    change leg G X n i ≫ _ = _
    rw [leg, inc, Category.assoc, Sigma.ι_comp_desc, Iso.hom_inv_id_assoc]
  · intro s l hl
    apply Sigma.hom_ext (f := fun n => word G X n i)
    intro n
    change ∀ n, leg G X n i ≫ l = s.inj n at hl
    rw [Sigma.ι_comp_desc, ← hl, leg, inc, Category.assoc, Iso.inv_hom_id_assoc]

variable {G} (ε : G ⟶ 𝟭 C)

omit [PreservesColimitsOfShape (Discrete ℕ) G] in
private lemma leg_zero (i : ℤ) : leg G X 0 i = inc G X i 0 := by
  rw [leg, termIso, Iso.refl_hom, Category.id_comp]

private lemma leg_d (n : ℕ) (i : ℤ) :
    ∃ a : ((column G (n + 1)).obj X).X i ⟶ ((column G n).obj X).X (i + 1),
      leg G X (n + 1) i ≫ d X ε i =
        ((column G (n + 1)).obj X).d i (i + 1) ≫ leg G X (n + 1) (i + 1) +
          a ≫ leg G X n (i + 1) := by
  induction n generalizing i with
  | zero =>
    refine ⟨ε.app (X.X (i + 1)), ?_⟩
    rw [leg_succ, leg_succ, Category.assoc, cons_d, comp_sub, ε.naturality, Functor.id_map,
      ← G.map_comp_assoc, leg_zero, leg_zero, inc_d, G.map_comp, column_d, neg_comp,
      Category.assoc, sub_eq_neg_add]
    rfl
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (i + 1)
    let b : G.obj (((column G (n + 1)).obj X).X (i + 1)) ⟶
        (𝟭 C).obj (((column G (n + 1)).obj X).X (i + 1)) := G.map a
    refine ⟨ε.app (((column G (n + 1)).obj X).X (i + 1)) - b, ?_⟩
    unfold b
    rw [leg_succ, leg_succ G X (n + 1), Category.assoc, cons_d, comp_sub, ε.naturality,
      Functor.id_map, ← G.map_comp_assoc, ha, G.map_add, add_comp, G.map_comp, G.map_comp,
      column_d G X (n + 1), neg_comp, sub_comp, Category.assoc, Category.assoc,
      ← leg_succ G X n]
    rw [add_comm (G.map _ ≫ _), ← sub_sub, sub_eq_neg_add]

variable {X} {Y : CochainComplex C ℤ} (f : X ⟶ Y)

private lemma leg_totalMap (n : ℕ) (i : ℤ) :
    leg G X n i ≫ totalMap G f i = ((column G n).map f).f i ≫ leg G Y n i := by
  induction n generalizing i with
  | zero => rw [leg_zero, leg_zero, inc_totalMap, wordMap]; rfl
  | succ n ih =>
    rw [leg_succ, leg_succ, Category.assoc, cons_totalMap, ← G.map_comp_assoc, ih,
      G.map_comp, Category.assoc]
    rfl

variable {D : Type*} [Category* D] [Abelian D] (H : C ⥤ D) [H.Additive] (X)

/-- Let `C` be preadditive with countable coproducts and `G` an additive endofunctor preserving
them. For `ε : G ⟶ 𝟭 C` and any additive functor `H` to an abelian category, the image of the
bar differential under `H` is triangular by word length with the shifted columns mapped by
`G ⋙ H` on the diagonal. -/
theorem bar_triangular : TriangularSum.IsTriangular
    ((H.mapHomologicalComplex _).obj (bar X ε))
    (fun n => ((G ⋙ H).mapHomologicalComplex _).obj ((column G n).obj X))
    (fun n i => H.map (G.map (leg G X n i))) := by
  intro n i A z hz
  change H.map (G.map (leg G X n i)) ≫ H.map ((bar X ε).d i (i + 1)) ≫ z =
    H.map (G.map (((column G n).obj X).d i (i + 1))) ≫
      H.map (G.map (leg G X n (i + 1))) ≫ z
  have hd : (bar X ε).d i (i + 1) = barD X ε i :=
    CochainComplex.of_d _ (barD X ε) _
  rw [hd, ← H.map_comp_assoc, barD, comp_sub, ε.naturality_assoc,
    Functor.id_map, ← G.map_comp]
  cases n with
  | zero =>
    rw [leg_zero, inc_d, inc_rest, comp_zero, sub_zero, G.map_comp, H.map_comp,
      Category.assoc, leg_zero]
    rfl
  | succ n =>
    obtain ⟨a, ha⟩ := leg_d X ε n i
    have hz' : H.map (G.map (leg G X n (i + 1))) ≫ z = 0 := hz n n.lt_succ_self
    rw [ha, G.map_add, G.map_comp, G.map_comp, leg_succ G X n i, Category.assoc,
      cons_rest, Category.comp_id]
    simp only [H.map_sub, H.map_add, H.map_comp, add_comp, sub_comp, Category.assoc, hz',
      comp_zero, add_zero, sub_zero]

omit [HasColimitsOfShape (Discrete ℕ) C] [PreservesColimitsOfShape (Discrete ℕ) G] in
private lemma column_quasiIso [CategoryWithHomology C] [G.PreservesHomology]
    [QuasiIso f] (n : ℕ) : QuasiIso ((column G n).map f) := by
  induction n with
  | zero => exact ‹QuasiIso f›
  | succ n ih =>
    exact (CochainComplex.quasiIso_shift_iff
      ((G.mapHomologicalComplex _).map ((column G n).map f)) (1 : ℤ)).mpr (by infer_instance)

variable {X}

/-- If the additive functors `G` and `H` preserve countable coproducts and
`G` and `G ⋙ H` preserve homology, then applying the bar resolution for
`ε : G ⟶ 𝟭 C` followed by `H` preserves quasi-isomorphisms of unbounded
cochain complexes. The source is preadditive with homology and countable
coproducts and the target is abelian with enough injectives. -/
theorem quasiIso_barMap [CategoryWithHomology C] [EnoughInjectives D]
    [PreservesColimitsOfShape (Discrete ℕ) H] [G.PreservesHomology]
    [(G ⋙ H).PreservesHomology] [QuasiIso f] :
    QuasiIso ((H.mapHomologicalComplex _).map (barMap f ε)) := by
  refine TriangularSum.quasiIso _
    (P := fun n => ((G ⋙ H).mapHomologicalComplex _).obj ((column G n).obj X))
    (Q := fun n => ((G ⋙ H).mapHomologicalComplex _).obj ((column G n).obj Y))
    (fun n => ((G ⋙ H).mapHomologicalComplex _).map ((column G n).map f)) _ _
    (fun i => isColimitCofanMkObjOfIsColimit (G ⋙ H) _ _ (legSum G X i))
    (fun i => isColimitCofanMkObjOfIsColimit (G ⋙ H) _ _ (legSum G Y i))
    (bar_triangular X ε H) (bar_triangular Y ε H) ?_ ?_
  · intro n i
    exact (H.map_comp _ _).symm.trans (congrArg H.map (show G.map (leg G X n i) ≫
      G.map (totalMap G f i) = G.map (((column G n).map f).f i) ≫ G.map (leg G Y n i) by
        rw [← G.map_comp, leg_totalMap, G.map_comp]) |>.trans (H.map_comp _ _))
  · intro n
    have := column_quasiIso (G := G) X f n
    infer_instance

end CategoryTheory.BarTotal
