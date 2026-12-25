/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleTower
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Near cycles with their original later-filtration witness

The pullback of the differential `F^p_n → F^p_(n+1)` along the actual
inclusion `F^(p+r)_(n+1) → F^p_(n+1)` retains both a near cycle and a witness
for its differential in the later filtration piece. Its maps use the original
decreasing diagram. No kernel/cokernel comparison or exactness is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CochainComplex.DecreasingDiagram.PullbackModel

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

/-- The differential of the filtration piece `p` from degree `n` to degree `n + 1`. -/
abbrev differential (p n : ℤ) := (F.obj (op p)).d n (n + 1)

/-- The inclusion of the filtration piece `p + r` into the filtration piece `p` in degree `n +
1`. -/
abbrev laterInclusion (p : ℤ) (r : ℕ) (n : ℤ) :=
  (inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)

/-- The original pullback of the differential and later-filtration inclusion. -/
abbrev obj (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)] : C :=
  pullback (differential F p n) (laterInclusion F p r n)

/-- The near-cycle component in the original filtration piece. -/
abbrev ι (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)] :
    obj F p r n ⟶ (F.obj (op p)).X n :=
  pullback.fst _ _

/-- The original witness for the differential in the later filtration piece. -/
abbrev witness (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)] :
    obj F p r n ⟶ (F.obj (op (p + (r : ℤ)))).X (n + 1) :=
  pullback.snd _ _

/-- The differential of the near-cycle component is the inclusion of its witness. -/
@[reassoc]
theorem condition (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)] :
    ι F p r n ≫ differential F p n = witness F p r n ≫ laterInclusion F p r n :=
  pullback.condition

/-- A cycle component and an actual later-filtration witness give the lift. -/
abbrev lift {W : C} (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)]
    (a : W ⟶ (F.obj (op p)).X n)
    (b : W ⟶ (F.obj (op (p + (r : ℤ)))).X (n + 1))
    (h : a ≫ differential F p n = b ≫ laterInclusion F p r n) : W ⟶ obj F p r n :=
  pullback.lift a b h

/-- The near-cycle component of a lift is the given map. -/
@[reassoc (attr := simp)]
theorem lift_ι {W : C} (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)]
    (a : W ⟶ (F.obj (op p)).X n)
    (b : W ⟶ (F.obj (op (p + (r : ℤ)))).X (n + 1))
    (h : a ≫ differential F p n = b ≫ laterInclusion F p r n) :
    lift F p r n a b h ≫ ι F p r n = a :=
  pullback.lift_fst _ _ _

/-- The witness of a lift is the given witness. -/
@[reassoc (attr := simp)]
theorem lift_witness {W : C} (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)]
    (a : W ⟶ (F.obj (op p)).X n)
    (b : W ⟶ (F.obj (op (p + (r : ℤ)))).X (n + 1))
    (h : a ≫ differential F p n = b ≫ laterInclusion F p r n) :
    lift F p r n a b h ≫ witness F p r n = b :=
  pullback.lift_snd _ _ _

/-- The near-cycle component is a monomorphism when the later-filtration inclusion is one. -/
instance ι_mono (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)]
    [Mono (laterInclusion F p r n)] : Mono (ι F p r n) := by
  infer_instance

private theorem inclusion_self_f (p n : ℤ) :
    (inclusion F p p le_rfl).f n = 𝟙 ((F.obj (op p)).X n) := by
  have identity : inclusion F p p le_rfl = 𝟙 (F.obj (op p)) := by
    change F.map (𝟙 (op p)) = 𝟙 (F.obj (op p))
    exact F.map_id (op p)
  exact (congrArg (fun m : F.obj (op p) ⟶ F.obj (op p) => m.f n) identity).trans
    (HomologicalComplex.id_f _ _)

private theorem inclusion_comp_f (p q t : ℤ) (hpq : p ≤ q) (hqt : q ≤ t) (n : ℤ) :
    (inclusion F q t hqt).f n ≫ (inclusion F p q hpq).f n =
      (inclusion F p t (hpq.trans hqt)).f n := by
  let upper : op t ⟶ op q := (homOfLE hqt).op
  let lower : op q ⟶ op p := (homOfLE hpq).op
  let direct : op t ⟶ op p := (homOfLE (hpq.trans hqt)).op
  have composite : F.map upper ≫ F.map lower = F.map direct :=
    (F.map_comp upper lower).symm.trans (F.congr_map (Subsingleton.elim (upper ≫ lower) direct))
  exact (HomologicalComplex.comp_f (F.map upper) (F.map lower) n).symm.trans
    (congrArg (fun m : F.obj (op t) ⟶ F.obj (op p) => m.f n) composite)

section Maps

variable [HasPullbacks C]

/-- The actual later-filtration square used by the pullback maps. -/
theorem later_square (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    laterInclusion F q s n ≫ (inclusion F p q hpq).f (n + 1) =
      (inclusion F (p + (r : ℤ)) (q + (s : ℤ)) hcut).f (n + 1) ≫
        laterInclusion F p r n := by
  have afterP : p ≤ p + (r : ℤ) := by omega
  have afterQ : q ≤ q + (s : ℤ) := by omega
  exact (inclusion_comp_f F p q (q + (s : ℤ)) hpq afterQ (n + 1)).trans
    (inclusion_comp_f F p (p + (r : ℤ)) (q + (s : ℤ)) afterP hcut (n + 1)).symm

/-- The original maps of filtration pieces and witnesses induce the map. -/
def map (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    obj F q s n ⟶ obj F p r n :=
  pullback.map (differential F q n) (laterInclusion F q s n)
    (differential F p n) (laterInclusion F p r n)
    ((inclusion F p q hpq).f n)
    ((inclusion F (p + (r : ℤ)) (q + (s : ℤ)) hcut).f (n + 1))
    ((inclusion F p q hpq).f (n + 1))
    ((inclusion F p q hpq).comm n (n + 1)).symm
    (later_square F p q r s hpq hcut n)

/-- The map of pullbacks commutes with the near-cycle components and the inclusion of filtration
pieces. -/
@[reassoc (attr := simp)]
theorem map_ι (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    map F p q r s hpq hcut n ≫ ι F p r n =
      ι F q s n ≫ (inclusion F p q hpq).f n := by
  simp only [map, pullback.map, pullback.lift_fst]

/-- The map of pullbacks commutes with the witnesses and the inclusion of later filtration
pieces. -/
@[reassoc (attr := simp)]
theorem map_witness (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    map F p q r s hpq hcut n ≫ witness F p r n =
      witness F q s n ≫
        (inclusion F (p + (r : ℤ)) (q + (s : ℤ)) hcut).f (n + 1) := by
  simp only [map, pullback.map, pullback.lift_snd]

/-- The map of pullbacks for unchanged indices is the identity. -/
@[simp]
theorem map_self (p : ℤ) (r : ℕ) (n : ℤ) :
    map F p p r r le_rfl le_rfl n = 𝟙 _ := by
  apply pullback.hom_ext
  · change map F p p r r le_rfl le_rfl n ≫ ι F p r n = 𝟙 (obj F p r n) ≫ ι F p r n
    exact (map_ι F p p r r le_rfl le_rfl n).trans
      ((congrArg (fun m => ι F p r n ≫ m) (inclusion_self_f F p n)).trans
        ((Category.comp_id (ι F p r n)).trans (Category.id_comp (ι F p r n)).symm))
  · change map F p p r r le_rfl le_rfl n ≫ witness F p r n =
      𝟙 (obj F p r n) ≫ witness F p r n
    exact (map_witness F p p r r le_rfl le_rfl n).trans
      ((congrArg (fun m => witness F p r n ≫ m) (inclusion_self_f F (p + (r : ℤ)) (n + 1))).trans
        ((Category.comp_id (witness F p r n)).trans (Category.id_comp (witness F p r n)).symm))

/-- The maps of pullbacks for two successive changes of indices compose to the map for the composite
change. -/
@[reassoc]
theorem map_comp (p q t : ℤ) (r s u : ℕ) (hpq : p ≤ q) (hqt : q ≤ t)
    (hcut₁ : p + (r : ℤ) ≤ q + (s : ℤ))
    (hcut₂ : q + (s : ℤ) ≤ t + (u : ℤ)) (n : ℤ) :
    map F q t s u hqt hcut₂ n ≫ map F p q r s hpq hcut₁ n =
      map F p t r u (hpq.trans hqt) (hcut₁.trans hcut₂) n := by
  apply pullback.hom_ext
  · simp only [Category.assoc, map_ι_assoc, map_ι]
    change ι F t u n ≫ ((inclusion F q t hqt).f n ≫ (inclusion F p q hpq).f n) =
      ι F t u n ≫ (inclusion F p t (hpq.trans hqt)).f n
    exact congrArg (fun m => ι F t u n ≫ m) (inclusion_comp_f F p q t hpq hqt n)
  · simp only [Category.assoc, map_witness_assoc, map_witness]
    change witness F t u n ≫
        ((inclusion F (q + (s : ℤ)) (t + (u : ℤ)) hcut₂).f (n + 1) ≫
          (inclusion F (p + (r : ℤ)) (q + (s : ℤ)) hcut₁).f (n + 1)) =
      witness F t u n ≫
        (inclusion F (p + (r : ℤ)) (t + (u : ℤ)) (hcut₁.trans hcut₂)).f (n + 1)
    exact congrArg (fun m => witness F t u n ≫ m)
      (inclusion_comp_f F (p + (r : ℤ)) (q + (s : ℤ)) (t + (u : ℤ)) hcut₁ hcut₂ (n + 1))

/-- The adjacent map keeps the same later-filtration witness cutoff. -/
def adjacentStep (p : ℤ) (r : ℕ) (n : ℤ) : obj F (p + 1) r n ⟶ obj F p (r + 1) n :=
  map F p (p + 1) (r + 1) r (by omega) (by omega) n

/-- The adjacent step followed by restriction to offset `r` is the map from filtration index `p + 1`
to `p` at offset `r`. -/
theorem adjacentStep_transition (p : ℤ) (r : ℕ) (n : ℤ) :
    adjacentStep F p r n ≫ map F p p r (r + 1) le_rfl (by omega) n =
      map F p (p + 1) r r (by omega) (by omega) n :=
  map_comp F p p (p + 1) r (r + 1) r le_rfl (by omega) (by omega) (by omega) n

variable {F} {G H : ℤᵒᵖ ⥤ CochainComplex C ℤ}

/-- The original coefficient transformation gives the later-filtration square. -/
theorem later_coefficient_square (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) :
    laterInclusion F p r n ≫ (τ.app (op p)).f (n + 1) =
      (τ.app (op (p + (r : ℤ)))).f (n + 1) ≫ laterInclusion G p r n := by
  simpa only [laterInclusion, inclusion, HomologicalComplex.comp_f] using
    congrArg (fun a : F.obj (op (p + (r : ℤ))) ⟶ G.obj (op p) => a.f (n + 1))
      (τ.naturality ((homOfLE (show p ≤ p + (r : ℤ) by omega)).op))

/-- Coefficient maps preserve both the original cycle and its actual witness. -/
def coefficientMap (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) :
    obj F p r n ⟶ obj G p r n :=
  pullback.map (differential F p n) (laterInclusion F p r n)
    (differential G p n) (laterInclusion G p r n)
    ((τ.app (op p)).f n) ((τ.app (op (p + (r : ℤ)))).f (n + 1))
    ((τ.app (op p)).f (n + 1)) ((τ.app (op p)).comm n (n + 1)).symm
    (later_coefficient_square τ p r n)

/-- The coefficient map commutes with the near-cycle components. -/
@[reassoc (attr := simp)]
theorem coefficientMap_ι (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) :
    coefficientMap τ p r n ≫ ι G p r n = ι F p r n ≫ (τ.app (op p)).f n := by
  simp only [coefficientMap, pullback.map, pullback.lift_fst]

/-- The coefficient map commutes with the witnesses. -/
@[reassoc (attr := simp)]
theorem coefficientMap_witness (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) :
    coefficientMap τ p r n ≫ witness G p r n =
      witness F p r n ≫ (τ.app (op (p + (r : ℤ)))).f (n + 1) := by
  simp only [coefficientMap, pullback.map, pullback.lift_snd]

/-- The identity transformation induces the identity of the pullback. -/
@[simp]
theorem coefficientMap_id (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p : ℤ) (r : ℕ) (n : ℤ) :
    coefficientMap (𝟙 F) p r n = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [coefficientMap_ι, NatTrans.id_app, HomologicalComplex.id_f,
      Category.id_comp, Category.comp_id]
  · simp only [coefficientMap_witness, NatTrans.id_app, HomologicalComplex.id_f,
      Category.id_comp, Category.comp_id]

/-- The coefficient map of a composite is the composite of the coefficient maps. -/
@[reassoc]
theorem coefficientMap_comp (τ : F ⟶ G) (σ : G ⟶ H) (p : ℤ) (r : ℕ) (n : ℤ) :
    coefficientMap (τ ≫ σ) p r n =
      coefficientMap τ p r n ≫ coefficientMap σ p r n := by
  apply pullback.hom_ext
  · simp only [Category.assoc, coefficientMap_ι_assoc, coefficientMap_ι,
      NatTrans.comp_app, HomologicalComplex.comp_f]
  · simp only [Category.assoc, coefficientMap_witness_assoc, coefficientMap_witness,
      NatTrans.comp_app, HomologicalComplex.comp_f]

/-- Coefficient maps commute with the actual offset and filtration maps. -/
theorem map_coefficient (τ : F ⟶ G) (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    map F p q r s hpq hcut n ≫ coefficientMap τ p r n =
      coefficientMap τ q s n ≫ map G p q r s hpq hcut n := by
  apply pullback.hom_ext
  · simp only [Category.assoc, coefficientMap_ι_assoc, coefficientMap_ι,
      map_ι_assoc, map_ι]
    simpa only [inclusion, HomologicalComplex.comp_f, Category.assoc] using
      congrArg (fun a : F.obj (op q) ⟶ G.obj (op p) => ι F q s n ≫ a.f n)
        (τ.naturality ((homOfLE hpq).op))
  · simp only [Category.assoc, coefficientMap_witness_assoc, coefficientMap_witness,
      map_witness_assoc, map_witness]
    simpa only [inclusion, HomologicalComplex.comp_f, Category.assoc] using
      congrArg (fun a : F.obj (op (q + (s : ℤ))) ⟶ G.obj (op (p + (r : ℤ))) =>
        witness F q s n ≫ a.f (n + 1)) (τ.naturality ((homOfLE hcut).op))

end Maps

end CochainComplex.DecreasingDiagram.PullbackModel
