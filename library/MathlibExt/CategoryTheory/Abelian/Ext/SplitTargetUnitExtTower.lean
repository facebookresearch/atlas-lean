/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SplitTargetUnitExtImage

/-!
# Ordered coefficient returns and tower obstructions

Two source units and two target maps compose in the order of the coefficient functors. The
composite Ext return equals the successive returns. Its image obstruction decomposes into
the two stage obstructions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Abelian.Ext

universe uC vC uD vD uE vE wC wD wE

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  (F : C ⥤ D) (G : D ⥤ C) (H : D ⥤ E) (K : E ⥤ D)
  [F.Additive] [G.Additive] [H.Additive] [K.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  (η : 𝟭 C ⟶ F ⋙ G) (θ : 𝟭 D ⟶ H ⋙ K)

/-- Let $C,D,E$ be abelian categories, $F:C\to D$, $G:D\to C$, $H:D\to E$, $K:E\to D$ exact
additive functors, and $\eta:\mathrm{id}_C\to GF$, $\theta:\mathrm{id}_D\to KH$ natural
transformations. Define the composite source unit for $HF$ and $GK$ at $X$ by $\eta_X;
G(\theta_{FX})$. -/
def splitTargetTowerUnit : 𝟭 C ⟶ (F ⋙ H) ⋙ (K ⋙ G) where
  app X := η.app X ≫ G.map (θ.app (F.obj X))
  naturality X Y a := by
    change a ≫ (η.app Y ≫ G.map (θ.app (F.obj Y))) =
      (η.app X ≫ G.map (θ.app (F.obj X))) ≫ G.map (K.map (H.map (F.map a)))
    rw [← Category.assoc, η.naturality a, Category.assoc,
      ← G.map_comp, θ.naturality (F.map a), G.map_comp, ← Category.assoc]

/-- Let $C,D,E$ be abelian categories, $F:C\to D$, $G:D\to C$, $H:D\to E$, $K:E\to D$ exact
additive functors, and $\eta:\mathrm{id}_C\to GF$, $\theta:\mathrm{id}_D\to KH$ natural
transformations. For $r:GFY\to Y$ and $s:KHFY\to FY$ retracting $\eta_Y$ and $\theta_{FY}$,
the map $G(s); r$ retracts the composite source unit at $Y$. -/
lemma splitTargetTowerUnit_retraction {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (s : K.obj (H.obj (F.obj Y)) ⟶ F.obj Y)
    (hr : η.app Y ≫ r = 𝟙 Y) (hs : θ.app (F.obj Y) ≫ s = 𝟙 (F.obj Y)) :
    (splitTargetTowerUnit F G H K η θ).app Y ≫ (G.map s ≫ r) = 𝟙 Y := by
  change (η.app Y ≫ G.map (θ.app (F.obj Y))) ≫ (G.map s ≫ r) = 𝟙 Y
  rw [Category.assoc,
    ← Category.assoc (G.map (θ.app (F.obj Y))) (G.map s) r,
    ← G.map_comp, hs, G.map_id, Category.id_comp, hr]

/-- Let $C,D,E$ be abelian categories, $F:C\to D$, $G:D\to C$, $H:D\to E$, $K:E\to D$ exact
additive functors, and $\eta:\mathrm{id}_C\to GF$, $\theta:\mathrm{id}_D\to KH$ natural
transformations. For $r:GFY\to Y$, $s:KHFY\to FY$ and $a\in\operatorname{Ext}^n_E(HFX,HFY)$,
return along the composite source unit with target $G(s); r$ equals successive returns
through $K$ and then $G$. -/
lemma splitTargetUnitReturn_tower {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (s : K.obj (H.obj (F.obj Y)) ⟶ F.obj Y)
    (X : C) (n : ℕ) (a : Ext.{wE} (H.obj (F.obj X)) (H.obj (F.obj Y)) n) :
    splitTargetUnitReturn (F ⋙ H) (K ⋙ G) (splitTargetTowerUnit F G H K η θ)
        (G.map s ≫ r) X n a =
      splitTargetUnitReturn F G η r X n
        (splitTargetUnitReturn H K θ s (F.obj X) n a) := by
  change ((mk₀ (η.app X ≫ G.map (θ.app (F.obj X)))).comp
      (a.mapExactFunctor (K ⋙ G)) (zero_add n)).comp
      (mk₀ (G.map s ≫ r)) (add_zero n) =
    ((mk₀ (η.app X)).comp
      ((((mk₀ (θ.app (F.obj X))).comp (a.mapExactFunctor K) (zero_add n)).comp
        (mk₀ s) (add_zero n)).mapExactFunctor G) (zero_add n)).comp
      (mk₀ r) (add_zero n)
  rw [comp_mapExactFunctor a K G]
  simp only [mapExactFunctor_comp G, mapExactFunctor_mk₀ G]
  rw [← comp_assoc_of_third_deg_zero, mk₀_comp_mk₀_assoc,
    comp_assoc_of_second_deg_zero, mk₀_comp_mk₀]

/-- Let $C,D,E$ be abelian categories, $F:C\to D$, $G:D\to C$, $H:D\to E$, $K:E\to D$ exact
additive functors, and $\eta:\mathrm{id}_C\to GF$, $\theta:\mathrm{id}_D\to KH$ natural
transformations. The composite image obstruction of $a$ is the $H$-stage obstruction of $a$
plus the $H$-image of the $F$-stage obstruction of its $K$-return. -/
lemma splitTargetUnitObstruction_tower {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (s : K.obj (H.obj (F.obj Y)) ⟶ F.obj Y)
    (X : C) (n : ℕ) (a : Ext.{wE} (H.obj (F.obj X)) (H.obj (F.obj Y)) n) :
    splitTargetUnitObstruction (F ⋙ H) (K ⋙ G) (splitTargetTowerUnit F G H K η θ)
        (G.map s ≫ r) X n a =
      splitTargetUnitObstruction H K θ s (F.obj X) n a +
        (splitTargetUnitObstruction F G η r X n
          (splitTargetUnitReturn H K θ s (F.obj X) n a)).mapExactFunctor H := by
  change a - (splitTargetUnitReturn (F ⋙ H) (K ⋙ G)
      (splitTargetTowerUnit F G H K η θ) (G.map s ≫ r) X n a).mapExactFunctor (F ⋙ H) =
    (a - (splitTargetUnitReturn H K θ s (F.obj X) n a).mapExactFunctor H) +
      (splitTargetUnitReturn H K θ s (F.obj X) n a -
        (splitTargetUnitReturn F G η r X n
          (splitTargetUnitReturn H K θ s (F.obj X) n a)).mapExactFunctor F).mapExactFunctor H
  rw [splitTargetUnitReturn_tower F G H K η θ r s X n,
    comp_mapExactFunctor]
  have hsub (b c : Ext.{wD} (F.obj X) (F.obj Y) n) :
      (b - c).mapExactFunctor H = b.mapExactFunctor H - c.mapExactFunctor H :=
    (H.mapExtAddHom (F.obj X) (F.obj Y) n).map_sub b c
  rw [hsub]
  exact (sub_add_sub_cancel _ _ _).symm

/-- Let $C,D,E$ be abelian categories, $F:C\to D$, $G:D\to C$, $H:D\to E$, $K:E\to D$ exact
additive functors, and $\eta:\mathrm{id}_C\to GF$, $\theta:\mathrm{id}_D\to KH$ natural
transformations. If the two target maps retract their source units, the composite image
obstruction of $a$ is zero exactly when both the $H$-stage obstruction of $a$ and the
$F$-stage obstruction of its $K$-return are zero. -/
lemma splitTargetUnitObstruction_tower_eq_zero_iff {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (s : K.obj (H.obj (F.obj Y)) ⟶ F.obj Y)
    (hr : η.app Y ≫ r = 𝟙 Y) (hs : θ.app (F.obj Y) ≫ s = 𝟙 (F.obj Y))
    (X : C) (n : ℕ) (a : Ext.{wE} (H.obj (F.obj X)) (H.obj (F.obj Y)) n) :
    splitTargetUnitObstruction (F ⋙ H) (K ⋙ G) (splitTargetTowerUnit F G H K η θ)
        (G.map s ≫ r) X n a = 0 ↔
      splitTargetUnitObstruction H K θ s (F.obj X) n a = 0 ∧
        splitTargetUnitObstruction F G η r X n
          (splitTargetUnitReturn H K θ s (F.obj X) n a) = 0 := by
  have hret := splitTargetTowerUnit_retraction F G H K η θ r s hr hs
  rw [splitTargetUnitObstruction_eq_zero_iff (F ⋙ H) (K ⋙ G)
    (splitTargetTowerUnit F G H K η θ) (G.map s ≫ r) hret X n a]
  constructor
  · rintro ⟨e, rfl⟩
    rw [comp_mapExactFunctor e F H]
    constructor
    · exact (splitTargetUnitObstruction_eq_zero_iff H K θ s hs (F.obj X) n _).2
        ⟨e.mapExactFunctor F, rfl⟩
    · rw [splitTargetUnitReturn_mapExactFunctor H K θ s hs]
      exact (splitTargetUnitObstruction_eq_zero_iff F G η r hr X n _).2 ⟨e, rfl⟩
  · rintro ⟨hH, hF⟩
    change a - (splitTargetUnitReturn H K θ s (F.obj X) n a).mapExactFunctor H = 0 at hH
    change splitTargetUnitReturn H K θ s (F.obj X) n a -
      (splitTargetUnitReturn F G η r X n
        (splitTargetUnitReturn H K θ s (F.obj X) n a)).mapExactFunctor F = 0 at hF
    refine ⟨splitTargetUnitReturn F G η r X n
      (splitTargetUnitReturn H K θ s (F.obj X) n a), ?_⟩
    rw [comp_mapExactFunctor, ← sub_eq_zero.mp hF, ← sub_eq_zero.mp hH]

end CategoryTheory.Abelian.Ext
