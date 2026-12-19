/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SplitTargetUnitExtImage

/-!
# Exact coefficient towers have ordered native Ext returns and image obstructions

Two actual units compose by mapping the second source component through the
first return functor. Their target retractions compose in the corresponding
order. Native exact-functor Ext composition identifies the resulting return
with the two successive returns. The composite image obstruction has an
explicit two-stage decomposition, and vanishes exactly when both stage
obstructions vanish at their actual returned classes.

Source: derived here.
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

/-- **Two actual coefficient units compose in their original source order.**
Let $C,D,E$ be abelian with independent category and Ext worlds, let
$F:C\to D$, $G:D\to C$, $H:D\to E$, $K:E\to D$ be exact additive, and
let $\eta:\mathrm{id}_C\to GF$, $\theta:\mathrm{id}_D\to KH$ be actual units.
The composite unit from an original $X$ to $GKHFX$ is
$\eta_X;G(\theta_{FX})$. The original naturality squares of both units
prove that these actual maps form a natural transformation.

Source: derived here. -/
def splitTargetTowerUnit : 𝟭 C ⟶ (F ⋙ H) ⋙ (K ⋙ G) where
  app X := η.app X ≫ G.map (θ.app (F.obj X))
  naturality X Y a := by
    change a ≫ (η.app Y ≫ G.map (θ.app (F.obj Y))) =
      (η.app X ≫ G.map (θ.app (F.obj X))) ≫ G.map (K.map (H.map (F.map a)))
    rw [← Category.assoc, η.naturality a, Category.assoc,
      ← G.map_comp, θ.naturality (F.map a), G.map_comp, ← Category.assoc]

/-- **Actual fixed-target unit retractions compose without a new splitting premise.**
Let $C,D,E,F,G,H,K,\eta,\theta$ have the original exact additive hypotheses.
Fix original $Y$, actual $r:GFY\to Y$, $s:KHFY\to FY$ and original equations
$\eta_Y;r=\mathrm{id}_Y$, $\theta_{FY};s=\mathrm{id}_{FY}$.
Then $G(s);r:GKH FY\to Y$ retracts the actual composite unit at $Y$.
Functoriality of $G$ and the two original retraction equations prove this fact.

Source: derived here. -/
lemma splitTargetTowerUnit_retraction {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (s : K.obj (H.obj (F.obj Y)) ⟶ F.obj Y)
    (hr : η.app Y ≫ r = 𝟙 Y) (hs : θ.app (F.obj Y) ≫ s = 𝟙 (F.obj Y)) :
    (splitTargetTowerUnit F G H K η θ).app Y ≫ (G.map s ≫ r) = 𝟙 Y := by
  change (η.app Y ≫ G.map (θ.app (F.obj Y))) ≫ (G.map s ≫ r) = 𝟙 Y
  rw [Category.assoc,
    ← Category.assoc (G.map (θ.app (F.obj Y))) (G.map s) r,
    ← G.map_comp, hs, G.map_id, Category.id_comp, hr]

/-- **The actual composite native Ext return equals the ordered two-stage return.**
Let $C,D,E,F,G,H,K,\eta,\theta$ have the original exact additive hypotheses.
Fix original $X,Y$, $n\in\mathbb N$ and actual target maps
$r:GFY\to Y$, $s:KHFY\to FY$.
For every actual $a\in\operatorname{Ext}^n_E(HFX,HFY)$, the return through
$K$ and then $G$ equals the composite return with source map
$\eta_X;G(\theta_{FX})$ and target map $G(s);r$.
Native Ext coefficient composition and degree-zero associativity prove this
ordered equation without a target retraction or expected tower square.

Source: derived here. -/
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

/-- **The native composite image obstruction is the sum of its actual stage defects.**
Let $C,D,E,F,G,H,K,\eta,\theta$ have the original exact additive hypotheses.
Fix original $X,Y$, $n\in\mathbb N$, actual target maps $r,s$ and actual
$a\in\operatorname{Ext}^n_E(HFX,HFY)$.
The composite obstruction equals the $H$-stage obstruction of $a$ plus the
$H$-image of the $F$-stage obstruction of its actual $K$-return.
The ordered return equation and additivity of the actual native coefficient
map prove this decomposition. No stage defect is assumed to vanish.

Source: derived here. -/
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

/-- **The native composite image criterion is exactly the two actual stage image criteria.**
Let $C,D,E,F,G,H,K,\eta,\theta$ have the original exact additive hypotheses.
Fix original $Y$ and actual $r,s$ with original unit retraction equations
$\eta_Y;r=\mathrm{id}_Y$ and $\theta_{FY};s=\mathrm{id}_{FY}$.
For original $X$, $n\in\mathbb N$ and actual coefficient class $a$, the
composite image obstruction vanishes exactly when the $H$-stage obstruction
of $a$ and the $F$-stage obstruction of its actual $K$-return both vanish.
The explicit stage returns construct the original class in the reverse
direction; the forward direction uses their proved native left-inverse laws.

Source: derived here. -/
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
