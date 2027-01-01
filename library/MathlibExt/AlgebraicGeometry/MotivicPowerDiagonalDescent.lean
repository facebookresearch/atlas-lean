/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPowerDescentModels
import MathlibExt.AlgebraicGeometry.MotivicPowerBundlePullback
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Diagonal into a finite power quotient

For a smooth scheme $X$ and a free quotient $U \to U/H$ by a finite constant group, the
repeated diagonal induces a unique map $X \times (U/H) \to (X^n \times U)/H$ over $U/H$
with the prescribed normalization, given the power quotient for the permutation action.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels MotivicFinitePermutationModels
open MotivicFinitePowerCycles MotivicPowerQuotientModels MotivicPowerDescentModels

variable {k : Type} [Field k] (P : SmoothProductSystem k) {X : SmoothScheme k}

private theorem product_ext {T : Over (Spec (.of k))} {Y : SmoothScheme k}
    {f g : T ⟶ (P.obj X Y).scheme}
    (h₁ : f ≫ (P.geometry X Y).fst = g ≫ (P.geometry X Y).fst)
    (h₂ : f ≫ (P.geometry X Y).snd = g ≫ (P.geometry X Y).snd) : f = g :=
  Over.OverMorphism.ext ((productSquare P X Y).hom_ext
    (congrArg Over.Hom.left h₂) (congrArg Over.Hom.left h₁))

private theorem power_ext {T : Over (Spec (.of k))} {n : ℕ}
    {f g : T ⟶ (powerObj P X n).scheme}
    (h : ∀ j, f ≫ powerProjection P X n j = g ≫ powerProjection P X n j) : f = g := by
  induction n with
  | zero =>
    apply Over.OverMorphism.ext
    apply (cancel_mono P.unitIso.hom).mp
    rw [← P.unit_base]
    exact (Over.w f).trans (Over.w g).symm
  | succ n ih =>
    refine product_ext P (X := X) (Y := powerObj P X n) (h 0) (ih fun j => ?_)
    rw [Category.assoc, Category.assoc]
    exact h j.succ

variable {H : Type} [Group H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (U : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm (Fin n))
  (Q : PowerQuotient P U r X)

private theorem base_fst :
    (upperBaseQuotient P U : (P.obj X U.total).scheme ⟶ (P.obj X U.base).scheme) ≫
      (P.geometry X U.base).fst = (P.geometry X U.total).fst := by
  change productMap P (𝟙 X) U.projection ≫ (P.geometry X U.base).fst = _
  rw [productMap, Category.assoc, P.map_fst, Category.comp_id]

private theorem base_snd :
    (upperBaseQuotient P U : (P.obj X U.total).scheme ⟶ (P.obj X U.base).scheme) ≫
      (P.geometry X U.base).snd = (P.geometry X U.total).snd ≫ U.projection := by
  change productMap P (𝟙 X) U.projection ≫ (P.geometry X U.base).snd = _
  rw [productMap, Category.assoc, P.map_snd]

private theorem base_effectiveEpi : EffectiveEpi (upperBaseQuotient P U (X := X)).left := by
  have h : upperBaseQuotient P U (X := X) = (P.tensor.obj X).map U.projection := by
    change (P.tensor.map (𝟙 X)).app U.total ≫ (P.tensor.obj X).map U.projection = _
    rw [P.tensor.map_id X]
    exact Category.id_comp _
  rw [h]
  have sq := productMapSquare P X (Y := U.total) (Z := U.base) U.projection
  have hf : Flat U.projection.left := by
    change Flat (U.totalIso.hom.left ≫ U.torsor.projection.left)
    infer_instance
  have hs : Surjective U.projection.left := by
    change Surjective (U.totalIso.hom.left ≫ U.torsor.projection.left)
    infer_instance
  have hp : LocallyOfFinitePresentation U.projection.left := by
    change LocallyOfFinitePresentation (U.totalIso.hom.left ≫ U.torsor.projection.left)
    infer_instance
  have := MorphismProperty.of_isPullback (P := @Flat) sq hf
  have := MorphismProperty.of_isPullback (P := @Surjective) sq hs
  have := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq hp
  infer_instance

private theorem diagonal_x (j : Fin n) :
    (upperDiagonal P U : (P.obj X U.total).scheme ⟶ (powerTotal P U (n := n) X).scheme) ≫
      sourceCoordinate P U X j = (P.geometry X U.total).fst := by
  change productMap P (powerDiagonal P X n) (𝟙 U.total) ≫
    ((P.geometry (powerObj P X n) U.total).fst ≫ powerProjection P X n j) = _
  rw [← Category.assoc, productMap, Category.assoc _ _ (P.geometry (powerObj P X n) U.total).fst,
    P.map_fst, Category.assoc, powerDiagonal_projection, Category.comp_id]

private theorem diagonal_u :
    (upperDiagonal P U : (P.obj X U.total).scheme ⟶ (powerTotal P U (n := n) X).scheme) ≫
      totalU P U (n := n) X = (P.geometry X U.total).snd := by
  change productMap P (powerDiagonal P X n) (𝟙 U.total) ≫
    (P.geometry (powerObj P X n) U.total).snd = _
  rw [productMap, Category.assoc, P.map_snd, Category.comp_id]

private theorem same_orbit {T : Over (Spec (.of k))} (u v : T ⟶ U.total.scheme)
    (h : u ≫ U.projection = v ≫ U.projection) :
    ∃ g, U.actPoint T g u = v := by
  let G := constantScheme (k := k) (H := H)
  let A := U.torsor
  have sq : IsPullback (snd G A.total).left γ[G,A.total].left A.projection.left
      A.projection.left :=
    .of_iso_pullback ⟨congrArg Over.Hom.left A.invariant.symm⟩
      (asIso (GroupTorsorGeometry.relation G γ[G,A.total] A.projection A.invariant))
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hc : (u ≫ U.totalIso.hom).left ≫ A.projection.left =
      (v ≫ U.totalIso.hom).left ≫ A.projection.left := by
    simpa only [FreeQuotient.projection, Category.assoc, Over.comp_left] using
      congrArg Over.Hom.left h
  let w : T ⟶ G ⊗ A.total := Over.homMk (sq.lift _ _ hc) (by
    rw [← Over.w (snd G A.total), ← Category.assoc, sq.lift_fst]
    exact Over.w _)
  have hs : w ≫ snd G A.total = u ≫ U.totalIso.hom :=
    Over.OverMorphism.ext (sq.lift_fst _ _ hc)
  have ha : w ≫ γ[G,A.total] = v ≫ U.totalIso.hom :=
    Over.OverMorphism.ext (sq.lift_snd _ _ hc)
  refine ⟨w ≫ fst G A.total, ?_⟩
  rw [FreeQuotient.actPoint, ← hs, ← comp_lift, lift_fst_snd, Category.comp_id,
    ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [Group H] C in
private theorem component_ext [Finite H] {T Z : Over (Spec (.of k))}
    (g : T ⟶ constantScheme (H := H)) (a b : T ⟶ Z)
    (h : ∀ {S : Over (Spec (.of k))} (i : S ⟶ T) (x : H),
      i ≫ g = componentPoint S x → i ≫ a = i ≫ b) : a = b := by
  let R : H → CommRingCat := fun _ => .of k
  let π := g.left ≫ inv (sigmaSpec R)
  let 𝒰 := sigmaOpenCover fun x => Spec (R x)
  apply Over.OverMorphism.ext
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ π) _ _ fun (x : H) => ?_
  let inc := Sigma.ι (fun t => Spec (R t)) x
  let j := pullback.fst π inc
  let S := Over.mk (j ≫ T.hom)
  let i : S ⟶ T := Over.homMk j rfl
  suffices i ≫ g = componentPoint S x from congrArg Over.Hom.left (h i x this)
  apply Over.OverMorphism.ext
  have hj : j ≫ g.left = pullback.snd π inc ≫ (constantPoint (k := k) x).left := by
    have hh := pullback.condition_assoc (f := π) (g := inc) (sigmaSpec R)
    change j ≫ (g.left ≫ inv (sigmaSpec R)) ≫ sigmaSpec R =
      pullback.snd π inc ≫ Sigma.ι (fun t => Spec (R t)) x ≫ sigmaSpec R at hh
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ι_sigmaSpec] at hh
    exact hh
  have hh : pullback.snd π inc = S.hom := by
    have he := (congrArg (· ≫ (constantScheme (k := k) (H := H)).hom) hj).symm
    rw [Category.assoc, Category.assoc, Over.w, Over.w] at he
    exact (Category.comp_id (pullback.snd π inc)).symm.trans he
  rw [hh] at hj
  exact hj

private theorem component_invariant {T : Over (Spec (.of k))}
    (a b : T ⟶ (P.obj X U.total).scheme) (x : H)
    (hx : a ≫ (P.geometry X U.total).fst = b ≫ (P.geometry X U.total).fst)
    (hu : U.actPoint T (componentPoint T x) (a ≫ (P.geometry X U.total).snd) =
      b ≫ (P.geometry X U.total).snd) :
    (a ≫ upperDiagonal P U (n := n)) ≫ Q.map P U r =
      (b ≫ upperDiagonal P U (n := n)) ≫ Q.map P U r := by
  let v := a ≫ upperDiagonal P U (n := n)
  let w := b ≫ upperDiagonal P U (n := n)
  let t := Q.quotient.actPoint T (componentPoint T x) (v ≫ Q.sourceIso.hom)
  have ht : t ≫ Q.sourceIso.inv = w := by
    apply product_ext P (X := powerObj P X n) (Y := U.total)
    · apply power_ext P (X := X) (n := n)
      intro j
      change ((t ≫ Q.sourceIso.inv) ≫ (P.geometry (powerObj P X n) U.total).fst) ≫
          powerProjection P X n j = (w ≫ (P.geometry (powerObj P X n) U.total).fst) ≫
            powerProjection P X n j
      rw [Category.assoc, Category.assoc, Category.assoc]
      refine (Q.actionX T x v j).trans ?_
      change (a ≫ upperDiagonal P U (n := n)) ≫ sourceCoordinate P U X ((r x).symm j) =
        (b ≫ upperDiagonal P U (n := n)) ≫ sourceCoordinate P U X j
      rw [Category.assoc, Category.assoc]
      erw [diagonal_x P U (X := X) ((r x).symm j), diagonal_x P U (X := X) j, hx]
    · rw [Category.assoc]
      refine (Q.actionU T x v).trans ?_
      change U.actPoint T (componentPoint T x)
          ((a ≫ upperDiagonal P U (n := n)) ≫ totalU P U (n := n) X) =
        (b ≫ upperDiagonal P U (n := n)) ≫ totalU P U (n := n) X
      rw [Category.assoc, Category.assoc]
      erw [diagonal_u P U (X := X) (n := n), hu]
  change v ≫ Q.sourceIso.hom ≫ Q.quotient.projection = w ≫ Q.sourceIso.hom ≫ Q.quotient.projection
  rw [← Category.assoc, ← Category.assoc, ← Q.sourceIso.comp_inv_eq.mp ht]
  exact (Q.quotient.actPoint_projection T (componentPoint T x) (v ≫ Q.sourceIso.hom)).symm

private theorem invariant [Finite H] {T : Over (Spec (.of k))}
    (a b : T ⟶ (P.obj X U.total).scheme)
    (h : a ≫ upperBaseQuotient P U = b ≫ upperBaseQuotient P U) :
    (a ≫ upperDiagonal P U (n := n)) ≫ Q.map P U r =
      (b ≫ upperDiagonal P U (n := n)) ≫ Q.map P U r := by
  have hx := congrArg (fun z : T ⟶ (P.obj X U.base).scheme => z ≫ (P.geometry X U.base).fst) h
  have hu := congrArg (fun z : T ⟶ (P.obj X U.base).scheme => z ≫ (P.geometry X U.base).snd) h
  rw [Category.assoc a, Category.assoc b] at hx hu
  erw [base_fst P U (X := X)] at hx
  erw [base_snd P U (X := X), ← Category.assoc a, ← Category.assoc b] at hu
  obtain ⟨g, hg⟩ := same_orbit U _ _ hu
  apply component_ext g
  intro S i x hi
  simp only [← Category.assoc]
  apply component_invariant P U r Q (i ≫ a) (i ≫ b) x
  · rw [Category.assoc, Category.assoc, hx]
  · have he := congrArg (i ≫ ·) hg
    simp only [FreeQuotient.actPoint, comp_lift_assoc, hi, Category.assoc] at he ⊢
    exact he

private theorem compatible [Finite H] {Z : Scheme.{0}}
    (f g : Z ⟶ (P.obj X U.total).scheme.left)
    (h : f ≫ (upperBaseQuotient P U (X := X)).left = g ≫ (upperBaseQuotient P U (X := X)).left) :
    f ≫ (upperDiagonal P U (n := n) ≫ Q.map P U r).left =
      g ≫ (upperDiagonal P U (n := n) ≫ Q.map P U r).left := by
  let q := upperBaseQuotient P U (X := X)
  let T := Over.mk ((f ≫ q.left) ≫ (P.obj X U.base).scheme.hom)
  let a : T ⟶ (P.obj X U.total).scheme := Over.homMk f (by
    dsimp only [T, Over.mk_hom]
    rw [Category.assoc, Over.w])
  let b : T ⟶ (P.obj X U.total).scheme := Over.homMk g (by
    dsimp only [T, Over.mk_hom, q]
    rw [h, Category.assoc, Over.w])
  have he := invariant P U r Q a b (Over.OverMorphism.ext h)
  rw [Category.assoc, Category.assoc] at he
  exact congrArg Over.Hom.left he

/-- Descend the actual repeated-X diagonal along the same original U quotient. -/
public def powerDiagonalDescent (k H : Type) [Field k] [Group H] [Fintype H]
    [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
    (U : FreeQuotient (k := k) (H := H)) (n : ℕ) (r : H →* Equiv.Perm (Fin n))
    (X : SmoothScheme k) (Q : PowerQuotient P U r X) : DiagonalDescent P U r Q := by
  let q := upperBaseQuotient P U (X := X)
  let e := upperDiagonal P U (n := n) ≫ Q.map P U r
  have : EffectiveEpi q.left := base_effectiveEpi P U
  let d := EffectiveEpi.desc q.left e.left (compatible P U r Q)
  have hd : q.left ≫ d = e.left := EffectiveEpi.fac _ _ _
  let m : P.obj X U.base ⟶ Q.quotient.base := Over.homMk d (by
    apply (cancel_epi q.left).mp
    rw [← Category.assoc, hd, Over.w, Over.w])
  refine ⟨m, ?_, Over.OverMorphism.ext hd.symm, ?_⟩
  · apply Over.OverMorphism.ext
    apply (cancel_epi q.left).mp
    change q.left ≫ d ≫ Q.baseMap.left = q.left ≫ (P.geometry X U.base).snd.left
    rw [← Category.assoc, hd]
    have he : e ≫ Q.baseMap = q ≫ (P.geometry X U.base).snd := by
      change (upperDiagonal P U (n := n) ≫ Q.sourceIso.hom ≫ Q.quotient.projection) ≫
        Q.baseMap = upperBaseQuotient P U ≫ (P.geometry X U.base).snd
      rw [Category.assoc, Category.assoc]
      erw [Q.baseEquation]
      rw [← Category.assoc]
      erw [diagonal_u P U (X := X) (n := n), base_snd P U (X := X)]
    exact congrArg Over.Hom.left he
  · intro f hf
    apply Over.OverMorphism.ext
    apply (cancel_epi q.left).mp
    exact (congrArg Over.Hom.left hf).symm.trans hd.symm

end WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted
