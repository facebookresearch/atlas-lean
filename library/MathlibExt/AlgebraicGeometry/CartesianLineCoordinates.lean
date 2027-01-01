/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SectionCoordinates
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization

/-!
# Affine coordinates for cartesian module sections

Finite projectivity gives a retraction from finite free coordinates. Extend the splitting
along every affine arrow using the cartesian property. Its image is the fixed scheme of
an endomorphism of affine space. No choice of basis on the whole chart is needed.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AlgebraicGeometry.StackVectorBundles

open CategoryTheory CategoryTheory.Limits Opposite
open StackCycleGeometry StackFibreModels StackAffineModules

variable {S : Scheme.{0}} {X : Stack S}

namespace Sections

variable {M : FPModule X} {a b c : AffinePoint X}

private abbrev R (a : AffinePoint X) := (rings X).obj (op a)
private abbrev V (M : FPModule X) (a : AffinePoint X) := M.presheaf.obj (op a)
private abbrev ring (f : b ⟶ a) := ((rings X).map f.op).hom
private abbrev pullM (M : FPModule X) (f : b ⟶ a) : V M a →ₛₗ[ring f] V M b :=
  M.presheaf.restrictₛₗ f.op

/-- Projectivity on an affine point follows from `Module.flat_of_localized_span` and
`Module.Flat.projective_of_finitePresentation` for the given constant-rank module. -/
private theorem projective {r : ℕ} (h : HasConstantRank M r) (a : AffinePoint X) :
    Module.Projective (R a) (V M a) := by
  let s : Set (R a) := {x | Nonempty (Module.Basis (Fin r) (Localization.Away x)
    (LocalizedModule.Away x (V M a)))}
  have hs : Ideal.span s = ⊤ := by
    by_contra hn
    obtain ⟨I, hm, hI⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨x, hx, hb⟩ := h (op a) ⟨I, hm.isPrime⟩
    exact hx (hI (Ideal.subset_span (show x ∈ s from hb)))
  have hf : Module.Flat (R a) (V M a) := by
    apply Module.flat_of_localized_span _ _ s hs
    intro x
    have := Module.Free.of_basis (show Nonempty (Module.Basis (Fin r) (Localization.Away x.val)
      (LocalizedModule.Away x.val (V M a))) from x.property).some
    exact Module.Flat.trans (R a) (Localization.Away x.val) _
  have := M.finitePresentation (op a)
  exact Module.Flat.projective_of_finitePresentation

private structure Frame (M : FPModule X) (a : AffinePoint X) where
  n : ℕ
  vec : Fin n → V M a
  form : Fin n → V M a →ₗ[R a] R a
  split : ∀ m, ∑ i, form i m • vec i = m

/-- Write the finite projective module on an affine point in dual coordinates via
`Module.Finite.exists_comp_eq_id_of_projective`. -/
private theorem frame_exists [Module.Projective (R a) (V M a)] : Nonempty (Frame M a) := by
  have := M.finitePresentation (op a)
  obtain ⟨n, p, j, _, _, h⟩ := Module.Finite.exists_comp_eq_id_of_projective (R a) (V M a)
  refine ⟨⟨n, fun i => p (Pi.single i 1), fun i => (LinearMap.proj i).comp j, ?_⟩⟩
  intro m
  change ∑ i, j m i • p (Pi.single i 1) = m
  refine Eq.trans ?_ (show p (j m) = m from DFunLike.congr_fun h m)
  simp only [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

/-- Extend a linear form along an affine arrow by the surjectivity in
`FPModule.cartesian` applied to the target ring. -/
private theorem form_exists (f : b ⟶ a) (l : V M a →ₗ[R a] R a) :
    ∃ g : V M b →ₗ[R b] R b, ∀ m, g (pullM M f m) = ring f (l m) := by
  let v : V M a →ₛₗ[ring f] R b := (ring f).toSemilinearMap.comp l
  obtain ⟨g, hg⟩ := (M.cartesian f.op (ModuleCat.of (R b) (R b))).surjective v
  exact ⟨g, fun m => DFunLike.congr_fun hg m⟩

private def extendForm (f : b ⟶ a) (l : V M a →ₗ[R a] R a) :=
  (form_exists f l).choose

private theorem extend_apply (f : b ⟶ a) (l : V M a →ₗ[R a] R a) (m : V M a) :
    extendForm f l (pullM M f m) = ring f (l m) := (form_exists f l).choose_spec m

private theorem extend_nat (k : c ⟶ b) (f : b ⟶ a) (l : V M a →ₗ[R a] R a) (m : V M b) :
    ring k (extendForm f l m) = extendForm (k ≫ f) l (pullM M k m) := by
  let := (ring k).toAlgebra
  let g : V M b →ₗ[R b] R c := {
    toFun := fun x => ring k (extendForm f l x)
    map_add' := by intros; simp
    map_smul' := by intro r x; rw [map_smul, smul_eq_mul, map_mul]; rfl }
  let j : V M b →ₗ[R b] R c := {
    toFun := fun x => extendForm (k ≫ f) l (pullM M k x)
    map_add' := by intros; simp
    map_smul' := by intro r x; rw [map_smulₛₗ, map_smul]; rfl }
  have e : g = j := by
    apply (M.cartesian f.op (ModuleCat.of (R b) (R c))).injective
    ext x
    change ring k (extendForm f l (pullM M f x)) =
      extendForm (k ≫ f) l (pullM M k (pullM M f x))
    have he : pullM M k (pullM M f x) = pullM M (k ≫ f) x :=
      (M.presheaf.map_comp_apply f.op k.op x).symm
    rw [he, extend_apply, extend_apply]
    rfl
  exact DFunLike.congr_fun e m

namespace Frame

variable (F : Frame M a)

private def coords (f : b ⟶ a) (m : V M b) (i : Fin F.n) :=
  extendForm f (F.form i) m

private def combine (f : b ⟶ a) (w : Fin F.n → R b) : V M b :=
  ∑ i, w i • pullM M f (F.vec i)

private theorem combine_coords (f : b ⟶ a) (m : V M b) :
    F.combine f (F.coords f m) = m := by
  let L : V M b →ₗ[R b] V M b := {
    toFun x := F.combine f (F.coords f x)
    map_add' := by intros; simp only [combine, coords, map_add, add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp only [combine, coords, map_smul, Finset.smul_sum, smul_assoc,
      RingHom.id_apply] }
  have h : L = LinearMap.id := by
    apply (M.cartesian f.op (ModuleCat.of (R b) (V M b))).injective
    ext x
    change F.combine f (F.coords f (pullM M f x)) = pullM M f x
    calc
      _ = pullM M f (∑ i, F.form i x • F.vec i) := by
        simp only [combine, coords, extend_apply, map_sum, map_smulₛₗ]
      _ = _ := by rw [F.split]
  exact DFunLike.congr_fun h m

open AffineSpace

private abbrev ambient := 𝔸(Fin F.n; a.obj.base.left)
private abbrev proj := F.ambient ↘ a.obj.base.left

private def projector : F.ambient ⟶ F.ambient :=
  homOfVector F.proj (fun i => ∑ j, coord a.obj.base.left j *
    F.proj.appTop (F.form i (F.vec j)))

private def plot (f : b ⟶ a) (m : V M b) : b.obj.base.left ⟶ F.ambient :=
  homOfVector f.hom.base.left (F.coords f m)

private def tuple (g : b.obj.base.left ⟶ F.ambient) (i : Fin F.n) : R b :=
  g.appTop (coord a.obj.base.left i)

/-- Evaluate the coordinates of a plotted module element using
`AffineSpace.homOfVector_appTop_coord`. -/
private theorem tuple_plot (f : b ⟶ a) (m : V M b) :
    F.tuple (b := b) (F.plot f m) = F.coords f m :=
  funext (homOfVector_appTop_coord _ _)

private theorem plot_nat (k : c ⟶ b) (f : b ⟶ a) (m : V M b) :
    k.hom.base.left ≫ F.plot f m = F.plot (k ≫ f) (pullM M k m) := by
  unfold plot
  rw [comp_homOfVector]
  exact congrArg (homOfVector (k.hom.base.left ≫ f.hom.base.left))
    (funext fun i => extend_nat k f (F.form i) m)

private theorem comp_projector (f : b ⟶ a) (g : b.obj.base.left ⟶ F.ambient)
    (w : g ≫ F.proj = f.hom.base.left) :
    g ≫ F.projector = F.plot f (F.combine f (F.tuple (b := b) g)) := by
  unfold projector plot
  rw [comp_homOfVector, w]
  congr 1
  funext i
  simp only [Function.comp_apply, coords, combine, map_sum, map_smul, extend_apply,
    smul_eq_mul, map_mul, tuple]
  apply Finset.sum_congr rfl
  intro j _
  have e := congrArg (fun k => Scheme.Hom.appTop k (F.form i (F.vec j))) w
  exact congrArg (fun r => g.appTop (coord a.obj.base.left j) * r) e

private abbrev fixed := equalizer F.projector (𝟙 _)
private abbrev incl := equalizer.ι F.projector (𝟙 _)

private def lift (f : b ⟶ a) (m : V M b) : b.obj.base.left ⟶ F.fixed :=
  equalizer.lift (F.plot f m) (by
    rw [F.comp_projector f (F.plot f m) (homOfVector_over _ _), F.tuple_plot,
      F.combine_coords, Category.comp_id])

/-- The lifted plot recovers the original plot by `equalizer.lift_ι`. -/
private theorem lift_incl (f : b ⟶ a) (m : V M b) :
    F.lift f m ≫ F.incl = F.plot f m := equalizer.lift_ι _ _

private def chart : AffineRepresentation M a.obj where
  space := F.fixed
  proj := F.incl ≫ F.proj
  coord b f := F.lift (ObjectProperty.homMk (X := b) (Y := a) f)
  over b f m := by
    rw [← Category.assoc, F.lift_incl]
    exact homOfVector_over _ _
  natural {c b} k f m := by
    rw [← cancel_mono F.incl, Category.assoc, F.lift_incl, F.lift_incl]
    exact F.plot_nat k (ObjectProperty.homMk f) m
  inj b f m m' e := by
    let l : b ⟶ a := ObjectProperty.homMk f
    have h := congrArg (fun g : b.obj.base.left ⟶ F.fixed => g ≫ F.incl) e
    change F.lift l m ≫ F.incl = F.lift l m' ≫ F.incl at h
    rw [F.lift_incl, F.lift_incl] at h
    have he := congrArg (F.tuple (b := b)) h
    rw [F.tuple_plot, F.tuple_plot] at he
    exact Function.LeftInverse.injective (F.combine_coords l) he
  surj b f g w := by
    let l : b ⟶ a := ObjectProperty.homMk f
    refine ⟨F.combine l (F.tuple (b := b) (g ≫ F.incl)), ?_⟩
    rw [← cancel_mono F.incl, F.lift_incl, ← F.comp_projector l _ (by
      rw [Category.assoc]; exact w)]
    rw [Category.assoc, show F.incl ≫ F.projector = F.incl from
      (equalizer.condition F.projector (𝟙 _)).trans (Category.comp_id _)]

end Frame

/-- For a finitely presented cartesian module of constant finite rank on the affine points
of a stack over a small scheme, its sections over any affine point are represented on
all tests over that point. -/
public def affineModel {r : ℕ} (h : HasConstantRank M r) (a : AffinePoint X) :
    Representation M a.obj :=
  have := projective h a
  (frame_exists (M := M) (a := a)).some.chart.extend

end Sections
end AlgebraicGeometry.StackVectorBundles
