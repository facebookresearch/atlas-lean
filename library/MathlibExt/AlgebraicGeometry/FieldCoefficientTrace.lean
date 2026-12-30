/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FieldLocalTateTrace
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The coefficient trace for a finite field extension

The geometric sum determines a section uniquely and commutes with restriction.
This gives compatibility on overlaps of splitting tests, then linearity and
naturality of the glued map. The formula extends from sections to all stalk
elements by joint surjectivity of the colimit insertions.
-/

set_option backward.isDefEq.respectTransparency false
public noncomputable section

namespace MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.Opposite
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality
open MathlibExt.AlgebraicGeometry.SmallEtaleTateRestriction
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.SmallEtaleCohomologySystem

variable {l : ℕ} [Fact l.Prime]
variable {sh : AllSheafificationSources} {ct : AllContinuousSources}
  {ds : AllDerivedSectionsSources} {dp : AllDerivedPushSources}
variable (S : Data l) (P : StalkSources S) (j : ℕ)

variable {X Y : Scheme.{0}} {f : Y ⟶ X} [IsFinite f] {U V : X.Etale}
  {a : ((pushforward f).obj (S.coefficient Y j)).obj.obj (op U)}
  {b : (S.coefficient X j).obj.obj (op U)}

omit [Fact l.Prime] in
private theorem traceRestriction (h : TateTraceFormula S P j f U a b) (i : V ⟶ U) :
    TateTraceFormula S P j f V
      (((pushforward f).obj (S.coefficient Y j)).obj.map i.op a)
      ((S.coefficient X j).obj.map i.op b) := by
  intro B _ _ p t ζ hu hζ
  let Φ := Scheme.pointSmallEtale p
  have e (F : Coefficients X) (z : F.obj.obj (op U)) :
      stalkSection p F V t (F.obj.map i.op z) = stalkSection p F U (Φ.fiber.map i t) z :=
    Φ.toPresheafFiber_w_apply i t F.obj z
  dsimp only
  rw [e, e]
  exact h B p (Φ.fiber.map i t) ζ hu hζ

private theorem traceUnique (hl : IsUnit (l : Γ(X, ⊤))) {c : (S.coefficient X j).obj.obj (op U)}
    (hb : TateTraceFormula S P j f U a b) (hc : TateTraceFormula S P j f U a c) : b = c := by
  apply etaleGermExt (S.coefficient X j)
  intro B _ _ p t
  have hu : IsUnit (l : B) := by
    simpa using hl.map ((Scheme.ΓSpecIso (.of B)).hom.hom.comp p.appTop.hom)
  have : NeZero (l : B) := ⟨hu.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot B l
  have hζ := hz.isUnit_unit (NeZero.ne l)
  exact (ConcreteCategory.bijective_of_isIso
    ((P.coordinates X B p _ hu hζ).comparison j).hom).1
      ((hb B p t _ hu hζ).trans (hc B p t _ hu hζ).symm)

omit [Fact l.Prime] in
private theorem traceAdd {a' : ((pushforward f).obj (S.coefficient Y j)).obj.obj (op U)}
    {b' : (S.coefficient X j).obj.obj (op U)}
    (h : TateTraceFormula S P j f U a b) (h' : TateTraceFormula S P j f U a' b') :
    TateTraceFormula S P j f U (a + a') (b + b') := by
  intro B _ _ p t ζ hu hζ
  have e (F : Coefficients X) (x y : F.obj.obj (op U)) :
      stalkSection p F U t (x + y) = stalkSection p F U t x + stalkSection p F U t y :=
    map_add _ _ _
  dsimp only
  rw [e, e, map_add, h B p t ζ hu hζ, h' B p t ζ hu hζ, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_add, map_add, smul_add]

variable {k L : Type} [Field k] [Field L] [Algebra k L] [Module.Finite k L]
  [IsFinite (Spec.algebraMap k L)]

/-- Assume small étale sheafification, continuous base change, derived
sections, and derived pushforwards, with cohomology and stalk data for
a prime `l`. For a finite extension L/k with `l` invertible in k, every
pushed section of each nonnegative twist has a unique trace on every
étale test over k. -/
theorem fieldTateTraceSection (hl : IsUnit (l : k)) (U : (Spec (.of k)).Etale)
    (x : ((pushforward (Spec.algebraMap k L)).obj (S.coefficient (Spec (.of L)) j)).obj.obj
      (op U)) :
    ∃! y, TateTraceFormula S P j (Spec.algebraMap k L) U x y := by
  let f := Spec.algebraMap k L
  let F := (pushforward f).obj (S.coefficient (Spec (.of L)) j)
  let G := S.coefficient (Spec (.of k)) j
  have hX : IsUnit (l : Γ(Spec (.of k), ⊤)) := by
    simpa using hl.map (Scheme.ΓSpecIso (.of k)).inv.hom
  have h (y : U.left) : ∃ (V : (Spec (.of k)).Etale) (i : V ⟶ U),
      y ∈ Set.range i.left ∧ ∃ b, TateTraceFormula S P j f V (F.obj.map i.op x) b := by
    obtain ⟨Ω, _, _, z, hz⟩ := geometricPointAbove _ y
    let : Algebra k Ω := (Spec.preimage (z ≫ U.hom)).hom.toAlgebra
    let t : GeometricLift (Spec.algebraMap k Ω) U :=
      Over.homMk z (Spec.map_preimage (z ≫ U.hom)).symm
    obtain ⟨V, i, v, hv, b, hb⟩ := fieldLocalTateTrace S P j hl t x
    refine ⟨V, i, ⟨v default, ?_⟩, b, hb⟩
    exact (congrArg (fun q : Spec (.of Ω) ⟶ U.left => q default) hv).trans hz
  choose W i hi c hc using h
  have compat (y z : U.left) (Z : (Spec (.of k)).Etale) (g : Z ⟶ W y) (r : Z ⟶ W z)
      (e : g ≫ i y = r ≫ i z) : G.obj.map g.op (c y) = G.obj.map r.op (c z) := by
    apply traceUnique S P j hX (traceRestriction S P j (hc y) g)
    have eq : F.obj.map g.op (F.obj.map (i y).op x) = F.obj.map r.op (F.obj.map (i z).op x) := by
      rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp, e, op_comp, F.obj.map_comp]
      rfl
    rw [eq]
    exact traceRestriction S P j (hc z) r
  obtain ⟨b, hb, _⟩ := glueEtaleSections G i (fun y => ⟨y, hi y⟩) c compat
  suffices h : TateTraceFormula S P j f U x b from
    ⟨b, h, fun _ h' => traceUnique S P j hX h' h⟩
  intro B _ _ p t ζ hu hζ
  let y := t.left (default : Spec (.of B))
  obtain ⟨w, hw⟩ := hi y
  have : Etale ((i y).left ≫ U.hom) := by rw [MorphismProperty.Over.w]; infer_instance
  have := Etale.of_comp (i y).left U.hom
  obtain ⟨v, hv, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (i y).left t.left w hw
  let t' : GeometricLift p (W y) := Over.homMk v (by
    change v ≫ (W y).hom = p
    rw [← MorphismProperty.Over.w (i y), ← Category.assoc, hv]
    exact t.w)
  have ht : (Scheme.pointSmallEtale p).fiber.map (i y) t' = t := Over.OverMorphism.ext hv
  have e (H : Coefficients (Spec (.of k))) (z : H.obj.obj (op U)) :
      stalkSection p H (W y) t' (H.obj.map (i y).op z) = stalkSection p H U t z := by
    rw [← ht]
    exact (Scheme.pointSmallEtale p).toPresheafFiber_w_apply (i y) t' H.obj z
  have hy := hc y B p t' ζ hu hζ
  rw [← hb y, e, e] at hy
  exact hy

private theorem fieldTraceMap (hl : IsUnit (l : k)) :
    ∃ m : (pushforward (Spec.algebraMap k L)).obj (S.coefficient (Spec (.of L)) j) ⟶
        S.coefficient (Spec (.of k)) j,
      ∀ (U : (Spec (.of k)).Etale) (x : _),
        TateTraceFormula S P j (Spec.algebraMap k L) U x (m.hom.app (op U) x) := by
  let f := Spec.algebraMap k L
  let F := (pushforward f).obj (S.coefficient (Spec (.of L)) j)
  let G := S.coefficient (Spec (.of k)) j
  have h (U : (Spec (.of k)).Etale) (x : F.obj.obj (op U)) :=
    fieldTateTraceSection S P j hl U x
  choose g hg using fun U x => (h U x).exists
  let add (U : (Spec (.of k)).Etale) : F.obj.obj (op U) →+ G.obj.obj (op U) :=
    AddMonoidHom.mk' (g U) fun x y =>
      (h U (x + y)).unique (hg U _) (traceAdd S P j (hg U x) (hg U y))
  let m (U : (Spec (.of k)).Etale) : F.obj.obj (op U) ⟶ G.obj.obj (op U) :=
    ModuleCat.ofHom {
      toFun := add U
      map_add' := (add U).map_add
      map_smul' := by
        intro r x
        have hr : r = (r.down : ℤ) := by apply ULift.ext; simp
        rw [hr, RingHom.id_apply, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul] }
  refine ⟨ObjectProperty.homMk { app := fun U => m U.unop, naturality := ?_ }, hg⟩
  intro U V i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (h V.unop (F.obj.map i x)).unique (hg V.unop _) (traceRestriction S P j
    (hg U.unop x) i.unop)

/-- Assume small étale sheafification, continuous base change, derived
sections, and derived pushforwards, with cohomology and stalk data for
a prime `l`. For a finite field extension L/k with finite flat structure
map and `l` invertible in k, this gives the coefficient trace in all
nonnegative twists, normalized on every geometric stalk with the local-ring
lengths of the geometric fibre. -/
def fieldCoefficientTrace (L : Type) [Field L] [Algebra k L] [Module.Finite k L]
    [IsFinite (Spec.algebraMap k L)] [Flat (Spec.algebraMap k L)] (hl : IsUnit (l : k)) :
    CoefficientTrace S (Spec.algebraMap k L) P (by
      simpa using hl.map (Scheme.ΓSpecIso (.of k)).inv.hom) := by
  let f := Spec.algebraMap k L
  let m (j : ℕ) := (fieldTraceMap S P j (L := L) hl).choose
  refine ⟨m, ?_⟩
  intro j B _ _ p ζ hu hζ a
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits
    (forget (ModuleCat.{1} Scalar))
  let F := (pushforward f).obj (S.coefficient (Spec (.of L)) j)
  obtain ⟨U, t, x, hx⟩ := (Scheme.pointSmallEtale p).toPresheafFiber_jointly_surjective
    (P := F.obj) a
  have he : ((Scheme.pointSmallEtale p).sheafFiber.map (m j)).hom a =
      stalkSection p (S.coefficient (Spec (.of k)) j) U t ((m j).hom.app (op U) x) := by
    rw [← hx]
    exact (Scheme.pointSmallEtale p).toPresheafFiber_naturality_apply (m j).hom U t x
  dsimp only
  rw [he, ← hx]
  exact (fieldTraceMap S P j (L := L) hl).choose_spec U x B p t ζ hu hζ

end MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
