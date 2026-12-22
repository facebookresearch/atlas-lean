/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.Cofibration
public import MathlibExt.Topology.Compactness.CompactlyGeneratedProduct
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Connected.PathConnected

/-!
# Homotopy lifting for restriction between compact-open mapping spaces

Lifting a homotopy through restriction is extending a family of maps. We use ordinary
compact-open mapping spaces and arbitrary parameter spaces. The restriction need not be
surjective: a map of the subspace need not extend even when the inclusion is a cofibration.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, author's revised online edition
  (https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 7, §2, p. 50,
  for the covering homotopy conclusion in compactly generated spaces. May requires a fibration
  to be surjective (Chapter 7, §1, p. 49); surjectivity of restriction is not asserted here.
-/

public noncomputable section
open Topology Set ContinuousMap CategoryTheory
open scoped unitInterval MonoidalCategory

universe u v w
namespace ContinuousMap.Restriction
variable {X : Type u} {Y : Type v} {W : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W] (A : Set X)

-- This is the existing restriction operation with its compact-open continuity.
abbrev res : C(C(X, Y), C(A, Y)) := ⟨fun f ↦ f.restrict A, ContinuousMap.continuous_restrict A⟩

private def paste (f : C(W, C(X, Y))) (h : C(I × W, C(A, Y))) (w : W) (t : I) (x : X) : Y := by
  classical exact if hx : x ∈ A then h (t, w) ⟨x, hx⟩ else f w x

-- Evaluation after precomposition on a compact Hausdorff probe is jointly continuous,
-- whether or not the original mapping-space domain is locally compact.
private theorem evalOn {D P T : Type*} [TopologicalSpace D] [LocallyCompactSpace D]
    [TopologicalSpace P] [TopologicalSpace T] (f : C(P, C(T, Y))) (g : C(D, T)) :
    Continuous (fun z : P × D ↦ f z.1 (g z.2)) :=
  continuous_eval.comp (((ContinuousMap.continuous_precomp g).comp
    (f.continuous.comp continuous_fst)).prodMk continuous_snd)

-- The spatial and time coordinates of a compact test map into the bottom and wall. On
-- the wall we evaluate only on its closed part of the compact probe, hence a locally
-- compact domain. The parameter W is never assumed compact, Hausdorff or a k-space.
private theorem paste_probe (hA : IsClosed A) (f : C(W, C(X, Y))) (h : C(I × W, C(A, Y)))
    (agree : ∀ w (a : A), h (0, w) a = f w a.val)
    {D : Type*} [TopologicalSpace D] [T2Space D] [CompactSpace D] (r : C(D, I × X))
    (wall : ∀ d, (r d).1 = 0 ∨ (r d).2 ∈ A) :
    Continuous fun z : W × D ↦ paste A f h z.1 (r z.2).1 (r z.2).2 := by
  classical
  let g := ContinuousMap.snd.comp r
  let S := g ⁻¹' A
  let T := (ContinuousMap.fst.comp r) ⁻¹' ({0} : Set I)
  have hs : IsClosed S := hA.preimage g.continuous
  have ht : IsClosed T := isClosed_singleton.preimage (ContinuousMap.fst.comp r).continuous
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  let ga : C(S, A) := ⟨fun d ↦ ⟨g d.val, d.2⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let F (z : W × D) := paste A f h z.1 (r z.2).1 (r z.2).2
  have left : ContinuousOn F (Prod.snd ⁻¹' T) := by
    apply (evalOn f g).continuousOn.congr
    rintro ⟨w, d⟩ hd; change (r d).1 = 0 at hd
    by_cases ha : (r d).2 ∈ A
    · change paste A f h w (r d).1 (r d).2 = f w (r d).2
      simpa only [paste, dite_eq_left ha, hd] using agree w ⟨_, ha⟩
    · simp [F, paste, ha, g]
  have right : ContinuousOn F (Prod.snd ⁻¹' S) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let point : C((Prod.snd ⁻¹' S : Set (W × D)), S) := ⟨fun z ↦ ⟨z.val.2, z.2⟩,
      (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
    let input : C((Prod.snd ⁻¹' S : Set (W × D)), I × W) := ⟨fun z ↦ ((r z.val.2).1, z.val.1),
      ((continuous_fst.comp (r.continuous.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (continuous_fst.comp continuous_subtype_val))⟩
    apply ((evalOn h ga).comp (input.prodMk point).continuous).congr
    intro z; exact (dite_eq_left (show (r z.val.2).2 ∈ A from z.2) : F z.val = _).symm
  have full : (Prod.snd ⁻¹' T ∪ Prod.snd ⁻¹' S : Set (W × D)) = univ :=
    eq_univ_of_forall fun z ↦ wall z.2
  exact continuousOn_univ.mp (full ▸ left.union_of_isClosed right
    (ht.preimage continuous_snd) (hs.preimage continuous_snd))

variable [T2Space X] [CompactlyGeneratedSpace X]

/-- **A homotopy of restrictions lifts with arbitrary parameters.** Let $A$ be a
subspace of a compactly generated Hausdorff space $X$ whose inclusion is a cofibration.
Given a continuous family of maps $X\to Y$ indexed by $W$, any continuous homotopy of its
restrictions to $A$ lifts to a homotopy of the family. The maps at time zero and the
prescribed restrictions at every time are recovered exactly. Both mapping spaces have the
ordinary compact-open topology; neither $X$ nor $A$ need be locally compact.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 7, §2, final lemma on p. 50, for the homotopy lifting conclusion in
the compactly generated category. May's definition on p. 49 includes surjectivity; the
restriction need not be onto and no such conclusion is asserted here. The ordinary
compact-open topologies and unrestricted parameter and target spaces are used here. -/
theorem exists_lift (hep : A.HasHomotopyExtensionProperty.{u, u})
    (f : C(W, C(X, Y))) (h : C(I × W, C(A, Y))) (agree : ∀ w, h (0, w) = (f w).restrict A) :
    ∃ H : C(I × W, C(X, Y)), (∀ w, H (0, w) = f w) ∧ ∀ t w, (H (t, w)).restrict A = h (t, w) := by
  classical
  let S := {p : I × X | p.1 = 0 ∨ p.2 ∈ A}
  let bot : C(X, S) := ⟨fun x ↦ ⟨(0, x), Or.inl rfl⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let side : C(I × A, S) := ⟨fun z ↦ ⟨(z.1, z.2.val), Or.inr z.2.2⟩,
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  obtain ⟨r, r0, ra⟩ := hep S bot side (fun _ ↦ rfl)
  let R := (subtypeVal S).comp r
  have hA : IsClosed A := by
    let j : C(X, I × X) := (ContinuousMap.const _ 1).prodMk (.id _)
    have eq : A = {x | R (j x) = j x} := by
      ext x; constructor
      · intro hx; exact congrArg Subtype.val (ra 1 ⟨x, hx⟩)
      · intro e; have hw : (R (j x)).1 = 0 ∨ (R (j x)).2 ∈ A := (r (j x)).2
        change R (j x) = j x at e; rw [e] at hw; exact hw.resolve_left one_ne_zero
    exact eq ▸ isClosed_eq (R.continuous.comp j.continuous) j.continuous
  have law (w : W) (a : A) : h (0, w) a = f w a.val := DFunLike.congr_fun (agree w) a
  let L (z : I × W) (x : X) := paste A f h z.2 (R (z.1, x)).1 (R (z.1, x)).2
  have onK (K : Set X) (hK : IsCompact K) :
      Continuous fun p : (I × W) × K ↦ L p.1 p.2.val := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let g := R.comp ((ContinuousMap.id I).prodMap (subtypeVal K))
    have hc := paste_probe A hA f h law g (fun z ↦ (r (z.1, z.2.val)).2)
    exact hc.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have lc (z : I × W) : Continuous (L z) := by
    apply CompactlyCoherentSpace.isCoherentWith.continuous_iff.mpr
    intro K hK; apply continuousOn_iff_continuous_domRestrict.mpr
    exact (onK K hK).comp ((continuous_const (y := z)).prodMk continuous_id)
  let maps (z : I × W) : C(X, Y) := ⟨L z, lc z⟩
  have cc : Continuous maps := by
    apply continuous_iff_continuousAt.mpr; intro z
    apply (ContinuousMap.tendsto_compactOpen_iff_forall maps (maps z)).mpr
    intro K hK; exact (ContinuousMap.continuous_of_continuous_uncurry _ (onK K hK)).continuousAt
  refine ⟨⟨maps, cc⟩, ?_, ?_⟩
  · intro w; ext x; change paste A f h w (R (0, x)).1 (R (0, x)).2 = _
    have e : R (0, x) = (0, x) := congrArg Subtype.val (r0 x)
    rw [e]; by_cases hx : x ∈ A
    · simpa only [paste, dite_eq_left hx] using law w ⟨x, hx⟩
    · simp [paste, hx]
  · intro t w; ext a; change paste A f h w (R (t, a.val)).1 (R (t, a.val)).2 = _
    have e : R (t, a.val) = (t, a.val) := congrArg Subtype.val (ra t a)
    rw [e]; simp [paste, a.2]

-- The fibration statement in the same categorical cylinder convention as the disk and
-- mapping-path lifting results. There is deliberately no surjectivity field.
theorem hasLiftingProperty (hep : A.HasHomotopyExtensionProperty.{u, u})
    (Y : Type v) [TopologicalSpace Y] (P : TopCat.{max u v}) :
    HasLiftingProperty (TopCat.ι₀ (X := P)) (TopCat.ofHom (res (Y := Y) A)) := by
  constructor; intro f h sq
  let h' := h.hom.comp (⟨fun z ↦ (z.2, TopCat.I.homeomorph.symm z.1),
    continuous_snd.prodMk (TopCat.I.homeomorph.symm.continuous.comp continuous_fst)⟩ :
      C(I × P, (P ⊗ TopCat.I : TopCat)))
  obtain ⟨L, h₀, hL⟩ := exists_lift A hep f.hom h' (fun w ↦
    (ConcreteCategory.congr_hom sq.w w).symm)
  let l : P ⊗ TopCat.I ⟶ TopCat.of C(X, Y) := TopCat.ofHom (L.comp ⟨fun z ↦
    (TopCat.I.homeomorph z.2, z.1), (TopCat.I.homeomorph.continuous.comp continuous_snd).prodMk
    continuous_fst⟩)
  refine CommSq.HasLift.mk' ⟨l, ConcreteCategory.hom_ext _ _ h₀, ?_⟩
  apply ConcreteCategory.hom_ext; intro z; exact hL (TopCat.I.homeomorph z.2) z.1

-- A continuous path of maps out of a compactly generated Hausdorff X is an ordinary
-- homotopy. Joint evaluation on all of C(X, Y) × X was not assumed.
omit [T2Space X] in
private theorem uncurry_path (p : C(I, C(X, Y))) : Continuous fun z : I × X ↦ p z.1 z.2 := by
  have : UCompactlyGeneratedSpace.{u} (I × X) :=
    uCompactlyGeneratedSpace_prod_of_locallyCompact_left
  apply continuous_from_uCompactlyGeneratedSpace.{u}
  intro K g
  exact (evalOn p (ContinuousMap.snd.comp g)).comp
    ((continuous_fst.comp g.continuous).prodMk continuous_id)

-- For the converse it already suffices to lift paths (one-point parameter), for all targets.
omit [T2Space X] in
theorem hep_of_point_lifting
    (lift : ∀ (Y : Type v) [TopologicalSpace Y], HasLiftingProperty
      (TopCat.ι₀ (X := TopCat.of PUnit.{max u v + 1})) (TopCat.ofHom (res (Y := Y) A))) :
    A.HasHomotopyExtensionProperty.{u, v} := by
  intro Y _ f h hstart
  let P := TopCat.of PUnit.{max u v + 1}
  let a : P ⟶ TopCat.of C(X, Y) := TopCat.const f
  let b : P ⊗ TopCat.I ⟶ TopCat.of C(A, Y) := TopCat.ofHom (h.curry.comp
    ⟨fun z ↦ TopCat.I.homeomorph z.2, TopCat.I.homeomorph.continuous.comp continuous_snd⟩)
  have sq : CommSq a TopCat.ι₀ (TopCat.ofHom (res (Y := Y) A)) b :=
    ⟨ConcreteCategory.hom_ext _ _ fun _ ↦ ContinuousMap.ext fun x ↦ (hstart x).symm⟩
  have := lift Y
  let p := sq.lift.hom.comp (⟨fun t ↦ (PUnit.unit, TopCat.I.homeomorph.symm t),
    continuous_const.prodMk TopCat.I.homeomorph.symm.continuous⟩ : C(I, (P ⊗ TopCat.I : TopCat)))
  refine ⟨⟨_, uncurry_path p⟩, fun x ↦ DFunLike.congr_fun (ConcreteCategory.congr_hom sq.fac_left
    PUnit.unit) x, fun t x ↦ ?_⟩
  exact DFunLike.congr_fun (ConcreteCategory.congr_hom sq.fac_right (PUnit.unit,
    TopCat.I.homeomorph.symm t)) x

/-- **Mapping-space lifting characterizes homotopy extension.** For a subspace $A$ of a
compactly generated Hausdorff space $X$, the inclusion has the homotopy extension property
if and only if, for every target $Y$, restriction $C(X,Y)\to C(A,Y)$ has the homotopy
lifting property for every parameter space. Both mapping spaces have the ordinary
compact-open topology. Restriction is not required to be onto.

Source: The equivalence is derived here. J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 7, §2, p. 50, is cited only for the forward lifting conclusion in
the compactly generated category. May's definition on p. 49 requires surjectivity; neither
surjectivity nor the converse is attributed to that lemma here. -/
theorem hep_iff_restriction_lifts : A.HasHomotopyExtensionProperty.{u, u} ↔
    ∀ (Y : Type u) [TopologicalSpace Y] (P : TopCat.{u}),
      HasLiftingProperty (TopCat.ι₀ (X := P)) (TopCat.ofHom (res (Y := Y) A)) :=
  ⟨fun h Y _ ↦ hasLiftingProperty A h Y, fun h ↦ hep_of_point_lifting A fun Y _ ↦ h Y _⟩

omit [CompactlyGeneratedSpace X] [T2Space X] in
/-- **Restriction is onto for every target exactly when the subspace is a retract.** For a
subspace $A$ of a topological space $X$, every continuous map from $A$ to any target $Y$
extends to $X$ if and only if there is a continuous map $r:X\to A$ that fixes each point
of $A$. No homotopy extension or separation assumption is needed.

Source: This retraction criterion is derived here. -/
theorem surjective_forall_iff_retract :
    (∀ (Y : Type u) [TopologicalSpace Y], Function.Surjective (res (Y := Y) A)) ↔
      ∃ r : C(X, A), Function.LeftInverse r Subtype.val := by
  constructor
  · intro h; obtain ⟨r, hr⟩ := h A (ContinuousMap.id A)
    exact ⟨r, DFunLike.congr_fun hr⟩
  · rintro ⟨r, hr⟩ Y _ f; exact ⟨f.comp r, ContinuousMap.ext fun x ↦ congrArg f (hr x)⟩

-- Passing to the image really does give a surjective map with the lifting property. The
-- original codomain need not consist of extendible maps.
abbrev toImage : C(C(X, Y), Set.range (res (Y := Y) A)) :=
  ⟨fun f ↦ ⟨f.restrict A, f, rfl⟩, (ContinuousMap.continuous_restrict A).subtype_mk _⟩

omit [CompactlyGeneratedSpace X] [T2Space X] in
theorem toImage_surjective : Function.Surjective (toImage (Y := Y) A) := by
  rintro ⟨g, f, rfl⟩; exact ⟨f, rfl⟩

theorem hasLiftingProperty_toImage (hep : A.HasHomotopyExtensionProperty.{u, u})
    (Y : Type v) [TopologicalSpace Y] (P : TopCat.{max u v}) :
    HasLiftingProperty (TopCat.ι₀ (X := P)) (TopCat.ofHom (toImage (Y := Y) A)) := by
  have := hasLiftingProperty A hep Y P
  constructor; intro f h sq
  let j := TopCat.ofHom (subtypeVal (Set.range (res (Y := Y) A)))
  have sq' : CommSq f TopCat.ι₀ (TopCat.ofHom (res (Y := Y) A)) (h ≫ j) :=
    ⟨ConcreteCategory.hom_ext _ _ fun x ↦ congrArg Subtype.val (ConcreteCategory.congr_hom sq.w x)⟩
  exact CommSq.HasLift.mk' ⟨sq'.lift, sq'.fac_left, ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext (ConcreteCategory.congr_hom sq'.fac_right z)⟩

-- Extendibility is constant on path components of the compact-open mapping space.
theorem mem_range_iff_of_joined (hep : A.HasHomotopyExtensionProperty.{u, u}) {g k : C(A, Y)}
    (p : Joined g k) : g ∈ Set.range (res A) ↔ k ∈ Set.range (res A) := by
  suffices move : ∀ {a b : C(A, Y)}, Joined a b → a ∈ Set.range (res A) → b ∈ Set.range (res A)
    from ⟨move p, move p.symm⟩
  rintro a b ⟨γ⟩ ⟨f, rfl⟩
  obtain ⟨F, _, h⟩ := exists_lift A hep (ContinuousMap.const Unit f)
    (γ.toContinuousMap.comp ContinuousMap.fst) (fun _ ↦ γ.source)
  exact ⟨F (1, ()), (h 1 ()).trans γ.target⟩

end ContinuousMap.Restriction
