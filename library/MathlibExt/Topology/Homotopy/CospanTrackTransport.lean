/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.TopCat.HomotopyPullback
public import MathlibExt.Topology.Homotopy.PathEndpointWhisker
import Mathlib.Tactic

/-! # Two-leg transport in the compact-open homotopy pullback

The private assembly and point extensionality arguments adapt the coordinate helpers of
ATLAS #33932, `Topology/Category/TopCat/HomotopyPullback.lean`.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopCat ContinuousMap Topology PathEndpoints
universe u

namespace CospanTracks
variable {W X Y B : TopCat.{u}} (f : X ⟶ B) (g : Y ⟶ B)
local notation "L" => homotopyPullbackLeft
local notation "R" => homotopyPullbackRight
local notation "P" => homotopyPullbackPath

private def lower (p : C(TopCat.I.{u}, B)) :=
  p.comp (ContinuousMap.ofClass TopCat.I.homeomorph.symm)

private def upper (p : C(unitInterval, B)) := p.comp (ContinuousMap.ofClass TopCat.I.homeomorph.{u})

private lemma lower_upper (p : C(unitInterval, B)) : lower (upper p) = p := by
  ext t; simp [lower, upper]

private lemma lower_zero (p : C(TopCat.I.{u}, B)) : lower p 0 = p 0 := by
  apply congrArg p; apply TopCat.I.homeomorph.injective; simp

private lemma lower_one (p : C(TopCat.I.{u}, B)) : lower p 1 = p 1 := by
  apply congrArg p; apply TopCat.I.homeomorph.injective; simp

/-- **The stored path of a point of the homotopy pullback.** It reads the path component of `z`,
from `f` of its left point to `g` of its right point, reparametrized from the universe-lifted
interval `TopCat.I` to `unitInterval`. -/
public def stored (z : homotopyPullback f g) : Path (f (L f g z)) (g (R f g z)) where
  toContinuousMap := lower (P f g z)
  source' := (lower_zero _).trans (ConcreteCategory.congr_hom (homotopyPullbackPath_evalZero f g) z)
  target' := (lower_one _).trans (ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne f g) z)

public theorem stored_apply (z : homotopyPullback f g) (t : unitInterval) :
    stored f g z t = homotopyPullbackPath f g z (TopCat.I.homeomorph.symm t) := by rfl

private lemma cstored : Continuous (fun z ↦ (stored f g z).toContinuousMap) :=
  (continuous_precomp _).comp (P f g).hom.continuous

private def pack (a : C(W, X)) (b : C(W, Y)) (p : C(W, C(unitInterval, B)))
    (h₀ : ∀ w, p w 0 = f (a w)) (h₁ : ∀ w, p w 1 = g (b w)) : W ⟶ homotopyPullback f g := by
  let q : W ⟶ pathObject B := ofHom ⟨fun w ↦ upper (p w), (continuous_precomp _).comp p.continuous⟩
  refine pullback.lift (prod.lift (ofHom a) (ofHom b)) q ?_
  apply prod.hom_ext
  · simp only [Category.assoc, prod.map_fst, pathEndpoints, prod.lift_fst]
    rw [← Category.assoc, prod.lift_fst]
    apply ConcreteCategory.hom_ext; intro w
    change f (a w) = p w (TopCat.I.homeomorph.{u} 0)
    rw [TopCat.I.homeomorph_zero]; exact (h₀ w).symm
  · simp only [Category.assoc, prod.map_snd, pathEndpoints, prod.lift_snd]
    rw [← Category.assoc, prod.lift_snd]
    apply ConcreteCategory.hom_ext; intro w
    change g (b w) = p w (TopCat.I.homeomorph.{u} 1)
    rw [TopCat.I.homeomorph_one]; exact (h₁ w).symm
variable (a : C(W, X)) (b : C(W, Y)) (p : C(W, C(unitInterval, B)))
    (h₀ : ∀ w, p w 0 = f (a w)) (h₁ : ∀ w, p w 1 = g (b w))

private lemma pack_left (w : W) : L f g (pack f g a b p h₀ h₁ w) = a w := by
  have h : pack f g a b p h₀ h₁ ≫ L f g = ofHom a := by simp [pack, homotopyPullbackLeft]
  exact ConcreteCategory.congr_hom h w

private lemma pack_right (w : W) : R f g (pack f g a b p h₀ h₁ w) = b w := by
  have h : pack f g a b p h₀ h₁ ≫ R f g = ofHom b := by simp [pack, homotopyPullbackRight]
  exact ConcreteCategory.congr_hom h w

private lemma pack_path (w : W) : (stored f g (pack f g a b p h₀ h₁ w)).toContinuousMap = p w := by
  have h : pack f g a b p h₀ h₁ ≫ P f g = ofHom ⟨fun x ↦ upper (p x),
    (continuous_precomp _).comp p.continuous⟩ := by simp [pack, homotopyPullbackPath]
  exact (congrArg lower (ConcreteCategory.congr_hom h w)).trans (lower_upper _)

private lemma ext_point {v w : homotopyPullback f g} (ha : L f g v = L f g w)
    (hb : R f g v = R f g w)
    (hp : (stored f g v).toContinuousMap = (stored f g w).toContinuousMap) : v = w := by
  apply (homeoOfIso (pullbackIsoProdSubtype _ _)).injective
  apply Subtype.ext; apply Prod.ext
  · apply (homeoOfIso (prodIsoProd X Y)).injective; exact Prod.ext ha hb
  · apply ContinuousMap.ext; intro t
    change P f g v t = P f g w t
    simpa [stored, lower] using DFunLike.congr_fun hp (TopCat.I.homeomorph t)
variable {f g} {f' : X ⟶ B} {g' : Y ⟶ B} (H : f.hom.Homotopy f'.hom) (K : g.hom.Homotopy g'.hom)

private def tracks {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z] {l m : C(A, Z)}
    (h : l.Homotopy m) : C(A, C(unitInterval, Z)) := (h.toContinuousMap.comp .prodSwap).curry

private def pathFamily : C(homotopyPullback f g, C(unitInterval, B)) := by
  let a := (L f g).hom; let b := (R f g).hom
  let p (z) := stored f g z
  let l := (tracks H).comp a; let r := (tracks K).comp b
  have h₀ (z) : (p z) 0 = l z 0 := (p z).source.trans (H.apply_zero _).symm
  have h₁ (z) : (p z) 1 = r z 0 := (p z).target.trans (K.apply_zero _).symm
  exact ⟨_, continuous_move (fun z ↦ (p z).toContinuousMap) l r (fun _ ↦ 1) h₀ h₁
    (cstored f g) l.continuous r.continuous continuous_const⟩

private lemma family_left (z) : pathFamily H K z 0 = f' (L f g z) :=
  (move_left ..).trans (H.apply_one _)

private lemma family_right (z) : pathFamily H K z 1 = g' (R f g z) :=
  (move_right ..).trans (K.apply_one _)

/-- **Transport for specified homotopies of both legs.**
Changing both legs of a cospan by specified homotopies gives a continuous map between
the compact-open homotopy pullbacks. Its two projections keep the original input points.

Source: Derived here from the path-space construction in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.3, pp. 406–407, in connection with Exercise 12 on p. 420
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public def transport : C(homotopyPullback f g, homotopyPullback f' g') :=
  (pack f' g' (L f g).hom (R f g).hom (pathFamily H K) (family_left H K) (family_right H K)).hom

public theorem left (z) : L f' g' (transport H K z) = L f g z := pack_left ..

public theorem right (z) : R f' g' (transport H K z) = R f g z := pack_right ..

/-- **The stored path after two-leg transport.**
The new stored path is exactly the reverse left track followed by the old stored path,
then the forward right track, using left-associated parametrized concatenation.

Source: Derived here from the path-space construction in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.3, pp. 406–407, in connection with Exercise 12 on p. 420
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem path (z) : (stored f' g' (transport H K z)).toContinuousMap =
    (((H.evalAt (L f g z)).symm.trans (stored f g z)).trans (K.evalAt (R f g z))).toContinuousMap :=
  (pack_path ..).trans (move_full (stored f g z) (H.evalAt (L f g z)) (K.evalAt (R f g z)))

private def roundFamily : C(unitInterval × homotopyPullback f g, C(unitInterval, B)) := by
  let snd : C(unitInterval × homotopyPullback f g, homotopyPullback f g) := ContinuousMap.snd
  let l := ((tracks H).comp (L f g).hom).comp snd
  let r := ((tracks K).comp (R f g).hom).comp snd
  let p (v : unitInterval × homotopyPullback f g) := stored f g v.2
  have h₀ (v) : p v 0 = l v 0 := (p v).source.trans (H.apply_zero _).symm
  have h₁ (v) : p v 1 = r v 0 := (p v).target.trans (K.apply_zero _).symm
  exact ⟨_, continuous_trip (fun v ↦ (p v).toContinuousMap) l r Prod.fst h₀ h₁
    ((cstored f g).comp continuous_snd) l.continuous r.continuous continuous_fst⟩

private def sweep : C(unitInterval × homotopyPullback f g, homotopyPullback f g) :=
  (pack (W := TopCat.of (unitInterval × homotopyPullback f g)) f g
    ((L f g).hom.comp ContinuousMap.snd) ((R f g).hom.comp ContinuousMap.snd)
    (roundFamily H K) (fun v ↦ (trip_left ..).trans (stored f g v.2).source)
    (fun v ↦ (trip_right ..).trans (stored f g v.2).target)).hom

private lemma move_congr {p q l m r n : C(unitInterval, B)} (h : p = q) (hl : l = m) (hr : r = n)
    (a b c d) : move p l r a b 1 = move q m n c d 1 := by subst_vars; rfl

private lemma sweep_path (v) : (stored f g (sweep H K v)).toContinuousMap = roundFamily H K v :=
  pack_path ..

private lemma transport_path (z) : (stored f' g'
    (transport H K z)).toContinuousMap = pathFamily H K z := pack_path ..

private lemma sweep_one (z) : sweep H K (1, z) = transport H.symm K.symm (transport H K z) := by
  apply ext_point
  · rw [left, left]; exact pack_left ..
  · rw [right, right]; exact pack_right ..
  · rw [sweep_path, transport_path]
    unfold roundFamily pathFamily
    dsimp only [ContinuousMap.coe_mk, Prod.fst, Prod.snd]; rw [trip_final]
    apply move_congr
    · exact (transport_path H K z).symm
    · change _ = tracks H.symm (L f' g' (transport H K z)); rw [left]; rfl
    · change _ = tracks K.symm (R f' g' (transport H K z)); rw [right]; rfl

private def undo : (ContinuousMap.id _).Homotopy ((transport H.symm K.symm).comp
    (transport H K)) where
  toContinuousMap := sweep H K
  map_zero_left z := by
    apply ext_point
    · exact pack_left ..
    · exact pack_right ..
    · exact (pack_path ..).trans (trip_initial ..)
  map_one_left := sweep_one H K

/-- **Changing both legs of a homotopy pullback preserves its fibers over the two inputs.**
Specified homotopies on the two legs transport each stored path with its left and right points
unchanged. Transport along the reversed homotopies is an inverse up to homotopies that keep
both points unchanged at every time. No fibration assumption on either leg is needed.

Source: Derived here from the mapping-path construction in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.3, pp. 406–407, in connection with Exercise 12 on p. 420
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem inverse_over :
    ((transport H.symm K.symm).comp (transport H K)).HomotopicWith (.id _) (fun a ↦ ∀ z,
      L f g (a z) = L f g z ∧ R f g (a z) = R f g z) ∧
    ((transport H K).comp (transport H.symm K.symm)).HomotopicWith (.id _) (fun a ↦ ∀ z,
      L f' g' (a z) = L f' g' z ∧ R f' g' (a z) = R f' g' z) := by
  have aux {U V : TopCat.{u}} {a a' : U ⟶ B} {b b' : V ⟶ B}
      (G : a.hom.Homotopy a'.hom) (J : b.hom.Homotopy b'.hom) :
      ((transport G.symm J.symm).comp (transport G J)).HomotopicWith (.id _) (fun k ↦ ∀ z,
        L a b (k z) = L a b z ∧ R a b (k z) = R a b z) := by
    refine ⟨⟨(undo G J).symm, fun s z ↦ ⟨?_, ?_⟩⟩⟩
    · exact pack_left ..
    · exact pack_right ..
  exact ⟨aux H K, by simpa only [Homotopy.symm_symm] using aux H.symm K.symm⟩

/-- **Transporting the mapping-path fibration of a homotopic map.**
The mapping-path projections of two homotopic maps into a common base are fiber homotopy
equivalent. The forward and inverse maps keep the endpoint exactly, and both inverse homotopies
keep it at every time.

Source: Posed as an exercise in A. Hatcher, *Algebraic Topology*, author's online edition,
§4.3, Exercise 12, p. 420; p. 407 defines the mapping-path fibration
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem mapping_path {X B : TopCat.{u}} {f g : X ⟶ B} (h : f.hom.Homotopy g.hom) :
    ∃ (F : C(homotopyPullback f (𝟙 B), homotopyPullback g (𝟙 B)))
      (G : C(homotopyPullback g (𝟙 B), homotopyPullback f (𝟙 B))),
      (∀ z, R g (𝟙 B) (F z) = R f (𝟙 B) z) ∧ (∀ z, R f (𝟙 B) (G z) = R g (𝟙 B) z) ∧
      (G.comp F).HomotopicWith (.id _) (fun a ↦ ∀ z, R f (𝟙 B) (a z) = R f (𝟙 B) z) ∧
      (F.comp G).HomotopicWith (.id _) (fun a ↦ ∀ z, R g (𝟙 B) (a z) = R g (𝟙 B) z) := by
  let k := Homotopy.refl (TopCat.Hom.hom (𝟙 B))
  obtain ⟨⟨A⟩, ⟨D⟩⟩ := inverse_over h k
  exact ⟨_, _, right h k, right h.symm k.symm, ⟨⟨A.toHomotopy, fun t z ↦ (A.prop t z).2⟩⟩,
    ⟨⟨D.toHomotopy, fun t z ↦ (D.prop t z).2⟩⟩⟩

/-- **Reading a path from a homotopy pullback of two points.**
For the maps from singleton spaces selecting two points of a space, the stored path is a
homeomorphism from their homotopy pullback to the ordinary compact-open path space between them.

Source: Derived from the mapping-path model in A. Hatcher, *Algebraic Topology*, author's
online edition, §4.3, p. 407 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public def pointPaths (B : TopCat.{u}) (x y : B) :
    homotopyPullback (TopCat.const x : TopCat.of PUnit ⟶ B)
      (TopCat.const y : TopCat.of PUnit ⟶ B) ≃ₜ Path x y := by
  let f : TopCat.of PUnit ⟶ B := TopCat.const x
  let g : TopCat.of PUnit ⟶ B := TopCat.const y
  let W := TopCat.of (Path x y)
  let a : C(W, PUnit) := ContinuousMap.const _ PUnit.unit
  let p : C(W, C(unitInterval, B)) := ⟨fun z ↦ z.toContinuousMap, continuous_induced_dom⟩
  let A := pack f g a a p (fun z ↦ z.source) (fun z ↦ z.target)
  refine { toFun := stored f g, invFun := A, left_inv := ?_, right_inv := ?_,
           continuous_toFun := ?_, continuous_invFun := A.hom.continuous }
  · intro z; apply ext_point <;> first | exact Subsingleton.elim .. | exact pack_path ..
  · intro z; apply Path.ext; funext t
    exact DFunLike.congr_fun (pack_path f g a a p (fun v ↦ v.source) (fun v ↦ v.target) z) t
  · exact continuous_induced_rng.mpr (cstored f g)

public theorem pointPaths_apply (B : TopCat.{u}) (x y : B) (z) :
    pointPaths B x y z = stored (TopCat.const x) (TopCat.const y) z := by rfl

end CospanTracks
end
