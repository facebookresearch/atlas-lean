/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module


public import MathlibExt.Topology.Homotopy.LiftedCubeTracks
public import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.Topology.Homotopy.BasepointChange
import Mathlib.Tactic

/-! # The marked deck action on higher homotopy groups

The change of basepoint along a path, `HomotopyGroup.changeBasepoint`, and its group isomorphism
`HomotopyGroup.changeBasepointMulEquiv` are those of `MathlibExt.Topology.Homotopy.BasepointChange`.
-/
noncomputable section
open ContinuousMap Set Topology Function HomotopyGroup MulOpposite
open scoped unitInterval Topology.Homotopy
namespace HigherDeck
variable {n : ℕ} {X : Type*} [TopologicalSpace X] {x y z : X}

private theorem tracks_iff (γ : Path x y) (a : π_ n X x) (b : π_ n X y) :
    Tracks γ a b ↔ changeBasepoint n γ b = a := by
  constructor
  · rintro ⟨u, v, rfl, rfl, H, h⟩; exact changeBasepoint_eq_of_trace γ u v H h
  · rintro rfl; induction b using Quotient.inductionOn with | h v =>
      obtain ⟨u, hu, H⟩ := exists_trace_changeBasepoint γ v
      exact ⟨u, v, hu.symm, rfl, H⟩

private lemma map_tracks {Y : Type*} [TopologicalSpace Y] {a b : X} {a' b' : Y}
    (f : C(X, Y)) (ha : f a = a') (hb : f b = b') (γ : Path a b) (δ : Path a' b')
    (e : ∀ t, f (γ t) = δ t) {u : π_ n X a} {v : π_ n X b} (tr : Tracks γ u v) :
    Tracks δ (mapOfEq f ha u) (mapOfEq f hb v) := by
  obtain ⟨A, B, rfl, rfl, H, h⟩ := tr
  refine ⟨GenLoop.mapOfEq f ha A, GenLoop.mapOfEq f hb B, (mapOfEq_mk ..).symm,
    (mapOfEq_mk ..).symm, ?_⟩
  let K : (GenLoop.mapOfEq f ha A).val.Homotopy (GenLoop.mapOfEq f hb B).val :=
    { toFun := fun z ↦ f (H z)
      continuous_toFun := f.continuous.comp H.continuous
      map_zero_left z := congrArg f (H.apply_zero z)
      map_one_left z := congrArg f (H.apply_one z) }
  exact ⟨K, fun t z hz ↦ (congrArg f (h t z hz)).trans (e t)⟩
private lemma natural {Y : Type*} [TopologicalSpace Y] {a b : X} {a' b' : Y}
    (f : C(X, Y)) (ha : f a = a') (hb : f b = b') (γ : Path a b) (δ : Path a' b')
    (e : ∀ t, f (γ t) = δ t) (u : π_ n X b) :
    mapOfEq f ha (changeBasepoint n γ u) = changeBasepoint n δ (mapOfEq f hb u) :=
  ((tracks_iff ..).mp (map_tracks f ha hb γ δ e ((tracks_iff ..).mpr rfl))).symm

private def onLoop (n : ℕ) (γ : Path.Homotopic.Quotient x x) : MulAut (π_ (n + 1) X x) :=
  γ.lift (changeBasepointMulEquiv n) (fun _ _ h ↦ MulEquiv.ext (congrFun (changeBasepoint_congr h)))

/-- **A loop acts on positive homotopy groups by returning the boundary to its start.**
The action on cubical homotopy classes pulls back along the loop: its input is at the
terminal end of the boundary track and its output at the initial end. With loops
multiplied in traversal order this is a homomorphism into group automorphisms.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.1, pp. 341–342, for the action in positive degrees. -/
public def loopAction (n : ℕ) (x : X) : (FundamentalGroup X x)ᵐᵒᵖ →* MulAut (π_ (n + 1) X x) where
  toFun γ := onLoop n γ.unop.toPath
  map_one' := MulEquiv.ext (congrFun (changeBasepoint_refl x))
  map_mul' a b := by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.unop.toPath
    obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective b.unop.toPath
    apply MulEquiv.ext; intro u
    change onLoop n (a.unop.toPath.trans b.unop.toPath) u =
      onLoop n a.unop.toPath (onLoop n b.unop.toPath u)
    rw [← hγ, ← hδ, ← Path.Homotopic.Quotient.mk_trans]
    exact congrFun (changeBasepoint_trans γ δ) u

public theorem loopAction_iff (γ : Path x x) (u v : π_ (n + 1) X x) :
    loopAction n x (op (FundamentalGroup.fromPath (.mk γ))) v = u ↔ Tracks γ u v :=
  (tracks_iff γ u v).symm

variable {E B : Type*} [TopologicalSpace E] {p : E → B}
private def deckMap (d : deck p) : C(E, E) := ⟨fun z ↦ d • z, continuous_const_smul d⟩
private lemma stageMul (e : E) (d g : deck p) (a : π_ n E e) :
    mapOfEq (deckMap (d * g)) (x := e) rfl a =
      mapOfEq (deckMap d) (x := g • e) rfl (mapOfEq (deckMap g) rfl a) :=
  congrFun (mapOfEq_comp (deckMap d) (deckMap g) (x := e) rfl rfl) a
private lemma stageOne (e : E) (a : π_ n E e) : mapOfEq (deckMap (1 : deck p)) rfl a = a :=
  congrFun (mapOfEq_id (N := Fin n) (x := e)) a

private def corrected [SimplyConnectedSpace E] (n : ℕ) (e : E) (d : deck p) :
    π_ (n + 1) E e →* π_ (n + 1) E e :=
  (changeBasepointMulEquiv n (PathConnectedSpace.somePath e (d • e))).toMonoidHom.comp
    (mapOfEqMonoidHom (deckMap d) rfl)
private lemma corrected_read [SimplyConnectedSpace E] (n : ℕ) (e : E) (d : deck p)
    (η : Path e (d • e)) (a : π_ (n + 1) E e) : corrected n e d a =
      changeBasepoint (n + 1) η (mapOfEq (deckMap d) rfl a) :=
  congrFun (changeBasepoint_congr (SimplyConnectedSpace.paths_homotopic _ η)) _
private lemma corrected_one [SimplyConnectedSpace E] (n : ℕ) (e : E) (a : π_ (n + 1) E e) :
    corrected n e (1 : deck p) a = a := by
  exact (corrected_read n e 1 (Path.refl e) a).trans
    ((congrFun (changeBasepoint_refl (n := n + 1) e) _).trans (stageOne e a))
private lemma corrected_mul [SimplyConnectedSpace E] (n : ℕ) (e : E) (d g : deck p)
    (a : π_ (n + 1) E e) : corrected n e (d * g) a = corrected n e d (corrected n e g a) := by
  let η := PathConnectedSpace.somePath e (d • e)
  let θ := PathConnectedSpace.somePath e (g • e)
  let dθ := θ.map (deckMap d).continuous
  rw [corrected_read n e (d * g) (η.trans dθ), corrected_read n e d η, corrected_read n e g θ]
  refine (congrFun (changeBasepoint_trans (n := n + 1) η dθ) _).trans ?_
  refine (congrArg (fun u ↦ changeBasepoint _ η (changeBasepoint _ dθ u))
    (stageMul e d g a)).trans ?_
  exact congrArg (changeBasepoint _ η) (natural (deckMap d) rfl rfl θ dθ (fun _ ↦ rfl) _).symm

/-- **A deck transformation acts on higher cubes with the basepoint returned along a path.**
For a simply connected total space, apply the deck transformation to a based cube and
bring its boundary back from the transformed basepoint along a path. This gives a group
action by automorphisms; it does not require a choice of a preferred returning path.

Source: The deck action with basepoint correction occurs in the problem posed as an exercise
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.1, Exercise 4, p. 358. Its formulation for transformations
over an arbitrary map with simply connected source is derived here. -/
public def deckAction [SimplyConnectedSpace E] (p : E → B) (n : ℕ) (e : E) :
    deck p →* MulAut (π_ (n + 1) E e) where
  toFun d := ((d : E ≃ₜ E).homotopyGroupMulEquiv (Fin (n + 1)) e).trans
    (changeBasepointMulEquiv n (PathConnectedSpace.somePath e (d • e)))
  map_one' := MulEquiv.ext (corrected_one n e)
  map_mul' d g := MulEquiv.ext (corrected_mul n e d g)

public theorem deckAction_iff [SimplyConnectedSpace E] (d : deck p) {e : E} (η : Path e (d • e))
    (a b : π_ (n + 1) E e) : deckAction p n e d a = b ↔
      Tracks η b (mapOfEq (⟨(d : E ≃ₜ E), d.val.continuous⟩ : C(E, E)) rfl a) := by
  change corrected n e d a = b ↔ _
  rw [corrected_read n e d η]; exact (tracks_iff ..).symm

/-- **The covering isomorphism intertwines boundary loops with marked deck transformations.**
Choose a sheet of a surjective covering with simply connected, locally path-connected
total space. In every degree at least two, projecting a cube after the corrected deck
action gives the same class as acting on the projected cube by the base loop. The deck
transformation sends the marked sheet to the forward endpoint of the lifted loop.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.1, Exercise 4, p. 358; the covering isomorphism is Proposition 4.1, p. 342. -/
public theorem covering_action [TopologicalSpace B] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E]
    (p : C(E, B)) (hp : IsCoveringMap p) (hs : Surjective p) (e : E) (n : ℕ)
    (γ : FundamentalGroup B (p e)) (a : π_ (n + 2) E e) :
    let d := (hp.fundamentalGroupMulEquivDeck hs ⟨e, rfl⟩ γ).unop
    (MulEquiv.ofBijective (mapOfEqMonoidHom p rfl) (hp.mapOfEqMonoidHom_pi_bijective n e))
      (deckAction p (n + 1) e d a) = loopAction (n + 1) (p e) (op γ) (mapOfEq p rfl a) := by
  obtain ⟨g, hg⟩ := Path.Homotopic.Quotient.mk_surjective γ.toPath
  obtain rfl : γ = FundamentalGroup.fromPath (.mk g) := CategoryTheory.End.ext hg.symm
  let d := (hp.fundamentalGroupMulEquivDeck hs ⟨e, rfl⟩ (FundamentalGroup.fromPath (.mk g))).unop
  let η : Path e (d • e) :=
    ⟨hp.liftPath g.toContinuousMap e g.source, hp.liftPath_zero ..,
      (hp.coe_monodromy_mk g ⟨e, rfl⟩).symm.trans (hp.fundamentalGroupMulEquivDeck_smul ..).symm⟩
  have proj : ∀ t, p (η t) = g t := congrFun (hp.liftPath_lifts g.toContinuousMap e g.source)
  have dproj : mapOfEq p (deck.proj_smul d e) (mapOfEq (deckMap d) rfl a) = mapOfEq p rfl a := by
    have fac : p.comp (deckMap d) = p := ContinuousMap.ext (deck.proj_smul d)
    have h := congrFun (mapOfEq_comp p (deckMap d) (deck.proj_smul d e) (x := e) rfl) a
    simpa only [fac, Function.comp_apply] using h.symm
  change mapOfEq p rfl (corrected (n + 1) e d a) = changeBasepoint (n + 2) g (mapOfEq p rfl a)
  rw [corrected_read _ e d η]; exact (natural p rfl (deck.proj_smul d e) η g proj _).trans
    (congrArg (changeBasepoint (n + 2) g) dproj)

end HigherDeck
end
