/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.BallRestriction
public import MathlibExt.Probability.PercolationLocality.ClosedWalkBall
import Mathlib.Order.KonigLemma

/-! # Extending rooted marked ball isomorphisms to a global isomorphism -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

variable {V W A : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {v : W}

private abbrev Dom (G : SimpleGraph V) (u : V) (r : ℕ) := {x // G.dist u x ≤ r}

private abbrev Match (m : V → V → A) (m' : W → W → A) (P : V → W → Prop)
    (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) (r : ℕ) :=
  {e : ball G u r ≃g ball H v r // (e ⟨u, by simp⟩ : W) = v ∧
    (∀ x : Dom G u r, P x (e x)) ∧ ∀ x y : Dom G u r, m x y = m' (e x) (e y)}

private def shrink {m : V → V → A} {m' : W → W → A} {P : V → W → Prop} {r R : ℕ}
    (hc : G.Connected) (hd : H.Connected) (hr : r ≤ R) (f : Match m m' P G H u v R) :
    Match m m' P G H u v r :=
  ⟨restrictBallIso hc hd hr f.val f.property.1, f.property.1,
    (fun x => f.property.2.1 ⟨x.val, x.property.trans hr⟩),
    fun x y => f.property.2.2 ⟨x.val, x.property.trans hr⟩ ⟨y.val, y.property.trans hr⟩⟩

private theorem finite_dom [G.LocallyFinite] (hc : G.Connected) (u : V) (r : ℕ) :
    Finite (Dom G u r) := by
  classical
  have hs := (closedWalkBall G u r).finite_toSet
  rw [coe_closedWalkBall G hc] at hs
  exact hs.to_subtype

private theorem coherent_matches [G.LocallyFinite] [H.LocallyFinite] (hc : G.Connected)
    (hd : H.Connected) {m : V → V → A} {m' : W → W → A} {P : V → W → Prop}
    (h : ∀ r, Nonempty (Match m m' P G H u v r)) :
    ∃ f : ∀ r, Match m m' P G H u v r, ∀ ⦃i j⦄ (hij : i ≤ j), shrink hc hd hij (f j) = f i := by
  classical
  let domFinite (i : ℕ) : Finite (Dom G u i) := finite_dom hc u i
  let codomFinite (i : ℕ) : Finite (Dom H v i) := finite_dom hd v i
  let matchFinite (i : ℕ) : Finite (Match m m' P G H u v i) :=
    Finite.of_injective (fun f => (f.val : Dom G u i → Dom H v i))
      (fun a b h => Subtype.ext (DFunLike.coe_injective h))
  apply exists_seq_forall_proj_of_forall_finite (fun hij e => shrink hc hd hij e)
  · intro i a; rfl
  · intro i j k hij hjk a; rfl
  · intro i a; exact Set.toFinite _

/-- **Global isomorphism from finite marked balls.** Fix roots in connected locally finite graphs
with marks on ordered vertex pairs and a relation on source and target vertices. If each source
ball and its target ball of the same radius $r$ have a centre-preserving isomorphism that
preserves marks and sends each vertex to a related vertex, so do the full graphs. The choices of
ball isomorphisms need not be compatible.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem marked_iso_of_all_balls [G.LocallyFinite] [H.LocallyFinite] (hc : G.Connected)
    (hd : H.Connected) (m : V → V → A) (m' : W → W → A) (P : V → W → Prop)
    (h : ∀ r : ℕ, ∃ e : ball G u r ≃g ball H v r, (e ⟨u, by simp⟩ : W) = v ∧
      (∀ x, P x.val (e x)) ∧ ∀ x y, m x.val y.val = m' (e x) (e y)) :
    ∃ e : G ≃g H, e u = v ∧ (∀ x, P x (e x)) ∧ ∀ x y, m x y = m' (e x) (e y) := by
  classical
  have hne (r : ℕ) : Nonempty (Match m m' P G H u v r) := by
    obtain ⟨e, he⟩ := h r
    exact ⟨⟨e, he⟩⟩
  obtain ⟨f, hf⟩ := coherent_matches hc hd hne
  let F (x : V) : W := ((f (G.dist u x)).val ⟨x, le_rfl⟩).val
  let L (y : W) : V := ((f (H.dist v y)).val.symm ⟨y, le_rfl⟩).val
  have fAt {r : ℕ} (x : Dom G u r) : F x.val = ((f r).val x).val :=
    congrArg (fun a : Match m m' P G H u v (G.dist u x) => (a.val ⟨x.val, le_rfl⟩).val)
      (hf x.property).symm
  have lAt {r : ℕ} (y : Dom H v r) : L y.val = ((f r).val.symm y).val :=
    congrArg (fun a : Match m m' P G H u v (H.dist v y) => (a.val.symm ⟨y.val, le_rfl⟩).val)
      (hf y.property).symm
  have sameBall (x y : V) : ∃ r : ℕ, G.dist u x ≤ r ∧ G.dist u y ≤ r :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  let e : G ≃g H := {
    toFun := F
    invFun := L
    left_inv := fun x => (lAt ((f (G.dist u x)).val ⟨x, le_rfl⟩)).trans
      (congrArg Subtype.val ((f (G.dist u x)).val.symm_apply_apply ⟨x, le_rfl⟩))
    right_inv := fun y => (fAt ((f (H.dist v y)).val.symm ⟨y, le_rfl⟩)).trans
      (congrArg Subtype.val ((f (H.dist v y)).val.apply_symm_apply ⟨y, le_rfl⟩))
    map_rel_iff' := by
      intro x y
      obtain ⟨r, hx, hy⟩ := sameBall x y
      change H.Adj (F x) (F y) ↔ G.Adj x y
      rw [fAt (r := r) ⟨x, hx⟩, fAt (r := r) ⟨y, hy⟩]
      exact (f r).val.map_rel_iff }
  refine ⟨e, (fAt (r := 0) ⟨u, by simp⟩).trans (f 0).property.1,
    fun x => (f (G.dist u x)).property.2.1 ⟨x, le_rfl⟩, ?_⟩
  intro x y
  obtain ⟨r, hx, hy⟩ := sameBall x y
  change m x y = m' (F x) (F y)
  rw [fAt (r := r) ⟨x, hx⟩, fAt (r := r) ⟨y, hy⟩]
  exact (f r).property.2.2 ⟨x, hx⟩ ⟨y, hy⟩

end MathlibExt.Probability.PercolationLocality
