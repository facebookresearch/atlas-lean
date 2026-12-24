/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Connected.ConeBaseRecovery
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic

open CategoryTheory Topology TopologicalSpace Set ConePuncture
open scoped OnePoint

namespace ConePunctureTest

local notation "pt(" X "," a "," t ")" => TopCat.coneCylinder X (a, Homeomorph.symm TopCat.I.homeomorph t)
local notation "ap(" X ")" => TopCat.conePoint X PUnit.unit
local notation "off(" p ")" => Set.compl (singleton p)

private lemma no_paths {A : Type*} [TopologicalSpace A] [TotallyDisconnectedSpace A]
    {a b : A} (h : Joined a b) : a = b := by
  obtain ⟨p⟩ := h
  exact (isConnected_range p.continuous).2.subsingleton p.source_mem_range p.target_mem_range

private lemma cantor_nonisolated (a : ℕ → Bool) : ¬ IsOpen ({a} : Set (ℕ → Bool)) := by
  classical
  intro h; obtain ⟨J,v,hv,sub⟩ := isOpen_pi_iff.mp h a rfl
  obtain ⟨n,hn⟩ := J.exists_notMem
  let b := Function.update a n (!(a n))
  have eq : b = a := sub (fun i hi ↦ by
    change Function.update a n _ i ∈ v i
    have ine : i ≠ n := fun eq ↦ hn (eq ▸ (show i ∈ J from hi))
    rw [Function.update_of_ne ine]; exact (hv i hi).2)
  have bad := congrFun eq n; simp [b] at bad

-- An arbitrary arm of the native cone on Cantor space, not an abstract disconnected base.
example (a : ℕ → Bool) (t : unitInterval) (lo : 0 < t) (hi : t < 1) :
    let X := TopCat.of (ℕ → Bool); let p := pt(X,a,t)
    IsConnected off(p) ∧ ¬ IsPathConnected off(p) ∧
    pathComponentIn off(p) (TopCat.coneBase X a) = (fun s : unitInterval ↦ pt(X,a,s)) '' Iio t := by
  let X := TopCat.of (ℕ → Bool); have h := interior_paths X a t lo hi
  exact ⟨(interior_connected X a t lo hi).1.mpr (fun hc ↦ cantor_nonisolated a hc.2),
    fun pc ↦ by obtain ⟨b,ne,j⟩ := h.1.mp pc; exact ne (no_paths j).symm,
    (h.2 fun _ j ↦ (no_paths j).symm).1⟩

-- In one cone, two different labels at the same height give different ordinary cuts.
example (n : ℕ) (t : unitInterval) (lo : 0 < t) (hi : t < 1) :
    let X := TopCat.of (OnePoint ℕ)
    ¬ IsConnected off(pt(X,(n : OnePoint ℕ),t)) ∧ IsConnected off(pt(X,(∞ : OnePoint ℕ),t)) ∧
      ¬ IsPathConnected off(pt(X,(∞ : OnePoint ℕ),t)) := by
  let X := TopCat.of (OnePoint ℕ)
  have op : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
    (OnePoint.isOpen_iff_of_notMem (by simp)).mpr (isOpen_discrete _)
  have nf : ¬ IsOpen ({∞} : Set (OnePoint ℕ)) := by
    intro h; have fin := ((OnePoint.isOpen_iff_of_mem (mem_singleton _) ).mp h).2.finite_of_discrete
    simpa using (show ¬ (univ : Set ℕ).Finite from infinite_univ) (by simpa using fin)
  refine ⟨fun h ↦ (interior_connected X _ t lo hi).1.mp h ⟨isClosed_singleton,op⟩,
    (interior_connected X _ t lo hi).1.mpr (fun c ↦ nf c.2),fun pc ↦ ?_⟩
  obtain ⟨b,ne,j⟩ := (interior_paths X _ t lo hi).1.mp pc; exact ne (no_paths j).symm

-- Moving the label along a base path supplies an actual detour in the cone over an interval.
example (a t : unitInterval) (lo : 0 < t) (hi : t < 1) :
    IsPathConnected off(pt(TopCat.of unitInterval,a,t)) := by
  obtain ⟨b,ne⟩ := exists_ne a
  exact (interior_paths (TopCat.of unitInterval) a t lo hi).1.mpr ⟨b,ne,⟨⟨⟨Icc.convexComb a b,Icc.continuous_convexComb ..⟩,Icc.convexComb_zero ..,Icc.convexComb_one ..⟩⟩⟩

-- The nontrivial-base hypothesis in tip recognition matters: the apex of the interval
-- cone on one label is another non-cut point, not a base tip.
example : let X := TopCat.of Unit
    IsPathConnected off(ap(X)) ∧ ap(X) ∉ range (TopCat.coneBase X) := by
  let X := TopCat.of Unit; refine ⟨(apex_deletion X).2.1.mpr inferInstance,?_⟩
  rintro ⟨a,e⟩; have eq := congrArg (TopCat.coneHeight X) e
  exact TopCat.zero_ne_one_I ((TopCat.coneHeight_coneBase_apply X a).symm.trans
    (eq.trans (TopCat.coneHeight_conePoint_apply X)))

-- An open singleton need not be a cut label without T₁: True is open but not closed
-- in the Sierpiński space, and the punctured cone remains connected.
example (t : unitInterval) (lo : 0 < t) (hi : t < 1) :
    IsOpen ({True} : Set Prop) ∧ IsConnected off(pt(TopCat.of Prop,True,t)) := by
  refine ⟨isOpen_singleton_true,(interior_connected (TopCat.of Prop) True t lo hi).1.mpr ?_⟩
  intro c
  have hF : False ∈ ({True}ᶜ : Set Prop) := by simp
  have hm := c.1.isOpen_compl.mem_nhds hF
  rw [nhds_false,Filter.mem_top] at hm
  have bad : True ∈ ({True}ᶜ : Set Prop) := hm ▸ mem_univ True
  exact bad rfl

-- The unmarked assertion gives the actual base map on tip representatives.
universe u
example {X Y : TopCat.{u}} [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace Y]
    [Nontrivial X] [Nontrivial Y] (H : TopCat.cone X ≃ₜ TopCat.cone Y) :
    ∃! e : X ≃ₜ Y, ∀ a, H (TopCat.coneBase X a) = TopCat.coneBase Y (e a) :=
  (recover_base X Y (fun _ _ ↦ no_paths) (fun _ _ ↦ no_paths)).1 H

end ConePunctureTest
