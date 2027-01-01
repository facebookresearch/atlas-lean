/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SmallCriticalExponent.Lift
import Mathlib.Order.Zorn

/-!
# Descent along strict superlevels

An extension at every positive threshold suffices: a chain of extensions glues on the
strict superlevel at the infimum, even if there are infinitely many critical levels.
-/

open Set Filter Topology

namespace MathlibExt.LocalIncrement

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

private structure Layer (a : X → G) (F : X → ℝ) where
  level : ℝ
  nonneg : 0 ≤ level
  inc : X → X → FreeGroup G
  valid : LiftOn a inc {x | level < F x}

variable {a : X → G} {F : X → ℝ}

private instance instPreorderLayer : Preorder (Layer a F) where
  le u v := v.level ≤ u.level ∧ ∀ x, u.level < F x → v.inc x = u.inc x
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ huv hvw := ⟨hvw.1.trans huv.1,
    fun x hx => (hvw.2 x (huv.1.trans_lt hx)).trans (huv.2 x hx)⟩

private theorem chain_bound (hF : Continuous F) (hInv : ∀ (g : G) x, F (g • x) = F x)
    (C : Set (Layer a F))
    (hc : IsChain (· ≤ ·) C) (hne : C.Nonempty) : BddAbove C := by
  classical
  let L := Layer.level '' C
  have hn : L.Nonempty := hne.image _
  have h0 : 0 ∈ lowerBounds L := by
    rintro _ ⟨v, _, rfl⟩
    exact v.nonneg
  let c := sInf L
  have hle (v : Layer a F) (hv : v ∈ C) : c ≤ v.level :=
    csInf_le ⟨0, h0⟩ (mem_image_of_mem _ hv)
  have ex (x) (hx : c < F x) : ∃ v ∈ C, v.level < F x := by
    obtain ⟨_, ⟨v, hv, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hn hx
    exact ⟨v, hv, ht⟩
  let d (x) := if h : c < F x then (ex x h).choose.inc x else fun _ => 1
  have eq (v) (hv : v ∈ C) (x) (hx : v.level < F x) : d x = v.inc x := by
    have he := hle v hv |>.trans_lt hx
    obtain ⟨hw, hwx⟩ := (ex x he).choose_spec
    obtain ⟨z, _, hz, hz'⟩ := hc.directedOn _ hw _ hv
    rw [show d x = (ex x he).choose.inc x from dite_eq_left he]
    exact (hz.2 x hwx).symm.trans (hz'.2 x hx)
  have valid : LiftOn a d {x | c < F x} := by
    constructor
    · intro x hx
      obtain ⟨v, hv, hxv⟩ := ex x hx
      obtain ⟨b, hb⟩ := v.valid.localOn x hxv
      refine ⟨b, ?_⟩
      filter_upwards [hb, hF.continuousAt.eventually (lt_mem_nhds hxv)] with y hy hyv
      unfold RealizesAt
      rw [eq v hv y hyv]
      exact hy
    · intro x hx
      obtain ⟨v, hv, hxv⟩ := ex x hx
      rw [eq v hv x hxv]
      exact v.valid.projects _ hxv
    · intro g x hx
      obtain ⟨v, hv, hxv⟩ := ex x hx
      have hg : v.level < F (g • x) := by rwa [hInv]
      rw [eq v hv x hxv, eq v hv _ hg]
      exact v.valid.invariant g x hxv
  exact ⟨⟨c, le_csInf hn h0, d, valid⟩, fun v hv => ⟨hle v hv, eq v hv⟩⟩

/-- Lifts that extend across every positive level of a bounded positive invariant function
extend over the entire space. -/
public theorem exists_lift_of_descent (hF : Continuous F) (hp : ∀ x, 0 < F x)
    (hInv : ∀ (g : G) x, F (g • x) = F x) (hbound : ∃ M, 0 ≤ M ∧ ∀ x, F x ≤ M)
    (step : ∀ c : ℝ, 0 < c → ∀ d, LiftOn a d {x | c < F x} →
      ∃ r : ℝ, 0 ≤ r ∧ r < c ∧ ∃ e, LiftOn a e {x | r < F x} ∧
        ∀ x, c < F x → e x = d x) : ∃ d, LiftOn a d univ := by
  obtain ⟨M, hM, hm⟩ := hbound
  have empty : {x | M < F x} = ∅ := eq_empty_of_forall_notMem fun x => not_lt.mpr (hm x)
  have : Nonempty (Layer a F) := ⟨⟨M, hM, fun _ _ => 1, by
    rw [empty]
    constructor <;> simp [LocalOn]⟩⟩
  obtain ⟨v, hv⟩ := zorn_le_nonempty (α := Layer a F) (chain_bound hF hInv)
  rcases v.nonneg.eq_or_lt with he | hpos
  · exact ⟨v.inc, v.valid.mono fun x _ => he ▸ hp x⟩
  obtain ⟨r, hr, hlt, e, he, eq⟩ := step _ hpos _ v.valid
  have h := hv (b := ⟨r, hr, e, he⟩) ⟨hlt.le, eq⟩
  exact (hlt.not_ge h.1).elim

end MathlibExt.LocalIncrement
