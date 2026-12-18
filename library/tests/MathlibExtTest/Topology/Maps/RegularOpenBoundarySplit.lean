/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Maps.RegularOpenBoundarySplit
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic

open Set Function Topology TopologicalSpace RegularOpenMap

namespace RegularOpenMapTest

local notation "RO(" X ")" => Heyting.Regular (Opens X)
local notation "carrier(" U ")" => SetLike.coe (Heyting.Regular.val U)

private lemma reg {X : Type*} [TopologicalSpace X] (U : Opens X) :
    carrier(Heyting.Regular.toRegular U) = interior (closure (U : Set X)) := by
  change ((Uᶜᶜ : Opens X) : Set X) = _
  rw [Opens.coe_compl_eq_interior_compl,Opens.coe_compl_eq_interior_compl,
    ← closure_eq_compl_interior_compl]

-- In particular, regular Hausdorff sources have the required nonempty regular opens.
-- The test below in fact needs only regularity, not Hausdorffness.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X]
    (f : C(X, Y)) (hc : IsClosedMap f) (hs : Surjective f) :
    (∀ F : Set X, F ≠ univ → IsClosed F → f '' F ≠ univ) ↔ Surjective (pull f) := by
  apply recognize f hc hs; rintro U hU ⟨x,hx⟩
  obtain ⟨F,nh,cl,sub⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hx)
  obtain ⟨W,hW,op,mem⟩ := mem_nhds_iff.mp nh
  let O : Opens X := ⟨W,op⟩; refine ⟨Heyting.Regular.toRegular O,?_,?_⟩ <;> rw [reg]
  · exact ⟨x,op.subset_interior_closure mem⟩
  · exact interior_subset.trans ((closure_minimal hW cl).trans sub)

-- The two sheets of the positive-ray split really include two different lifts of zero.
-- One of them belongs to the regularized, but not to the ordinary, inverse image.
private def positive : RO(ℝ) := Heyting.Regular.toRegular (⟨Ioi 0,isOpen_Ioi⟩ : Opens ℝ)
private lemma pos_eq : carrier(positive) = Ioi (0 : ℝ) := by
  rw [positive,reg]; change interior (closure (Ioi (0 : ℝ))) = _; rw [closure_Ioi,interior_Ici]

local notation "D" => Sum (closure carrier(positive)) (Set.compl carrier(positive))
local notation "p" => (Sum.elim Subtype.val Subtype.val : D → ℝ)

example : Continuous p ∧ IsClosedMap p ∧ Surjective p ∧
    (∀ F : Set D, F ≠ univ → IsClosed F → p '' F ≠ univ) ∧
    (∀ y, ((p ⁻¹' {y}).encard = 2 ↔ y = 0)) ∧
    ∃ x : D, p x = 0 ∧ x ∉ p ⁻¹' Ioi 0 ∧ x ∈ interior (closure (p ⁻¹' Ioi 0)) := by
  obtain ⟨cf,hc,h,irr,cards,pullback⟩ := boundary_split positive
  have fr : frontier carrier(positive) = {0} := by rw [pos_eq,frontier_Ioi]
  refine ⟨cf,hc,h,irr,fun y ↦ ?_,?_⟩
  · have many : (∃ a b : D, a ≠ b ∧ p a = y ∧ p b = y) ↔ y = 0 := (cards y).2.trans
      (show y ∈ frontier carrier(positive) ↔ y = 0 by rw [fr]; rfl)
    have low : 1 < (p ⁻¹' {y}).encard ↔ y = 0 := by
      rw [one_lt_encard_iff,← many]; constructor
      · rintro ⟨a,b,ha,hb,n⟩; exact ⟨a,b,n,ha,hb⟩
      · rintro ⟨a,b,n,ha,hb⟩; exact ⟨a,b,ha,hb,n⟩
    refine ⟨fun e ↦ low.mp (by rw [e]; decide),fun e ↦ (cards y).1.antisymm ?_⟩
    exact ENat.natCast_add_one_le_iff.mpr (low.mpr e)
  · have z : (0 : ℝ) ∈ closure carrier(positive) := by rw [pos_eq,closure_Ioi]; exact le_rfl
    refine ⟨Sum.inl ⟨0,z⟩,rfl,lt_irrefl _,?_⟩
    have eq : interior (closure (p ⁻¹' Ioi 0)) = range (Sum.inl : closure carrier(positive) → D) := by
      calc _ = interior (closure (p ⁻¹' carrier(positive))) := congrArg (fun G : Set ℝ ↦ interior (closure (p ⁻¹' G))) pos_eq.symm
           _ = _ := pullback
    rw [eq]; exact mem_range_self _

-- On the Sierpiński space regularization forgets the distinction between {True} and univ.
-- Its constant map onto a point is reducible but its specified regularized pullback is
-- an order isomorphism. The regular-open π-base hypothesis cannot simply be omitted.
private lemma prop_reg (V : RO(Prop)) : V = ⊥ ∨ V = ⊤ := by
  have eq := reg (V : Opens Prop); rw [Heyting.Regular.toRegular_coe] at eq
  rcases (carrier(V)).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · left; apply Heyting.Regular.coe_injective; exact Opens.ext he
  right; have has : True ∈ carrier(V) := by
    by_cases x0 : x
    · exact (propext (iff_true_intro x0)) ▸ hx
    · have hf : False ∈ carrier(V) := (propext (iff_false_intro x0)) ▸ hx
      have h := V.val.isOpen.mem_nhds hf; rw [nhds_false,Filter.mem_top] at h; exact h ▸ mem_univ True
  have cl : closure carrier(V) = univ := eq_univ_of_forall fun q ↦ by
    by_cases hq : q
    · have h : q = True := propext (iff_true_intro hq); exact h ▸ subset_closure has
    · have h : q = False := propext (iff_false_intro hq); rw [h,mem_closure_iff_nhds]
      intro W hw; rw [nhds_false,Filter.mem_top] at hw; exact ⟨True,hw ▸ mem_univ True,has⟩
  rw [cl,interior_univ] at eq; apply Heyting.Regular.coe_injective; exact Opens.ext eq

example : let f : C(Prop, Unit) := ContinuousMap.const _ ()
    IsClosedMap f ∧ Surjective f ∧ (∃ F : Set Prop, F ≠ univ ∧ IsClosed F ∧ f '' F = univ) ∧
      ∃ e : RO(Unit) ≃o RO(Prop), ∀ U, e U = pull f U := by
  classical
  let f : C(Prop, Unit) := ContinuousMap.const _ ()
  have isbot : pull f ⊥ = ⊥ := by
    apply Heyting.Regular.coe_injective; apply Opens.ext
    change carrier(Heyting.Regular.toRegular (⟨∅,isOpen_empty⟩ : Opens Prop)) = ∅
    rw [reg]; exact (show interior (closure (∅ : Set Prop)) = ∅ by simp)
  have istop : pull f ⊤ = ⊤ := by
    apply Heyting.Regular.coe_injective; apply Opens.ext
    change carrier(Heyting.Regular.toRegular (⟨univ,isOpen_univ⟩ : Opens Prop)) = univ
    rw [reg]; exact (show interior (closure (univ : Set Prop)) = univ by simp)
  have casesU (V : RO(Unit)) : V = ⊥ ∨ V = ⊤ := by
    rcases (carrier(V)).eq_empty_or_nonempty with h | ⟨u,hu⟩
    · left; apply Heyting.Regular.coe_injective; exact Opens.ext h
    · right; apply Heyting.Regular.coe_injective; exact Opens.ext (eq_univ_of_forall fun _ ↦ hu)
  have sur : Surjective (pull f) := fun V ↦ (prop_reg V).elim (fun h ↦ ⟨⊥,isbot.trans h.symm⟩)
    (fun h ↦ ⟨⊤,istop.trans h.symm⟩)
  have reflect {V W : RO(Unit)} : pull f V ≤ pull f W ↔ V ≤ W := by
    rcases casesU V with rfl | rfl
    · rw [isbot]; exact iff_of_true bot_le bot_le
    rcases casesU W with rfl | rfl
    · rw [isbot,istop]; apply iff_of_false
      · intro h; exact h (show True ∈ carrier((⊤ : RO(Prop))) from trivial)
      · intro h; exact h (show () ∈ carrier((⊤ : RO(Unit))) from trivial)
    · exact iff_of_true le_rfl le_rfl
  have inj : Injective (pull f) := fun _ _ h ↦ le_antisymm (reflect.mp h.le) (reflect.mp h.ge)
  refine ⟨fun _ _ ↦ isClosed_discrete _,fun _ ↦ ⟨True,rfl⟩,?_,⟨⟨Equiv.ofBijective _ ⟨inj,sur⟩,reflect⟩,fun _ ↦ rfl⟩⟩
  exact ⟨{True}ᶜ,by simp,isOpen_singleton_true.isClosed_compl,eq_univ_of_forall fun _ ↦
    ⟨False,by simp,rfl⟩⟩

-- Both directions of the correspondence are marked on the actual half-line split.
example : ∃ f : C(D, ℝ), (∀ x, f x = p x) ∧ ∃ e : RO(ℝ) ≃o RO(D),
    carrier(e positive) = range (Sum.inl : closure carrier(positive) → D) ∧
      kernImage f carrier(e positive) = Ioi 0 := by
  obtain ⟨cf,hc,hs,hi,_,he⟩ := boundary_split positive
  let f : C(D, ℝ) := ⟨p,cf⟩
  obtain ⟨e,fwd,bwd⟩ := correspondence f hc hs hi
  refine ⟨f,fun _ ↦ rfl,e,?_,?_⟩
  · rw [fwd]; change carrier(Heyting.Regular.toRegular _) = _
    exact (reg _).trans he
  · rw [← bwd,e.symm_apply_apply,pos_eq]

-- Irreducibility in the two-point test is essential even for a one-point target.
example : let f : Bool → Unit := fun _ ↦ ()
    Continuous f ∧ IsClosedMap f ∧ Surjective f ∧ (∀ y, (f ⁻¹' {y}).encard ≤ 2) ∧
      ¬ IsHomeomorph f := by
  exact ⟨continuous_const,fun _ _ ↦ isClosed_discrete _,fun _ ↦ ⟨false,rfl⟩,
    fun y ↦ (encard_le_card ..).trans_eq (by simp),fun h ↦ (by
      have e : false = true := h.injective rfl
      cases e)⟩

end RegularOpenMapTest
