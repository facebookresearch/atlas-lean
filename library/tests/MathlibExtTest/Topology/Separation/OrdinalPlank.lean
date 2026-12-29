/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Separation.OrdinalPlank
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic

open Set Function Ordinal Cardinal Order Topology OrdinalPlank
open scoped Ordinal Cardinal

namespace OrdinalPlankTest

private noncomputable def firstLimit : Ordinal.{0} := ω
private noncomputable def firstUncountable : Ordinal.{0} := ω₁
local notation "o₀" => firstLimit
local notation "o₁" => firstUncountable
local notation "H(" a "," b ")" => Set.ofPred (fun p : carrier a b ↦ Prod.snd (Subtype.val p) = b)
local notation "V(" a "," b ")" => Set.ofPred (fun p : carrier a b ↦ Prod.fst (Subtype.val p) = a)

-- The genuine classical plank, not two unrelated copies of the same ordinal space.
example : IsClosed H(o₀,o₁) ∧ IsClosed V(o₀,o₁) ∧ Disjoint H(o₀,o₁) V(o₀,o₁) ∧
    ¬ SeparatedNhds H(o₀,o₁) V(o₀,o₁) ∧ ¬ NormalSpace (carrier o₀ o₁) := by
  unfold firstLimit firstUncountable; obtain ⟨ch, cv, d⟩ := edges o₀ o₁
  refine ⟨ch, cv, d, ?_, ?_⟩
  · rw [open_separation isSuccLimit_omega0 (isSuccLimit_omega 1), cof_omega0, cof_omega_one]
    exact aleph0_lt_aleph_one.ne
  · rw [normality isSuccLimit_omega0 (isSuccLimit_omega 1), cof_omega_one]
    exact fun h ↦ aleph0_lt_aleph_one.ne' h.2

-- Choose disjoint neighborhoods in the deleted omega-one square. They nevertheless
-- have common closure points above *any* two prescribed proper coordinate bounds.
example : (∃ U W : Set (carrier o₁ o₁), IsOpen U ∧ IsOpen W ∧ H(o₁,o₁) ⊆ U ∧
    V(o₁,o₁) ⊆ W ∧ Disjoint U W ∧ ∀ c < o₁, ∀ d < o₁,
      ∃ z : carrier o₁ o₁, z.val.1 ∈ Ioo c o₁ ∧ z.val.2 ∈ Ioo d o₁ ∧ z ∈ closure U ∩ closure W) ∧
    ¬ NormalSpace (carrier o₁ o₁) := by
  have lim : IsSuccLimit o₁ := isSuccLimit_omega 1
  obtain ⟨U, W, ou, ow, hu, hw, d⟩ := (open_separation (a := o₁) lim lim).mpr rfl
  have big : ℵ₀ < (o₁).cof := by change ℵ₀ < (ω₁ : Ordinal).cof; rw [cof_omega_one]; exact aleph0_lt_aleph_one
  refine ⟨⟨U,W,ou,ow,hu,hw,d,fun c hc k hk ↦ ?_⟩,fun n ↦ big.ne' ((normality lim lim).mp n).1⟩
  exact common_adherence big big ou ow hu hw hc hk

-- The rectangle with endpoints omega-one times omega and omega has a genuinely
-- uncountable first side, yet both sides admit countable cofinal sets.
example : let a := o₁ * o₀
    ℵ₀ < a.card ∧ NormalSpace (carrier a o₀) ∧ SigmaCompactSpace (carrier a o₀) ∧
      ∃ U W : Set (carrier a o₀), IsOpen U ∧ IsOpen W ∧ H(a,o₀) ⊆ U ∧ V(a,o₀) ⊆ W ∧
        Disjoint (closure U) (closure W) := by
  have pos : 0 < o₁ := (isSuccLimit_omega 1).pos
  have lim := isSuccLimit_mul_right pos isSuccLimit_omega0
  have co : (o₁ * o₀).cof = ℵ₀ := (cof_mul pos.ne' isSuccLimit_omega0.isSuccPrelimit).trans cof_omega0
  have size := Ordinal.card_le_card (Ordinal.le_mul_left o₁ omega0_pos)
  refine ⟨?_, (normality lim isSuccLimit_omega0).mpr ⟨co, cof_omega0⟩,
    (covering lim isSuccLimit_omega0).2.mpr ⟨co, cof_omega0⟩,
    (closed_separation lim isSuccLimit_omega0).mpr ⟨co, cof_omega0⟩⟩
  exact (show ℵ₀ < firstUncountable.card by simp [firstUncountable]).trans_le size

-- Omitting the nonzero-limit assumption from the edge test would be wrong. A
-- successor-endpoint fiber is clopen and separates the two edges even with unequal
-- cofinalities. Its complement and itself also have disjoint relative closures.
example : let a := succ o₀
    a.cof ≠ (o₁).cof ∧ ∃ U W : Set (carrier a o₁), IsClopen U ∧ IsClopen W ∧
      H(a,o₁) ⊆ U ∧ V(a,o₁) ⊆ W ∧ Disjoint (closure U) (closure W) := by
  let a := succ o₀; let W := V(a,o₁)
  have cw : IsClopen W := ⟨(edges a o₁).2.1, (SuccOrder.isOpen_singleton_of_not_isSuccLimit
    (not_isSuccLimit_succ o₀)).preimage (continuous_fst.comp continuous_subtype_val)⟩
  refine ⟨?_,
    Wᶜ, W, cw.compl, cw, ?_, Subset.rfl, ?_⟩
  · change (o₀ + 1).cof ≠ (ω₁ : Ordinal.{0}).cof; rw [cof_add_one, cof_omega_one]
    exact (one_lt_aleph0.trans aleph0_lt_aleph_one).ne
  · intro p hp hv; exact disjoint_left.mp (edges a o₁).2.2 hp hv
  · rw [cw.isOpen.isClosed_compl.closure_eq, cw.isClosed.closure_eq]; exact disjoint_compl_left

-- Neither of the two nonnormal examples acquires either countable-cover property.
example : ¬ LindelofSpace (carrier o₀ o₁) ∧ ¬ SigmaCompactSpace (carrier o₁ o₁) := by
  have big : ℵ₀ < firstUncountable.cof := by simp [firstUncountable]
  exact ⟨fun h ↦ big.ne' (((covering isSuccLimit_omega0 (isSuccLimit_omega 1)).1.mp h).2),
    fun h ↦ big.ne' (((covering (isSuccLimit_omega 1) (isSuccLimit_omega 1)).2.mp h).1)⟩

end OrdinalPlankTest
