/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.PerfectRightOrderableGroup
import MathlibExt.GroupTheory.Permutation.Order

/-!
# A perfect interval group with dense orbits

Replace each point in a perfect right-ordered group by a rational fiber. Conjugating the
regular action by a change of coordinates in just one fiber supplies translations and
contractions there without losing perfectness. Transport the resulting action by Cantor's
isomorphism theorem.
-/

open Equiv Set MetaMathlibExt
open MathlibExt.GroupTheory.PerfectRightOrderableGroupKourovka2Problem71Wanted

noncomputable section

namespace OrderedSwitch

/-- The rational interval used for local actions. -/
public abbrev Segment := Ioo (-1 : ℚ) 1

variable {H : Type} [Group H]

private def regular (H : Type) [Group H] : H →* Perm (H ×ₗ ℚ) where
  toFun g := (ofLex.trans ((Equiv.mulRight g⁻¹).prodCongr (Equiv.refl ℚ))).trans toLex
  map_one' := Perm.ext fun x ↦ by
    change toLex ((ofLex x).1 * (1 : H)⁻¹, (ofLex x).2) = x
    simp
  map_mul' g h := Perm.ext fun x ↦ by
    change toLex ((ofLex x).1 * (g * h)⁻¹, (ofLex x).2) =
      toLex ((ofLex x).1 * h⁻¹ * g⁻¹, (ofLex x).2)
    rw [mul_inv_rev, mul_assoc]

private def fiber (H : Type) [Group H] (u : Perm ℚ) : Perm (H ×ₗ ℚ) := by
  classical
  let f (i : H) := if i = 1 then u else 1
  exact ⟨fun x ↦ toLex ((ofLex x).1, f (ofLex x).1 (ofLex x).2),
    fun x ↦ toLex ((ofLex x).1, (f (ofLex x).1).symm (ofLex x).2),
    by intro x; simp, by intro x; simp⟩

private def twist (H : Type) [Group H] (u : Perm ℚ) : H →* Perm (H ×ₗ ℚ) :=
  (MulAut.conj (fiber H u)).toMonoidHom.comp (regular H)

private lemma twist_action (u : Perm ℚ) (g : H) (hg : g ≠ 1) (t : ℚ) :
    (twist H u g * regular H g⁻¹) (toLex (1, t)) = toLex (1, u t) := by
  classical
  simp [twist, MulAut.conj_apply, Perm.mul_apply, Perm.inv_def, regular, fiber, hg]
  rfl

private lemma perfect_sup {A B : Subgroup H} (ha : Group.IsPerfect A) (hb : Group.IsPerfect B) :
    Group.IsPerfect ↥(A ⊔ B) := by
  apply Subgroup.isPerfect_iff.mpr
  refine le_antisymm (Subgroup.commutator_le_of_le le_rfl le_rfl) (sup_le ?_ ?_)
  · exact (Subgroup.isPerfect_iff.mp ha).symm.le.trans
      (Subgroup.commutator_mono le_sup_left le_sup_left)
  · exact (Subgroup.isPerfect_iff.mp hb).symm.le.trans
      (Subgroup.commutator_mono le_sup_right le_sup_right)

private def halve : Perm ℚ :=
  ⟨fun t ↦ t / 2, fun t ↦ t * 2, by intro; ring, by intro; ring⟩

private def enlarged (H : Type) [Group H] : Subgroup (Perm (H ×ₗ ℚ)) :=
  (regular H).range ⊔ (twist H (Equiv.addRight 1)).range ⊔ (twist H halve).range

private lemma enlarged_inc [LinearOrder H] (ho : ∀ a b c : H, a ≤ b → a * c ≤ b * c) :
    enlarged H ≤ orderAutSubgroup _ := by
  have inc {p : Perm (H ×ₗ ℚ)} (hp : StrictMono p) : p ∈ orderAutSubgroup _ :=
    fun _ _ ↦ hp.lt_iff_lt.symm
  have hr : (regular H).range ≤ orderAutSubgroup _ := by
    rintro _ ⟨g, rfl⟩
    apply inc
    intro x y h
    apply Prod.Lex.lt_iff.mpr
    rcases Prod.Lex.lt_iff.mp h with h | ⟨e, h⟩
    · exact .inl ((ho _ _ _ h.le).lt_of_ne (fun e ↦ h.ne (mul_right_cancel e)))
    · exact .inr ⟨congrArg (· * g⁻¹) e, h⟩
  have ht (u : Perm ℚ) (hu : StrictMono u) : (twist H u).range ≤ orderAutSubgroup _ := by
    classical
    have hf : fiber H u ∈ orderAutSubgroup (H ×ₗ ℚ) := by
      apply inc
      intro x y h
      apply Prod.Lex.lt_iff.mpr
      rcases Prod.Lex.lt_iff.mp h with h | ⟨e, h⟩
      · exact .inl h
      · refine .inr ⟨e, ?_⟩
        simp only [fiber, coe_fn_mk, ofLex_toLex, e]
        split
        · exact hu h
        · exact h
    rintro _ ⟨g, rfl⟩
    exact (orderAutSubgroup _).mul_mem ((orderAutSubgroup _).mul_mem hf (hr ⟨g, rfl⟩))
      ((orderAutSubgroup _).inv_mem hf)
  exact sup_le (sup_le hr (ht _ (fun _ _ h ↦ add_lt_add_left h _)))
    (ht _ (fun _ _ h ↦ div_lt_div_of_pos_right h (by decide : (0 : ℚ) < 2)))

private lemma fiber_dense [Nontrivial H] (t a b : ℚ) (hab : a < b) :
    ∃ p ∈ enlarged H, ∃ z ∈ Ioo a b, p (toLex (1, t)) = toLex (1, z) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : H)
  have hr : (regular H).range ≤ enlarged H := le_sup_left.trans le_sup_left
  let s := twist H (Equiv.addRight 1) g * regular H g⁻¹
  let d := twist H halve g * regular H g⁻¹
  have hs : s ∈ enlarged H := (enlarged H).mul_mem
    ((show (twist H (Equiv.addRight 1)).range ≤ enlarged H from le_sup_right.trans le_sup_left)
      ⟨g, rfl⟩) (hr ⟨g⁻¹, rfl⟩)
  have hd : d ∈ enlarged H := (enlarged H).mul_mem
    ((show (twist H halve).range ≤ enlarged H from le_sup_right) ⟨g, rfl⟩) (hr ⟨g⁻¹, rfl⟩)
  have step (x : ℚ) : s (toLex (1, x)) = toLex (1, x + 1) := twist_action _ g hg x
  have shift (m : ℤ) : (s ^ m) (toLex (1, t)) = toLex (1, t + m) := by
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add, zpow_one, ← Commute.eq (Commute.self_zpow s _),
        Perm.mul_apply, ih, step]; simp [add_assoc]
    | pred i ih =>
      apply s.injective
      rw [← Perm.mul_apply, show s * s ^ (-(i : ℤ) - 1) = s ^ (-(i : ℤ)) by
        have h := zpow_add s 1 (-(i : ℤ) - 1)
        rw [show 1 + (-(i : ℤ) - 1) = -i by omega, zpow_one] at h
        exact h.symm, ih, step]
      push_cast
      congr 2
      ring
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hab) (by norm_num : (1 / 2 : ℚ) < 1)
  let δ := (1 / 2 : ℚ) ^ n
  have hδ : 0 < δ := pow_pos (by norm_num) _
  let m := ⌊a / δ - t⌋ + 1
  refine ⟨d ^ n * s ^ m, (enlarged H).mul_mem ((enlarged H).pow_mem hd _)
    ((enlarged H).zpow_mem hs _), (t + m) * δ, ⟨?_, ?_⟩, ?_⟩
  · apply (div_lt_iff₀ hδ).mp
    dsimp [m]
    push_cast
    linarith [Int.lt_floor_add_one (a / δ - t)]
  · have hm : t + m ≤ a / δ + 1 := by
      dsimp [m]
      push_cast
      linarith [Int.floor_le (a / δ - t)]
    have h := mul_le_mul_of_nonneg_right hm hδ.le
    rw [add_mul (a / δ), div_mul_cancel₀ _ hδ.ne', one_mul] at h
    exact h.trans_lt (by change δ < b - a at hn; linarith)
  · have scale (k : ℕ) (x : ℚ) : (d ^ k) (toLex (1, x)) = toLex (1, x * (1 / 2) ^ k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ih, show ∀ y : ℚ, d (toLex (1, y)) =
          toLex (1, y / 2) from twist_action halve g hg, pow_succ, ← mul_assoc]
        simp [div_eq_mul_inv]
    rw [Perm.mul_apply, shift, scale]

private lemma dense [LinearOrder H] [Nontrivial H] (x a b : H ×ₗ ℚ) (hab : a < b) :
    ∃ p ∈ enlarged H, p x ∈ Ioo a b := by
  let i := (ofLex x).1
  let j := (ofLex a).1
  have hit : ∃ c : ℚ, (ofLex a).2 < c ∧ ∀ z ∈ Ioo (ofLex a).2 c, toLex (j, z) ∈ Ioo a b := by
    rcases Prod.Lex.lt_iff.mp hab with h | ⟨e, h⟩
    · exact ⟨_, lt_add_one _, fun _ hz ↦
        ⟨Prod.Lex.lt_iff.mpr (.inr ⟨rfl, hz.1⟩), Prod.Lex.lt_iff.mpr (.inl h)⟩⟩
    · exact ⟨_, h, fun _ hz ↦ ⟨Prod.Lex.lt_iff.mpr (.inr ⟨rfl, hz.1⟩),
        Prod.Lex.lt_iff.mpr (.inr ⟨e, hz.2⟩)⟩⟩
  obtain ⟨c, hc, h⟩ := hit
  obtain ⟨p, hp, z, hz, he⟩ := fiber_dense (H := H) (ofLex x).2 _ _ hc
  have hr : (regular H).range ≤ enlarged H := le_sup_left.trans le_sup_left
  refine ⟨regular H j⁻¹ * (p * regular H i), (enlarged H).mul_mem (hr ⟨_, rfl⟩)
    ((enlarged H).mul_mem hp (hr ⟨_, rfl⟩)), ?_⟩
  rw [Perm.mul_apply, Perm.mul_apply, show regular H i x = toLex (1, (ofLex x).2) by
    change toLex (i * i⁻¹, (ofLex x).2) = _; rw [mul_inv_cancel], he]
  change toLex (1 * (j⁻¹)⁻¹, z) ∈ _
  simpa using h z hz

/-- A finitely generated perfect group of increasing permutations of the open rational
interval `(-1,1)` in which each orbit meets every nonempty open subinterval. -/
public theorem exists_intervalGroup : ∃ L : Subgroup (Perm Segment), Group.FG L ∧
    Group.IsPerfect L ∧ (∀ p ∈ L, StrictMono p) ∧
    ∀ x a b : Segment, a < b → ∃ p ∈ L, p x ∈ Ioo a b := by
  obtain ⟨H, _, hH, fg, ⟨o, ho⟩, perf⟩ := perfectRightOrderableGroupExists_holds
  have : Group.IsPerfect H := ⟨perf⟩
  have : Countable H := by
    obtain ⟨α, _, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp fg
    have h : Function.Surjective (FreeGroup.mk : List (α × Bool) → FreeGroup α) := by
      rintro ⟨l⟩
      exact ⟨l, rfl⟩
    exact (hf.comp h).countable
  have : Nonempty Segment := ⟨⟨0, by constructor <;> norm_num⟩⟩
  have : Countable (H ×ₗ ℚ) := (toLex : H × ℚ ≃ _).surjective.countable
  obtain ⟨e⟩ := Order.iso_of_countable_dense (H ×ₗ ℚ) Segment
  let f := e.toEquiv.permCongrHom.toMonoidHom
  have : Group.IsPerfect (enlarged H) := perfect_sup
    (perfect_sup (Group.IsPerfect.range _) (Group.IsPerfect.range _)) (Group.IsPerfect.range _)
  have fin (u : H →* Perm (H ×ₗ ℚ)) : u.range.FG :=
    (Group.fg_iff_subgroup_fg _).mp inferInstance
  have : Group.FG (enlarged H) := (Group.fg_iff_subgroup_fg _).mpr
    (((fin _).sup (fin _)).sup (fin _))
  refine ⟨(enlarged H).map f, ?_, Group.IsPerfect.map f, ?_, ?_⟩
  · have he : (f.comp (enlarged H).subtype).range = (enlarged H).map f := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
    rw [← he]
    infer_instance
  · rintro _ ⟨p, hp, rfl⟩
    have m : StrictMono p := fun _ _ h ↦ (enlarged_inc ho hp _ _).mp h
    exact e.strictMono.comp (m.comp e.symm.strictMono)
  · intro x a b h
    obtain ⟨p, hp, h₁, h₂⟩ := dense (e.symm x) _ _ (e.symm.strictMono h)
    refine ⟨f p, ⟨p, hp, rfl⟩, ?_⟩
    change e (p (e.symm x)) ∈ Ioo a b
    simpa using And.intro (e.strictMono h₁) (e.strictMono h₂)

end OrderedSwitch
