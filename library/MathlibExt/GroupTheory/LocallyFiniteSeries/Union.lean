/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupClassesShared
public import MathlibExt.GroupTheory.LocallyFiniteSeries.IntegerSeries
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The union of the marked extensions

Membership at any fixed level is reflected by all transition maps, so it descends to
the direct limit. For simplicity of a factor, represent two elements at one stage:
there one nonidentity class normally generates the other.
-/

namespace LocallyFiniteSeries

open MathlibExt.GroupTheory.GroupClassesShared (IsLocallyFinite)

private structure Tower where
  obj : ℕ → Stage
  arrow : ∀ n, (obj n).carrier →* (obj (n + 1)).carrier
  start : (obj 0).level 0 ≠ ⊥
  proper : (obj 1).level 0 ≠ ⊤
  reflect : ∀ n k x, arrow n x ∈ (obj (n + 1)).level k ↔ x ∈ (obj n).level k
  kill : ∀ n (D : Type) [Group D] (g : (obj (n + 1)).carrier →* D) (x : (obj n).carrier),
    x ≠ 1 → g (arrow n x) = 1 → ∀ y, g (arrow n y) = 1

private theorem exists_tower : Nonempty Tower := by
  obtain ⟨X, hx⟩ := Stage.exists_start
  choose Y f hy hf hg using Stage.extend
  let obj : ℕ → Stage := Nat.rec X (fun _ s ↦ Y s)
  exact ⟨⟨obj, fun n ↦ f (obj n), hx, hy X, fun n ↦ hf (obj n), fun n ↦ hg (obj n)⟩⟩

namespace Tower

variable (T : Tower)

private abbrev E (i : ℕ) := (T.obj i).carrier

private def transition (i j : ℕ) (h : i ≤ j) : T.E i →* T.E j :=
  Nat.leRecOn (motive := fun n ↦ T.E i →* T.E n) h
    (fun {n} g ↦ (T.arrow n).comp g) (MonoidHom.id _)

private theorem transition_self (i) (x : T.E i) : T.transition i i le_rfl x = x := by
  rw [transition, Nat.leRecOn_self]
  rfl

private theorem transition_succ {i j} (h : i ≤ j) (x : T.E i) :
    T.transition i (j + 1) (Nat.le_succ_of_le h) x = T.arrow j (T.transition i j h x) := by
  unfold transition
  rw [Nat.leRecOn_succ h]
  rfl

private instance instSystem : DirectedSystem T.E (T.transition · · ·) where
  map_self {i} := T.transition_self i
  map_map {k j i} hij hjk x := by
    induction hjk with
    | refl => exact T.transition_self _ _
    | @step k h ih => rw [T.transition_succ h, T.transition_succ (hij.trans h), ih]

private theorem mem_transition {i j} (h : i ≤ j) (k : ℤ) (x : T.E i) :
    T.transition i j h x ∈ (T.obj j).level k ↔ x ∈ (T.obj i).level k := by
  induction h with
  | refl => rw [T.transition_self]
  | step h ih => rw [T.transition_succ h, T.reflect, ih]

private abbrev G := DirectLimit T.E T.transition

private def incl (i : ℕ) : T.E i →* T.G where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' x y := (DirectLimit.mul_def i x y).symm

private theorem compat {i j} (h : i ≤ j) (x : T.E i) :
    T.incl j (T.transition i j h x) = T.incl i x := DirectLimit.mk_apply i j x h

private theorem compat_next (i) (x : T.E i) : T.incl (i + 1) (T.arrow i x) = T.incl i x := by
  have he := T.compat (Nat.le_succ i) x
  rwa [T.transition_succ le_rfl, T.transition_self] at he

private theorem pair (x y : T.G) : ∃ i a b, x = T.incl i a ∧ y = T.incl i b :=
  DirectLimit.exists_eq_mk₂ T.transition x y

private def level (k : ℤ) : Subgroup T.G where
  carrier := {z | DirectLimit.lift T.transition (fun i x ↦ x ∈ (T.obj i).level k)
    (fun _ _ h x ↦ propext (T.mem_transition h k x).symm) z}
  one_mem' := by
    rw [← map_one (T.incl 0)]
    exact ((T.obj 0).level k).one_mem
  mul_mem' {x y} := by
    obtain ⟨i, a, b, rfl, rfl⟩ := T.pair x y
    rw [← map_mul]
    exact fun ha hb ↦ ((T.obj i).level k).mul_mem ha hb
  inv_mem' {x} := by
    obtain ⟨i, a, _, rfl, _⟩ := T.pair x 1
    rw [← map_inv]
    exact fun ha ↦ ((T.obj i).level k).inv_mem ha

private theorem mem_level (i) (x : T.E i) (k) :
    T.incl i x ∈ T.level k ↔ x ∈ (T.obj i).level k := Iff.rfl

private theorem locallyFinite : IsLocallyFinite T.G := by
  classical
  intro s
  have cover (t : Finset T.G) : ∃ i, ∀ x ∈ t, x ∈ (T.incl i).range := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert x t _ ih =>
      obtain ⟨i, hx⟩ := ih
      obtain ⟨j, a, _, rfl, _⟩ := T.pair x 1
      obtain ⟨m, hi, hj⟩ := exists_ge_ge i j
      refine ⟨m, fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | ht
      · exact ⟨_, T.compat hj a⟩
      · obtain ⟨b, rfl⟩ := hx y ht
        exact ⟨_, T.compat hi b⟩
  obtain ⟨i, hi⟩ := cover s
  have h : Subgroup.closure (s : Set T.G) ≤ (T.incl i).range :=
    (Subgroup.closure_le _).mpr (fun x hx ↦ hi x hx)
  have : Finite (T.incl i).range := Finite.of_surjective _ (T.incl i).rangeRestrict_surjective
  exact Finite.of_injective _ (Subgroup.inclusion_injective h)

private theorem incl_injective (i) : Function.Injective (T.incl i) := by
  apply DirectLimit.mk_injective T.transition _ i
  intro j k hjk
  refine (MonoidHom.ker_eq_bot_iff _).mp ((Subgroup.eq_bot_iff_forall _).mpr ?_)
  intro x hx
  obtain ⟨l, _, hl⟩ := (T.obj j).series.1
  have hm := (T.mem_transition hjk l x).mp (by
    rw [MonoidHom.mem_ker.mp hx]
    exact ((T.obj k).level l).one_mem)
  rwa [hl, Subgroup.mem_bot] at hm

private theorem intermediate : T.level 0 ≠ ⊥ ∧ T.level 0 ≠ ⊤ := by
  constructor
  · obtain ⟨x, hx, hx'⟩ := IsConcreteLE.exists_of_lt T.start.bot_lt
    intro he
    have hm := (T.mem_level 0 x 0).mpr hx
    rw [he, Subgroup.mem_bot] at hm
    exact hx' (T.incl_injective 0 (hm.trans (map_one _).symm))
  · obtain ⟨x, _, hx⟩ := IsConcreteLE.exists_of_lt T.proper.lt_top
    intro he
    exact hx ((T.mem_level 1 x 0).mp (by rw [he]; trivial))

private theorem simple : IsSimpleGroup T.G := by
  obtain ⟨x, hx, hx'⟩ := IsConcreteLE.exists_of_lt T.intermediate.1.bot_lt
  have : Nontrivial T.G := ⟨x, 1, hx'⟩
  refine ⟨fun N hn ↦ or_iff_not_imp_left.mpr ?_⟩
  intro hN
  obtain ⟨z, hz, hz'⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hN)
  rw [Subgroup.mem_bot] at hz'
  apply (Subgroup.eq_top_iff' _).mpr
  intro y
  obtain ⟨i, a, b, rfl, rfl⟩ := T.pair z y
  have ha : a ≠ 1 := fun h ↦ hz' (by rw [h, map_one])
  let q := QuotientGroup.mk' N
  have hb := T.kill i _ (q.comp (T.incl (i + 1))) a ha (by
    rw [MonoidHom.comp_apply, T.compat_next]
    exact (QuotientGroup.eq_one_iff _).mpr hz) b
  rw [MonoidHom.comp_apply, T.compat_next] at hb
  exact (QuotientGroup.eq_one_iff _).mp hb

private theorem mono : Monotone T.level := by
  intro k l h x hx
  obtain ⟨i, a, _, rfl, _⟩ := T.pair x 1
  exact (T.obj i).series.monotone h ((T.mem_level i a k).mp hx)

private theorem normal (k : ℤ) : ((T.level k).subgroupOf (T.level (k + 1))).Normal := by
  constructor
  rintro ⟨x, hx⟩ hx' ⟨y, hy⟩
  change x ∈ T.level k at hx'
  change y * x * y⁻¹ ∈ T.level k
  obtain ⟨i, a, b, rfl, rfl⟩ := T.pair x y
  rw [← map_inv, ← map_mul, ← map_mul, T.mem_level]
  let A := (T.obj i).level k
  let B := (T.obj i).level (k + 1)
  have hn : (A.subgroupOf B).Normal := by
    rcases (T.obj i).series.2.2 k with he | h
    · change A = B at he
      rw [he, Subgroup.subgroupOf_self]
      infer_instance
    · exact h.2.choose
  exact hn.conj_mem (⟨a, hx⟩ : B) hx' ⟨b, hy⟩

private theorem simple_step (k : ℤ) (h : T.level k < T.level (k + 1)) :
    SimpleStep (T.level k) (T.level (k + 1)) := by
  let A := T.level k
  let B := T.level (k + 1)
  have hn := T.normal k
  have : Nontrivial (B ⧸ A.subgroupOf B) :=
    QuotientGroup.nontrivial_iff.mpr (fun he ↦ h.not_ge (Subgroup.subgroupOf_eq_top.mp he))
  let q := QuotientGroup.mk' (A.subgroupOf B)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  refine ⟨h.le, hn, ⟨fun N hN ↦ or_iff_not_imp_left.mpr ?_⟩⟩
  intro hne
  obtain ⟨z, hz, hz'⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
  rw [Subgroup.mem_bot] at hz'
  apply (Subgroup.eq_top_iff' _).mpr
  intro w
  obtain ⟨⟨x, hx⟩, rfl⟩ := hq z
  obtain ⟨⟨y, hy⟩, rfl⟩ := hq w
  obtain ⟨i, a, b, rfl, rfl⟩ := T.pair x y
  let U := (T.obj i).level k
  let V := (T.obj i).level (k + 1)
  have ha : a ∉ U := fun ha ↦ hz' ((QuotientGroup.eq_one_iff _).mpr ha)
  have hab : SimpleStep U V := ((T.obj i).series.2.2 k).resolve_left fun he ↦
    ha (show a ∈ (T.obj i).level k by rw [he]; exact (T.mem_level _ _ _).mp hx)
  obtain ⟨_, hn', hs⟩ := hab
  let f : V →* B := ((T.incl i).comp V.subtype).codRestrict B (fun v ↦ v.property)
  have hk : U.subgroupOf V ≤ (q.comp f).ker := fun u hu ↦ (QuotientGroup.eq_one_iff _).mpr hu
  let g := QuotientGroup.lift (U.subgroupOf V) (q.comp f) hk
  -- The simple stage factor sees a nonidentity element in the inverse image of N.
  have hall : N.comap g = ⊤ := by
    refine (hN.comap g).eq_bot_or_eq_top.resolve_left fun he ↦ ?_
    have hm : (↑(⟨a, hx⟩ : V) : V ⧸ U.subgroupOf V) ∈ N.comap g := hz
    rw [he, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hm
    exact ha hm
  exact (Subgroup.eq_top_iff' _).mp hall (↑(⟨b, hy⟩ : V) : V ⧸ U.subgroupOf V)

end Tower

/-- There exists a locally finite simple group with an exhaustive, separating increasing
integer series, a proper nontrivial zero level and simple normal steps at all strict increases. -/
public theorem exists_simple_union :
    ∃ (G : Type) (_ : Group G), IsLocallyFinite G ∧ IsSimpleGroup G ∧
      ∃ H : ℤ → Subgroup G, Monotone H ∧ (∀ x, ∃ k, x ∈ H k) ∧
        (∀ x, (∀ k, x ∈ H k) → x = 1) ∧ (H 0 ≠ ⊥ ∧ H 0 ≠ ⊤) ∧
        ∀ k, H k < H (k + 1) → SimpleStep (H k) (H (k + 1)) := by
  obtain ⟨T⟩ := exists_tower
  refine ⟨T.G, inferInstance, T.locallyFinite, T.simple, T.level, T.mono, ?_, ?_,
    T.intermediate, T.simple_step⟩
  · intro x
    obtain ⟨i, a, _, rfl, _⟩ := T.pair x 1
    obtain ⟨u, _, hu⟩ := (T.obj i).series.2.1
    exact ⟨u, (T.mem_level i a u).mpr (by rw [hu]; trivial)⟩
  · intro x hx
    obtain ⟨i, a, _, rfl, _⟩ := T.pair x 1
    obtain ⟨l, _, hl⟩ := (T.obj i).series.1
    have ha := (T.mem_level i a l).mp (hx l)
    rw [hl, Subgroup.mem_bot] at ha
    rw [ha, map_one]

end LocallyFiniteSeries
