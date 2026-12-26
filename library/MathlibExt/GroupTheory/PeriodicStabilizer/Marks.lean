/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Cut
import Mathlib.Tactic.Group

/-!
# Group labels at cut vertices

Record a trivial vertex product by a function on its darts whose values
advance by right multiplication by the successive corner labels. Factoring
each label and moving the start of the reading between its factors lets a
cut exchange two incoming arrows without changing the multipliers.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Equiv Equiv.Perm MetaMathlibExt

variable {D G L : Type*} [Group G] {V : Perm D} {w : D → G} {a b : D}

/-- A vertex is balanced if its corner labels are the successive quotients
of a potential around its cycle. The potential is read before each corner. -/
def Balanced (V : Perm D) (w : D → G) (a : D) : Prop :=
  ∃ z : D → G, ∀ d, V.SameCycle a d → z d * w d = z (V d)

/-- A mark records failure of the potential equations on a vertex cycle. -/
def marked (V : Perm D) (w : D → G) (a : D) : Prop := ¬Balanced V w a

/-- The mark is independent of the chosen starting dart of a vertex. -/
theorem marked_iff (h : V.SameCycle a b) : marked V w a ↔ marked V w b := by
  have he : V.SameCycle a = V.SameCycle b :=
    funext fun _ => propext ⟨h.symm.trans, h.trans⟩
  unfold marked Balanced
  rw [he]

private theorem advance_start (l r : D → G) :
    Balanced V (fun d => l d * r d) a ↔ Balanced V (fun d => r d * l (V d)) a := by
  constructor
  · rintro ⟨z, h⟩
    refine ⟨fun d => z d * l d, fun d hd => ?_⟩
    simp only [mul_assoc, ← h d hd]
  rintro ⟨z, h⟩
  refine ⟨fun d => z d * (l d)⁻¹, fun d hd => ?_⟩
  dsimp only at h ⊢
  rw [← h d hd]
  group

variable [Finite D]

/-- On a finite dart type, if a cycle is balanced, a potential satisfying all its
steps except possibly the one ending at `a` satisfies that step as well. -/
theorem Balanced.close (h : Balanced V w a) (z : D → G)
    (hz : ∀ d, V.SameCycle a d → V d ≠ a → z d * w d = z (V d)) :
    ∀ d, V.SameCycle a d → z d * w d = z (V d) := by
  obtain ⟨u, hu⟩ := h
  let k := z a * (u a)⁻¹
  have eq (d) (hd : V.SameCycle a d) : z d = k * u d := by
    obtain ⟨i, rfl⟩ := hd.exists_nat_pow_eq
    clear hd
    induction i with
    | zero => simp [k]
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases he : V ((V ^ i) a) = a
      · rw [he]
        simp [k]
      have hc : V.SameCycle a ((V ^ i) a) := (SameCycle.refl V a).pow_right
      rw [← hz _ hc he, ← hu _ hc, ih, mul_assoc]
  intro d hd
  rw [eq _ hd, eq _ hd.apply_right, mul_assoc, hu d hd]

variable [DecidableEq D]

private theorem on_join (hne : ¬V.SameCycle a b) (d : D) :
    (swap a b * V).SameCycle a d ↔ V.SameCycle a d ∨ V.SameCycle b d := by
  change SameCycle.setoid (swap a b * V) a d ↔ _
  rw [sameCycle_setoid_swap_mul_of_not_sameCycle hne, sup_sameCycle_setoid_swap_iff]
  constructor
  · rintro (e | ⟨_, e⟩ | ⟨_, e⟩)
    · exact .inl e
    · exact .inr e
    · exact .inl e
  exact fun e => e.elim Or.inl (fun h => .inr (.inl ⟨SameCycle.rfl, h⟩))

private theorem balance_join (hne : ¬V.SameCycle a b) (ha : Balanced V w a) :
    Balanced (swap a b * V) w a ↔ Balanced V w b := by
  constructor
  · rintro ⟨z, hz⟩
    have ht := ha.close z (by
      intro d hd hn
      have he : V d ≠ b := fun h => hne (h ▸ hd.apply_right)
      simpa only [Perm.mul_apply, swap_apply_of_ne_of_ne hn he] using
        hz d ((on_join hne d).mpr (.inl hd)))
    have ze : z a = z b := by
      have hh := hz (V.symm a) ((on_join hne _).mpr (.inl (SameCycle.refl V a).symm_apply_right))
      rw [Perm.mul_apply, V.apply_symm_apply, swap_apply_left,
        ht _ (SameCycle.refl V a).symm_apply_right, V.apply_symm_apply] at hh
      exact hh
    refine ⟨z, fun d hd => ?_⟩
    rw [hz d ((on_join hne d).mpr (.inr hd)), Perm.mul_apply, apply_swap_eq_self ze]
  rintro ⟨y, hy⟩
  obtain ⟨z, hz⟩ := ha
  classical
  let k := z a * (y b)⁻¹
  let u (d) := if V.SameCycle a d then z d else k * y d
  have he (d : D) : u (swap a b d) = u d := by
    have e : u a = u b := by simp [u, hne, SameCycle.rfl, k]
    exact apply_swap_eq_self e d
  refine ⟨u, fun d hd => ?_⟩
  rw [Perm.mul_apply, he]
  simp only [u, sameCycle_apply_right]
  split
  · exact hz d ‹_›
  rw [mul_assoc, hy _ (((on_join hne _).mp hd).resolve_left ‹_›)]

private theorem joined_mark (hne : ¬V.SameCycle a b) (ha : ¬marked V w a) :
    marked (swap a b * V) w a ↔ marked V w b :=
  not_congr (balance_join hne (not_not.mp ha))

private theorem joined_mark_other (hne : ¬V.SameCycle a b) (hb : ¬marked V w b) :
    marked (swap a b * V) w a ↔ marked V w a := by
  have ne : a ≠ b := fun e => hne (e.sameCycle _)
  rw [marked_iff ((sameCycle_swap_mul_iff ne).mpr hne), swap_comm]
  exact joined_mark (fun e => hne e.symm) hb

private theorem away {d : D} (ha : ¬V.SameCycle a d) (hb : ¬V.SameCycle b d) :
    marked (swap a b * V) w d ↔ marked V w d := by
  have step (u) (hu : V.SameCycle d u) : (swap a b * V) u = V u :=
    swap_apply_of_ne_of_ne (fun e => ha ((e ▸ hu.apply_right : V.SameCycle d a).symm))
      (fun e => hb ((e ▸ hu.apply_right : V.SameCycle d b).symm))
  have eq (i : ℕ) : ((swap a b * V) ^ i) d = (V ^ i) d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ' V, Perm.mul_apply, Perm.mul_apply, ih]
      exact step _ (SameCycle.refl _ _).pow_right
  have e (u) : (swap a b * V).SameCycle d u ↔ V.SameCycle d u := by
    constructor <;> intro h <;> obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    · rw [eq]
      exact (SameCycle.refl _ _).pow_right
    rw [← eq]
    exact (SameCycle.refl _ _).pow_right
  unfold marked Balanced
  apply not_congr
  exact exists_congr fun z => forall_congr' fun u => by
    rw [e]
    exact imp_congr_right fun h => by rw [step _ h]

private theorem cut_rule {v : D → L} (ne : a ≠ b) (same : v a = v b)
    (val : ∀ {x y}, V.SameCycle x y → v x = v y)
    (apart : marked V w a → marked V w b → V.SameCycle a b) :
    MarkCut (SameCycle.setoid V) (SameCycle.setoid (swap a b * V))
      a b (marked V w) (marked (swap a b * V) w) v := by
  refine ⟨same, val, fun h => marked_iff h, fun h => marked_iff h,
    fun _ h k => away h k, ?_, ?_, ?_⟩
  · intro h
    by_cases ha : marked V w a
    · have hb : ¬marked V w b := fun hb => h (apart ha hb)
      exact (joined_mark_other h hb).trans (or_iff_left hb).symm
    exact (joined_mark h ha).trans (or_iff_right ha).symm
  · intro h k
    have e := joined_mark ((sameCycle_swap_mul_iff ne).not.mpr (not_not.mpr h)) k
    rw [← mul_assoc, swap_mul_self, one_mul, marked_iff (w := w) h] at e
    exact e.symm
  · intro h k
    have e := joined_mark_other ((sameCycle_swap_mul_iff ne).not.mpr (not_not.mpr h)) k
    rw [← mul_assoc, swap_mul_self, one_mul] at e
    exact e.symm

omit [Finite D] in
private theorem shifted (l r : D → G) :
    marked (swap a b * V) (fun d => l (swap a b d) * r d) =
      marked (swap a b * V) (fun d => r d * l (V d)) := by
  ext d
  unfold marked
  rw [advance_start (fun u => l (swap a b u)) r]
  simp

/-- On a finite dart type, split the corner labels into incoming factors `l` and
outgoing factors `r` at all darts. Exchanging the incoming factors at distinct,
equally valued sites and swapping the incoming vertex arrows obeys `MarkCut` if
values are constant on vertices and the two sites share a vertex whenever both are
marked. -/
theorem marked_splice (l r : D → G) {v : D → L} (ne : a ≠ b) (same : v a = v b)
    (val : ∀ {x y}, V.SameCycle x y → v x = v y)
    (apart : marked V (fun d => l d * r d) a →
      marked V (fun d => l d * r d) b → V.SameCycle a b) :
    MarkCut (SameCycle.setoid V) (SameCycle.setoid (swap a b * V))
      a b (marked V (fun d => l d * r d))
        (marked (swap a b * V) (fun d => l (swap a b d) * r d)) v := by
  have e : marked V (fun d => l d * r d) = marked V (fun d => r d * l (V d)) :=
    funext fun _ => propext (not_congr (advance_start l r))
  rw [e] at apart
  rw [e, shifted]
  exact cut_rule ne same val apart

variable {F J : Perm D} {s : Finset D}

/-- Cut one face of a finite bipartite sphere with one marked vertex or two
differently valued marked vertices. At distinct sites of equal type and value,
exchange the incoming arrows together with the incoming factors of the corner
labels. If values are constant on the old vertices, there is a resulting component
with the same alternative for the new marks. -/
theorem BipartiteSphere.cut_labels {color : D → Bool} (h : BipartiteSphere s F J color)
    (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b) (hc : F.SameCycle a b)
    (ht : color a = color b) {v : D → L} (same : v a = v b)
    (val : ∀ {x y}, (F * J).SameCycle x y → v x = v y) (l r : D → G)
    (bad : Offending s (SameCycle.setoid (F * J)) (marked (F * J) (fun d => l d * r d)) v) :
    ∃ t ⊆ s, (a ∈ t ∨ b ∈ t) ∧ BipartiteSphere t (swap a b * F) J color ∧
      Offending t (SameCycle.setoid (swap a b * F * J))
        (marked (swap a b * F * J) (fun d => l (swap a b d) * r d)) v := by
  apply h.cut ha hb ne hc ht bad
  rw [mul_assoc]
  exact marked_splice l r ne same val (fun x y => bad.apart a ha x b hb y same)

omit [DecidableEq D] in
/-- On a finite dart type, changing exactly one label of a balanced cycle marks
that cycle. -/
theorem Balanced.change (h : Balanced V w a) {u : D → G} (hne : w a ≠ u a)
    (he : ∀ d, V.SameCycle a d → d ≠ a → w d = u d) : marked V u a := by
  rintro ⟨z, hz⟩
  have h' : Balanced V (fun d => w (V d)) a := by
    simpa using (advance_start (V := V) (a := a) w (fun _ => 1)).mp (by simpa)
  have ht := h'.close (fun d => z (V d)) (by
    intro d hd hn
    rw [← hz _ hd.apply_right]
    exact congrArg _ (he _ hd.apply_right hn))
  have e := ht (V.symm a) (SameCycle.refl V a).symm_apply_right
  rw [V.apply_symm_apply, ← hz _ SameCycle.rfl] at e
  exact hne (mul_left_cancel e)

omit [Finite D] [DecidableEq D] in
/-- A singleton vertex is balanced precisely when its label is the identity. -/
theorem balanced_fixed (h : V a = a) : Balanced V w a ↔ w a = 1 := by
  constructor
  · rintro ⟨z, hz⟩
    have e := hz a SameCycle.rfl
    rw [h] at e
    exact mul_left_cancel (e.trans (mul_one _).symm)
  intro hw
  exact ⟨fun _ => 1, fun d hd => by rw [← hd.eq_of_left h, hw, mul_one]⟩

end MathlibExt.GroupTheory.PeriodicStabilizer
