/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Diagram
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Reading and splitting cycles

A segment lists the interior darts traversed between two specified darts.
Closing it at the initial dart and requiring distinct entries gives a
single cycle, including the case of a fixed point. Keeping the endpoints
out of the interior list permits a change to the last arrow alone.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Equiv Equiv.Perm MetaMathlibExt MulOpposite

variable {D G C : Type*} {F P : Perm D} {a b c d : D} {xs ys : List D}

/-- Starting at `a`, follow the permutation through the displayed interior
darts to the endpoint `b`. Even the empty list requires one step. -/
def Segment (F : Perm D) (a : D) (xs : List D) (b : D) : Prop :=
  match xs with
  | [] => F a = b
  | x :: l => F a = x ∧ Segment F x l b

/-- A cycle starting at `a` with the remaining darts in order. -/
structure Circuit (F : Perm D) (a : D) (xs : List D) : Prop where
  /-- Neither the starting dart nor any other dart is repeated. -/
  nodup : (a :: xs).Nodup
  /-- Following the indicated arrows returns to the starting dart. -/
  route : Segment F a xs a

/-- A specified intermediate dart separates two consecutive segments. -/
theorem segment_append :
    Segment F a (xs ++ b :: ys) c ↔ Segment F a xs b ∧ Segment F b ys c := by
  induction xs generalizing a with
  | nil => simp [Segment]
  | cons x xs ih => simp [Segment, ih, and_assoc]

/-- A segment ends on the same cycle on which it starts. -/
theorem Segment.same (h : Segment F a xs b) : F.SameCycle a b := by
  induction xs generalizing a with
  | nil => exact (show F a = b from h) ▸ (SameCycle.refl F a).apply_right
  | cons x xs ih =>
    obtain ⟨e, h⟩ := h
    rw [← e] at h
    exact (ih h).of_apply_left

/-- A segment stays intact when only its last arrow is redirected,
provided all the interior darts are fixed by the redirecting permutation. -/
theorem Segment.redirect (h : Segment F a xs b) (he : ∀ x ∈ xs, P x = x) :
    Segment (P * F) a xs (P b) := by
  induction xs generalizing a with
  | nil => rw [Segment] at h ⊢; rw [Perm.mul_apply, h]
  | cons x xs ih =>
    obtain ⟨e, h⟩ := h
    exact ⟨by rw [Perm.mul_apply, e, he x (by simp)], ih h (fun d hd => he d (by simp [hd]))⟩

/-- Changing the permutation off the darts visited before the endpoint
preserves a segment. -/
theorem Segment.congr (h : Segment F a xs b) (he : ∀ x ∈ a :: xs, P x = F x) :
    Segment P a xs b := by
  induction xs generalizing a with
  | nil => exact (he a (by simp)).trans h
  | cons x xs ih =>
    obtain ⟨e, h⟩ := h
    exact ⟨(he a (by simp)).trans e, ih h (fun d hd => he d (List.mem_cons_of_mem a hd))⟩

/-- Moving the starting point past a segment preserves a circuit. -/
theorem Circuit.rotate (h : Circuit F a (xs ++ b :: ys)) :
    Circuit F b (ys ++ a :: xs) := by
  have nodup : ((b :: ys) ++ a :: xs).Nodup :=
    List.nodup_append_comm.mp (show ((a :: xs) ++ b :: ys).Nodup from h.nodup)
  exact ⟨nodup, segment_append.mpr (segment_append.mp h.route).symm⟩

private theorem segment_follow (h : Segment F a xs b) (hd : d ∈ a :: xs) :
    F d ∈ xs ++ [b] := by
  induction xs generalizing a with
  | nil =>
    simp at hd
    simp [hd, show F a = b from h]
  | cons x xs ih =>
    obtain ⟨e, h⟩ := h
    rcases List.mem_cons.mp hd with rfl | hd
    · simp [e]
    exact List.mem_cons_of_mem _ (ih h hd)

/-- On a finite dart type, membership in a circuit is precisely membership in its
permutation cycle. This includes a circuit with empty tail. -/
theorem Circuit.mem_iff [Finite D] (h : Circuit F a xs) :
    d ∈ a :: xs ↔ F.SameCycle a d := by
  constructor
  · intro hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact SameCycle.rfl
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hd
    exact (segment_append.mp h.route).1.same
  intro hd
  obtain ⟨i, rfl⟩ := hd.exists_nat_pow_eq
  clear hd
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    simpa [or_comm] using segment_follow h.route ih

/-- A circuit without repeated darts splits at any other listed dart into two
circuits for the incoming-arrow swap. -/
theorem Circuit.cut [DecidableEq D] (h : Circuit F a (xs ++ b :: ys)) :
    Circuit (swap a b * F) a xs ∧ Circuit (swap a b * F) b ys := by
  have hn := List.nodup_append.mp (show ((a :: xs) ++ b :: ys).Nodup from h.nodup)
  obtain ⟨l, r⟩ := segment_append.mp h.route
  have left (d) (hd : d ∈ xs) : swap a b d = d :=
    swap_apply_of_ne_of_ne (fun e => hn.1.notMem (e ▸ hd))
      (hn.2.2 d (List.mem_cons_of_mem a hd) b (by simp))
  have right (d) (hd : d ∈ ys) : swap a b d = d :=
    swap_apply_of_ne_of_ne (hn.2.2 a (by simp) d (List.mem_cons_of_mem b hd)).symm
      (fun e => hn.2.1.notMem (e ▸ hd))
  exact ⟨⟨hn.1, by simpa using l.redirect left⟩, ⟨hn.2.1, by simpa using r.redirect right⟩⟩

/-- A nonempty duplicate-free list is a circuit of its `List.formPerm`. -/
theorem circuit_formPerm [DecidableEq D] (hn : (a :: xs).Nodup) :
    Circuit (a :: xs).formPerm a xs := by
  induction xs generalizing a with
  | nil => exact ⟨hn, rfl⟩
  | cons x xs ih =>
    have h := ih hn.of_cons
    have step (d) (hd : d ∈ xs) : swap a x d = d := swap_apply_of_ne_of_ne
      (fun e => hn.notMem (List.mem_cons_of_mem x (e ▸ hd))) (fun e => h.nodup.notMem (e ▸ hd))
    refine ⟨hn, List.formPerm_apply_head _ _ _ hn, ?_⟩
    rw [List.formPerm_cons_cons]
    simpa using h.route.redirect step

/-- On a finite dart type every dart starts a circuit. For a nonfixed dart take
the cycle list from `Equiv.Perm.toList`, using `Equiv.Perm.next_toList_eq_apply`.
-/
theorem circuit_exists [Finite D] (F : Perm D) (a : D) : ∃ xs, Circuit F a xs := by
  classical
  let := Fintype.ofFinite D
  by_cases e : F a = a
  · exact ⟨[], List.nodup_singleton _, e⟩
  have ha := mem_support.mpr e
  have hn := nodup_toList F a
  have eq (d) (hd : d ∈ F.toList a) : F d = (F.toList a).formPerm d := by
    rw [List.formPerm_apply_mem_eq_next hn d hd, next_toList_eq_apply]
  have head := toList_getElem_zero F a ha
  obtain ⟨xs, hx⟩ : ∃ xs, F.toList a = a :: xs := by
    cases h : F.toList a with
    | nil => exact False.elim (by simpa [h] using length_toList_pos_of_mem_support F a ha)
    | cons d ds =>
      refine ⟨ds, ?_⟩
      have : d = a := by simpa [h] using head
      rw [this]
  rw [hx] at hn eq
  exact ⟨xs, hn, (circuit_formPerm hn).route.congr eq⟩

/-- For a fixed starting dart a circuit has a unique tail. -/
theorem Circuit.unique (h : Circuit F a xs) (k : Circuit F a ys) : xs = ys := by
  have go {d : D} (hx : a ∉ xs) (hy : a ∉ ys)
      (u : Segment F d xs a) (v : Segment F d ys a) : xs = ys := by
    clear h k
    induction xs generalizing d ys with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        exact (hy (List.mem_cons.mpr (.inl ((show F d = a from u).symm.trans v.1)))).elim
    | cons x xs ih =>
      cases ys with
      | nil => exact (hx (List.mem_cons.mpr (.inl ((show F d = a from v).symm.trans u.1)))).elim
      | cons y ys =>
        have eq : y = x := v.1.symm.trans u.1
        subst y
        rw [ih (fun u => hx (List.mem_cons_of_mem x u))
          (fun u => hy (List.mem_cons_of_mem x u)) u.2 v.2]
  exact go h.nodup.notMem k.nodup.notMem h.route k.route

variable {s : Finset D}

private theorem segment_values {B : Type*} {f : D → B} {g : B → B}
    (h : Segment F a xs b) (ha : a ∈ s) (step : ∀ x ∈ s, F x ∈ s)
    (flip : ∀ x ∈ s, f (F x) = g (f x)) : f b = g^[xs.length + 1] (f a) := by
  induction xs generalizing a with
  | nil => rw [← (show F a = b from h)]; exact flip _ ha
  | cons x xs ih =>
    obtain ⟨e, h⟩ := h
    subst x
    rw [ih h (step a ha), List.length_cons,
      Function.iterate_succ_apply g (xs.length + 1), flip a ha]

/-- If a segment starts in a set closed under face steps that flip the two types
and has an odd number of interior darts, its endpoints have equal type. -/
theorem Segment.same_type {t : D → Bool} (h : Segment F a xs b) (ha : a ∈ s)
    (step : ∀ x ∈ s, F x ∈ s) (flip : ∀ x ∈ s, t (F x) ≠ t x)
    (odd : xs.length % 2 = 1) : t a = t b := by
  have e := segment_values (g := Bool.not) (f := t) h ha step (by
    intro x hx
    have he := flip x hx
    cases h₁ : t x <;> cases h₂ : t (F x) <;> simp_all)
  have hn : xs.length + 1 = 2 * ((xs.length + 1) / 2) := by omega
  rw [e, hn, Function.iterate_mul, show Bool.not^[2] = id by funext z; cases z <;> rfl]
  simp

variable [Group G] {w : D → G}

/-- The label product along the interior of a segment sends the color of
its first dart to that of its last dart before the endpoint, provided the
selected darts are closed under the permutation and the color steps hold. -/
theorem Segment.color [MulAction Gᵐᵒᵖ C] {p : D → C} (h : Segment F a xs b) (ha : a ∈ s)
    (step : ∀ x ∈ s, F x ∈ s) (act : ∀ x ∈ s, op (w (F x)) • p x = p (F x)) :
    op (xs.map w).prod • p a = p (F.symm b) := by
  induction xs generalizing a with
  | nil => simp [← (show F a = b from h)]
  | cons x xs ih =>
    obtain ⟨e, h⟩ := h
    subst x
    rw [List.map_cons, List.prod_cons, op_mul, mul_smul, act _ ha, ih h (step _ ha)]

/-- On a balanced circuit the product of the labels in the displayed
order is the identity. -/
theorem Circuit.product (h : Circuit F a xs) (hb : Balanced F w a) :
    w a * (xs.map w).prod = 1 := by
  obtain ⟨z, hz⟩ := hb
  have go {d} (u : Segment F d xs a) (hd : F.SameCycle a d) :
      z d * (w d * (xs.map w).prod) = z a := by
    clear h
    induction xs generalizing d with
    | nil => simpa [show F d = a from u] using hz d hd
    | cons x xs ih =>
      obtain ⟨e, u⟩ := u
      subst x
      rw [List.map_cons, List.prod_cons, ← mul_assoc (z d), hz d hd, ih u hd.apply_right]
  exact mul_left_cancel ((go h.route SameCycle.rfl).trans (mul_one _).symm)

end MathlibExt.GroupTheory.PeriodicStabilizer
