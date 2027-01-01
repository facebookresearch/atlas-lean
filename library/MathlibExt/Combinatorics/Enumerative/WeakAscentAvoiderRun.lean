/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderProfile

/-!
# Symbol lists in the profiles of weak ascent sequences

This module computes the functions `anyUsed`, `sweep` and `kids` on symbol lists that are put
together from letters, runs of equal symbols and arbitrary lists.
-/

namespace MetaMathlibExt.WeakAscentProfile

open List
open AscentProfile (Flags Sym anyUsed killBelow killAbove sweep)

-- The symbol with the given second flag.
@[expose] public def mark (a : Bool) : Sym → Sym
  | .dead => .dead
  | .site u _ => .site u a

/-! ### Choosing a usable value -/

public theorem eq_of_mem_splits : ∀ {l : List Sym} {s : List Sym × (Bool × Bool) × List Sym},
    s ∈ splits l → l = s.1 ++ .site s.2.1.1 s.2.1.2 :: s.2.2
  | .dead :: l, s, h => by
    obtain ⟨t, ht, rfl⟩ := mem_map.mp h
    exact congrArg _ (eq_of_mem_splits ht)
  | .site u a :: l, s, h => by
    rcases mem_cons.mp h with rfl | h
    · rfl
    · obtain ⟨t, ht, rfl⟩ := mem_map.mp h
      exact congrArg _ (eq_of_mem_splits ht)

public theorem sum_kids_append (F : Flags) (op : Bool) (R : List Sym) (g : Bool × List Sym → ℕ) :
    ∀ A l : List Sym, ((kids F op l (A ++ R)).map g).sum =
      ((splits A).map fun s => g (upd F op (l ++ s.1) s.2.1.1 s.2.1.2 (s.2.2 ++ R))).sum +
        ((kids F op (l ++ A) R).map g).sum
  | [], l => by simp [splits]
  | .dead :: A, l => by
    have ih := sum_kids_append F op R g A (l ++ [.dead])
    simpa [splits, Function.comp_def] using ih
  | .site u a :: A, l => by
    have ih := sum_kids_append F op R g A (l ++ [.site u a])
    simp only [append_assoc, singleton_append] at ih
    simp [splits, Function.comp_def, ih, Nat.add_assoc]

public theorem sum_kids_splits (F : Flags) (op : Bool) (g : Bool × List Sym → ℕ) (l R : List Sym) :
    ((kids F op l R).map g).sum =
      ((splits R).map fun s => g (upd F op (l ++ s.1) s.2.1.1 s.2.1.2 s.2.2)).sum := by
  rw [kids, map_map]; rfl

/-! ### Runs of unused values -/

public theorem anyUsed_append : ∀ l r : List Sym, anyUsed (l ++ r) = (anyUsed l || anyUsed r)
  | [], _ => rfl
  | .dead :: _, _ => rfl
  | .site u _ :: l, r => by simp [anyUsed, anyUsed_append l r, Bool.or_assoc]

public theorem letter_false (a : Bool) : letter false a = .dead := rfl

public theorem anyUsed_letter (u a : Bool) (R : List Sym) : anyUsed (letter u a :: R) = true := by
  cases u <;> rfl

public theorem anyUsed_deads (r : ℕ) : anyUsed (replicate r .dead) = decide (0 < r) := by
  cases r <;> rfl

public theorem anyUsed_run_nil (a : Bool) (i : ℕ) :
    anyUsed (replicate i (.site false a)) = false := by
  induction i <;> simp_all [replicate_succ, anyUsed]

public theorem anyUsed_run (a : Bool) (i : ℕ) (R : List Sym) :
    anyUsed (replicate i (.site false a) ++ R) = anyUsed R := by
  rw [anyUsed_append, anyUsed_run_nil, Bool.false_or]

public theorem sweep_letter (kill : Bool → Bool → Bool → Bool) (a b u a' : Bool) (R : List Sym) :
    sweep kill a b (letter u a' :: R) =
      letter (u && !kill true b (anyUsed R)) a :: sweep kill a true R := by
  cases u <;> cases h : kill true b (anyUsed R) <;> simp [letter, sweep, h]

public theorem sweep_run (kill : Bool → Bool → Bool → Bool) (a b a' : Bool) (R : List Sym) (i : ℕ) :
    sweep kill a b (replicate i (.site false a') ++ R) =
      replicate (if kill false b (anyUsed R) then 0 else i) (.site false a) ++
        sweep kill a b R := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [replicate_succ, cons_append, sweep, anyUsed_run, Bool.or_false, ih]
    cases kill false b (anyUsed R) <;> simp [replicate_succ]

public theorem sweep_deads (kill : Bool → Bool → Bool → Bool) (a : Bool) : ∀ (r : ℕ) (b : Bool),
    sweep kill a b (replicate r .dead) = replicate r .dead
  | 0, _ => rfl
  | r + 1, b => by rw [replicate_succ, sweep, sweep_deads kill a r]

public theorem sum_kids_letter (F : Flags) (op : Bool) (l : List Sym) (u a : Bool) (r : List Sym)
    (g : Bool × List Sym → ℕ) : ((kids F op l (letter u a :: r)).map g).sum =
      (if u then g (upd F op l true a r) else 0) +
        ((kids F op (l ++ [letter u a]) r).map g).sum := by
  cases u <;> simp [letter]

private theorem splits_run (u a : Bool) (i : ℕ) : splits (replicate i (.site u a)) =
    (range i).map fun k =>
      (replicate k (.site u a), (u, a), replicate (i - 1 - k) (.site u a)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp [replicate_succ, splits, ih, range_succ_eq_map, Function.comp_def, Nat.sub_sub,
      Nat.add_comm 1]

public theorem sum_kids_run (F : Flags) (op u a : Bool) (R : List Sym) (g : Bool × List Sym → ℕ)
    (i : ℕ) (l : List Sym) : ((kids F op l (replicate i (.site u a) ++ R)).map g).sum =
      ∑ k ∈ Finset.range i, g (upd F op (l ++ replicate k (.site u a)) u a
        (replicate (i - 1 - k) (.site u a) ++ R)) +
          ((kids F op (l ++ replicate i (.site u a)) R).map g).sum := by
  rw [sum_kids_append, splits_run, map_map]
  rfl

public theorem kids_deads (F : Flags) (op : Bool) : ∀ (r : ℕ) (l : List Sym),
    kids F op l (replicate r .dead) = []
  | 0, _ => rfl
  | r + 1, l => by rw [replicate_succ, kids_dead, kids_deads F op r]

public theorem sweep_run_nil (kill : Bool → Bool → Bool → Bool) (a b a' : Bool) (i : ℕ) :
    sweep kill a b (replicate i (.site false a')) =
      replicate (if kill false b false then 0 else i) (.site false a) := by
  have h := sweep_run kill a b a' [] i
  rwa [append_nil, sweep, append_nil] at h

public theorem anyUsed_deads_append (d : ℕ) (R : List Sym) :
    anyUsed (replicate d .dead ++ R) = (decide (0 < d) || anyUsed R) := by
  rw [anyUsed_append, anyUsed_deads]

public theorem anyUsed_uses (a : Bool) (i : ℕ) (R : List Sym) :
    anyUsed (replicate i (.site true a) ++ R) = (decide (0 < i) || anyUsed R) := by
  cases i <;> simp [replicate_succ, anyUsed]

public theorem sweep_deads_append (kill : Bool → Bool → Bool → Bool) (a : Bool) (R : List Sym) :
    ∀ (d : ℕ) (b : Bool), sweep kill a b (replicate d .dead ++ R) =
      replicate d .dead ++ sweep kill a (b || decide (0 < d)) R
  | 0, b => by simp
  | d + 1, b => by
    rw [replicate_succ, cons_append, sweep, sweep_deads_append kill a R d]
    simp

public theorem sweep_uses {kill : Bool → Bool → Bool → Bool} {v : Bool}
    (h : ∀ b c, kill true b c = v) (a a' : Bool) (R : List Sym) : ∀ (i : ℕ) (b : Bool),
      sweep kill a b (replicate i (.site true a') ++ R) =
        replicate i (letter (!v) a) ++ sweep kill a (b || decide (0 < i)) R
  | 0, b => by simp
  | i + 1, b => by
    rw [replicate_succ, cons_append, sweep, h]
    simp only [sweep_uses h a a' R i]
    cases v <;> simp [letter, replicate_succ]

public theorem kids_deads_append (F : Flags) (op : Bool) (R : List Sym) : ∀ (d : ℕ) (l : List Sym),
    kids F op l (replicate d .dead ++ R) = kids F op (l ++ replicate d .dead) R
  | 0, l => by simp
  | d + 1, l => by
    rw [replicate_succ, cons_append, kids_dead, kids_deads_append F op R d, append_assoc]; rfl

/-! ### Values below the largest letter -/

@[expose] public section

-- The number of usable values, and the number of letters.
def slots (l : List Sym) : ℕ := (splits l).length

def uses (l : List Sym) : ℕ := l.countP (anyUsed [·])

-- The symbols after all usable values, if `v` holds, or none of them have become unusable.
def wipe (v a : Bool) (l : List Sym) : List Sym :=
  if v then replicate (uses l) .dead else l.map (mark a)

end

public theorem slots_dead (l : List Sym) : slots (.dead :: l) = slots l := by simp [slots, splits]

public theorem slots_site (u a : Bool) (l : List Sym) : slots (.site u a :: l) = slots l + 1 := by
  simp [slots, splits]

public theorem slots_append (l r : List Sym) : slots (l ++ r) = slots l + slots r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons x l ih => cases x <;> simp [slots_dead, slots_site, ih, Nat.add_right_comm]

public theorem slots_deads (d : ℕ) : slots (replicate d .dead) = 0 := by
  induction d <;> simp_all [replicate_succ, slots, splits]

public theorem slots_run (a : Bool) (k : ℕ) : slots (replicate k (.site false a)) = k := by
  induction k <;> simp_all [replicate_succ, slots, splits]

public theorem uses_deads (d : ℕ) : uses (replicate d .dead) = d := by
  simp [uses, countP_replicate, anyUsed]

public theorem wipe_true (a : Bool) (l : List Sym) : wipe true a l = replicate (uses l) .dead := rfl

private theorem wipe_dead (v a : Bool) (l : List Sym) :
    wipe v a (.dead :: l) = .dead :: wipe v a l := by
  cases v <;> simp [wipe, uses, countP_cons, anyUsed, mark, replicate_succ]

private theorem wipe_site (v a u b : Bool) (l : List Sym) : wipe v a (.site u b :: l) =
    if v then if u then .dead :: wipe v a l else wipe v a l else .site u a :: wipe v a l := by
  cases v <;> cases u <;> simp [wipe, uses, anyUsed, mark, replicate_succ]

public theorem slots_wipe (v a : Bool) (l : List Sym) :
    slots (wipe v a l) = if v then 0 else slots l := by
  cases v
  · induction l with
    | nil => rfl
    | cons x l ih => cases x <;> simpa [wipe_dead, wipe_site, slots_dead, slots_site] using ih
  · exact slots_deads _

public theorem anyUsed_mark (a : Bool) : ∀ l : List Sym, anyUsed (l.map (mark a)) = anyUsed l
  | [] => rfl
  | .dead :: _ => rfl
  | .site u _ :: l => congrArg (u || ·) (anyUsed_mark a l)

public theorem mem_wipe {v a a' u : Bool} {l : List Sym} (h : .site u a' ∈ wipe v a l) :
    a' = a ∧ ∃ b, .site u b ∈ l := by
  cases v
  · obtain ⟨x, hx, h⟩ := mem_map.mp h
    cases x <;> cases h
    exact ⟨rfl, _, hx⟩
  · simp [wipe_true] at h

-- The sum over the states reached from the usable values of `B`, if the count after the choice of
-- such a value depends only on the number of usable values of `B` below it.
public theorem sum_kids_slots (F : Flags) (op : Bool) (R : List Sym) (g : Bool × List Sym → ℕ) :
    ∀ (B l : List Sym) (h : ℕ → ℕ), (∀ B₁ u a B₂, B = B₁ ++ .site u a :: B₂ →
      g (upd F op (l ++ B₁) u a (B₂ ++ R)) = h (slots B₁)) →
        ((kids F op l (B ++ R)).map g).sum =
          ∑ i ∈ Finset.range (slots B), h i + ((kids F op (l ++ B) R).map g).sum
  | [], l, _, _ => by simp [slots, splits]
  | .dead :: B, l, h, H => by
    have ih := sum_kids_slots F op R g B (l ++ [.dead]) h fun B₁ u a B₂ hB => by
      have := H (.dead :: B₁) u a B₂ (by simp [hB])
      simpa [slots_dead] using this
    simpa [slots_dead] using ih
  | .site u a :: B, l, h, H => by
    have ih := sum_kids_slots F op R g B (l ++ [.site u a]) (fun i => h (i + 1))
      fun B₁ u' a' B₂ hB => by
        have := H (.site u a :: B₁) u' a' B₂ (by simp [hB])
        simpa [slots_site] using this
    have h0 := H [] u a B rfl
    rw [append_nil] at h0
    rw [cons_append, kids_site, map_cons, sum_cons, ih, h0, slots_site, Finset.sum_range_succ',
      append_assoc, singleton_append, Nat.add_right_comm, Nat.add_comm (h (slots []))]
    rfl

-- The symbols of `B` after a step that treats its usable values alike.
public theorem sweep_wipe_split {kill : Bool → Bool → Bool → Bool} {v : Bool} (a : Bool)
    (R : List Sym) : ∀ (B : List Sym) (b : Bool), (∀ B₁ u a' B₂ b, B = B₁ ++ .site u a' :: B₂ →
      kill u b (anyUsed (B₂ ++ R)) = v) →
        sweep kill a b (B ++ R) = wipe v a B ++ sweep kill a (b || anyUsed B) R
  | [], b, _ => by cases v <;> simp [wipe, uses, anyUsed]
  | .dead :: B, b, h => by
    have ih := sweep_wipe_split a R B true fun B₁ u a' B₂ b hB =>
      h (.dead :: B₁) u a' B₂ b (by simp [hB])
    simpa [sweep, wipe_dead, anyUsed] using ih
  | .site u a' :: B, b, h => by
    have ih (b : Bool) := sweep_wipe_split a R B b fun B₁ u' a'' B₂ b hB =>
      h (.site u a' :: B₁) u' a'' B₂ b (by simp [hB])
    have h0 := h [] u a' B b rfl
    rw [cons_append, sweep, h0]
    cases v <;> cases u <;> simp [wipe_site, ih, anyUsed]

public theorem sweep_wipe {kill : Bool → Bool → Bool → Bool} {v : Bool} (a : Bool)
    (R B : List Sym) (b : Bool)
    (h : ∀ u a' b c, .site u a' ∈ B → (anyUsed R = true → c = true) → kill u b c = v) :
    sweep kill a b (B ++ R) = wipe v a B ++ sweep kill a (b || anyUsed B) R :=
  sweep_wipe_split a R B b fun B₁ u a' B₂ b hB =>
    h u a' b _ (by simp [hB]) fun hR => by simp [anyUsed_append, hR]

-- The usable values of the list are not letters, and all of them have the second flag `a`.
@[expose] public def Unused (a : Bool) (l : List Sym) : Prop :=
  ∀ u b, .site u b ∈ l → u = false ∧ b = a

public theorem Unused.append {a : Bool} {l r : List Sym} (h : Unused a l) (h' : Unused a r) :
    Unused a (l ++ r) := fun u b hu => (mem_append.mp hu).elim (h u b) (h' u b)

public theorem Unused.wipe {a : Bool} {l : List Sym} (h : Unused a l) (v b : Bool) :
    Unused b (wipe v b l) := fun u c hu => by
  obtain ⟨rfl, d, hd⟩ := mem_wipe hu
  exact ⟨(h u d hd).1, rfl⟩

public theorem unused_deads (a : Bool) (d : ℕ) : Unused a (replicate d .dead) := by simp [Unused]

public theorem unused_run (a : Bool) (k : ℕ) : Unused a (replicate k (.site false a)) := by
  simp [Unused]

-- No letter lies above a usable value of the list.
@[expose] public def Tidy (F : Flags) : List Sym → Prop
  | [] => True
  | .dead :: l => Tidy F l
  | .site u a :: l => a = false ∧ (F.p010 = true → u = false) ∧ anyUsed l = false ∧ Tidy F l

public theorem Tidy.split {F : Flags} {u a : Bool} {r : List Sym} : ∀ {l : List Sym},
    Tidy F (l ++ .site u a :: r) → Tidy F l ∧ (u = true → slots l = 0) ∧ a = false ∧
      (F.p010 = true → u = false) ∧ anyUsed r = false
  | [], h => ⟨trivial, fun _ => rfl, h.1, h.2.1, h.2.2.1⟩
  | .dead :: l, h => by rw [slots_dead]; exact Tidy.split (l := l) h
  | .site v b :: l, ⟨h1, h2, h3, h4⟩ => by
    obtain ⟨h5, h6, h7⟩ := Tidy.split h4
    have h3 : anyUsed (l ++ .site u a :: r) = false := h3
    rw [anyUsed_append, Bool.or_eq_false_iff] at h3
    refine ⟨⟨h1, h2, h3.1, h5⟩, fun hu => ?_, h7⟩
    simp [hu, anyUsed] at h3

public theorem tidy_deads (F : Flags) (d : ℕ) : Tidy F (replicate d .dead) :=
  d.rec trivial fun _ ih => ih

public theorem Tidy.wipe {F : Flags} (v : Bool) {l : List Sym} (h : Tidy F l) :
    Tidy F (wipe v false l) := by
  cases v
  · induction l with
    | nil => trivial
    | cons x l ih =>
      cases x with
      | dead => exact ih h
      | site u a => exact ⟨rfl, h.2.1, (anyUsed_mark false l).trans h.2.2.1, ih h.2.2.2⟩
  · exact tidy_deads F _

/-! ### Changing the second flags -/

public theorem sweep_mark {kill : Bool → Bool → Bool → Bool} (h : ∀ u b c, kill u b c = false)
    (a : Bool) : ∀ (l : List Sym) (b : Bool), sweep kill a b l = l.map (mark a)
  | [], _ => rfl
  | .dead :: l, _ => congrArg _ (sweep_mark h a l true)
  | .site u _ :: l, _ => by simp [sweep, h, mark, sweep_mark h a l]

end MetaMathlibExt.WeakAscentProfile
