/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Billing

/-!
# An order of excursions from a balanced assignment
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

open Finset

variable {n m : ℕ} {f w : Fin n → ℕ} {P s b : ℕ}

/-- The rank given to arm position `k` when the pairing on the arm changes at `d`. -/
def slot (d k : ℕ) : ℕ :=
  if k = 2 * d then 2 * k else
  if k % 2 = 0 then (if k < 2 * d then 2 * k + 1 else 2 * k - 1)
  else (if k < 2 * d then 2 * k - 1 else 2 * k + 1)

private def zone (f : Fin n → ℕ) : Token n m → ℕ
  | .inl (i,k) => slot (f i) k.val
  | x => ratio x

private def who : Token n m → ℕ
  | .inl (i,_) => i.val
  | .inr _ => n

private def schedule (f : Fin n → ℕ) (x : Token n m) : ℕ :=
  (n + 1) * zone f x + who x

private theorem who_le (x : Token n m) : who x ≤ n := by
  rcases x with ⟨i,k⟩ | x <;> simp [who]

private theorem sched_mono {x y : Token n m} (h : zone f x < zone f y) :
    schedule f x < schedule f y := by
  have hf := Nat.mul_le_mul_left (n + 1) (show zone f x + 1 ≤ zone f y from h)
  rw [Nat.mul_succ] at hf
  have := who_le x
  unfold schedule
  omega

private theorem sched_excl : Exclusive (schedule (m := m) f) := by
  intro x y h
  have hz : zone f x = zone f y :=
    le_antisymm (le_of_not_gt (fun lt => (sched_mono lt).ne h.symm))
      (le_of_not_gt (fun lt => (sched_mono lt).ne h))
  rw [schedule, schedule, hz, Nat.add_left_cancel_iff] at h
  rcases x with ⟨i,j⟩ | x <;> rcases y with ⟨a,k⟩ | y
  · have hi : i = a := Fin.ext h
    subst a
    exact Or.inr ⟨i, j.val, k.val, by simp [point, min_eq_left (Nat.le_of_lt_succ j.isLt)],
      by simp [point, min_eq_left (Nat.le_of_lt_succ k.isLt)]⟩
  · exact (i.isLt.ne h).elim
  · exact (a.isLt.ne h.symm).elim
  left
  rcases x with ⟨d,c⟩ | ⟨⟩ <;> rcases y with ⟨e,z⟩ | ⟨⟩
  · cases c <;> cases z <;>
      simp only [zone, ratio, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq,
        Prod.mk.injEq, and_true, Bool.true_eq_false, and_false] at hz ⊢ <;>
      first | exact start_inj (by omega) | omega
  · have := start_lt d
    simp [zone, ratio] at hz
    split at hz <;> omega
  · have := start_lt e
    simp [zone, ratio] at hz
    split at hz <;> omega
  · rfl

private theorem sched_pairs : Paired (schedule (m := m) f) f := by
  intro i t ht
  simp only [schedule, point, zone, who]
  split <;> congr 2 <;> unfold slot <;> split_ifs <;> omega

private theorem window (hf : ∀ i, f i ≤ m) (x : Token n m) :
    zone f x ≤ ratio x + 1 ∧ ratio x ≤ zone f x + 1 ∧
    (zone f x % 2 = 0 → ratio x = zone f x) ∧ (zone f x % 2 = 1 → zone f x < 4 * m) := by
  rcases x with ⟨i,k⟩ | ⟨d,c⟩ | ⟨⟩
  · have := hf i
    simp only [zone, ratio, slot]
    split_ifs <;> omega
  · have := start_lt d
    cases c <;> simp [zone, ratio, Nat.add_mod]
    omega
  · simp [zone, ratio]
    omega

private theorem ends {x : Token n m} {d : Gap m} (hz : zone f x = 2 * start d + 1) :
    (zone f x ≤ ratio x → ∃ a ∈ keys d f, after d a = x) ∧
    (ratio x ≤ zone f x → ∃ a ∈ keys d f, before d a = x) := by
  rcases x with ⟨i,k⟩ | ⟨e,c⟩ | ⟨⟩
  · rcases d with ⟨t,u⟩
    constructor <;> intro hr <;> refine ⟨some i, ?_, ?_⟩ <;> cases u <;>
      simp only [keys, side, after, before, point, start, zone, ratio, Bool.false_eq_true,
        ↓reduceIte, add_zero, mem_insert, mem_image, mem_filter, mem_univ, true_and, false_or,
        mem_compl, reduceCtorEq, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq,
        Fin.ext_iff] at hz hr ⊢ <;>
      unfold slot at hz hr <;> split_ifs at hz hr <;> (first | omega | exact ⟨i, by omega, rfl⟩)
  · have he : e = d ∧ c = false := by
      cases c <;> simp only [zone, ratio, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false,
        and_true, and_false] at hz ⊢ <;> first | exact start_inj (by omega) | omega
    obtain ⟨rfl, rfl⟩ := he
    constructor <;> intro _ <;> exact ⟨none, by simp [keys], rfl⟩
  · simp only [zone, ratio] at hz
    omega

private theorem inv_mem (hf : ∀ i, f i ≤ m) (v : Token n m → ℕ) (x y : Token n m)
    (hne : inv v (schedule f) (x, y) ≠ 0) : (x, y) ∈ billed f m := by
  classical
  have h : schedule f x < schedule f y ∧ ratio y < ratio x := by
    by_contra! h
    apply hne
    simp only [inv]
    split
    · next hs => rw [Nat.sub_eq_zero_of_le (h hs), mul_zero]
    · rfl
  have hz : zone f x ≤ zone f y := le_of_not_gt fun h' => (sched_mono h').not_gt h.1
  have hx := window hf x
  have hy := window hf y
  have hz' : zone f x = zone f y ∧ zone f x % 2 = 1 := by omega
  obtain ⟨d, hd⟩ := gap_exists (m := m) (zone f x / 2) (by omega)
  obtain ⟨a, ha, ea⟩ := (ends (x := x) (d := d) (f := f) (by omega)).1 (by omega)
  obtain ⟨c, hc, ec⟩ := (ends (x := y) (d := d) (f := f) (by omega)).2 (by omega)
  exact mem_image.mpr ⟨⟨d,a,c⟩, mem_sigma.mpr ⟨mem_univ _, mem_product.mpr ⟨ha,hc⟩⟩,
    Prod.ext ea ec⟩

/-- The order `g` visits the first position of each arm no later than the others. -/
def RootFirst (g : Token n m → ℕ) : Prop :=
  ∀ i k, g (point i 0) ≤ g (point i k)

private theorem sched_root : RootFirst (schedule (m := m) f) := by
  intro i k
  simp only [schedule, point, who, zone]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  unfold slot
  split_ifs <;> omega

/-- Balanced weights have a cheap, exclusive visit order that visits first positions first. -/
theorem cheap_of_balanced (hs : (∑ i, w i) = s) (hb : s = m * b)
    (h : Balanced m b w) (P : ℕ) :
    ∃ g : Token n m → ℕ, Exclusive g ∧ RootFirst g ∧ Cheap s b P w g := by
  obtain ⟨-, f, hf⟩ := h
  let u (i : Fin n) := min (f i) m
  have hu : ∀ i, u i ≤ m := fun i => min_le_right _ _
  have hl : ∀ t < m, loadBefore w u (t + 1) = (t + 1) * b := by
    intro t ht
    rw [← hf t ht]
    exact sum_congr rfl fun i _ => by unfold u; split_ifs <;> omega
  have ha := (charges_iff hs hb).mpr hl
  let g := schedule (m := m) u
  have he : Exclusive g := sched_excl
  have hp : Paired g u := sched_pairs
  refine ⟨g, he, sched_root, ?_⟩
  have hi : (∑ p ∈ billed u m, inv (mass s b P w) g p) = ∑ p, inv (mass s b P w) g p := by
    apply sum_subset (subset_univ _)
    rintro ⟨x,y⟩ _ hn
    exact by_contra fun hne => hn (inv_mem hu _ x y hne)
  have hx := bill_eq (b := b) (P := P) hp he hs
  rw [hi] at hx
  have hg : setup w g ≤ (m + 1) * s := by
    rw [← hs, mul_comm, sum_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (visits_upper (hp i))
  have hmul := Nat.mul_le_mul_right (terminalScale m s) hg
  rw [Nat.mul_comm (setup w g)] at hmul
  unfold Cheap
  omega

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
