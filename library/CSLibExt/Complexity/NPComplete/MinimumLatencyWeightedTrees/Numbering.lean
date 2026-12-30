/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Metric
import Mathlib.Tactic.Ring

/-!
# Numbering the vertices of the tree
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

open Finset

variable {n m s b P C : ℕ} {w : Fin n → ℕ} {v : Token n m → ℕ}

/-- The position of a job in the job list. -/
def pos : Token n m → ℕ
  | .inl (i,k) => i.val * (2 * m + 1) + k.val
  | .inr (.inl (d,u)) => n * (2 * m + 1) + (2 * start d + if u then 1 else 0)
  | .inr (.inr _) => n * (2 * m + 1) + m * 4

/-- The vertex number of a job, one more than its position; the root has number zero. -/
def addr (q : Option (Token n m)) := q.elim 0 (fun x => pos x + 1)

private theorem band (i : Fin n) (k : Fin (2 * m + 1)) :
    i.val * (2 * m + 1) + k.val < n * (2 * m + 1) := by
  have h := Nat.mul_le_mul_right (2 * m + 1) (show i.val + 1 ≤ n from i.isLt)
  rw [Nat.succ_mul] at h
  omega

private theorem pos_bound (x : Token n m) : pos x < n * (2 * m + 1) + m * 4 + 1 := by
  rcases x with ⟨i,k⟩ | ⟨d,c⟩ | ⟨⟩
  · have := band i k
    simp only [pos]; omega
  · have := start_lt d
    simp only [pos]; split <;> omega
  · exact Nat.lt_succ_self _

/-- Different jobs have different positions. -/
theorem pos_inj : Function.Injective (pos (n := n) (m := m)) := by
  have disjoint (p : Fin n × Fin (2 * m + 1)) (y : (Gap m × Bool) ⊕ Unit) :
      pos (m := m) (n := n) (.inl p) < pos (n := n) (.inr y) := by
    rcases p with ⟨i,k⟩
    have := band i k
    rcases y with ⟨d,c⟩ | ⟨⟩ <;> simp only [pos] <;> omega
  rintro (⟨i,k⟩ | x) (⟨j,l⟩ | y) h
  · simp only [pos] at h
    have he : i = j := by
      rcases lt_trichotomy i.val j.val with hl | he | hl
      · have hm := Nat.mul_le_mul_right (2 * m + 1) (show i.val + 1 ≤ j.val from hl)
        rw [Nat.succ_mul] at hm
        omega
      · exact Fin.ext he
      · have hm := Nat.mul_le_mul_right (2 * m + 1) (show j.val + 1 ≤ i.val from hl)
        rw [Nat.succ_mul] at hm
        omega
    subst j
    exact congrArg (fun a => Sum.inl (i,a)) (Fin.ext (Nat.add_left_cancel h))
  · exact ((disjoint _ _).ne h).elim
  · exact ((disjoint _ _).ne h.symm).elim
  · rcases x with ⟨d,u⟩ | ⟨⟩ <;> rcases y with ⟨e,z⟩ | ⟨⟩
    · cases u <;> cases z <;>
        simp only [pos, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq,
          Prod.mk.injEq, and_true, Bool.true_eq_false, and_false] at h ⊢ <;>
        first | apply start_inj; omega | omega
    · have := start_lt d; simp only [pos] at h; split at h <;> omega
    · have := start_lt e; simp only [pos] at h; split at h <;> omega
    · rfl

private theorem flat_length {α β : Type} (l : List α) (F : α → List β) (d : ℕ)
    (hf : ∀ a, (F a).length = d) : (l.flatMap F).length = l.length * d := by
  simp [List.length_flatMap, hf, List.sum_replicate, smul_eq_mul]

private theorem reindex {α : Type} {l : List α} {i j : ℕ} {h : i < l.length}
    (e : i = j) (hj : j < l.length) : l[i] = l[j] := by subst i; rfl

private theorem flat_get {α β : Type} (l : List α) (F : α → List β) (d : ℕ)
    (hf : ∀ a, (F a).length = d) (i j : ℕ) (hi : i < l.length) (hj : j < d)
    (hk : i * d + j < (l.flatMap F).length) :
    (l.flatMap F)[i * d + j] = (F l[i])[j]'(by rw [hf]; exact hj) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hf]; exact hj)]
    | succ i =>
      simp only [List.flatMap_cons, List.length_append, hf, Nat.succ_mul] at hk
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hf, Nat.succ_mul]; omega)]
      refine Eq.trans ?_ (ih i (by simpa using hi) (by omega))
      apply reindex
      rw [hf, Nat.succ_mul]
      omega

private theorem regular_length (m b : ℕ) (us : List ℕ) :
    (regular m b us).length = us.length * (2 * m + 1) + m * 4 := by
  rw [regular, List.length_append,
    flat_length _ _ (2 * m + 1) (by intro a; simp [arm]), flat_length _ _ 4 (by intro a; rfl),
    List.length_zipIdx, List.length_range]

private theorem roster_length (m b : ℕ) (us : List ℕ) :
    (roster m b us).length = us.length * (2 * m + 1) + m * 4 + 1 := by
  simp [roster, regular_length]

/-- The bijection between the jobs and the positions of the job list. -/
noncomputable def order (m b : ℕ) (w : Fin n → ℕ) :
    Token n m ≃ Fin (roster m b (List.ofFn w)).length :=
  Equiv.ofBijective (fun x => ⟨pos x, by rw [roster_length, List.length_ofFn]; exact pos_bound x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => pos_inj (congrArg Fin.val h), by
        simp [Token, Gap, roster_length, Fintype.card_sum, Fintype.card_prod]; ring⟩)

@[simp] private theorem order_val (x : Token n m) : (order m b w x).val = pos x := rfl

private theorem get_arm (i : Fin n) (k : Fin (2 * m + 1)) :
    let us := List.ofFn w
    let jobs := roster m b us
    jobs.get (order m b w (.inl (i,k))) =
      (w i, 2 * k.val, if k.val = 0 then 0 else i.val * (2 * m + 1) + 1) := by
  let F := fun p : ℕ × ℕ => arm m p.2 p.1
  have hf : ∀ p, (F p).length = 2 * m + 1 := by simp [F, arm]
  have hi : i.val < (List.ofFn w).zipIdx.length := by simp
  have hk : i.val * (2 * m + 1) + k.val < ((List.ofFn w).zipIdx.flatMap F).length := by
    rw [flat_length _ _ _ hf, List.length_zipIdx, List.length_ofFn]
    exact band i k
  change (roster m b (List.ofFn w))[i.val * (2 * m + 1) + k.val]'(by
    rw [roster_length, List.length_ofFn]; have := band i k; omega) = _
  have hreg : i.val * (2 * m + 1) + k.val < (regular m b (List.ofFn w)).length := by
    rw [regular_length, List.length_ofFn]; have := band i k; omega
  simp only [roster,regular]
  erw [List.getElem_append_left hreg, List.getElem_append_left hk,
    flat_get _ F _ hf i.val k.val hi k.isLt hk]
  simp [F, List.getElem_zipIdx, arm]

private theorem get_mark (d : Gap m) (c : Bool) :
    (roster m b (List.ofFn w)).get (order m b w (.inr (.inl (d,c)))) =
      ((if c then guardWeight m (List.ofFn w).sum else price (List.ofFn w).sum b d),
        2 * start d + (if c then 2 else 1), 0) := by
  let us := List.ofFn w
  let items := us.zipIdx.flatMap fun p => arm m p.2 p.1
  have el : items.length = n * (2 * m + 1) := by
    unfold items
    rw [flat_length _ _ (2 * m + 1) (by intro a; simp [arm])]
    simp [us]
  let F := marks m us.sum b
  have hf : ∀ t, (F t).length = 4 := fun _ => rfl
  let j := 2 * start d + if c then 1 else 0
  let k := 2 * (if d.2 then 1 else 0) + if c then 1 else 0
  have hj : j = d.1.val * 4 + k := by unfold j k start; omega
  have hk : k < 4 := by unfold k; split_ifs <;> omega
  have hb : j < ((List.range m).flatMap F).length := by
    rw [flat_length _ _ _ hf, List.length_range]; omega
  have hreg : n * (2 * m + 1) + j < (regular m b us).length := by
    change _ < (items ++ (List.range m).flatMap F).length
    rw [List.length_append, el]; omega
  change (roster m b us)[n * (2 * m + 1) + j]'(by
    rw [roster, List.length_append]; omega) = _
  simp only [roster,regular]
  erw [List.getElem_append_left hreg,
    List.getElem_append_right (show items.length ≤ n * (2 * m + 1) + j by omega)]
  have eq : n * (2 * m + 1) + j - items.length = d.1.val * 4 + k := by omega
  refine (reindex (l := (List.range m).flatMap F) eq (by rwa [← hj])).trans ?_
  rw [flat_get _ F _ hf d.1.val k (by simp) hk (by rwa [← hj])]
  rcases d with ⟨t,u⟩
  cases u <;> cases c <;> simp [F,marks,k,price,start,us] <;> omega

/-- The depth scale determined by the regular jobs. -/
abbrev scale (m b : ℕ) (us : List ℕ) := unitScale m us.sum (total (regular m b us))

/-- The list entry of a job consists of its mass, its depth and the address of its parent. -/
theorem roster_get (m b : ℕ) (w : Fin n → ℕ) (x : Token n m) :
    let us := List.ofFn w
    (roster m b us).get (order m b w x) =
      (mass us.sum b (scale m b us) w x, ratio x, addr (parent x)) := by
  dsimp only
  rcases x with ⟨i,k⟩ | ⟨d,c⟩ | ⟨⟩
  · rw [get_arm]
    by_cases hk : k.val = 0
    · simp [mass, ratio, addr, parent, owner, point, pos, Fin.ext_iff, hk]
    · simp [mass, ratio, addr, parent, owner, point, pos, Fin.ext_iff, hk, Ne.symm hk]
  · rw [get_mark]; simp [parent, owner, mass, ratio, addr]
  · change (roster m b (List.ofFn w))[n * (2 * m + 1) + m * 4]'(by
      rw [roster_length, List.length_ofFn]; omega) = _
    simp only [roster]
    rw [List.getElem_append_right (by rw [regular_length, List.length_ofFn])]
    simp [regular_length, parent, owner, addr, mass, ratio, scale]

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
