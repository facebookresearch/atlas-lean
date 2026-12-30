/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.BinaryAction

/-!
# Alternating words and the weights of sections

Reduction to an alternating spelling preserves the element and cannot
increase the total weight or the number of directed letters.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter

-- Elaborate the letter case splits in sequence.
set_option Elab.async false

/-- Weight of one letter, with empty steps contributing zero. -/
def Letter.wt : Letter → ℕ
  | idle => 0
  | a => 3
  | b => 6
  | c => 5
  | d => 4

/-- Total weight in a spelling. -/
def weight (w : List Letter) : ℕ := (w.map Letter.wt).sum

/-- The number of directed letters. -/
def count (w : List Letter) : ℕ := w.countP Letter.live

/-- Weight adds on concatenation. -/
@[simp] theorem weight_append (v w : List Letter) :
    weight (v ++ w) = weight v + weight w := by simp [weight]

/-- Reversing a spelling preserves weight. -/
@[simp] theorem weight_reverse (w : List Letter) : weight w.reverse = weight w := by
  simp [weight]

/-- Count adds on concatenation. -/
@[simp] theorem count_append (v w : List Letter) :
    count (v ++ w) = count v + count w := by simp [count]

/-- Reversing a spelling preserves its count. -/
@[simp] theorem count_reverse (w : List Letter) : count w.reverse = count w := by
  simp [count]

/-- Weight of an empty spelling. -/
@[simp] theorem weight_nil : weight [] = 0 := rfl

/-- Weight of a prefixed spelling. -/
@[simp] theorem weight_cons (x : Letter) (w : List Letter) :
    weight (x :: w) = x.wt + weight w := by simp [weight]

/-- The empty spelling has no directed letters. -/
@[simp] theorem count_nil : count [] = 0 := rfl

/-- Count of a prefixed spelling. -/
@[simp] theorem count_cons (x : Letter) (w : List Letter) :
    count (x :: w) = count w + (if x.live then 1 else 0) := by
  simp [count, List.countP_cons]

/-- Combine one letter with the first letter of a spelling where possible. -/
def push (x : Letter) (w : List Letter) : List Letter :=
  match x, w with
  | idle, v => v
  | a, a :: v | b, b :: v | c, c :: v | d, d :: v => v
  | b, c :: v | c, b :: v => d :: v
  | b, d :: v | d, b :: v => c :: v
  | c, d :: v | d, c :: v => b :: v
  | y, v => y :: v

/-- Reduce by inserting letters from the right. -/
def red (w : List Letter) : List Letter := w.foldr push []

/-- Inserting a letter at the left preserves the product. -/
@[simp] theorem eval_push (x : Letter) (w : List Letter) :
    eval (push x w) = gen x * eval w := by
  cases w with
  | nil => cases x <;> simp [push]
  | cons y w =>
    cases x <;> cases y <;> simp [push, ← mul_assoc, klein_table]

/-- Reduction preserves the product. -/
@[simp] theorem eval_red (w : List Letter) : eval (red w) = eval w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change eval (push x (red w)) = _
    rw [eval_push, ih, eval_cons]

/-- A spelling without empty steps, alternating between directed letters
and `a`, starting with the indicated cost type if nonempty. -/
def Alternating : Bool → List Letter → Prop
  | _, [] => True
  | i, x :: w => x ≠ idle ∧ x.live = i ∧ Alternating (!i) w

/-- A reduced spelling is alternating from one of the two starting types. -/
def Reduced (w : List Letter) : Prop := ∃ i, Alternating i w

private theorem push_reduced {w : List Letter} (hw : Reduced w) (x : Letter) :
    Reduced (push x w) := by
  obtain ⟨i, hi⟩ := hw
  cases w with
  | nil => cases x <;> simp [push, Reduced, Alternating, Letter.live]
  | cons y w =>
    obtain ⟨hy, rfl, hw⟩ := (show y ≠ idle ∧ y.live = i ∧ Alternating (!i) w from hi)
    cases x <;> cases y <;>
      simp_all [push, Reduced, Alternating, Letter.live]

/-- The right fold produces an alternating spelling. -/
theorem reduced_red (w : List Letter) : Reduced (red w) := by
  induction w with
  | nil => exact ⟨false, trivial⟩
  | cons x w ih => exact push_reduced ih x

/-- Reduction does not increase weight or directed letter count. -/
theorem red_le (w : List Letter) : weight (red w) ≤ weight w ∧ count (red w) ≤ count w := by
  induction w with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons x w ih =>
    change weight (push x (red w)) ≤ _ ∧ count (push x (red w)) ≤ _
    cases hw : red w with
    | nil => cases x <;> simp [push, Letter.live, Letter.wt]
    | cons y v =>
      rw [hw] at ih
      cases x <;> cases y <;>
        simp [push, Letter.live, Letter.wt] at ih ⊢ <;> omega

/-- Two directed letters combine at strictly smaller weight. -/
theorem push_live {x y : Letter} (hx : x.live = true) (hy : y.live = true)
    (v : List Letter) : weight (push x (y :: v)) < weight (x :: y :: v) := by
  cases x <;> cases y <;>
    simp_all [push, Letter.live, Letter.wt] <;> omega

/-- Sum of the two section weights. -/
def mass (w : List Letter) := weight (parts w false) + weight (parts w true)

private theorem mass_cons (x : Letter) (w : List Letter) :
    mass (x :: w) + (if x.live then 1 else 0) + (if x = a then 3 else 0) =
      mass w + x.wt + (if x.live then 3 else 0) := by
  cases x <;> simp [mass, parts, pass, part, Letter.live, Letter.wt] <;> omega

private theorem section_bound {w : List Letter} {i : Bool} (h : Alternating i w) :
    mass w + count w ≤ weight w + (if i then 3 else 0) ∧
    (mass w + count w + 3 ≤ weight w + (if i then 3 else 0) ∨
      (w = [] ∧ i = false) ∨ ∃ v y, w = v ++ [y] ∧ y.live = true) := by
  induction w generalizing i with
  | nil => cases i <;> simp [mass, parts]
  | cons x w ih =>
    obtain ⟨hx, rfl, hw⟩ := (show x ≠ idle ∧ x.live = i ∧ Alternating (!i) w from h)
    obtain ⟨hle, hs⟩ := ih hw
    have ht := mass_cons x w
    simp only [count_cons, weight_cons]
    constructor
    · cases x <;> simp [Letter.live] at hx hle ht ⊢ <;> omega
    rcases hs with hs | ⟨rfl, he⟩ | ⟨v, y, rfl, hy⟩
    · left
      cases x <;> simp [Letter.live] at hx hs ht ⊢ <;> omega
    · exact Or.inr (Or.inr ⟨[], x, rfl, by simpa using he⟩)
    · exact Or.inr (Or.inr ⟨x :: v, y, rfl, hy⟩)

/-- In an alternating spelling the excess of the section weights plus
the count over the original weight is at most three. -/
theorem Reduced.bound {w : List Letter} (h : Reduced w) :
    mass w + count w ≤ weight w + 3 := by
  obtain ⟨i, hi⟩ := h
  exact (section_bound hi).1.trans (by cases i <;> simp)

/-- If the sum of the section weights fails to decrease on an alternating
spelling with a directed letter, its first and last letters are directed. -/
theorem Reduced.ends {x : Letter} {w : List Letter} (h : Reduced (x :: w))
    (hc : 0 < count (x :: w)) (hm : weight (x :: w) ≤ mass (x :: w)) :
    x.live = true ∧ ∃ v y, x :: w = v ++ [y] ∧ y.live = true := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨hle, hs⟩ := section_bound hi
  have he : x.live = i := (show x ≠ idle ∧ x.live = i ∧ Alternating (!i) w from hi).2.1
  cases i
  · simp at hle hm hc
    omega
  · refine ⟨he, ?_⟩
    rcases hs with hs | ⟨h', _⟩ | h'
    · simp at hs hm hc
      omega
    · contradiction
    · exact h'

/-- A word without directed letters acts as the identity or the root swap. -/
theorem count_zero {w : List Letter} (h : count w = 0) : eval w = 1 ∨ eval w = gen a := by
  induction w with
  | nil => exact Or.inl rfl
  | cons x w ih =>
    have hz : count w = 0 := by rw [count_cons] at h; omega
    rcases ih hz with he | he <;> cases x <;> simp [Letter.live, he] at h ⊢

/-- The counts of the two sections sum to the original count. -/
theorem count_parts (w : List Letter) (i : Bool) :
    count (parts w i) + count (parts w (!i)) = count w := by
  induction w generalizing i with
  | nil => rfl
  | cons x w ih =>
    have h := ih false
    cases x <;> cases i <;> simp [parts, pass, part, Letter.live] at h ⊢ <;> omega

/-- Alternating words beginning with a directed letter, or empty, with
directed count at most the argument. -/
def stems : ℕ → List (List Letter)
  | 0 => [[]]
  | n + 1 => [] :: [b, c, d].flatMap fun x =>
    [x] :: (stems n).map (fun v => x :: a :: v)

/-- Test list including the possible leading `a`. -/
def tails (n : ℕ) := stems n ++ (stems n).map (a :: ·)

private theorem mem_stems {w : List Letter} {n : ℕ}
    (hw : Alternating true w) (hc : count w ≤ n) : w ∈ stems n := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => exact .head _
    | cons x w =>
      rw [count_cons, (show x.live = true from (Alternating.eq_2 .. ▸ hw).2.1)] at hc
      simp at hc
  | succ n ih =>
    cases w with
    | nil => exact .head _
    | cons x w =>
      obtain ⟨_, hx, hw⟩ := (show x ≠ idle ∧ x.live = true ∧ Alternating false w from hw)
      have hmem : x ∈ [b, c, d] := by cases x <;> simp_all [Letter.live]
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨x, hmem, ?_⟩
      cases w with
      | nil => exact .head _
      | cons y w =>
        obtain ⟨hne, hy, hw'⟩ := (show y ≠ idle ∧ y.live = false ∧ Alternating true w from hw)
        have he : y = a := by cases y <;> simp_all [Letter.live]
        subst y
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨w, ih hw' (by rw [count_cons, hx] at hc; simpa [Letter.live] using hc), rfl⟩)

/-- Every reduced spelling of directed count at most `n` is in the test list. -/
theorem Reduced.mem_tails {w : List Letter} {n : ℕ} (hw : Reduced w) (hc : count w ≤ n) :
    w ∈ tails n := by
  obtain ⟨i, hi⟩ := hw
  apply List.mem_append.mpr
  cases i with
  | true => exact Or.inl (mem_stems hi hc)
  | false =>
    cases w with
    | nil => exact Or.inl (mem_stems trivial hc)
    | cons x w =>
      obtain ⟨hne, hx, hw⟩ := (show x ≠ idle ∧ x.live = false ∧ Alternating true w from hi)
      have he : x = a := by cases x <;> simp_all [Letter.live]
      subst x
      exact Or.inr (List.mem_map.mpr ⟨w, mem_stems hw (by simpa [Letter.live] using hc), rfl⟩)

end MathlibExt.GroupTheory.BinaryBranchShift
