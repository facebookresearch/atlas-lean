/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.ModularChains

/-!
# Rectangular reductions of Hessenberg cuts

On a flat interval, consecutive changes can be made along its width or along its height.
The two chains start with the same two functions. Their common first difference gives the
rectangle reduction for every modular invariant, even when the original cut is not a midpoint.

## References

* [A. Abreu and A. Nigro, *Chromatic symmetric functions from the modular law*
  (Propositions 2.2–2.4)][abreuNigro2021modular].
-/

namespace StanleyStembridge.Hessenberg

/-- Data for sliding a plateau of a conjugate Hessenberg function. The input interval is
`[left, right)` at value `v`; `bottom < v` is the alternative first value. -/
public structure Rectangle {n : ℕ} (e : Hessenberg n) where
  /-- First input of the plateau (zero based). -/
  left : ℕ
  /-- End of the plateau, excluded. -/
  right : ℕ
  /-- Common cut value. -/
  v : ℕ
  /-- Lower endpoint of the vertical interpolation. -/
  bottom : ℕ
  /-- The plateau is nonempty. -/
  width_pos : left < right
  /-- The input interval is contained in the diagram. -/
  right_le : right ≤ n
  /-- The alternative cut is smaller than the original one. -/
  depth_pos : bottom < v
  /-- The plateau may be raised by one without exceeding the vertex index. -/
  room : v < left
  /-- Earlier cuts are at most the alternative first value. -/
  before : ∀ k : Fin n, k.val < left → e.cut k ≤ bottom
  /-- The original function is constant on the plateau. -/
  inside : ∀ k : Fin n, left ≤ k.val → k.val < right → e.cut k = v
  /-- Later cuts exceed the plateau value. -/
  after : ∀ k : Fin n, right ≤ k.val → v < e.cut k
  /-- No cut separates two neighboring vertices internal to the plateau. -/
  no_cut : ∀ k : Fin n, ¬ (left < e.cut k ∧ e.cut k < right)
  /-- At indices from `bottom` through `v` the cut does not change. -/
  flat : ∀ a b : Fin n, bottom ≤ a.val → a.val ≤ v → bottom ≤ b.val → b.val ≤ v → e.cut a = e.cut b

namespace Rectangle

variable {n : ℕ} {e : Hessenberg n}

private def patch (s : Rectangle e) (split a b : ℕ) (ha : s.bottom ≤ a) (hab : a ≤ b)
    (hb : b ≤ s.v + 1) : Hessenberg n where
  cut k := if k.val < s.left ∨ s.right ≤ k.val then e.cut k else if k.val < split then a else b
  bound k := by
    have h := e.bound k
    have hr := s.room
    split_ifs <;> omega
  mono i j hij := by
    change i.val ≤ j.val at hij
    dsimp only
    have hm := e.mono (show i ≤ j from hij)
    have hi := s.before i
    have hj := s.after j
    split_ifs <;> omega

private def row (s : Rectangle e) (k : ℕ) : Hessenberg n :=
  patch s (s.left + k) s.v (s.v + 1) s.depth_pos.le (by omega) le_rfl

private def column (s : Rectangle e) (k : ℕ) : Hessenberg n :=
  patch s (s.left + 1) (max s.bottom (s.v + 1 - k)) (s.v + 1)
    (Nat.le_max_left ..) (max_le (by have h := s.depth_pos; omega) (Nat.sub_le ..)) le_rfl

private theorem row_triple (s : Rectangle e) (k : ℕ) (hk : s.left + k + 2 ≤ s.right) :
    ModularTriple (row s (k + 2)) (row s (k + 1)) (row s k) := by
  have hR := s.right_le
  have hr := s.room
  let i : Fin n := ⟨s.left + k, by omega⟩
  let j : Fin n := ⟨s.left + k + 1, by omega⟩
  let t : Fin n := ⟨s.v, by omega⟩
  apply ModularTriple.neighboringInputs i j t rfl
  · intro m h
    have hn := s.no_cut m
    simp only [row, patch, j] at h
    split_ifs at h <;> omega
  · simp only [RaiseAt, row, patch, j, t]
    refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, fun z h => ?_⟩
    have hne : z.val ≠ s.left + k + 1 := Fin.val_ne_of_ne h
    split_ifs <;> omega
  · simp only [RaiseAt, row, patch, i, t]
    refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, fun z h => ?_⟩
    have hne : z.val ≠ s.left + k := Fin.val_ne_of_ne h
    split_ifs <;> omega

private theorem column_triple (s : Rectangle e) (k : ℕ) (hk : k + 2 ≤ s.v + 1 - s.bottom) :
    ModularTriple (column s (k + 2)) (column s (k + 1)) (column s k) := by
  have hR := s.right_le
  have hr := s.room
  have hw := s.width_pos
  let i : Fin n := ⟨s.left, by omega⟩
  let a : Fin n := ⟨s.v - k - 1, by omega⟩
  let b : Fin n := ⟨s.v - k, by omega⟩
  apply ModularTriple.consecutiveCuts i a b (show s.v - k = s.v - k - 1 + 1 by omega)
  · have he := s.flat a b (show s.bottom ≤ s.v - k - 1 by omega) (by dsimp [a]; omega)
      (show s.bottom ≤ s.v - k by omega) (by dsimp [b]; omega)
    have ha : a.val < s.left := by dsimp [a]; omega
    have hb : b.val < s.left := by dsimp [b]; omega
    simpa [column, patch, ha, hb] using he
  · simp only [RaiseAt, column, patch, i, a, Nat.max_def]
    refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, fun z h => ?_⟩
    have hne : z.val ≠ s.left := Fin.val_ne_of_ne h
    split_ifs <;> omega
  · simp only [RaiseAt, column, patch, i, b, Nat.max_def]
    refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, fun z h => ?_⟩
    have hne : z.val ≠ s.left := Fin.val_ne_of_ne h
    split_ifs <;> omega

private theorem cut_ext {p q : Hessenberg n} (h : ∀ k, p.cut k = q.cut k) : p = q := by
  cases p; cases q; congr; exact funext h

private theorem base_eq (s : Rectangle e) : column s 0 = row s 0 := by
  apply cut_ext
  intro k
  have h := s.depth_pos
  simp only [row, column, patch, Nat.max_def]
  split_ifs <;> omega

private theorem first_eq (s : Rectangle e) : column s 1 = row s 1 := by
  apply cut_ext
  intro k
  have h := s.depth_pos
  simp only [row, column, patch, Nat.max_def]
  split_ifs <;> omega

private theorem width_eq (s : Rectangle e) : row s (s.right - s.left) = e := by
  apply cut_ext
  intro k
  have h := s.width_pos
  have he := s.inside k
  simp only [row, patch]
  split_ifs <;> omega

/-- Endpoint with every cut of the plateau raised by one. -/
public def raised (s : Rectangle e) : Hessenberg n := row s 0

/-- Endpoint with the first plateau cut lowered to `bottom` and the others raised by one. -/
public def slid (s : Rectangle e) : Hessenberg n := column s (s.v + 1 - s.bottom)

/-- The raised endpoint adds one on the plateau and keeps every other cut unchanged. -/
public theorem raised_cut (s : Rectangle e) (z : Fin n) : s.raised.cut z =
    if s.left ≤ z.val ∧ z.val < s.right then s.v + 1 else e.cut z := by
  simp only [raised, row, patch]
  split_ifs <;> omega

/-- The slid endpoint lowers the first plateau value and raises each remaining plateau value. -/
public theorem slid_cut (s : Rectangle e) (z : Fin n) : s.slid.cut z = if z.val = s.left then
    s.bottom else if s.left ≤ z.val ∧ z.val < s.right then s.v + 1 else e.cut z := by
  have hw := s.width_pos
  have hd := s.depth_pos
  simp only [slid, column, patch, Nat.max_def]
  split_ifs <;> omega

/-- The difference between a modular invariant on the original plateau and on `raised`,
multiplied by the vertical chain length, is the plateau width times the difference between
the values on `slid` and `raised`. -/
public theorem reduce {A : Type*} [AddCommGroup A] (F : Hessenberg n → A)
    (hF : SatisfiesModularLaw F) (s : Rectangle e) :
    (s.v + 1 - s.bottom) • (F e - F s.raised) = (s.right - s.left) • (F s.slid - F s.raised) := by
  have hh := interpolate_chain F hF (row s) (N := s.right - s.left)
    (fun k hk => row_triple s k (by omega)) _ le_rfl
  have hv := interpolate_chain F hF (column s) (column_triple s) _ le_rfl
  rw [width_eq] at hh
  rw [base_eq, first_eq] at hv
  change _ • (F e - F (row s 0)) = _ • (F (column s _) - F (row s 0))
  rw [hh, hv, add_sub_cancel_left, add_sub_cancel_left, smul_smul, smul_smul, Nat.mul_comm]

end Rectangle
end StanleyStembridge.Hessenberg
