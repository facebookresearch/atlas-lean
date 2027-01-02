/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Base
public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.TwoRuns

/-!
# The second half of the intended play

When every gadget has lost its whites, the board is a checkerboard base below alternating red and
white layers, and it is cleared from the bottom: each click takes the lowest layer with the top
tiles of the base that touch it.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania

/- One click on the lowest layer: runs of `x` in both columns, resting on tiles of the other
color `y` (or on nothing) and under runs of `y` that are long enough. -/
theorem move_layer {A A' C C' : List ℕ} {x y k k' l l' : ℕ} (hxy : x ≠ y) (hk : 0 < k)
    (hA : ∀ r, A.length = r + 1 → A[r]? = some y) (hA' : ∀ r, A'.length = r + 1 → A'[r]? = some y)
    (hC : C = [] ∨ ∃ D, 0 < l ∧ C = List.replicate l y ++ D)
    (hC' : C' = [] ∨ ∃ D, 0 < l' ∧ C' = List.replicate l' y ++ D)
    (h1 : A.length = A'.length ∨ (A.length = A'.length + 1 ∧ 2 ≤ k'))
    (h2 : A.length + k ≤ A'.length + k' + l') (h3 : A'.length + k' ≤ A.length + k + l ∨ C = [])
    (hk' : 0 < k') :
    Move [A ++ List.replicate k x ++ C, A' ++ List.replicate k' x ++ C']
      ([A ++ C, A' ++ C'].filter fun col => !col.isEmpty) := by
  have hne : ∀ {z : ℕ}, z = y → some z ≠ some x := fun hz h =>
    hxy (by rw [← hz]; exact (Option.some.inj h).symm)
  -- the tiles above a run
  have above : ∀ {A C : List ℕ} {k l r : ℕ}, (C = [] ∨ ∃ D, 0 < l ∧ C = List.replicate l y ++ D) →
      A.length + k ≤ r → r < A.length + k + l ∨ C = [] ∨ r = A.length + k →
      (A ++ List.replicate k x ++ C)[r]? ≠ some x := fun {A C k l r} hC hr1 hr2 => by
    have hlen : (A ++ List.replicate k x).length = A.length + k := by simp
    rw [List.getElem?_append_right (by rw [hlen]; exact hr1), hlen]
    rcases hC with rfl | ⟨D, hl, rfl⟩
    · simp
    · have hr : r < A.length + k + l := by
        rcases hr2 with h | h | h
        · exact h
        · simp at h; omega
        · omega
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
        ite_eq_left (by omega)]
      exact hne rfl
  have below : ∀ {A C : List ℕ} {k : ℕ}, (∀ r, A.length = r + 1 → A[r]? = some y) →
      ∀ r, A.length = r + 1 → (A ++ List.replicate k x ++ C)[r]? ≠ some x := by
    intro A C k hA r hr
    rw [List.append_assoc, List.getElem?_append_left (by omega), hA r hr]
    exact hne rfl
  refine move_twoRuns (x := x) (fun z hz => List.eq_of_mem_replicate hz)
    (fun z hz => List.eq_of_mem_replicate hz) (by simp; omega) (below hA) ?_ (below hA')
      (fun _ => ?_)
    (fun r r1 r2 hn => ?_) (fun r r1 r2 hn => ?_) (fun _ => ?_) ?_
  · rw [List.length_replicate]; exact above hC le_rfl (.inr (.inr rfl))
  · rw [List.length_replicate]; exact above hC' le_rfl (.inr (.inr rfl))
  · rw [List.length_replicate] at r2 hn
    exact above hC' (by omega) (.inl (by omega))
  · rw [List.length_replicate] at r2 hn
    rcases Nat.lt_or_ge r A.length with h | h
    · rw [List.append_assoc, List.getElem?_append_left h, hA r (by omega)]
      exact hne rfl
    · refine above hC (by omega) ?_
      rcases h3 with h3 | h3
      · exact .inl (by omega)
      · exact .inr (.inl h3)
  · simp only [List.length_replicate]
    exact ⟨A.length, le_rfl, by omega, by omega, by omega⟩
  · simp only [List.length_replicate]; omega

/- The layers of gadget `j` once its whites are gone. -/
def layL (T Φ m j : ℕ) : List ℕ :=
  List.replicate (Φ + m + 7) 1 ++ List.replicate (4 * ((j + 1) * T) + Φ + 1) 0

def layR (T Φ m j : ℕ) : List ℕ :=
  List.replicate (Φ + m + 7) 1 ++
    List.replicate (4 * (if j + 1 < m then (j + 2) * T else 0) + Φ + 1) 0

theorem alt_top {x y h r : ℕ} (hr : (alt x y h).length = r + 1) :
    (alt x y h)[r]? = some (if r % 2 = 0 then x else y) := by
  rw [alt_length] at hr
  exact alt_getElem? (by omega)

/- **The layers are cleared from the bottom.** -/
theorem clear_layers {T Φ m : ℕ} (hΦ : 4 * (m * T) ≤ Φ) : ∀ k j e, j + (k + 1) = m → e ≤ Φ →
    Relation.ReflTransGen Move
      [alt 0 1 (2 * k + 2) ++ (List.replicate e 1 ++ (List.range' j (k + 1)).flatMap (layL T Φ m)),
        alt 1 0 (2 * k + 1) ++ (List.range' j (k + 1)).flatMap (layR T Φ m)] [] := by
  intro k
  induction k with
  | zero =>
    intro j e hj he
    have hjT : (j + 1) * T = m * T := by rw [hj]
    have e1 : (List.range' j (0 + 1)).flatMap (layL T Φ m) = layL T Φ m j := by simp
    have e2 : (List.range' j (0 + 1)).flatMap (layR T Φ m) = layR T Φ m j := by simp
    rw [e1, e2]
    -- the red layer
    have s1 : [alt 0 1 (2 * 0 + 2) ++ (List.replicate e 1 ++ layL T Φ m j),
        alt 1 0 (2 * 0 + 1) ++ layR T Φ m j] =
        [alt 0 1 1 ++ List.replicate (1 + e + (Φ + m + 7)) 1 ++
            List.replicate (4 * ((j + 1) * T) + Φ + 1) 0,
          alt 1 0 0 ++ List.replicate (1 + (Φ + m + 7)) 1 ++ List.replicate (Φ + 1) 0] := by
      rw [show 2 * 0 + 2 = 1 + 1 from rfl, alt_succ 0 1 1, show 2 * 0 + 1 = 0 + 1 from rfl,
        alt_succ 1 0 0,
        List.replicate_add, List.replicate_add, List.replicate_add 1]
      simp only [layL, layR, ite_eq_right (show ¬ j + 1 < m by omega), List.append_assoc]
      simp
    have m1 := move_layer (A := alt 0 1 1) (A' := alt 1 0 0) (x := 1) (y := 0)
      (k := 1 + e + (Φ + m + 7)) (k' := 1 + (Φ + m + 7))
      (C := List.replicate (4 * ((j + 1) * T) + Φ + 1) 0) (C' := List.replicate (Φ + 1) 0)
      (l := 4 * ((j + 1) * T) + Φ + 1) (l' := Φ + 1) (by omega) (by omega)
      (fun r hr => by rw [alt_top hr]; rw [alt_length] at hr; simp; omega) (fun r hr => by
        rw [alt_length] at hr; omega)
      (.inr ⟨[], by omega, by simp⟩) (.inr ⟨[], by omega, by simp⟩)
      (.inr ⟨by simp [alt_length], by omega⟩) (by simp only [alt_length]; omega)
      (.inl (by simp only [alt_length]; omega)) (by omega)
    -- the white layer
    have m2 := move_layer (A := []) (A' := []) (C := []) (C' := []) (x := 0) (y := 1)
      (k := 1 + (4 * ((j + 1) * T) + Φ + 1)) (k' := Φ + 1) (l := 0) (l' := 4 * ((j + 1) * T) + 1)
      (by omega) (by omega)
      (fun r hr => by simp at hr) (fun r hr => by simp at hr) (.inl rfl) (.inl rfl) (.inl rfl)
      (by simp only [List.length_nil]; omega) (.inr rfl) (by omega)
    rw [s1]
    refine .head m1 (.single ?_)
    have s2 : [alt 0 1 1 ++ List.replicate (4 * ((j + 1) * T) + Φ + 1) 0,
        alt 1 0 0 ++ List.replicate (Φ + 1) 0].filter (fun col => !col.isEmpty) =
        [[] ++ List.replicate (1 + (4 * ((j + 1) * T) + Φ + 1)) 0 ++ [],
          [] ++ List.replicate (Φ + 1) 0 ++ []] := by
      rw [List.replicate_add 1]
      simp [alt, List.replicate_succ]
    rw [s2]
    simpa using m2
  | succ k ih =>
    intro j e hj he
    have hjT : (j + 1) * T + T ≤ m * T := by
      calc (j + 1) * T + T = (j + 1 + 1) * T := (Nat.succ_mul (j + 1) T).symm
        _ ≤ m * T := Nat.mul_le_mul_right _ (by omega)
    have hjT2 : (j + 2) * T = (j + 1) * T + T := Nat.succ_mul (j + 1) T
    have e1 : (List.range' j (k + 1 + 1)).flatMap (layL T Φ m) =
        layL T Φ m j ++ (List.range' (j + 1) (k + 1)).flatMap (layL T Φ m) := by
      rw [List.range'_succ, List.flatMap_cons]
    have e2 : (List.range' j (k + 1 + 1)).flatMap (layR T Φ m) =
        layR T Φ m j ++ (List.range' (j + 1) (k + 1)).flatMap (layR T Φ m) := by
      rw [List.range'_succ, List.flatMap_cons]
    rw [e1, e2]
    set RL := (List.range' (j + 1) (k + 1)).flatMap (layL T Φ m) with hRL
    set RR := (List.range' (j + 1) (k + 1)).flatMap (layR T Φ m) with hRR
    have r1 : ∃ D, RL = List.replicate (Φ + m + 7) 1 ++ D := by
      rw [hRL, List.range'_succ, List.flatMap_cons, layL, List.append_assoc]; exact ⟨_, rfl⟩
    have r2 : ∃ D, RR = List.replicate (Φ + m + 7) 1 ++ D := by
      rw [hRR, List.range'_succ, List.flatMap_cons, layR, List.append_assoc]; exact ⟨_, rfl⟩
    obtain ⟨DL, hDL⟩ := r1
    obtain ⟨DR, hDR⟩ := r2
    -- the red layer
    have s1 : [alt 0 1 (2 * (k + 1) + 2) ++ (List.replicate e 1 ++ (layL T Φ m j ++ RL)),
        alt 1 0 (2 * (k + 1) + 1) ++ (layR T Φ m j ++ RR)] =
        [alt 0 1 (2 * k + 3) ++ List.replicate (1 + e + (Φ + m + 7)) 1 ++
            (List.replicate (4 * ((j + 1) * T) + Φ + 1) 0 ++ RL),
          alt 1 0 (2 * k + 2) ++ List.replicate (1 + (Φ + m + 7)) 1 ++
            (List.replicate (4 * ((j + 2) * T) + Φ + 1) 0 ++ RR)] := by
      rw [show 2 * (k + 1) + 2 = 2 * k + 3 + 1 by omega, alt_succ 0 1 (2 * k + 3),
        show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega, alt_succ 1 0 (2 * k + 2),
        List.replicate_add, List.replicate_add, List.replicate_add 1]
      simp only [layL, layR, ite_eq_left (show j + 1 < m by omega), List.append_assoc]
      rw [ite_eq_right (show ¬ (2 * k + 3) % 2 = 0 by omega),
        ite_eq_left (show (2 * k + 2) % 2 = 0 by omega)]
      simp
    have m1 := move_layer (A := alt 0 1 (2 * k + 3)) (A' := alt 1 0 (2 * k + 2)) (x := 1) (y := 0)
      (k := 1 + e + (Φ + m + 7)) (k' := 1 + (Φ + m + 7))
      (C := List.replicate (4 * ((j + 1) * T) + Φ + 1) 0 ++ RL)
      (C' := List.replicate (4 * ((j + 2) * T) + Φ + 1) 0 ++ RR) (l := 4 * ((j + 1) * T) + Φ + 1)
      (l' := 4 * ((j + 2) * T) + Φ + 1) (by omega) (by omega)
      (fun r hr => by
        rw [alt_top hr]; rw [alt_length] at hr; rw [ite_eq_left (show r % 2 = 0 by omega)])
      (fun r hr => by
        rw [alt_top hr]; rw [alt_length] at hr; rw [ite_eq_right (show ¬ r % 2 = 0 by omega)])
      (.inr ⟨RL, by omega, rfl⟩) (.inr ⟨RR, by omega, rfl⟩)
      (.inr ⟨by simp [alt_length], by omega⟩) (by simp only [alt_length]; omega)
      (.inl (by simp only [alt_length]; omega)) (by omega)
    rw [s1]
    refine .head m1 ?_
    -- the white layer
    have s2 : [alt 0 1 (2 * k + 3) ++ (List.replicate (4 * ((j + 1) * T) + Φ + 1) 0 ++ RL),
        alt 1 0 (2 * k + 2) ++ (List.replicate (4 * ((j + 2) * T) + Φ + 1) 0 ++ RR)].filter
          (fun col => !col.isEmpty) =
        [alt 0 1 (2 * k + 2) ++ List.replicate (1 + (4 * ((j + 1) * T) + Φ + 1)) 0 ++ RL,
          alt 1 0 (2 * k + 1) ++ List.replicate (1 + (4 * ((j + 2) * T) + Φ + 1)) 0 ++ RR] := by
      rw [show 2 * k + 3 = 2 * k + 2 + 1 by omega, alt_succ 0 1 (2 * k + 2),
        show 2 * k + 2 = 2 * k + 1 + 1 by omega, alt_succ 1 0 (2 * k + 1), List.replicate_add 1,
        List.replicate_add 1, ite_eq_left (show (2 * k + 1 + 1) % 2 = 0 by omega),
        ite_eq_right (show ¬ (2 * k + 1) % 2 = 0 by omega)]
      simp
    rw [s2]
    have m2 := move_layer (A := alt 0 1 (2 * k + 2)) (A' := alt 1 0 (2 * k + 1)) (x := 0) (y := 1)
      (k := 1 + (4 * ((j + 1) * T) + Φ + 1)) (k' := 1 + (4 * ((j + 2) * T) + Φ + 1))
      (C := RL) (C' := RR) (l := Φ + m + 7) (l' := Φ + m + 7) (by omega) (by omega)
      (fun r hr => by
        rw [alt_top hr]; rw [alt_length] at hr; rw [ite_eq_right (show ¬ r % 2 = 0 by omega)])
      (fun r hr => by
        rw [alt_top hr]; rw [alt_length] at hr; rw [ite_eq_left (show r % 2 = 0 by omega)])
      (.inr ⟨DL, by omega, hDL⟩) (.inr ⟨DR, by omega, hDR⟩)
      (.inr ⟨by simp [alt_length], by omega⟩) (by simp only [alt_length]; omega)
      (.inl (by simp only [alt_length]; omega)) (by omega)
    refine .head m2 ?_
    have s3 : [alt 0 1 (2 * k + 2) ++ RL, alt 1 0 (2 * k + 1) ++ RR].filter
        (fun col => !col.isEmpty) = [alt 0 1 (2 * k + 2) ++ (List.replicate 0 1 ++ RL),
          alt 1 0 (2 * k + 1) ++ RR] := by
      rw [show 2 * k + 2 = 2 * k + 1 + 1 by omega, alt_succ 0 1 (2 * k + 1), alt_succ 1 0 (2 * k)]
      simp
    rw [s3]
    exact ih (j + 1) 0 (by omega) (Nat.zero_le _)

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
