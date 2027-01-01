/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Activate
public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Finish
public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Plays
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Completeness

If the items can be ordered with the prefix sums `T, 2T, …`, the board can be cleared: click the
stacks of the first block, then the whites of the first gadget, whose gates are now aligned, and
so on; then the white input unit, and then the layers from the bottom.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania
open Spec (runF length_runF mem_runF)

variable {a : List ℕ} {T m : ℕ}

/- The state with the stacks `cl` clicked and the whites of the first `t` gadgets gone. -/
def stA (cl : ℕ → Bool) (t : ℕ) : Pc → Bool
  | .st i => !cl i
  | .c j => decide (t ≤ j)
  | _ => true

theorem val_stA (cl : ℕ → Bool) (t : ℕ) : Val a T m (stA cl t) (2 * m) (2 * m) where
  bl r hr := by simp [stA, hr]
  br r hr := by simp [stA, hr]
  hL2 := le_rfl
  hR2 := le_rfl
  d1 := by omega
  d2 := by omega
  cd _ _ := rfl
  z _ := ⟨rfl, rfl, rfl⟩
  b _ := rfl

theorem play_stack (hm : 0 < m) {cl : ℕ → Bool} {t i : ℕ} (hi : i < a.length) (hcl : cl i = false)
    (hpos : 0 < a.getD i 0) :
    Move (bd a T m (stA cl t)) (bd a T m (stA (fun k => cl k || decide (k = i)) t)) := by
  have h := move_st (a := a) (T := T) (m := m) (val_stA cl t) rfl hi (by simp [stA, hcl]) hpos
  have e : (fun x => stA cl t x && !decide (x = .st i)) =
      stA (fun k => cl k || decide (k = i)) t := by
    funext x
    cases x <;> simp [stA]
  rw [e, bd_filter (val_stA _ _) (by omega) (by omega)] at h
  exact h

theorem play_whites (hS : a.sum = m * T) {cl : ℕ → Bool} {t : ℕ} (ht : t < m)
    (hR : Rst a (stA cl t) + (t + 1) * T = a.sum) :
    Move (bd a T m (stA cl t)) (bd a T m (stA cl (t + 1))) := by
  have hV : Val a T m (stA cl t) (2 * m) (2 * m) := val_stA cl t
  obtain ⟨E, -, hE, e⟩ := shift hV ht
  rw [hE fun i _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, Play.Nsep_full fun i _ => rfl] at e
  rw [ite_eq_left (show stA cl t .z = true from rfl), ite_eq_left
    (show stA cl t .b = true from rfl)] at e
  have h := move_c hV hS ht (by simp [stA]) rfl rfl rfl rfl (by
    have h1 : ((t + 1) * T : ℕ) = T * t + T := by ring
    have h2 : (T : ℤ) * (t : ℤ) = ((T * t : ℕ) : ℤ) := by push_cast; rfl
    rw [h2] at e
    rw [h1] at hR
    omega)
  have e : (fun x => stA cl t x && !decide (x = .c t)) = stA cl (t + 1) := by
    funext x
    cases x with
    | c j =>
      simp only [stA, Pc.c.injEq]
      by_cases h1 : t + 1 ≤ j
      · simp [h1, show t ≤ j by omega, show ¬ j = t by omega]
      · by_cases h2 : j = t
        · simp [h2]
        · simp [h2, show ¬ t ≤ j by omega, h1]
    | _ => simp [stA]
  rw [e, bd_filter (val_stA _ _) (by omega) (by omega)] at h
  exact h

/- The board after the white input unit has gone. -/
theorem play_input (hS : a.sum = m * T) {k : ℕ} (hk : m = k + 1) {cl : ℕ → Bool}
    (hcl : ∀ i < a.length, cl i = true) :
    Move (bd a T m (stA cl m))
      [alt 0 1 (2 * k + 2) ++ (List.replicate (4 * a.sum) 1 ++
          (List.range' 0 (k + 1)).flatMap (layL T (margin a.sum m) m)),
        alt 1 0 (2 * k + 1) ++ (List.range' 0 (k + 1)).flatMap (layR T (margin a.sum m) m)] := by
  have hV : Val a T m (stA cl m) (2 * m) (2 * m) := val_stA cl m
  have hR : Rst a (stA cl m) = 0 := by
    rw [Rst_eq]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [stA, hcl i (Finset.mem_range.1 hi)]
  have h := move_z hV hS (by omega) rfl hR (fun j hj => by simp [stA, hj]) rfl
  set P : Pc → Bool := fun x => stA cl m x && !decide (x = .z ∨ x = .br (2 * m - 1)) with hP
  have hV' : Val a T m P (2 * m) (2 * m - 1) := by
    refine ⟨fun r hr => ?_, fun r hr => ?_, le_rfl, by omega, by omega, by omega, fun j hc => ?_,
      fun hz => ?_, fun _ => rfl⟩
    · simp [hP, stA, hr]
    · simp only [hP, stA, Bool.true_and, Pc.br.injEq, reduceCtorEq, false_or]
      rw [← decide_not]
      exact decide_eq_decide.2 (by omega)
    · simp [hP, stA]
    · simp [hP] at hz
  have pz : P .z = false := by simp [hP]
  have pb : P .b = true := by simp [hP, stA]
  have pst : ∀ i < a.length, P (.st i) = false := fun i hi => by simp [hP, stA, hcl i hi]
  rw [bd_filter hV' (by omega) (by omega)] at h
  have e1 : ((List.range (2 * m)).map Pc.bl).map Pc.col = alt 0 1 (2 * m) := by
    simp only [List.map_map, alt]; rfl
  have e2 : ((List.range (2 * m - 1)).map Pc.br).map Pc.col = alt 1 0 (2 * m - 1) := by
    simp only [List.map_map, alt]; rfl
  -- the gadgets without their whites
  have pg : ∀ j < m, P (.gl j) = true ∧ P (.gr j) = true ∧ P (.c j) = false ∧ P (.d j) = true ∧
      P (.ul j) = true ∧ P (.ur j) = true ∧ P (.s j) = true := fun j hj => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hP, stA, hj]
  have g1 : (gads (spL a T m) P m).map Pc.col =
      (List.range' 0 (k + 1)).flatMap (layL T (margin a.sum m) m) := by
    unfold gads
    rw [List.filter_flatMap, List.map_flatMap, List.range_eq_range', hk]
    refine List.flatMap_congr fun j hj => ?_
    have hj' : j < m := by have := List.mem_range'_1.1 hj; omega
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := pg j hj'
    rw [← hk, Spec.filter_gad (hV'.cd j)]
    simp only [runF, Spec.midF, layL]
    rw [ite_eq_left (show P ((spL a T m).G j) = true from q1), ite_eq_right (by simp [q3]),
      ite_eq_left q4,
      ite_eq_left (show P ((spL a T m).U j) = true from q5), ite_eq_left q7]
    simp only [spL, List.map_append, List.map_replicate, Pc.col]
    rw [← List.replicate_add, ← List.replicate_add]
    congr 2
    omega
  have g2 : (gads (spR a T m) P m).map Pc.col =
      (List.range' 0 (k + 1)).flatMap (layR T (margin a.sum m) m) := by
    unfold gads
    rw [List.filter_flatMap, List.map_flatMap, List.range_eq_range', hk]
    refine List.flatMap_congr fun j hj => ?_
    have hj' : j < m := by have := List.mem_range'_1.1 hj; omega
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := pg j hj'
    rw [← hk, Spec.filter_gad (hV'.cd j)]
    simp only [runF, Spec.midF, layR]
    rw [ite_eq_left (show P ((spR a T m).G j) = true from q2), ite_eq_right (by simp [q3]),
      ite_eq_left q4,
      ite_eq_left (show P ((spR a T m).U j) = true from q6), ite_eq_left q7]
    simp only [spR, List.map_append, List.map_replicate, Pc.col]
    rw [← List.replicate_add, ← List.replicate_add]
    congr 2
    omega
  have g3 : (List.range a.length).flatMap (stk a P) = [] := by
    refine List.flatMap_eq_nil_iff.2 fun i hi => ?_
    simp [stk, runF, pst i (List.mem_range.1 hi), pz]
  have f1 := congrArg (List.map Pc.col) (colL_eq hV')
  have f2 := congrArg (List.map Pc.col) (colR_eq hV')
  rw [List.map_append, e1, List.map_append, g1, ite_eq_right (by simp [pz]), runF, ite_eq_left pb,
    List.map_replicate] at f1
  rw [List.map_append, e2, List.map_append, g2, g3] at f2
  simp only [runF, ite_eq_right (show ¬ P .z = true by simp [pz]), List.append_nil, List.map_nil,
    List.nil_append] at f2
  have e3 : bd a T m P = [alt 0 1 (2 * k + 2) ++ (List.replicate (4 * a.sum) 1 ++
          (List.range' 0 (k + 1)).flatMap (layL T (margin a.sum m) m)),
        alt 1 0 (2 * k + 1) ++ (List.range' 0 (k + 1)).flatMap (layR T (margin a.sum m) m)] := by
    unfold bd
    rw [f1, f2, show 2 * m = 2 * k + 2 by omega, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
    rfl
  rwa [e3] at h

/- **Completeness of the construction.** Let `m` be positive, and let the items be positive and have
the total `m * T`. If some order of them has the prefix sums `T, 2T, …, mT`, then the board can be
cleared. -/
theorem complete (hm : 0 < m) (hS : a.sum = m * T) (hpos : ∀ x ∈ a, 1 ≤ x) (h : SumOrd a T m) :
    ClickomaniaFeasible (board a T m) := by
  obtain ⟨g, hg, hsum⟩ := h
  have hpos' : ∀ i < a.length, 0 < a.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact hpos _ (List.getElem_mem hi)
  -- the state after the first `t` blocks
  have blocks : ∀ t ≤ m, Relation.ReflTransGen Move (board a T m)
      (bd a T m (stA (fun i => decide (g i < t)) t)) := fun t => by
    induction t with
    | zero =>
      intro _
      have : (fun _ => true : Pc → Bool) = stA (fun i => decide (g i < 0)) 0 := by
        funext x; cases x <;> simp [stA]
      rw [board_eq_bd, this]
    | succ t ih =>
      intro ht
      -- click the stacks of block `t`
      have inblock : ∀ k ≤ a.length, Relation.ReflTransGen Move (board a T m)
          (bd a T m (stA (fun i => decide (g i < t) || (decide (g i = t) && decide (i < k))) t)) :=
        fun k => by
          induction k with
          | zero =>
            intro _
            have : (fun i => decide (g i < t) || (decide (g i = t) && decide (i < 0))) =
                fun i => decide (g i < t) := by funext i; simp
            rw [this]; exact ih (by omega)
          | succ k ihk =>
            intro hk
            refine (ihk (by omega)).trans ?_
            by_cases hgk : g k = t
            · have := play_stack (a := a) (T := T) (m := m) hm (t := t)
                (cl := fun i => decide (g i < t) || (decide (g i = t) && decide (i < k)))
                (i := k) (by omega) (by simp [hgk]) (hpos' k (by omega))
              have e : (fun i => (decide (g i < t) || (decide (g i = t) && decide (i < k))) ||
                  decide (i = k)) =
                  fun i => decide (g i < t) || (decide (g i = t) && decide (i < k + 1)) := by
                funext i
                rcases Nat.lt_trichotomy i k with h1 | h1 | h1
                · simp [h1, show i < k + 1 by omega, show ¬ i = k by omega]
                · subst h1; simp [hgk]
                · simp [show ¬ i < k by omega, show ¬ i < k + 1 by omega, show ¬ i = k by omega]
              rw [e] at this
              exact .single this
            · have e : (fun i => decide (g i < t) || (decide (g i = t) && decide (i < k))) =
                  fun i => decide (g i < t) || (decide (g i = t) && decide (i < k + 1)) := by
                funext i
                rcases Nat.lt_trichotomy i k with h1 | h1 | h1
                · simp [h1, show i < k + 1 by omega]
                · subst h1; simp [hgk]
                · simp [show ¬ i < k by omega, show ¬ i < k + 1 by omega]
              rw [e]
      have e : bd a T m (stA (fun i => decide (g i < t) ||
          (decide (g i = t) && decide (i < a.length))) t) =
          bd a T m (stA (fun i => decide (g i < t + 1)) t) := by
        refine bd_congr fun x hx => ?_
        have hst : ∀ i, x = .st i → i < a.length := fun i hi => by
          subst hi
          rcases hx with hx | hx
          · rcases names_left hx with ⟨_, e⟩ | e | e | ⟨_, _, e | e | e | e | e⟩ <;>
              exact absurd e (by simp)
          · rcases names_right hx with ⟨_, e⟩ | e | ⟨i', hi', e⟩ | ⟨_, _, e | e | e | e | e⟩
            · exact absurd e (by simp)
            · exact absurd e (by simp)
            · simp only [Pc.st.injEq] at e; exact e ▸ hi'
            all_goals exact absurd e (by simp)
        cases x with
        | st i =>
          have := hst i rfl
          simp only [stA, this, decide_true, Bool.and_true]
          congr 1
          rw [← Bool.decide_or]
          exact decide_eq_decide.2 (by omega)
        | _ => rfl
      have h1 := inblock a.length le_rfl
      rw [e] at h1
      refine h1.tail (play_whites hS (by omega) ?_)
      -- the total of the clicked stacks
      have h2 := hsum (t + 1) ht
      rw [Finset.sum_filter] at h2
      rw [Rst_eq, sum_eq_range, ← h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h3 : g i < t + 1 <;> simp [stA, h3]
  have h1 := blocks m le_rfl
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h2 := play_input (a := a) (T := T) (m := m) hS hk (cl := fun i => decide (g i < m))
    fun i hi => by simpa using hg i hi
  refine (h1.tail h2).trans (clear_layers (by rw [← hS]; unfold margin; omega) k 0 _ (by omega) ?_)
  unfold margin; omega

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
