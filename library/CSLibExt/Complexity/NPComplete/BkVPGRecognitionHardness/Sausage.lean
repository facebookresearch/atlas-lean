/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Straight
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Two paths meeting in order

Two grid paths with the same ends and at most one bend in total are equal. Hence if two grid
paths with at most `k` bends each meet at `k + 1` points that come in the same order along both,
and the two pieces between consecutive meeting points always differ, every piece pair uses two
bends, and neither path bends after the last meeting point.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

private theorem bends_cons_le (a : ℕ × ℕ) : ∀ L : List (ℕ × ℕ), bends L ≤ bends (a :: L)
  | [] => by simp [bends_nil]
  | [b] => by simp [bends_pair, bends_singleton]
  | b :: c :: L => by rw [bends_cons_cons_cons]; omega

/- Cutting a list at index `i`, the point `P[i]` going to both halves, adds no bend. -/
private theorem bends_take_drop : ∀ (P : List (ℕ × ℕ)) (i : ℕ),
    bends (P.take (i + 1)) + bends (P.drop i) ≤ bends P
  | [], _ => by simp [bends_nil]
  | a :: P, 0 => by simp [bends_singleton]
  | a :: P, i + 1 => by
    have ih := bends_take_drop P i
    rw [List.take_succ_cons, List.drop_succ_cons]
    rcases P with _ | ⟨b, _ | ⟨c, P⟩⟩
    · simp [bends_nil, bends_singleton]
    · rcases i with _ | i <;> simp [bends_pair, bends_singleton, bends_nil]
    · rcases i with _ | i
      · simp only [zero_add, List.take_succ_cons, List.take_zero, List.drop_zero] at ih ⊢
        rw [bends_pair]
        have := bends_cons_le a (b :: c :: P)
        omega
      · simp only [List.take_succ_cons] at ih ⊢
        rw [bends_cons_cons_cons, bends_cons_cons_cons a b c P]
        omega

/- The part of `P` from index `i` to index `j`, both included. -/
def sub (P : List (ℕ × ℕ)) (i j : ℕ) : List (ℕ × ℕ) := (P.drop i).take (j + 1 - i)

private theorem bends_sub_drop (P : List (ℕ × ℕ)) {i j : ℕ} (hij : i ≤ j) :
    bends (sub P i j) + bends (P.drop j) ≤ bends (P.drop i) := by
  have h := bends_take_drop (P.drop i) (j - i)
  rw [List.drop_drop, show i + (j - i) = j by omega] at h
  unfold sub
  rwa [show j + 1 - i = j - i + 1 by omega]

private theorem bends_drop_le (P : List (ℕ × ℕ)) (i : ℕ) : bends (P.drop i) ≤ bends P := by
  have := bends_take_drop P i
  omega

/- For cut indices that never decrease, the bends of the pieces and of the rest add up to at most
the bends of the list from the first cut on. -/
private theorem sum_bends_sub (P : List (ℕ × ℕ)) (f : ℕ → ℕ) (hf : Monotone f) : ∀ k : ℕ,
    (∑ t ∈ Finset.range k, bends (sub P (f t) (f (t + 1)))) + bends (P.drop (f k)) ≤
      bends (P.drop (f 0))
  | 0 => by simp
  | k + 1 => by
    have ih := sum_bends_sub P f hf k
    have h := bends_sub_drop P (hf (Nat.le_succ k))
    simp only [Nat.succ_eq_add_one] at h
    rw [Finset.sum_range_succ]
    omega

/- A unit step in one of the four directions. -/
private def Step : Fin 4 → (ℕ × ℕ) → (ℕ × ℕ) → Prop
  | 0, a, b => b = (a.1 + 1, a.2)
  | 1, a, b => a = (b.1 + 1, b.2)
  | 2, a, b => b = (a.1, a.2 + 1)
  | 3, a, b => a = (b.1, b.2 + 1)

private theorem step_of_gridAdj {a b : ℕ × ℕ} (h : GridAdj a b) : ∃ d, Step d a b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [GridAdj] at h
  rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
  · exact ⟨2, by simp [Step, h]⟩
  · exact ⟨3, by simp [Step, h]⟩
  · exact ⟨0, by simp [Step, h]⟩
  · exact ⟨1, by simp [Step, h]⟩

/- Without a turn and without coming back, two consecutive steps have the same direction. -/
private theorem step_continue {a b c : ℕ × ℕ} {d : Fin 4} (hab : Step d a b) (hbc : GridAdj b c)
    (hac : a ≠ c) (ht : ¬((a.2 = b.2 ∧ b.2 ≠ c.2) ∨ (a.2 ≠ b.2 ∧ b.2 = c.2))) : Step d b c := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  simp only [GridAdj, ne_eq, Prod.mk.injEq] at hbc hac ht
  fin_cases d <;> simp only [Step, Prod.mk.injEq] at hab ⊢ <;> omega

private theorem step_unique {b c : ℕ × ℕ} {d d' : Fin 4} (h : Step d b c) (h' : Step d' b c) :
    d = d' := by
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  fin_cases d <;> fin_cases d' <;> simp only [Step, Prod.mk.injEq] at h h' <;> first | rfl | omega

/- A path without bends and with at least two points moves in one direction. -/
private theorem straight_steps : ∀ (ps : List (ℕ × ℕ)) (a b : ℕ × ℕ),
    IsGridPath (a :: b :: ps) → bends (a :: b :: ps) = 0 →
      ∃ d, (a :: b :: ps).IsChain (Step d)
  | [], a, b, hp, _ => by
    obtain ⟨d, hd⟩ := step_of_gridAdj (List.isChain_cons_cons.mp hp.2.2).1
    exact ⟨d, List.isChain_pair.mpr hd⟩
  | c :: ps, a, b, hp, hb => by
    obtain ⟨hne, hnd, hc⟩ := hp
    obtain ⟨hab, hc'⟩ := List.isChain_cons_cons.mp hc
    have hp' : IsGridPath (b :: c :: ps) := ⟨by simp, hnd.of_cons, hc'⟩
    rw [bends_cons_cons_cons] at hb
    split_ifs at hb with hturn
    · omega
    rw [zero_add] at hb
    obtain ⟨d, hd⟩ := straight_steps ps b c hp' hb
    have hbc := (List.isChain_cons_cons.mp hd).1
    obtain ⟨d', hd'⟩ := step_of_gridAdj hab
    have hac : a ≠ c := by
      intro e; subst e
      exact (List.nodup_cons.mp hnd).1 (by simp)
    have hd'' := step_continue hd' (List.isChain_cons_cons.mp hc').1 hac hturn
    have e : d' = d := step_unique hd'' hbc
    subst e
    exact ⟨d', List.isChain_cons_cons.mpr ⟨hd', hd⟩⟩

/- The point `t` steps from `p` in direction `d`, stopping at the axes. -/
private def move : Fin 4 → (ℕ × ℕ) → ℕ → ℕ × ℕ
  | 0, p, t => (p.1 + t, p.2)
  | 1, p, t => (p.1 - t, p.2)
  | 2, p, t => (p.1, p.2 + t)
  | 3, p, t => (p.1, p.2 - t)

/- A chain of steps in direction `d` is the list of points `move d p t`, and it never runs past
the axes. -/
private theorem chain_eq_map (d : Fin 4) : ∀ (ps : List (ℕ × ℕ)) (p : ℕ × ℕ),
    (p :: ps).IsChain (Step d) →
      p :: ps = (List.range (ps.length + 1)).map (move d p) ∧
      (d = 1 → ps.length ≤ p.1) ∧ (d = 3 → ps.length ≤ p.2)
  | [], p, _ => by fin_cases d <;> simp [move]
  | q :: ps, p, hc => by
    obtain ⟨hpq, hc'⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨ih, h1, h3⟩ := chain_eq_map d ps q hc'
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, ih]
      congr 1
      · fin_cases d <;> simp [move]
      · refine List.map_congr_left fun t ht => ?_
        have ht := List.mem_range.mp ht
        obtain ⟨p1, p2⟩ := p
        obtain ⟨q1, q2⟩ := q
        fin_cases d <;> simp only [Step, Prod.mk.injEq] at hpq <;>
          simp only [move, Function.comp_apply, Prod.mk.injEq] <;> simp at h1 h3 <;> omega
    · intro hd; subst hd
      have := h1 rfl
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      simp only [Step, Prod.mk.injEq] at hpq
      simp only [List.length_cons]; omega
    · intro hd; subst hd
      have := h3 rfl
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      simp only [Step, Prod.mk.injEq] at hpq
      simp only [List.length_cons]; omega

/- A straight grid path is a run of `move`s from its first point. -/
private theorem straight_form {s : List (ℕ × ℕ)} (hs : IsGridPath s) (hb : bends s = 0) :
    ∃ p d n, s = (List.range (n + 1)).map (move d p) ∧ (d = 1 → n ≤ p.1) ∧ (d = 3 → n ≤ p.2) := by
  rcases s with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · exact absurd rfl hs.1
  · exact ⟨p, 0, 0, by simp [move], by simp, by simp⟩
  · obtain ⟨d, hd⟩ := straight_steps rest p q hs hb
    obtain ⟨e, h1, h3⟩ := chain_eq_map d (q :: rest) p hd
    exact ⟨p, d, (q :: rest).length, e, h1, h3⟩

/- A grid path with exactly one bend is two straight runs meeting at a turn. -/
private theorem one_bend_split : ∀ (t : List (ℕ × ℕ)), IsGridPath t → bends t = 1 →
    ∃ A c B, t = A ++ c :: B ∧ A ≠ [] ∧ B ≠ [] ∧ bends (A ++ [c]) = 0 ∧ bends (c :: B) = 0 ∧
      ((∃ a ∈ A.getLast?, ∃ b ∈ B.head?, (a.2 = c.2 ∧ c.2 ≠ b.2) ∨ (a.2 ≠ c.2 ∧ c.2 = b.2)))
  | [], _, h => by simp [bends_nil] at h
  | [_], _, h => by simp [bends_singleton] at h
  | [_, _], _, h => by simp [bends_pair] at h
  | a :: b :: c :: rest, hp, hb => by
    rw [bends_cons_cons_cons] at hb
    by_cases ht : (a.2 = b.2 ∧ b.2 ≠ c.2) ∨ (a.2 ≠ b.2 ∧ b.2 = c.2)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)] at hb
      exact ⟨[a], b, c :: rest, rfl, by simp, by simp, bends_pair _ _, by omega,
        ⟨a, by simp, c, by simp, ht⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht), zero_add] at hb
      have hp' : IsGridPath (b :: c :: rest) :=
        ⟨by simp, hp.2.1.of_cons, (List.isChain_cons_cons.mp hp.2.2).2⟩
      obtain ⟨A, c', B, e, hA, hB, h1, h2, h3⟩ := one_bend_split (b :: c :: rest) hp' hb
      refine ⟨a :: A, c', B, by rw [e]; rfl, by simp, hB, ?_, h2, ?_⟩
      · obtain ⟨x, A', rfl⟩ := List.exists_cons_of_ne_nil hA
        have hx : x = b := (List.cons.inj e).1.symm
        subst hx
        rcases A' with _ | ⟨y, A''⟩
        · have hy : c' = c := (List.cons.inj (List.cons.inj e).2).1.symm
          subst hy
          simp only [List.cons_append, List.nil_append] at h1 ⊢
          rw [bends_cons_cons_cons, h1, ite_eq_right ht]
        · have hy : y = c := (List.cons.inj (List.cons.inj e).2).1.symm
          subst hy
          simp only [List.cons_append] at h1 ⊢
          rw [bends_cons_cons_cons, h1, ite_eq_right ht]
      · obtain ⟨x, hx, y, hy, h⟩ := h3
        refine ⟨x, ?_, y, hy, h⟩
        rw [List.getLast?_cons, Option.mem_def]
        rw [Option.mem_def] at hx
        rw [hx]; rfl

private theorem move_eq_move {p : ℕ × ℕ} {d d' : Fin 4} {n n' : ℕ}
    (h1 : d = 1 → n ≤ p.1) (h3 : d = 3 → n ≤ p.2) (h1' : d' = 1 → n' ≤ p.1)
    (h3' : d' = 3 → n' ≤ p.2) (e : move d p n = move d' p n') :
    n = n' ∧ (n = 0 ∨ d = d') := by
  obtain ⟨p1, p2⟩ := p
  fin_cases d <;> fin_cases d' <;> simp only [move, Prod.mk.injEq] at e <;>
    simp at h1 h3 h1' h3' <;>
    omega

private theorem move_zero (d : Fin 4) (p : ℕ × ℕ) : move d p 0 = p := by
  fin_cases d <;> simp [move]

private theorem head?_run (d : Fin 4) (p : ℕ × ℕ) (n : ℕ) :
    ((List.range (n + 1)).map (move d p)).head? = some p := by
  rw [List.range_succ_eq_map, List.map_cons, List.head?_cons, move_zero]

private theorem getLast?_run (d : Fin 4) (p : ℕ × ℕ) (n : ℕ) :
    ((List.range (n + 1)).map (move d p)).getLast? = some (move d p n) := by
  rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]

private theorem run_append {d : Fin 4} {p c : ℕ × ℕ} {n : ℕ} {A : List (ℕ × ℕ)}
    (h : A ++ [c] = (List.range (n + 1)).map (move d p)) :
    A = (List.range n).map (move d p) ∧ c = move d p n := by
  rw [List.range_succ, List.map_append, List.map_singleton] at h
  exact List.append_inj' h rfl |>.imp id (fun e => List.singleton_injective e)

/- Two grid paths with the same ends and at most one bend in total are equal. -/
private theorem eq_of_bends_le_one {s t : List (ℕ × ℕ)} (hs : IsGridPath s) (ht : IsGridPath t)
    (hh : s.head? = t.head?) (hl : s.getLast? = t.getLast?) (hb : bends s + bends t ≤ 1) :
    s = t := by
  have key : ∀ {s t : List (ℕ × ℕ)}, IsGridPath s → IsGridPath t → s.head? = t.head? →
      s.getLast? = t.getLast? → bends s = 0 → bends t ≤ 1 → s = t := by
    intro s t hs ht hh hl h0 h1
    obtain ⟨p, ds, ns, rfl, hs1, hs3⟩ := straight_form hs h0
    rw [head?_run] at hh
    rw [getLast?_run] at hl
    rcases Nat.lt_or_ge (bends t) 1 with ht0 | ht1
    · obtain ⟨p', dt, nt, rfl, ht1, ht3⟩ := straight_form ht (by omega)
      rw [head?_run, Option.some.injEq] at hh
      subst hh
      rw [getLast?_run, Option.some.injEq] at hl
      obtain ⟨e, h⟩ := move_eq_move hs1 hs3 ht1 ht3 hl
      subst e
      rcases h with rfl | rfl
      · simp [move_zero]
      · rfl
    · exfalso
      obtain ⟨A, c, B, rfl, hA, hB, hb1, hb2, ⟨a, ha, b, hb', hturn⟩⟩ :=
        one_bend_split t ht (by omega)
      have hp1 : IsGridPath (A ++ [c]) := by
        refine ⟨by simp, ?_, ?_⟩
        · have := ht.2.1
          rw [show A ++ c :: B = (A ++ [c]) ++ B by simp] at this
          exact this.sublist (List.sublist_append_left _ _)
        · have := ht.2.2
          rw [show A ++ c :: B = (A ++ [c]) ++ B by simp] at this
          exact this.left_of_append
      have hp2 : IsGridPath (c :: B) := by
        refine ⟨by simp, ?_, ?_⟩
        · exact ht.2.1.sublist (List.sublist_append_right _ _)
        · exact ht.2.2.right_of_append
      obtain ⟨p1, d1, n1, e1, h11, h13⟩ := straight_form hp1 hb1
      obtain ⟨p2, d2, n2, e2, h21, h23⟩ := straight_form hp2 hb2
      have hn1 : n1 = A.length := by
        have := congrArg List.length e1; simp at this; omega
      have hn2 : n2 = B.length := by
        have := congrArg List.length e2; simp at this; omega
      have hA1 : 1 ≤ n1 := by rw [hn1]; exact List.length_pos_iff.mpr hA
      have hB1 : 1 ≤ n2 := by rw [hn2]; exact List.length_pos_iff.mpr hB
      obtain ⟨eA, ec⟩ := run_append e1
      have hc2 : p2 = c := by
        have := congrArg List.head? e2
        rw [head?_run] at this; simp at this; exact this.symm
      subst hc2
      -- first point of `t` is `p1`
      have hp1p : p1 = p := by
        have h := hh
        rw [List.head?_append_of_ne_nil _ hA, eA] at h
        obtain ⟨n1', rfl⟩ : ∃ n', n1 = n' + 1 := ⟨n1 - 1, by omega⟩
        rw [head?_run, Option.some.injEq] at h
        exact h.symm
      subst hp1p
      -- the corner `a` before the bend and `b` after it
      have haA : a = move d1 p1 (n1 - 1) := by
        rw [eA] at ha
        obtain ⟨n1', rfl⟩ : ∃ n', n1 = n' + 1 := ⟨n1 - 1, by omega⟩
        rw [getLast?_run, Option.mem_def, Option.some.injEq] at ha
        simp only [Nat.add_sub_cancel]; exact ha.symm
      have hbB : b = move d2 p2 1 := by
        have hB' : B = (List.range n2).map (move d2 p2 ∘ Nat.succ) := by
          have := e2
          rw [List.range_succ_eq_map, List.map_cons, List.map_map] at this
          exact (List.cons.inj this).2
        rw [hB'] at hb'
        obtain ⟨n2', rfl⟩ : ∃ n', n2 = n' + 1 := ⟨n2 - 1, by omega⟩
        rw [List.range_succ_eq_map, List.map_cons, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hb'
        exact hb'.symm
      have hq : move d2 p2 n2 = move ds p1 ns := by
        have h := hl
        rw [List.getLast?_append_of_ne_nil _ (by simp), e2, getLast?_run, Option.some.injEq] at h
        exact h.symm
      subst haA hbB
      rw [ec] at h21 h23 hq hturn
      obtain ⟨x1, x2⟩ := p1
      clear hl hh e1 e2 eA ec hb1 hb2 hp1 hp2 ht hs
      fin_cases d1 <;> fin_cases d2 <;> fin_cases ds <;>
        simp only [move, Prod.mk.injEq, Fin.isValue] at hq hturn h21 h23 <;>
        simp at h11 h13 h21 h23 hs1 hs3 <;> omega
  rcases Nat.eq_zero_or_pos (bends s) with h0 | h0
  · exact key hs ht hh hl h0 (by omega)
  · exact (key ht hs hh.symm hl.symm (by omega) (by omega)).symm

theorem sub_infix (P : List (ℕ × ℕ)) (i j : ℕ) : sub P i j <:+: P :=
  ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix

theorem isGridPath_sub {P : List (ℕ × ℕ)} (hP : IsGridPath P) {i j : ℕ} (hij : i ≤ j)
    (hj : j < P.length) : IsGridPath (sub P i j) := by
  refine ⟨?_, hP.2.1.sublist (sub_infix P i j).sublist, hP.2.2.infix (sub_infix P i j)⟩
  unfold sub
  simp [List.take_eq_nil_iff, List.drop_eq_nil_iff]
  omega

theorem head?_sub (P : List (ℕ × ℕ)) {i j : ℕ} (hij : i ≤ j) :
    (sub P i j).head? = P[i]? := by
  unfold sub
  rw [show j + 1 - i = (j - i) + 1 by omega, List.head?_take, List.head?_drop]
  simp

theorem getLast?_sub (P : List (ℕ × ℕ)) {i j : ℕ} (hij : i ≤ j) (hj : j < P.length) :
    (sub P i j).getLast? = P[j]? := by
  unfold sub
  rw [List.getLast?_eq_getElem?]
  simp only [List.length_take, List.length_drop, List.getElem?_take, List.getElem?_drop]
  rw [show min (j + 1 - i) (P.length - i) = j + 1 - i by omega]
  rw [ite_eq_left (by omega), show i + (j + 1 - i - 1) = j by omega]

/- **Sausage links need two bends each.** Two grid paths meeting at `k + 1` points that come in the
same order along both, such that the two pieces between consecutive meeting points always differ,
have at least `2k` bends together. -/
theorem two_mul_le_bends_of_sausage {P Q : List (ℕ × ℕ)} (hP : IsGridPath P)
    (hQ : IsGridPath Q) {k : ℕ} {f g : ℕ → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) (hfk : f k < P.length) (hgk : g k < Q.length)
    (hmeet : ∀ t ≤ k, P[f t]? = Q[g t]?)
    (hlink : ∀ t < k, sub P (f t) (f (t + 1)) ≠ sub Q (g t) (g (t + 1))) :
    2 * k ≤ bends P + bends Q := by
  have hlink2 : ∀ t < k, 2 ≤ bends (sub P (f t) (f (t + 1))) + bends (sub Q (g t) (g (t + 1))) := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hf1 : f t ≤ f (t + 1) := hf.monotone (Nat.le_succ t)
    have hg1 : g t ≤ g (t + 1) := hg.monotone (Nat.le_succ t)
    have hft : f (t + 1) < P.length := lt_of_le_of_lt (hf.monotone (by omega)) hfk
    have hgt : g (t + 1) < Q.length := lt_of_le_of_lt (hg.monotone (by omega)) hgk
    refine hlink t ht (eq_of_bends_le_one (isGridPath_sub hP hf1 hft) (isGridPath_sub hQ hg1 hgt)
      ?_ ?_ (by omega))
    · rw [head?_sub P hf1, head?_sub Q hg1, hmeet t (by omega)]
    · rw [getLast?_sub P hf1 hft, getLast?_sub Q hg1 hgt, hmeet (t + 1) (by omega)]
  have sP := sum_bends_sub P f hf.monotone k
  have sQ := sum_bends_sub Q g hg.monotone k
  have dP := bends_take_drop P (f 0)
  have dQ := bends_take_drop Q (g 0)
  have hsum : 2 * k ≤ ∑ t ∈ Finset.range k,
      (bends (sub P (f t) (f (t + 1))) + bends (sub Q (g t) (g (t + 1)))) := by
    calc 2 * k = ∑ t ∈ Finset.range k, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun t ht => hlink2 t (Finset.mem_range.mp ht)
  rw [Finset.sum_add_distrib] at hsum
  omega

/- **Sausage links use up all the bends.** Two grid paths with at most `k` bends each, meeting
at `k + 1` points that come in the same order along both, such that the two pieces between
consecutive meeting points always differ, have no bend before their first meeting point and no
bend after their last one. -/
private theorem bends_drop_eq_zero_of_sausage {P Q : List (ℕ × ℕ)} (hP : IsGridPath P)
    (hQ : IsGridPath Q) {k : ℕ} (hPk : bends P ≤ k) (hQk : bends Q ≤ k) {f g : ℕ → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) (hfk : f k < P.length) (hgk : g k < Q.length)
    (hmeet : ∀ t ≤ k, P[f t]? = Q[g t]?)
    (hlink : ∀ t < k, sub P (f t) (f (t + 1)) ≠ sub Q (g t) (g (t + 1))) :
    bends (P.drop (f k)) = 0 ∧ bends (Q.drop (g k)) = 0 ∧
      bends (P.take (f 0 + 1)) = 0 ∧ bends (Q.take (g 0 + 1)) = 0 := by
  have hlink2 : ∀ t < k, 2 ≤ bends (sub P (f t) (f (t + 1))) + bends (sub Q (g t) (g (t + 1))) := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hf1 : f t ≤ f (t + 1) := hf.monotone (Nat.le_succ t)
    have hg1 : g t ≤ g (t + 1) := hg.monotone (Nat.le_succ t)
    have hft : f (t + 1) < P.length := lt_of_le_of_lt (hf.monotone (by omega)) hfk
    have hgt : g (t + 1) < Q.length := lt_of_le_of_lt (hg.monotone (by omega)) hgk
    refine hlink t ht (eq_of_bends_le_one (isGridPath_sub hP hf1 hft) (isGridPath_sub hQ hg1 hgt)
      ?_ ?_ (by omega))
    · rw [head?_sub P hf1, head?_sub Q hg1, hmeet t (by omega)]
    · rw [getLast?_sub P hf1 hft, getLast?_sub Q hg1 hgt, hmeet (t + 1) (by omega)]
  have sP := sum_bends_sub P f hf.monotone k
  have sQ := sum_bends_sub Q g hg.monotone k
  have dP := bends_take_drop P (f 0)
  have dQ := bends_take_drop Q (g 0)
  have hsum : 2 * k ≤ ∑ t ∈ Finset.range k,
      (bends (sub P (f t) (f (t + 1))) + bends (sub Q (g t) (g (t + 1)))) := by
    calc 2 * k = ∑ t ∈ Finset.range k, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun t ht => hlink2 t (Finset.mem_range.mp ht)
  rw [Finset.sum_add_distrib] at hsum
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ### Meetings in given intervals -/

theorem mem_sub_of {P : List (ℕ × ℕ)} {i j m : ℕ} (him : i ≤ m) (hmj : m ≤ j) (hm : m < P.length) :
    P[m] ∈ sub P i j := by
  unfold sub
  rw [List.mem_iff_getElem]
  refine ⟨m - i, by simp; omega, ?_⟩
  simp only [List.getElem_take, List.getElem_drop]
  congr 1; omega

private theorem bends_drop_mono {P : List (ℕ × ℕ)} {i j : ℕ} (hij : i ≤ j) :
    bends (P.drop j) ≤ bends (P.drop i) := by
  have := bends_drop_le (P.drop i) (j - i)
  rwa [List.drop_drop, show i + (j - i) = j by omega] at this

private theorem bends_take_mono {P : List (ℕ × ℕ)} {i j : ℕ} (hij : i ≤ j) :
    bends (P.take i) ≤ bends (P.take j) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [bends_nil]
  · have := bends_take_drop (P.take j) (i - 1)
    rw [List.take_take, show min (i - 1 + 1) j = i by omega] at this
    omega

/- **Straight ends from meetings.** Two paths with at most `k` bends meet at `k + 1` points, the
`t`-th one between positions `a t` and `b t` of `u` and between `c t` and `d t` of `v`, these
intervals coming in order along both paths, and `v` misses the point `u[b t]` for `t < k`. Then
neither path bends before its first interval or after its last one. -/
theorem straight_of_meetings {k : ℕ} {u v : List (ℕ × ℕ)} (hu : IsGridPath u) (hv : IsGridPath v)
    (huk : bends u ≤ k) (hvk : bends v ≤ k)
    {a b c d : ℕ → ℕ} (hb : ∀ t ≤ k, b t < u.length)
    (meet : ∀ t ≤ k, ∃ i j, ∃ (hi : i < u.length) (hj : j < v.length),
      a t < i ∧ i < b t ∧ c t < j ∧ j < d t ∧ u[i] = v[j])
    (door : ∀ t < k, ∀ (h : b t < u.length), u[b t] ∉ v)
    (ou : ∀ t < k, b t ≤ a (t + 1)) (ov : ∀ t < k, d t ≤ c (t + 1)) :
    bends (u.drop (b k)) = 0 ∧ bends (v.drop (d k)) = 0 ∧
      bends (u.take (a 0 + 1)) = 0 ∧ bends (v.take (c 0 + 1)) = 0 := by
  classical
  have meet' : ∀ t, ∃ i j, t ≤ k → ∃ (hi : i < u.length) (hj : j < v.length),
      a t < i ∧ i < b t ∧ c t < j ∧ j < d t ∧ u[i] = v[j] := by
    intro t
    by_cases ht : t ≤ k
    · obtain ⟨i, j, h⟩ := meet t ht
      exact ⟨i, j, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h ht⟩
  choose i j hij using meet'
  let f : ℕ → ℕ := fun t => if t ≤ k then i t else i k + t
  let g : ℕ → ℕ := fun t => if t ≤ k then j t else j k + t
  have fk : ∀ t ≤ k, f t = i t := fun t ht => ite_eq_left ht
  have gk : ∀ t ≤ k, g t = j t := fun t ht => ite_eq_left ht
  have hf : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun t => ?_
    by_cases ht : t < k
    · rw [fk t ht.le, fk (t + 1) ht]
      obtain ⟨-, -, -, h2, -⟩ := hij t ht.le
      obtain ⟨-, -, h3, -⟩ := hij (t + 1) ht
      have := ou t ht
      omega
    · have htk : k ≤ t := by omega
      simp only [f]
      split_ifs with h1 h2 h2
      · omega
      · obtain rfl : t = k := by omega
        omega
      · omega
      · omega
  have hg : StrictMono g := by
    refine strictMono_nat_of_lt_succ fun t => ?_
    by_cases ht : t < k
    · rw [gk t ht.le, gk (t + 1) ht]
      obtain ⟨-, -, -, -, -, h2, -⟩ := hij t ht.le
      obtain ⟨-, -, -, -, h3, -⟩ := hij (t + 1) ht
      have := ov t ht
      omega
    · have htk : k ≤ t := by omega
      simp only [g]
      split_ifs with h1 h2 h2
      · omega
      · obtain rfl : t = k := by omega
        omega
      · omega
      · omega
  obtain ⟨hik, hjk, -, hib, -, hjd, -⟩ := hij k le_rfl
  have hfk : f k < u.length := by rw [fk k le_rfl]; exact hik
  have hgk : g k < v.length := by rw [gk k le_rfl]; exact hjk
  have hmeet : ∀ t ≤ k, u[f t]? = v[g t]? := by
    intro t ht
    obtain ⟨hi, hj, -, -, -, -, e⟩ := hij t ht
    rw [fk t ht, gk t ht, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, e]
  have hlink : ∀ t < k, sub u (f t) (f (t + 1)) ≠ sub v (g t) (g (t + 1)) := by
    intro t ht e
    obtain ⟨-, -, -, h2, -⟩ := hij t ht.le
    obtain ⟨-, -, h3, -⟩ := hij (t + 1) ht
    have hob := ou t ht
    have hbt := hb t ht.le
    have hmem := mem_sub_of (P := u) (i := f t) (j := f (t + 1)) (m := b t)
      (by rw [fk t ht.le]; omega) (by rw [fk (t + 1) ht]; omega) hbt
    rw [e] at hmem
    exact door t ht hbt ((sub_infix _ _ _).subset hmem)
  obtain ⟨h1, h2, h3, h4⟩ := bends_drop_eq_zero_of_sausage hu hv huk hvk hf hg hfk hgk hmeet hlink
  obtain ⟨-, -, ha0, -, hc0, -⟩ := hij 0 (Nat.zero_le _)
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 2
  · have := bends_take_mono (P := u) (show a 0 + 1 ≤ f 0 + 1 by rw [fk 0 (Nat.zero_le _)]; omega)
    omega
  · have := bends_take_mono (P := v) (show c 0 + 1 ≤ g 0 + 1 by rw [gk 0 (Nat.zero_le _)]; omega)
    omega
  · have := bends_drop_mono (P := u) (show f k ≤ b k by rw [fk k le_rfl]; omega)
    omega
  · have := bends_drop_mono (P := v) (show g k ≤ d k by rw [gk k le_rfl]; omega)
    omega

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
