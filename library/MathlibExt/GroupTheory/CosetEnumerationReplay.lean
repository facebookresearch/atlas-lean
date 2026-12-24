/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Replaying coset enumerations

A coset enumeration is given by the points it defines and by the relators it applies, in order. The
function `check` replays it with natural numbers as tables, so the kernel can evaluate it.

* `mem_of_check`: if the relators hold in a group and the letters `sub` lie in a subgroup `H`, then
  a successful check of the letter `t` proves that `t` lies in `H`.
* `exists_table`: a replay over the trivial subgroup gives a table of left multiplications.

Letters are numbers below 8, the inverse of the letter `l` is `iv l`, and a relator `(w, n)` stands
for the `n`-th power of the word `w`. Tables hold at most 1023 points.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CosetReplay

-- The `i`-th ten-bit field of `T`.
def getField (T i : ℕ) : ℕ := (T >>> (10 * i)) % 1024

-- Write `v` into the `i`-th ten-bit field of `T`, assumed empty.
def setField (T i v : ℕ) : ℕ := if v < 1024 then T ||| (v <<< (10 * i)) else T

private theorem testBit_getField (T i b : ℕ) :
    (getField T i).testBit b = (decide (b < 10) && T.testBit (10 * i + b)) := by
  rw [getField, show 1024 = 2 ^ 10 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

private theorem getField_setField {T i v j w : ℕ} (h0 : getField T i = 0)
    (h : getField (setField T i v) j = w + 1) :
    (j = i ∧ v = w + 1) ∨ getField T j = w + 1 := by
  unfold setField at h
  split_ifs at h with hv
  · rcases eq_or_ne j i with rfl | hji
    · refine Or.inl ⟨rfl, ?_⟩
      rw [← h]
      refine Nat.eq_of_testBit_eq fun b => ?_
      have hb := congrArg (·.testBit b) h0
      simp only [testBit_getField, Nat.zero_testBit] at hb
      rw [testBit_getField, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hb10 : b < 10
      · simp only [hb10, decide_true, Bool.true_and] at hb ⊢
        simp [hb]
      · have : v.testBit b = false := by
          refine Nat.testBit_lt_two_pow (lt_of_lt_of_le hv ?_)
          calc 1024 = 2 ^ 10 := by decide
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        simp [hb10, this]
    · refine Or.inr ?_
      rw [← h]
      refine Nat.eq_of_testBit_eq fun b => ?_
      rw [testBit_getField, testBit_getField, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hb10 : b < 10
      · simp only [hb10, decide_true, Bool.true_and]
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have : ¬ 10 * i ≤ 10 * j + b := by omega
          simp [this]
        · have : v.testBit (10 * j + b - 10 * i) = false := by
            refine Nat.testBit_lt_two_pow (lt_of_lt_of_le hv ?_)
            calc 1024 = 2 ^ 10 := by decide
              _ ≤ 2 ^ (10 * j + b - 10 * i) := Nat.pow_le_pow_right (by decide) (by omega)
          simp [this]
      · simp [hb10]
  · exact Or.inr h

-- Follow the merging table `P` from `i`.
def root (P : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | n + 1, i => match getField P i with
    | 0 => i
    | j + 1 => root P n j

-- The known edges out of `b`, moved to `a`.
def movedEdges (T b a : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 8).filterMap fun m => match getField T (8 * b + m) with
    | 0 => none
    | v + 1 => some (a, m, v)

-- Add a list of edges to the table, merging points when two edges disagree.
def addEdges (iv : ℕ → ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | 0, _, T, P => (T, P)
  | _ + 1, [], T, P => (T, P)
  | n + 1, e :: q, T, P =>
    let i := root P 99 e.1
    let j := root P 99 e.2.2
    match getField T (8 * i + e.2.1) with
    | 0 => addEdges iv n ((j, iv e.2.1, i) :: q) (setField T (8 * i + e.2.1) (j + 1)) P
    | v + 1 =>
      let v := root P 99 v
      if v = j then addEdges iv n q T P
      else if v < j then
        if getField P j = 0 then
          addEdges iv n (movedEdges T j v ++ q) T (setField P j (v + 1))
        else (T, P)
      else if getField P v = 0 then
        addEdges iv n (movedEdges T v j ++ q) T (setField P v (j + 1))
      else (T, P)

-- Follow the word `w` (last letter first) from `i`; `0` means that an edge is missing and
-- `j + 1` that the walk ends in `j`.
def walk (T P : ℕ) : List ℕ → ℕ → ℕ
  | [], i => i + 1
  | l :: w, i => match walk T P w i with
    | 0 => 0
    | j + 1 => getField T (8 * root P 99 j + l)

-- Use the relator `d.2.1`, rotated by `d.2.2`, at the point `d.1`.
def deduce (iv : ℕ → ℕ) (rels : List (List ℕ)) (s : ℕ × ℕ) (d : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  match (rels.getD d.2.1 []).rotate d.2.2 with
  | [] => s
  | l :: w => match walk s.1 s.2 w d.1 with
    | 0 => s
    | j + 1 => addEdges iv 9999 [(j, l, d.1)] s.1 s.2

-- The defining edges of the points `1, 2, …`.
def defEdges : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | n, d :: ds => (d.1, d.2, n + 1) :: defEdges (n + 1) ds

-- The relator `(w, n)` stands for the word `w ^ n`.
def expand (r : List ℕ × ℕ) : List ℕ := (List.replicate r.2 r.1).flatten

-- Replay a coset enumeration.
def replay (iv : ℕ → ℕ) (rels : List (List ℕ × ℕ)) (sub : List ℕ) (defs : List (ℕ × ℕ))
    (deds : List (ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  deds.foldl (deduce iv (rels.map expand))
    (addEdges iv 9999 (sub.map (fun l => (0, l, 0)) ++ defEdges 0 defs) 0 0)

-- The points are defined in order.
def defsOk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, d :: ds => decide (d.1 ≤ n) && defsOk (n + 1) ds

-- All letters are at most 7 and the points are defined in order.
def wellFormed (rels : List (List ℕ × ℕ)) (sub : List ℕ) (defs : List (ℕ × ℕ)) : Bool :=
  rels.all (·.1.all (· < 8)) && sub.all (· < 8) && defs.all (·.2 < 8) && defsOk 0 defs

-- The replay is well formed and shows that the letter `t` fixes the point `0`.
def check (iv : ℕ → ℕ) (rels : List (List ℕ × ℕ)) (sub : List ℕ) (defs : List (ℕ × ℕ))
    (deds : List (ℕ × ℕ × ℕ)) (t : ℕ) : Bool :=
  let s := replay iv rels sub defs deds
  wellFormed rels sub defs && decide (t < 8) &&
    match getField s.1 t with
    | 0 => false
    | v + 1 => root s.2 99 v == 0

section Soundness

variable {G X : Type*} [Group G] [MulAction G X] (g : ℕ → G) (p : ℕ → X)

-- `e` is a true edge: the letter `e.2.1` moves the point `e.1` to `e.2.2`.
private def IsEdge (e : ℕ × ℕ × ℕ) : Prop := e.2.1 < 8 ∧ g e.2.1 • p e.1 = p e.2.2

-- All entries of the edge table `T` and of the merging table `P` are true.
private def Valid (T P : ℕ) : Prop :=
  (∀ i l v, l < 8 → getField T (8 * i + l) = v + 1 → g l • p i = p v) ∧
    ∀ i v, getField P i = v + 1 → p i = p v

variable {g p}

private theorem root_spec {T P : ℕ} (h : Valid g p T P) (n i : ℕ) : p (root P n i) = p i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    unfold root
    split
    · rfl
    · next j hj => rw [ih, h.2 i j hj]

private theorem movedEdges_spec {T P a b : ℕ} (h : Valid g p T P) (hab : p a = p b) :
    ∀ e ∈ movedEdges T b a, IsEdge g p e := by
  intro e he
  simp only [movedEdges, List.mem_filterMap, List.mem_range] at he
  obtain ⟨m, hm, he⟩ := he
  split at he
  · simp at he
  · next v hv =>
    obtain rfl : (a, m, v) = e := by simpa using he
    exact ⟨hm, by simpa [hab] using h.1 b m v hm hv⟩

private theorem addEdges_spec {iv : ℕ → ℕ} (hiv : ∀ l < 8, iv l < 8 ∧ g (iv l) * g l = 1) (n : ℕ)
    (q : List (ℕ × ℕ × ℕ)) (T P : ℕ) (h : Valid g p T P) (hq : ∀ e ∈ q, IsEdge g p e) :
    Valid g p (addEdges iv n q T P).1 (addEdges iv n q T P).2 := by
  induction n generalizing q T P with
  | zero => simpa [addEdges] using h
  | succ n ih =>
    cases q with
    | nil => simpa [addEdges] using h
    | cons e q =>
      obtain ⟨hl, he⟩ := hq e (by simp)
      have hq' : ∀ e ∈ q, IsEdge g p e := fun e he => hq e (by simp [he])
      have hi := root_spec h 99 e.1
      have hj := root_spec h 99 e.2.2
      unfold addEdges
      dsimp only
      split
      · next h0 =>
        apply ih
        · refine ⟨fun i l v hl' hv => ?_, h.2⟩
          rcases getField_setField h0 hv with ⟨h1, h2⟩ | h1
          · obtain ⟨rfl, rfl⟩ : i = root P 99 e.1 ∧ l = e.2.1 := by omega
            obtain rfl : root P 99 e.2.2 = v := by omega
            rw [hi, hj, he]
          · exact h.1 i l v hl' h1
        · intro e' he'
          rcases List.mem_cons.1 he' with rfl | he'
          · refine ⟨(hiv _ hl).1, ?_⟩
            dsimp only
            rw [hi, hj, ← he, ← mul_smul, (hiv _ hl).2, one_smul]
          · exact hq' e' he'
      · next v hv =>
        have hv' : p (root P 99 v) = p (root P 99 e.2.2) := by
          rw [root_spec h, hj, ← he, ← hi]
          exact (h.1 _ _ _ hl hv).symm
        split_ifs with h1 h2 h3 h4
        · exact ih _ _ _ h hq'
        · refine ih _ _ _ ⟨h.1, fun i w hw => ?_⟩ fun e' he' => ?_
          · rcases getField_setField h3 hw with ⟨rfl, h5⟩ | h5
            · obtain rfl : root P 99 v = w := by omega
              exact hv'.symm
            · exact h.2 i w h5
          · rcases List.mem_append.1 he' with he' | he'
            · exact movedEdges_spec h hv' e' he'
            · exact hq' e' he'
        · exact h
        · refine ih _ _ _ ⟨h.1, fun i w hw => ?_⟩ fun e' he' => ?_
          · rcases getField_setField h4 hw with ⟨rfl, h5⟩ | h5
            · obtain rfl : root P 99 e.2.2 = w := by omega
              exact hv'
            · exact h.2 i w h5
          · rcases List.mem_append.1 he' with he' | he'
            · exact movedEdges_spec h hv'.symm e' he'
            · exact hq' e' he'
        · exact h

private theorem walk_spec {T P : ℕ} (h : Valid g p T P) (w : List ℕ) (hw : ∀ l ∈ w, l < 8) (i j : ℕ)
    (hj : walk T P w i = j + 1) : (w.map g).prod • p i = p j := by
  induction w generalizing j with
  | nil =>
    obtain rfl : i = j := by simpa [walk] using hj
    simp
  | cons l w ih =>
    unfold walk at hj
    split at hj
    · simp at hj
    · next k hk =>
      rw [List.map_cons, List.prod_cons, mul_smul, ih (fun l hl => hw l (by simp [hl])) k hk,
        ← root_spec h 99 k]
      exact h.1 _ _ _ (hw l (by simp)) hj

private theorem deduce_spec {iv : ℕ → ℕ} (hiv : ∀ l < 8, iv l < 8 ∧ g (iv l) * g l = 1)
    {rels : List (List ℕ)} (hrels : ∀ r ∈ rels, (∀ l ∈ r, l < 8) ∧ (r.map g).prod = 1)
    (s : ℕ × ℕ) (d : ℕ × ℕ × ℕ) (h : Valid g p s.1 s.2) :
    Valid g p (deduce iv rels s d).1 (deduce iv rels s d).2 := by
  have hr : (∀ l ∈ rels.getD d.2.1 [], l < 8) ∧ ((rels.getD d.2.1 []).map g).prod = 1 := by
    rw [List.getD_eq_getElem?_getD]
    rcases h1 : rels[d.2.1]? with _ | r
    · simp
    · exact hrels r (List.mem_of_getElem? h1)
  have hr' : (∀ l ∈ (rels.getD d.2.1 []).rotate d.2.2, l < 8) ∧
      (((rels.getD d.2.1 []).rotate d.2.2).map g).prod = 1 := by
    refine ⟨fun l hl => hr.1 l (by simpa using hl), ?_⟩
    rw [List.map_rotate]
    exact List.prod_rotate_eq_one_of_prod_eq_one hr.2 _
  unfold deduce
  split
  · exact h
  · next l w hlw =>
    rw [hlw] at hr'
    split
    · exact h
    · next j hj =>
      refine addEdges_spec hiv _ _ _ _ h fun e he => ?_
      obtain rfl : e = (j, l, d.1) := by simpa using he
      refine ⟨hr'.1 l (by simp), ?_⟩
      have h1 := walk_spec h w (fun l hl => hr'.1 l (by simp [hl])) _ _ hj
      have h2 := hr'.2
      rw [List.map_cons, List.prod_cons] at h2
      dsimp only
      rw [← h1, ← mul_smul, h2, one_smul]

private theorem exists_points (g : ℕ → G) (x : X) (defs : List (ℕ × ℕ)) (hd : defsOk 0 defs) :
    ∃ p : ℕ → X, p 0 = x ∧ ∀ n (h : n < defs.length), g defs[n].2 • p defs[n].1 = p (n + 1) := by
  have key : ∀ (defs : List (ℕ × ℕ)) (m : ℕ) (q : ℕ → X), defsOk m defs →
      ∃ p : ℕ → X, (∀ k ≤ m, p k = q k) ∧
        ∀ n (h : n < defs.length), g defs[n].2 • p defs[n].1 = p (m + n + 1) := by
    intro defs
    induction defs with
    | nil => exact fun m q _ => ⟨q, fun _ _ => rfl, by simp⟩
    | cons d ds ih =>
      intro m q h
      simp only [defsOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨p, hp1, hp2⟩ := ih (m + 1) (Function.update q (m + 1) (g d.2 • q d.1)) h.2
      refine ⟨p, fun k hk => ?_, fun n hn => ?_⟩
      · rw [hp1 k (by omega), Function.update_of_ne (by omega)]
      · cases n with
        | zero =>
          have h1 := hp1 (m + 1) le_rfl
          rw [Function.update_self] at h1
          simp only [List.getElem_cons_zero, add_zero]
          rw [h1, hp1 d.1 (by omega), Function.update_of_ne (by omega)]
        | succ n =>
          have := hp2 n (by simpa using hn)
          simp only [List.getElem_cons_succ]
          rw [this]
          congr 1
          omega
  obtain ⟨p, h1, h2⟩ := key defs 0 (fun _ => x) hd
  exact ⟨p, h1 0 le_rfl, fun n h => by simpa using h2 n h⟩

private theorem defEdges_spec (defs : List (ℕ × ℕ)) (m : ℕ) (hl : ∀ d ∈ defs, d.2 < 8)
    (h : ∀ n (h : n < defs.length), g defs[n].2 • p defs[n].1 = p (m + n + 1)) :
    ∀ e ∈ defEdges m defs, IsEdge g p e := by
  induction defs generalizing m with
  | nil => simp [defEdges]
  | cons d ds ih =>
    intro e he
    simp only [defEdges, List.mem_cons] at he
    rcases he with rfl | he
    · have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero, add_zero] at h0
      exact ⟨hl d (by simp), h0⟩
    · refine ih (m + 1) (fun d hd => hl d (by simp [hd])) (fun n hn => ?_) e he
      have := h (n + 1) (by simpa using hn)
      simp only [List.getElem_cons_succ] at this
      rw [this]
      congr 1
      omega

private theorem replay_spec {iv : ℕ → ℕ} (hiv : ∀ l < 8, iv l < 8 ∧ g (iv l) * g l = 1)
    {rels : List (List ℕ × ℕ)} (hrels : ∀ r ∈ rels, (r.1.map g).prod ^ r.2 = 1) {sub : List ℕ}
    (hsub : ∀ l ∈ sub, g l • p 0 = p 0) {defs : List (ℕ × ℕ)}
    (hwf : wellFormed rels sub defs = true)
    (hdefs : ∀ n (h : n < defs.length), g defs[n].2 • p defs[n].1 = p (n + 1))
    (deds : List (ℕ × ℕ × ℕ)) :
    Valid g p (replay iv rels sub defs deds).1 (replay iv rels sub defs deds).2 := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hwf
  have hrels' : ∀ r ∈ rels.map expand, (∀ l ∈ r, l < 8) ∧ (r.map g).prod = 1 := by
    intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨w, hw, hl⟩ := List.mem_flatten.1 hl
      rw [List.eq_of_mem_replicate hw] at hl
      exact h1 r hr l hl
    · rw [expand, List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate,
        List.prod_replicate, hrels r hr]
  have key : ∀ (deds : List (ℕ × ℕ × ℕ)) (s : ℕ × ℕ), Valid g p s.1 s.2 →
      Valid g p (deds.foldl (deduce iv (rels.map expand)) s).1
        (deds.foldl (deduce iv (rels.map expand)) s).2 := by
    intro deds
    induction deds with
    | nil => exact fun s h => h
    | cons d ds ih => exact fun s h => ih _ (deduce_spec hiv hrels' s d h)
  refine key deds _ (addEdges_spec hiv _ _ _ _ ⟨?_, ?_⟩ fun e he => ?_)
  · intro i l v _ h
    simp [getField] at h
  · intro i v h
    simp [getField] at h
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
      exact ⟨h2 l hl, hsub l hl⟩
    · exact defEdges_spec defs 0 h3 (by simpa using hdefs) e he

-- **Soundness of the replay.** If the letters in `sub` lie in the subgroup `H` and the relators
-- hold, a successful check puts the letter `t` in `H`.
theorem mem_of_check (H : Subgroup G) (g : ℕ → G) (iv : ℕ → ℕ)
    (hiv : ∀ l < 8, iv l < 8 ∧ g (iv l) * g l = 1) (rels : List (List ℕ × ℕ))
    (hrels : ∀ r ∈ rels, (r.1.map g).prod ^ r.2 = 1) (sub : List ℕ) (hsub : ∀ l ∈ sub, g l ∈ H)
    (defs : List (ℕ × ℕ)) (deds : List (ℕ × ℕ × ℕ)) (t : ℕ)
    (h : check iv rels sub defs deds t = true) : g t ∈ H := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hwf, h5⟩, h6⟩ := h
  have h4 : defsOk 0 defs = true := by
    simp only [wellFormed, Bool.and_eq_true] at hwf
    exact hwf.2
  obtain ⟨p, hp0, hp⟩ := exists_points g ((1 : G) : G ⧸ H) defs h4
  have hs := replay_spec (g := g) (p := p) hiv hrels (sub := sub) (fun l hl => by
      rw [hp0, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
      exact QuotientGroup.eq.2 (by simpa using H.inv_mem (hsub l hl))) hwf hp deds
  split at h6
  · simp at h6
  · next v hv =>
    have h7 : g t • p 0 = p v := hs.1 0 t v h5 (by simpa using hv)
    rw [← root_spec hs 99 v, beq_iff_eq.1 h6, hp0, MulAction.Quotient.smul_coe, smul_eq_mul,
      mul_one] at h7
    simpa using (QuotientGroup.eq.1 h7.symm)

-- The edge table found by a replay over the trivial subgroup describes left multiplication.
theorem exists_table (g : ℕ → G) (iv : ℕ → ℕ) (hiv : ∀ l < 8, iv l < 8 ∧ g (iv l) * g l = 1)
    (rels : List (List ℕ × ℕ)) (hrels : ∀ r ∈ rels, (r.1.map g).prod ^ r.2 = 1)
    (defs : List (ℕ × ℕ)) (hwf : wellFormed rels [] defs = true) (deds : List (ℕ × ℕ × ℕ)) :
    ∃ p : ℕ → G, p 0 = 1 ∧ ∀ i l v, l < 8 →
      getField (replay iv rels [] defs deds).1 (8 * i + l) = v + 1 → g l * p i = p v := by
  have h4 : defsOk 0 defs = true := by
    simp only [wellFormed, Bool.and_eq_true] at hwf
    exact hwf.2
  obtain ⟨p, hp0, hp⟩ := exists_points g (1 : G) defs h4
  exact ⟨p, hp0, (replay_spec (g := g) (p := p) hiv hrels (by simp) hwf hp deds).1⟩

end Soundness

end MathlibExt.GroupTheory.CosetReplay
