/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RubiksSquareDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RubiksSquare

/-!
# SAT reduces to Rubik's Square

`satDec_polyManyOneRed_rubiksSquare` reduces SAT to Rubik's Square in polynomial time via
undirected Hamiltonian path. Each vertex gets a set of row pairs as its label. Two distinct
labels share one pair exactly when the corresponding vertices are adjacent. Column flips
record visits to labels, and the row flip budget forces consecutive visits to follow edges.

Any ordering of the vertices produces the same reachable configuration. A Hamiltonian path
produces it within budget. Conversely, reversing a short solution gives a sequence of flips
from which we read a Hamiltonian path.

On a graph encoding of length `L`, a Hamiltonian path can visit at most `2 * L + 1` vertices.
The reduction rejects larger graphs and malformed encodings before generating stickers.
-/

variable {n : ℕ}

private abbrev Move (n : ℕ) := Fin n ⊕ Fin n

private def play (C : Config n) (ms : List (Move n)) : Config n :=
  ms.foldl (fun D m => applyMove m D) C

private theorem config_eq {C D : Config n}
    (ht : C.top = D.top) (hb : C.bottom = D.bottom)
    (he : C.east = D.east) (hw : C.west = D.west)
    (hn : C.north = D.north) (hs : C.south = D.south) : C = D := by
  cases C
  cases D
  simp_all only

private theorem play_append (C : Config n) (ms ts : List (Move n)) :
    play C (ms ++ ts) = play (play C ms) ts :=
  List.foldl_append

private theorem move_twice (m : Move n) (C : Config n) :
    applyMove m (applyMove m C) = C := by
  cases m with
  | inl y =>
    apply config_eq <;> funext <;> simp only [applyMove, flipRow] <;>
      split <;> simp_all
  | inr x =>
    apply config_eq <;> funext <;> simp only [applyMove, flipColumn] <;>
      split <;> simp_all

private theorem play_reverse (C : Config n) (ms : List (Move n)) :
    play (play C ms) ms.reverse = C := by
  induction ms generalizing C with
  | nil => rfl
  | cons m ms ih =>
    rw [List.reverse_cons, play_append]
    change play (play (play (applyMove m C) ms) ms.reverse) [m] = C
    rw [ih]
    exact move_twice m C

private def oddRow (r : Fin n) : List (Move n) → Bool
  | [] => false
  | m :: ms => decide (m = .inl r) ^^ oddRow r ms

private theorem oddRow_append (r : Fin n) (ms ts : List (Move n)) :
    oddRow r (ms ++ ts) = (oddRow r ms ^^ oddRow r ts) := by
  induction ms with
  | nil => simp [oddRow]
  | cons m ms ih =>
    simp only [List.cons_append, oddRow, ih, Bool.xor_assoc]

private def rowBit (r : Fin n) (ms : List (Move n)) : Bool :=
  oddRow r ms ^^ oddRow r.rev ms

private def columnUsed (x : Fin n) (ms : List (Move n)) : Prop :=
  Sum.inr x ∈ ms ∨ Sum.inr x.rev ∈ ms

private theorem columnUsed_cons {x : Fin n} {m : Move n} {ms : List (Move n)} :
    columnUsed x (m :: ms) ↔ m = .inr x ∨ m = .inr x.rev ∨ columnUsed x ms := by
  simp only [columnUsed, List.mem_cons, @eq_comm _ (.inr x) m, @eq_comm _ (.inr x.rev) m]
  tauto

private theorem no_column (C : Config n) (x y : Fin n) (ms : List (Move n))
    (hm : ¬ columnUsed x ms) :
    ((play C ms).top x y, (play C ms).bottom x y) =
      if oddRow y ms then (C.bottom x.rev y, C.top x.rev y) else (C.top x y, C.bottom x y) := by
  induction ms generalizing C with
  | nil => rfl
  | cons m ms ih =>
    rw [columnUsed_cons, not_or, not_or] at hm
    change ((play (applyMove m C) ms).top x y, (play (applyMove m C) ms).bottom x y) = _
    rw [ih _ hm.2.2]
    cases m with
    | inl r =>
      by_cases hr : y = r
      · subst r
        cases hp : oddRow y ms <;> simp [applyMove, flipRow, oddRow, hp]
      · cases hp : oddRow y ms <;> simp [applyMove, flipRow, oddRow, hr, Ne.symm hr, hp]
    | inr c =>
      have hc : x ≠ c := fun h => hm.1 (by simp [h])
      have hd : x.rev ≠ c := fun h => hm.2.1 (by simp [h])
      cases hp : oddRow y ms <;> simp [applyMove, flipColumn, oddRow, hp, hc, hd]

private theorem columnUsed_rev (x : Fin n) (ms : List (Move n)) :
    columnUsed x.rev ms ↔ columnUsed x ms := by
  simp [columnUsed, or_comm]

private theorem top_ne_single_column (x y : Fin n) (hx : x ≠ x.rev)
    (t b e w no so : ℕ) (htb : t ≠ b) (pre post : List (Move n))
    (hp : ¬ columnUsed x pre) (hq : ¬ columnUsed x post) :
    ((play (monoConfig n t b e w no so) (pre ++ .inr x :: post)).top x y ≠
      (play (monoConfig n t b e w no so) (pre ++ .inr x :: post)).top x.rev y) ↔
      rowBit y pre = false := by
  rw [play_append]
  let C := play (monoConfig n t b e w no so) pre
  change (play (flipColumn x C) post).top x y ≠
    (play (flipColumn x C) post).top x.rev y ↔ _
  have hqr := fun h => hq ((columnUsed_rev x post).mp h)
  have hpr := fun h => hp ((columnUsed_rev x pre).mp h)
  have h₀ := no_column (monoConfig n t b e w no so) x y pre hp
  have h₁ := no_column (monoConfig n t b e w no so) x.rev y pre hpr
  have h₂ := no_column (monoConfig n t b e w no so) x y.rev pre hp
  have h₃ := congrArg Prod.fst (no_column (flipColumn x C) x y post hq)
  have h₄ := congrArg Prod.fst (no_column (flipColumn x C) x.rev y post hqr)
  change (C.top x y, C.bottom x y) = _ at h₀
  change (C.top x.rev y, C.bottom x.rev y) = _ at h₁
  change (C.top x y.rev, C.bottom x y.rev) = _ at h₂
  dsimp only at h₃ h₄
  rw [h₃, h₄]
  cases ha : oddRow y pre <;> cases hb : oddRow y.rev pre <;>
    cases hc : oddRow y post <;>
    simp_all [rowBit, monoConfig, flipColumn, Ne.symm hx, Ne.symm htb]

private theorem no_column_north (C : Config n) (x : Fin n) (ms : List (Move n))
    (hm : ¬ columnUsed x ms) (a : ℕ) (hx : C.north x = a) (hr : C.north x.rev = a) :
    (play C ms).north x = a ∧ (play C ms).north x.rev = a := by
  induction ms generalizing C with
  | nil => exact ⟨hx, hr⟩
  | cons m ms ih =>
    have hn : ¬ columnUsed x ms := fun h => hm
      (h.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
    change (play (applyMove m C) ms).north x = a ∧
      (play (applyMove m C) ms).north x.rev = a
    apply ih _ hn
    all_goals
      cases m with
      | inl r =>
        by_cases h : (r : ℕ) + 1 = n <;> simp [applyMove, flipRow, h, hx, hr]
      | inr c =>
        have hc : x ≠ c := fun h => hm (Or.inl (by simp [h]))
        have hd : x.rev ≠ c := fun h => hm (Or.inr (by simp [h]))
        simp [applyMove, flipColumn, hc, hd, hx, hr]

private abbrev GraphInstance := HamiltonianPathUndirected.HamiltonianPathUndirectedInstance

/-! ### Encoding vertices by sets -/

-- Each vertex has one feature per vertex of the graph. Adjacent vertices share the feature
-- indexed by their ordered endpoints. All other features are private to their vertex.
open Classical in
private noncomputable def feature (g : GraphInstance) (v u : Fin g.1) : Fin g.1 × Fin g.1 :=
  if u < v ∧ (HamiltonianPathUndirected.Graph g).Adj u v then (u, v) else (v, u)

private theorem feature_injective (g : GraphInstance) (v : Fin g.1) :
    Function.Injective (feature g v) := by
  intro u w h
  unfold feature at h
  split at h <;> split at h <;> simp_all

private noncomputable def label (g : GraphInstance) (v : Fin g.1) :
    Finset (Fin g.1 × Fin g.1) :=
  Finset.univ.image (feature g v)

private theorem card_label (g : GraphInstance) (v : Fin g.1) :
    (label g v).card = g.1 := by
  simp [label, Finset.card_image_of_injective, feature_injective]

private theorem label_common {g : GraphInstance} {v w : Fin g.1} (hvw : v ≠ w)
    (a : Fin g.1 × Fin g.1) :
    a ∈ label g v ∩ label g w ↔
      (HamiltonianPathUndirected.Graph g).Adj v w ∧ a = (min v w, max v w) := by
  classical
  wlog hlt : v < w generalizing v w
  · have h' : w < v := lt_of_le_of_ne (le_of_not_gt hlt) hvw.symm
    simpa [Finset.inter_comm, min_comm, max_comm,
      (HamiltonianPathUndirected.Graph g).adj_comm] using this hvw.symm h'
  simp only [min_eq_left hlt.le, max_eq_right hlt.le]
  constructor
  · intro h
    obtain ⟨hv, hw⟩ := Finset.mem_inter.mp h
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hv
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hw
    have hh : feature g w z = feature g v u := hz.trans hu.symm
    by_cases huv : u < v ∧ (HamiltonianPathUndirected.Graph g).Adj u v <;>
      by_cases hzw : z < w ∧ (HamiltonianPathUndirected.Graph g).Adj z w
    · have hp : (z, w) = (u, v) := by simpa [feature, huv, hzw] using hh
      exact False.elim (hvw (Prod.mk.inj hp).2.symm)
    · have hp : (w, z) = (u, v) := by simpa [feature, huv, hzw] using hh
      exact False.elim (lt_asymm hlt (by rw [(Prod.mk.inj hp).1]; exact huv.1))
    · have hp : (z, w) = (v, u) := by simpa [feature, huv, hzw] using hh
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨hzw.2, hu.symm.trans (ite_eq_right huv)⟩
    · have hp : (w, z) = (v, u) := by simpa [feature, huv, hzw] using hh
      exact False.elim (hvw (Prod.mk.inj hp).1.symm)
  · rintro ⟨hadj, rfl⟩
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _,
        ite_eq_right (fun h => lt_asymm hlt h.1)⟩
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, ite_eq_left ⟨hlt, hadj⟩⟩

open Classical in
private theorem card_label_inter {g : GraphInstance} {v w : Fin g.1} (hvw : v ≠ w) :
    (label g v ∩ label g w).card =
      if (HamiltonianPathUndirected.Graph g).Adj v w then 1 else 0 := by
  classical
  split_ifs with h
  · have he : label g v ∩ label g w = {(min v w, max v w)} := by
      ext a
      rw [label_common hvw]
      simp [h]
    simp [he]
  · have he : label g v ∩ label g w = ∅ := by
      ext a
      rw [label_common hvw]
      simp [h]
    simp [he]

private def changes {α : Type} [DecidableEq α] (a b : Finset α) : ℕ :=
  (a \ b).card + (b \ a).card

private theorem changes_triangle {α : Type} [DecidableEq α] (a b c : Finset α) :
    changes a c ≤ changes a b + changes b c := by
  have step (s t u : Finset α) : (s \ u).card ≤ (s \ t).card + (t \ u).card := by
    calc
      (s \ u).card ≤ ((s \ t) ∪ (t \ u)).card := Finset.card_le_card (by
        intro x hx
        obtain ⟨hs, hu⟩ := Finset.mem_sdiff.mp hx
        by_cases ht : x ∈ t
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht, hu⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs, ht⟩))
      _ ≤ _ := Finset.card_union_le _ _
  unfold changes
  have := step a b c
  have := step c b a
  omega

open Classical in
private theorem changes_label {g : GraphInstance} {v w : Fin g.1} (hvw : v ≠ w) :
    changes (label g v) (label g w) =
      2 * (g.1 - if (HamiltonianPathUndirected.Graph g).Adj v w then 1 else 0) := by
  classical
  rw [changes, Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm (label g w),
    card_label, card_label, card_label_inter hvw, Nat.two_mul]

private def routeCost {α : Type} [DecidableEq α] (finish : Finset α) :
    Finset α → List (Finset α) → ℕ
  | a, [] => changes a finish
  | a, b :: bs => changes a b + routeCost finish b bs

private theorem routeCost_le {α : Type} [DecidableEq α] {M : Type} (weight : M → ℕ)
    (next : Finset α → M → Finset α) (mark : M → Option (Finset α))
    (step : ∀ a m, changes a (next a m) ≤ weight m)
    (a : Finset α) (ms : List M)
    (valid : ∀ pre m post b, ms = pre ++ m :: post → mark m = some b →
      pre.foldl next a = b) :
    routeCost (ms.foldl next a) a (ms.filterMap mark) ≤ (ms.map weight).sum := by
  induction ms generalizing a with
  | nil => simp [routeCost, changes]
  | cons m ms ih =>
    have ht : ∀ pre u post b, ms = pre ++ u :: post → mark u = some b →
        pre.foldl next (next a m) = b := by
      intro pre u post b he hm
      exact valid (m :: pre) u post b (congrArg (m :: ·) he) hm
    have hb := ih (next a m) ht
    simp only [List.foldl_cons, List.filterMap_cons, List.map_cons, List.sum_cons]
    have hskip : routeCost (ms.foldl next (next a m)) a (ms.filterMap mark) ≤
        weight m + (ms.map weight).sum := by
      cases hq : List.filterMap mark ms with
      | nil =>
        simp only [hq, routeCost] at hb ⊢
        exact (changes_triangle _ _ _).trans (Nat.add_le_add (step a m) hb)
      | cons b bs =>
        simp only [hq, routeCost] at hb ⊢
        have hh := changes_triangle a (next a m) b
        have hs := step a m
        omega
    cases hm : mark m with
    | none => simpa only [hm] using hskip
    | some b =>
      have he : a = b := valid [] m ms b rfl hm
      simpa only [hm, routeCost, ← he, changes, Finset.sdiff_self, Finset.card_empty,
        Nat.zero_add] using hskip

private theorem routeCost_label_bounds (g : GraphInstance) (v : Fin g.1)
    (vs : List (Fin g.1)) (hd : (v :: vs).Nodup) :
    let bound := g.1 + 2 * (g.1 - 1) * vs.length
    let cost := routeCost ∅ (label g v) (vs.map (label g))
    bound ≤ cost ∧ (cost ≤ bound ↔ (v :: vs).IsChain (HamiltonianPathUndirected.Graph g).Adj) := by
  induction vs generalizing v with
  | nil => simp [routeCost, changes, card_label]
  | cons w ws ih =>
    have hne : v ≠ w := fun h => (List.nodup_cons.mp hd).1 (by simp [h])
    have ht := ih w (List.nodup_cons.mp hd).2
    simp only [List.map_cons, List.length_cons, routeCost, changes_label hne,
      List.isChain_cons_cons, Nat.mul_succ]
    dsimp only at ht
    cases g with
    | mk m es =>
      have hm : 0 < m := Nat.zero_lt_of_lt v.isLt
      dsimp only at ht ⊢
      by_cases h : (HamiltonianPathUndirected.Graph (m, es)).Adj v w
      · simp only [h, ite_true, true_and]
        constructor
        · omega
        · rw [← ht.2]
          exact ⟨by omega, by omega⟩
      · simp only [h, ite_false, false_and, Nat.sub_zero, iff_false]
        exact ⟨by omega, by omega⟩

-- Starting and ending at the empty label costs m flips each way. The m - 1 transitions
-- between vertices cost at least 2 * (m - 1) each, with equality exactly along edges.
private def rowBudget (m : ℕ) : ℕ := 2 * m + 2 * (m - 1) * (m - 1)

private theorem routeCost_budget {g : GraphInstance} {vs : List (Fin g.1)}
    (hl : vs.length = g.1) (hd : vs.Nodup) (hm : 0 < g.1) :
    routeCost ∅ ∅ (vs.map (label g)) ≤ rowBudget g.1 ↔
    vs.IsChain (HamiltonianPathUndirected.Graph g).Adj := by
  rcases vs with _ | ⟨v, vs⟩
  · simp at hl
    omega
  · have he : vs.length = g.1 - 1 := by simp at hl; omega
    simp only [List.map_cons, routeCost, changes, Finset.empty_sdiff, Finset.card_empty,
      Finset.sdiff_empty, Nat.zero_add, card_label, rowBudget]
    have h := (routeCost_label_bounds g v vs hd).2
    rw [he] at h
    rw [← h]
    omega

private def halfIndex (x : Fin n) : ℕ := min x.val x.rev.val

private theorem halfIndex_rev (x : Fin n) : halfIndex x.rev = halfIndex x := by
  simp [halfIndex, min_comm]

private theorem halfIndex_eq_iff (x y : Fin n) :
    halfIndex x = halfIndex y ↔ x = y ∨ x = y.rev := by
  constructor
  · unfold halfIndex
    by_cases hx : x.val ≤ x.rev.val <;> by_cases hy : y.val ≤ y.rev.val
    · simp only [min_eq_left hx, min_eq_left hy]
      exact fun h => Or.inl (Fin.ext h)
    · simp only [min_eq_left hx, min_eq_right (le_of_not_ge hy)]
      exact fun h => Or.inr (Fin.ext h)
    · simp only [min_eq_right (le_of_not_ge hx), min_eq_left hy]
      exact fun h => Or.inr (by simpa using congrArg Fin.rev (Fin.ext h))
    · simp only [min_eq_right (le_of_not_ge hx), min_eq_right (le_of_not_ge hy)]
      exact fun h => Or.inl (by simpa using congrArg Fin.rev (Fin.ext h))
  · rintro (rfl | rfl)
    · rfl
    · exact halfIndex_rev y

private def lowAxis (h : ℕ) (i : Fin h) : Fin (2 * h) := ⟨i, by omega⟩

private theorem halfIndex_lowAxis (h : ℕ) (i : Fin h) :
    halfIndex (lowAxis h i) = i := by
  unfold halfIndex
  simp only [lowAxis, Fin.val_rev]
  exact min_eq_left (by omega)

private theorem lowAxis_ne_rev (h : ℕ) (i : Fin h) :
    lowAxis h i ≠ (lowAxis h i).rev := by
  intro he
  have hv := congrArg Fin.val he
  simp only [lowAxis, Fin.val_rev] at hv
  omega

private def rowWeight {n : ℕ} : Move n → ℕ
  | .inl _ => 1
  | .inr _ => 0

private def colWeight {n : ℕ} : Move n → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem weight_sum (ts : List (Move n)) :
    (ts.map rowWeight).sum + (ts.map colWeight).sum = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [rowWeight, colWeight] <;> omega

private def flipsRowPair (r : Fin n) : Move n → Bool
  | .inl y => decide (halfIndex r = halfIndex y)
  | .inr _ => false

private theorem rowBit_cons (r : Fin n) (hr : r ≠ r.rev) (t : Move n) (ts : List (Move n)) :
    rowBit r (t :: ts) = (flipsRowPair r t ^^ rowBit r ts) := by
  cases t with
  | inr x => simp [flipsRowPair, rowBit, oddRow]
  | inl y =>
    by_cases hy : y = r
    · subst y
      simp [flipsRowPair, rowBit, oddRow, hr]
    · by_cases hz : y = r.rev
      · subst y
        simp [flipsRowPair, rowBit, oddRow, halfIndex_rev, Ne.symm hr]
      · have h : halfIndex r ≠ halfIndex y := by
          intro h
          rcases (halfIndex_eq_iff y r).mp h.symm with h | h
          · exact hy h
          · exact hz h
        simp [flipsRowPair, rowBit, oddRow, hy, hz, h]

private def toggle {α : Type} [DecidableEq α] (a : Finset α) (x : α) : Finset α :=
  if x ∈ a then a.erase x else insert x a

private theorem mem_toggle {α : Type} [DecidableEq α] (a : Finset α) (x y : α) :
    decide (y ∈ toggle a x) = (decide (y = x) ^^ decide (y ∈ a)) := by
  by_cases hy : y = x
  · subst y
    by_cases h : x ∈ a <;> simp [toggle, h]
  · by_cases h : x ∈ a <;> simp [toggle, h, hy]

private theorem changes_toggle {α : Type} [DecidableEq α] (a : Finset α) (x : α) :
    changes a (toggle a x) ≤ 1 := by
  by_cases h : x ∈ a
  · have he : a \ a.erase x = {x} := by ext y; simp; aesop
    simp [toggle, h, changes, he, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset _ _)]
  · have he : insert x a \ a = {x} := by ext y; simp; aesop
    simp [toggle, h, changes, he, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert _ _)]

-- More copies than the row budget force at least one column pair per vertex to be used exactly
-- once. An untouched column pair and an untouched row pair fix the final top and bottom colors.
private def copies (m : ℕ) := rowBudget m + 1

private def columns (m : ℕ) := m * copies m

private def budget (m : ℕ) := columns m + rowBudget m

private def halfSide (m : ℕ) := budget m + columns m + m * m + 2

private def rowPos (m : ℕ) (a : Fin m × Fin m) : Fin (2 * halfSide m) :=
  lowAxis _ ⟨(finProdFinEquiv a).val + 1, by
    have := (finProdFinEquiv a).isLt
    unfold halfSide
    omega⟩

private def colPos (m : ℕ) (v : Fin m) (j : Fin (copies m)) : Fin (2 * halfSide m) :=
  lowAxis _ ⟨(finProdFinEquiv (v, j)).val + 1, by
    have := (finProdFinEquiv (v, j)).isLt
    unfold halfSide columns
    omega⟩

private theorem halfIndex_rowPos (m : ℕ) (a : Fin m × Fin m) :
    halfIndex (rowPos m a) = (finProdFinEquiv a).val + 1 :=
  halfIndex_lowAxis _ _

private theorem halfIndex_colPos (m : ℕ) (v : Fin m) (j : Fin (copies m)) :
    halfIndex (colPos m v j) = (finProdFinEquiv (v, j)).val + 1 :=
  halfIndex_lowAxis _ _

private theorem colPos_unique {m : ℕ} {v w : Fin m} {i j : Fin (copies m)}
    (h : halfIndex (colPos m v i) = halfIndex (colPos m w j)) : v = w ∧ i = j := by
  simp only [halfIndex_colPos, Nat.add_right_cancel_iff] at h
  exact Prod.mk.inj (finProdFinEquiv.injective (Fin.ext h))

private def rowState (m : ℕ) (ms : List (Move (2 * halfSide m))) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun a => rowBit (rowPos m a) ms

private def rowStep (m : ℕ) (state : Finset (Fin m × Fin m)) :
    Move (2 * halfSide m) → Finset (Fin m × Fin m)
  | .inr _ => state
  | .inl r =>
    if h : 0 < halfIndex r ∧ halfIndex r ≤ m * m then
      toggle state (finProdFinEquiv.symm ⟨halfIndex r - 1, by omega⟩)
    else state

private theorem changes_rowStep (m : ℕ) (s : Finset (Fin m × Fin m))
    (t : Move (2 * halfSide m)) : changes s (rowStep m s t) ≤ rowWeight t := by
  cases t with
  | inr c => simp [rowStep, rowWeight, changes]
  | inl r =>
    simp only [rowStep, rowWeight]
    split
    · apply changes_toggle
    · simp [changes]

private theorem rowBit_append (r : Fin n) (ms ts : List (Move n)) :
    rowBit r (ms ++ ts) = (rowBit r ms ^^ rowBit r ts) := by
  unfold rowBit
  rw [oddRow_append, oddRow_append]
  cases oddRow r ms <;> cases oddRow r ts <;>
    cases oddRow r.rev ms <;> cases oddRow r.rev ts <;> rfl

private theorem rowState_snoc (m : ℕ) (ms : List (Move (2 * halfSide m)))
    (t : Move (2 * halfSide m)) : rowState m (ms ++ [t]) = rowStep m (rowState m ms) t := by
  apply Finset.ext
  intro a
  have hmem : decide (a ∈ rowState m ms) = rowBit (rowPos m a) ms := by
    cases hx : rowBit (rowPos m a) ms <;> simp [rowState, hx]
  suffices he : rowBit (rowPos m a) (ms ++ [t]) =
      decide (a ∈ rowStep m (rowState m ms) t) by
    rw [rowState, Finset.mem_filter, he, decide_eq_true_eq,
      and_iff_right (Finset.mem_univ _)]
  have hr : rowPos m a ≠ (rowPos m a).rev := lowAxis_ne_rev _ _
  rw [rowBit_append, rowBit_cons _ hr]
  change (rowBit (rowPos m a) ms ^^ (flipsRowPair (rowPos m a) t ^^ false)) = _
  rw [Bool.xor_false]
  cases t with
  | inr c =>
    rw [rowStep, flipsRowPair, Bool.xor_false]
    exact hmem.symm
  | inl r =>
    simp only [rowStep, flipsRowPair, halfIndex_rowPos]
    split
    · rename_i h
      rw [mem_toggle, hmem, Bool.xor_comm]
      have he : a = finProdFinEquiv.symm ⟨halfIndex r - 1, by omega⟩ ↔
          (finProdFinEquiv a).val + 1 = halfIndex r := by
        rw [Equiv.eq_symm_apply, Fin.ext_iff]
        change (finProdFinEquiv a).val = halfIndex r - 1 ↔ _
        omega
      simp only [he]
    · rename_i h
      have hne : (finProdFinEquiv a).val + 1 ≠ halfIndex r := by
        have := (finProdFinEquiv a).isLt
        omega
      rw [hmem]
      simp only [hne, decide_false, Bool.xor_false]

private theorem rowState_fold (m : ℕ) (ms : List (Move (2 * halfSide m))) :
    ms.foldl (rowStep m) ∅ = rowState m ms := by
  induction ms using List.reverseRecOn with
  | nil => simp [rowState, rowBit, oddRow]
  | append_singleton ms t ih => simp [List.foldl_append, ih, rowState_snoc]

private def edge (g : GraphInstance) (a b : ℕ) : Bool :=
  (g.2.contains (a, b) || g.2.contains (b, a))

private def labelBit (g : GraphInstance) (v a b : ℕ) : Bool :=
  if a < b then
    (v == a) || ((v == b) && edge g a b)
  else
    (v == a) && !(decide (b < a) && edge g b a)

private theorem labelBit_iff {g : GraphInstance} (v a b : Fin g.1) :
    labelBit g v a b = true ↔ (a, b) ∈ label g v := by
  classical
  have hadj {u w : Fin g.1} :
      (HamiltonianPathUndirected.Graph g).Adj u w ↔
      u ≠ w ∧ edge g u w = true := by
    simp [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj, edge]
  simp only [label, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    unfold labelBit at h
    split at h
    · rename_i hab
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with hva | ⟨hvb, he⟩
      · obtain rfl : v = a := Fin.ext hva
        exact ⟨b, ite_eq_right (fun hp => not_lt_of_ge hab.le hp.1)⟩
      · obtain rfl : v = b := Fin.ext hvb
        exact ⟨a, ite_eq_left ⟨hab, hadj.mpr ⟨ne_of_lt hab, he⟩⟩⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        Bool.and_eq_false_eq_eq_false_or_eq_false, decide_eq_false_iff_not] at h
      obtain rfl : v = a := Fin.ext h.1
      exact ⟨b, ite_eq_right (fun hp => h.2.elim (fun hn => hn hp.1)
        (fun hn => by simp [(hadj.mp hp.2).2] at hn))⟩
  · rintro ⟨u, hu⟩
    unfold feature at hu
    split at hu
    · obtain ⟨h, had⟩ := ‹u < v ∧ (HamiltonianPathUndirected.Graph g).Adj u v›
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
      simp [labelBit, h, (hadj.mp had).2]
    · rename_i hn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
      by_cases h : v < u
      · simp [labelBit, h]
      · by_cases he : u < v
        · have hno : edge g u v = false := by
            cases hc : edge g u v
            · rfl
            · exact False.elim (hn ⟨he, hadj.mpr ⟨ne_of_lt he, hc⟩⟩)
          simp [labelBit, h, hno]
        · simp [labelBit, h, he]

private def activeCol (m x : ℕ) : Bool := decide (0 < x ∧ x ≤ columns m)

private def topBit (g : GraphInstance) (x y : ℕ) : Bool :=
  let a := min y (2 * halfSide g.1 - 1 - y)
  activeCol g.1 x &&
    !(decide (0 < a ∧ a ≤ g.1 * g.1) &&
      labelBit g ((x - 1) / copies g.1) ((a - 1) / g.1) ((a - 1) % g.1))

private def puzzle (g : GraphInstance) : RubiksSquareInstance :=
  let n := 2 * halfSide g.1
  let data := List.range n
  (n, data.map (fun y => data.map fun x => (topBit g x y).toNat),
    data.map (fun y => data.map fun x => (!topBit g x y).toNat),
    data.map (fun _ => 2), data.map (fun _ => 3),
    data.map (fun x => if activeCol g.1 x then 5 else 4),
    data.map (fun x => if activeCol g.1 x then 4 else 5), budget g.1)

private theorem no_row (r : Fin n) (ms : List (Move n)) (h : Sum.inl r ∉ ms) :
    oddRow r ms = false := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.mem_cons, not_or] at h
    have hn : m ≠ .inl r := Ne.symm h.1
    simp [oddRow, hn, ih h.2]

private theorem no_column_append (x : Fin n) (pre post : List (Move n)) :
    ¬ columnUsed x (pre ++ post) ↔ ¬ columnUsed x pre ∧ ¬ columnUsed x post := by
  simp only [columnUsed, List.mem_append]
  tauto

private theorem single_column_values (x y : Fin n) (hx : x ≠ x.rev)
    (t b e w no so : ℕ) (pre post : List (Move n))
    (hp : ¬ columnUsed x pre) (hq : ¬ columnUsed x post)
    (he : oddRow y post = oddRow y pre)
    (hf : rowBit y pre = false → oddRow y pre = false) :
    let C := play (monoConfig n t b e w no so) (pre ++ .inr x :: post)
    ((C.top x y, C.bottom x y), (C.top x.rev y, C.bottom x.rev y)) =
      ((if rowBit y pre then (t, b) else (b, t)), (t, b)) := by
  rw [play_append]
  let C := play (monoConfig n t b e w no so) pre
  change (((play (flipColumn x C) post).top x y, (play (flipColumn x C) post).bottom x y),
    ((play (flipColumn x C) post).top x.rev y,
      (play (flipColumn x C) post).bottom x.rev y)) = _
  have hqr := fun h => hq ((columnUsed_rev x post).mp h)
  have hpr := fun h => hp ((columnUsed_rev x pre).mp h)
  have h₀ := no_column (monoConfig n t b e w no so) x y pre hp
  have h₁ := no_column (monoConfig n t b e w no so) x.rev y pre hpr
  have h₂ := no_column (monoConfig n t b e w no so) x y.rev pre hp
  change (C.top x y, C.bottom x y) = _ at h₀
  change (C.top x.rev y, C.bottom x.rev y) = _ at h₁
  change (C.top x y.rev, C.bottom x y.rev) = _ at h₂
  rw [no_column _ _ _ _ hq, no_column _ _ _ _ hqr, he]
  cases ha : oddRow y pre <;> cases hb : oddRow y.rev pre <;>
    simp_all [rowBit, monoConfig, flipColumn, Ne.symm hx]

private def interior (r : Fin n) : Prop := r.val ≠ 0 ∧ r.val + 1 ≠ n

private def interiorMove : Move n → Prop
  | .inl r => interior r
  | .inr c => interior c

private def oddCol (x : Fin n) : List (Move n) → Bool
  | [] => false
  | t :: ts => decide (t = .inr x) ^^ oddCol x ts

private theorem oddCol_append (r : Fin n) (ms ts : List (Move n)) :
    oddCol r (ms ++ ts) = (oddCol r ms ^^ oddCol r ts) := by
  induction ms with
  | nil => simp [oddCol]
  | cons m ms ih => simp only [List.cons_append, oddCol, ih, Bool.xor_assoc]

private theorem no_oddCol (x : Fin n) (ms : List (Move n)) (h : Sum.inr x ∉ ms) :
    oddCol x ms = false := by
  induction ms with
  | nil => rfl
  | cons t ts ih =>
    rw [List.mem_cons, not_or] at h
    simp [oddCol, Ne.symm h.1, ih h.2]

private theorem interior_sides (C : Config n) (x y : Fin n) (ts : List (Move n))
    (hi : ∀ t ∈ ts, interiorMove t) :
    ((play C ts).east y, (play C ts).west y) =
        (if oddRow y ts then (C.west y, C.east y) else (C.east y, C.west y)) ∧
    ((play C ts).north x, (play C ts).south x) =
        (if oddCol x ts then (C.south x, C.north x) else (C.north x, C.south x)) := by
  induction ts generalizing C with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    have h := hi t (by simp)
    have ht := ih (applyMove t C) (fun u hu => hi u (by simp [hu]))
    change ((play (applyMove t C) ts).east y, (play (applyMove t C) ts).west y) = _ ∧
      ((play (applyMove t C) ts).north x, (play (applyMove t C) ts).south x) = _
    rw [ht.1, ht.2]
    cases t with
    | inl r =>
      change interior r at h
      by_cases hr : y = r
      · subst r
        cases ho : oddRow y ts <;> cases hc : oddCol x ts <;>
          simp [applyMove, flipRow, h.1, h.2, oddRow, oddCol, ho, hc]
      · cases ho : oddRow y ts <;> cases hc : oddCol x ts <;>
          simp [applyMove, flipRow, h.1, h.2, oddRow, oddCol, hr, Ne.symm hr, ho, hc]
    | inr c =>
      change interior c at h
      by_cases hc : x = c
      · subst c
        cases ho : oddRow y ts <;> cases hr : oddCol x ts <;>
          simp [applyMove, flipColumn, h.1, h.2, oddRow, oddCol, ho, hr]
      · cases ho : oddRow y ts <;> cases hr : oddCol x ts <;>
          simp [applyMove, flipColumn, h.1, h.2, oddRow, oddCol, hc, Ne.symm hc, ho, hr]

private theorem puzzle_config (g : GraphInstance) :
    config (puzzle g) =
      { top := fun x y => (topBit g x y).toNat
        bottom := fun x y => (!topBit g x y).toNat
        east := fun _ => 2
        west := fun _ => 3
        north := fun x => if activeCol g.1 x then 5 else 4
        south := fun x => if activeCol g.1 x then 4 else 5 } := by
  apply config_eq <;> funext <;>
    simp [config, puzzle, List.getD_eq_getElem?_getD]

private theorem puzzle_dimensions (g : GraphInstance) (h :
    ∃ C₀ ∈ solvedPlacements (puzzle g).1, ∃ ts : List (Move (puzzle g).1),
      play C₀ ts = config (puzzle g)) : WellFormed (puzzle g) := by
  refine ⟨by dsimp [puzzle, halfSide]; omega, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h⟩
  all_goals
    simp only [puzzle, List.length_map, List.length_range, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  · intro y _
    refine ⟨trivial, fun x _ => ?_⟩
    cases topBit g x y <;> decide
  · intro y _
    refine ⟨trivial, fun x _ => ?_⟩
    cases topBit g x y <;> decide
  · intros
    decide
  · intros
    decide
  · intros
    split <;> decide
  · intros
    split <;> decide

private abbrev Label (m : ℕ) := Finset (Fin m × Fin m)

private abbrev SquareMove (m : ℕ) := Move (2 * halfSide m)

private theorem rowPos_injective (m : ℕ) : Function.Injective (rowPos m) := by
  intro a b hab
  have h := congrArg halfIndex hab
  simp only [halfIndex_rowPos, Nat.add_right_cancel_iff] at h
  exact finProdFinEquiv.injective (Fin.ext h)

private theorem rowPos_ne_rev (m : ℕ) (a b : Fin m × Fin m) :
    rowPos m a ≠ (rowPos m b).rev := by
  intro h
  have hh := congrArg halfIndex h
  rw [halfIndex_rev, halfIndex_rowPos, halfIndex_rowPos] at hh
  have he : a = b := finProdFinEquiv.injective (Fin.ext (by omega))
  subst b
  exact lowAxis_ne_rev _ _ h

private theorem colPos_ne_rev (m : ℕ) (u v : Fin m) (i j : Fin (copies m)) :
    colPos m u i ≠ (colPos m v j).rev := by
  intro h
  have hh := congrArg halfIndex h
  rw [halfIndex_rev] at hh
  obtain ⟨rfl, rfl⟩ := colPos_unique hh
  exact lowAxis_ne_rev _ _ h

private noncomputable def rowMoves (m : ℕ) (a b : Label m) : List (SquareMove m) :=
  ((a \ b) ∪ (b \ a)).toList.map fun c => .inl (rowPos m c)

private def colMoves (m : ℕ) (v : Fin m) : List (SquareMove m) :=
  (List.finRange (copies m)).map fun j => .inr (colPos m v j)

private noncomputable def movesTo (g : GraphInstance) (finish : Label g.1) :
    Label g.1 → List (Fin g.1) → List (SquareMove g.1)
  | a, [] => rowMoves g.1 a finish
  | a, v :: vs => rowMoves g.1 a (label g v) ++ colMoves g.1 v ++ movesTo g finish (label g v) vs

private theorem movesTo_length (g : GraphInstance) (a b : Label g.1) (vs : List (Fin g.1)) :
    (movesTo g b a vs).length = routeCost b a (vs.map (label g)) + copies g.1 * vs.length := by
  have hr (s t : Label g.1) : (rowMoves g.1 s t).length = changes s t := by
    have hd : Disjoint (s \ t) (t \ s) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_sdiff]
      tauto
    simp [rowMoves, changes, Finset.card_union_of_disjoint hd]
  induction vs generalizing a with
  | nil => simp [movesTo, routeCost, hr]
  | cons v vs ih =>
    simp only [movesTo, routeCost, List.length_append, List.map_cons, List.length_cons,
      ih, hr, colMoves, List.length_map, List.length_finRange, Nat.mul_succ]
    omega

private theorem movesTo_split (g : GraphInstance) (a b : Label g.1)
    (pre post : List (Fin g.1)) (v : Fin g.1) :
    movesTo g b a (pre ++ v :: post) =
      movesTo g (label g v) a pre ++ (colMoves g.1 v ++ movesTo g b (label g v) post) := by
  induction pre generalizing a with
  | nil => simp [movesTo, List.append_assoc]
  | cons u pre ih =>
    simp only [List.cons_append, movesTo, ih, List.append_assoc]

-- Each row pair encodes one bit. The forward construction uses the lower index of each pair.
private def rowOn (m : ℕ) (a : Label m) (r : Fin (2 * halfSide m)) : Prop :=
  ∃ c ∈ a, rowPos m c = r

private theorem oddRow_nodup (r : Fin n) (ts : List (Move n)) (hd : ts.Nodup) :
    oddRow r ts = decide (Sum.inl r ∈ ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hd
    rw [oddRow, ih ht]
    by_cases hm : t = .inl r
    · subst t
      simp [hn]
    · simp [hm, Ne.symm hm]

open Classical in
private theorem oddRow_rowMoves (m : ℕ) (a b : Label m) (r : Fin (2 * halfSide m)) :
    oddRow r (rowMoves m a b) =
      (decide (rowOn m a r) ^^ decide (rowOn m b r)) := by
  have hn : (rowMoves m a b).Nodup :=
    (Finset.nodup_toList _).map fun _ _ h => rowPos_injective _ (Sum.inl.inj h)
  rw [oddRow_nodup _ _ hn]
  apply Bool.eq_iff_iff.mpr
  simp only [rowMoves, List.mem_map, Finset.mem_toList, Sum.inl.injEq, Finset.mem_union,
    Finset.mem_sdiff, decide_eq_true_eq]
  change (∃ c, ((c ∈ a ∧ c ∉ b) ∨ (c ∈ b ∧ c ∉ a)) ∧ rowPos m c = r) ↔ _
  have unic {c d : Fin m × Fin m} (hc : rowPos m c = r) (hd : rowPos m d = r) :
      c = d := rowPos_injective m (hc.trans hd.symm)
  simp only [rowOn]
  constructor
  · rintro ⟨c, hc, hr⟩
    rcases hc with h | h
    · have hn : ¬ ∃ d ∈ b, rowPos m d = r := fun ⟨d, hd, hd'⟩ =>
        h.2 (unic hr hd' ▸ hd)
      simp [show ∃ d ∈ a, rowPos m d = r from ⟨c, h.1, hr⟩, hn]
    · have hn : ¬ ∃ d ∈ a, rowPos m d = r := fun ⟨d, hd, hd'⟩ =>
        h.2 (unic hr hd' ▸ hd)
      simp [show ∃ d ∈ b, rowPos m d = r from ⟨c, h.1, hr⟩, hn]
  · by_cases ha : ∃ d ∈ a, rowPos m d = r <;> by_cases hb : ∃ d ∈ b, rowPos m d = r
    · simp [ha, hb]
    · rintro _
      obtain ⟨c, hc, hr⟩ := ha
      exact ⟨c, Or.inl ⟨hc, fun h => hb ⟨c, h, hr⟩⟩, hr⟩
    · rintro _
      obtain ⟨c, hc, hr⟩ := hb
      exact ⟨c, Or.inr ⟨hc, fun h => ha ⟨c, h, hr⟩⟩, hr⟩
    · simp [ha, hb]

open Classical in
private theorem oddRow_movesTo (g : GraphInstance) (a b : Label g.1) (vs : List (Fin g.1))
    (r : Fin (2 * halfSide g.1)) :
    oddRow r (movesTo g b a vs) = (decide (rowOn g.1 a r) ^^ decide (rowOn g.1 b r)) := by
  induction vs generalizing a with
  | nil => exact oddRow_rowMoves _ _ _ _
  | cons v vs ih =>
    have hc : oddRow r (colMoves g.1 v) = false := no_row _ _ (by simp [colMoves])
    simp only [movesTo, oddRow_append, oddRow_rowMoves, hc, Bool.xor_false, ih]
    cases (decide (rowOn g.1 a r)) <;> cases (decide (rowOn g.1 (label g v) r)) <;>
      cases (decide (rowOn g.1 b r)) <;> rfl

private def onlyColumns {n : ℕ} (ts : List (Move n)) : List (Move n) :=
  ts.filter fun t => t.isRight

private theorem onlyColumns_movesTo (g : GraphInstance) (a b : Label g.1)
    (vs : List (Fin g.1)) : onlyColumns (movesTo g b a vs) = vs.flatMap (colMoves g.1) := by
  have hr (s t : Label g.1) : onlyColumns (rowMoves g.1 s t) = [] := by
    simp [onlyColumns, rowMoves, List.filter_map, Function.comp_def]
  have hc (v : Fin g.1) : onlyColumns (colMoves g.1 v) = colMoves g.1 v := by
    simp [onlyColumns, colMoves, List.filter_map, Function.comp_def]
  induction vs generalizing a with
  | nil => exact hr _ _
  | cons v vs ih =>
    change onlyColumns ((rowMoves g.1 a (label g v) ++ colMoves g.1 v) ++
      movesTo g b (label g v) vs) = _
    simp only [onlyColumns, List.filter_append]
    change (onlyColumns (rowMoves g.1 a (label g v)) ++ onlyColumns (colMoves g.1 v)) ++
      onlyColumns (movesTo g b (label g v) vs) = _
    rw [hr, hc, ih]
    rfl

private theorem onlyColumns_nodup (g : GraphInstance) (a b : Label g.1)
    (vs : List (Fin g.1)) (hd : vs.Nodup) : (onlyColumns (movesTo g b a vs)).Nodup := by
  rw [onlyColumns_movesTo, List.nodup_flatMap]
  refine ⟨?_, hd.pairwise_of_forall_ne ?_⟩
  · intro v _
    exact (List.nodup_finRange _).map fun i j h =>
      (colPos_unique (congrArg halfIndex (Sum.inr.inj h))).2
  · intro u _ v _ hn
    change List.Disjoint (colMoves g.1 u) (colMoves g.1 v)
    rw [List.disjoint_left]
    intro t ht hu
    simp only [colMoves, List.mem_map, List.mem_finRange, true_and] at ht hu
    obtain ⟨i, rfl⟩ := ht
    obtain ⟨j, h⟩ := hu
    exact hn (colPos_unique (congrArg halfIndex (Sum.inr.inj h.symm))).1

private theorem mem_col_movesTo (g : GraphInstance) (a b : Label g.1)
    (vs : List (Fin g.1)) (x : Fin (2 * halfSide g.1)) :
    Sum.inr x ∈ movesTo g b a vs ↔ ∃ v ∈ vs, ∃ j, colPos g.1 v j = x := by
  have hm : Sum.inr x ∈ onlyColumns (movesTo g b a vs) ↔
      Sum.inr x ∈ movesTo g b a vs := by simp [onlyColumns]
  rw [← hm, onlyColumns_movesTo]
  simp [colMoves, List.mem_flatMap]

private theorem movesTo_interior (g : GraphInstance) (a b : Label g.1)
    (vs : List (Fin g.1)) (t : SquareMove g.1) (ht : t ∈ movesTo g b a vs) :
    interiorMove t := by
  have hr (s t : Label g.1) (u : SquareMove g.1) (hu : u ∈ rowMoves g.1 s t) :
      interiorMove u := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hu
    have := (finProdFinEquiv c).isLt
    change (_ : ℕ) ≠ 0 ∧ (_ : ℕ) + 1 ≠ _
    simp only [rowPos, lowAxis, halfSide]
    omega
  induction vs generalizing a with
  | nil => exact hr _ _ _ ht
  | cons v vs ih =>
    simp only [movesTo, List.mem_append, colMoves, List.mem_map, List.mem_finRange,
      true_and] at ht
    rcases ht with (h | ⟨j, rfl⟩) | h
    · exact hr _ _ _ h
    · have := (finProdFinEquiv (v, j)).isLt
      change (_ : ℕ) ≠ 0 ∧ (_ : ℕ) + 1 ≠ _
      simp only [colPos, lowAxis, halfSide, columns]
      omega
    · exact ih _ h

private theorem colPos_val (m : ℕ) (v : Fin m) (j : Fin (copies m)) :
    (colPos m v j).val = (finProdFinEquiv (v, j)).val + 1 := rfl

private theorem activeCol_iff (m : ℕ) (x : Fin (2 * halfSide m)) :
    activeCol m x = true ↔ ∃ v j, colPos m v j = x := by
  simp only [activeCol, decide_eq_true_eq]
  constructor
  · intro h
    let a : Fin (m * copies m) := ⟨x.val - 1, by unfold columns at h; omega⟩
    let v := (finProdFinEquiv.symm a).1
    let j := (finProdFinEquiv.symm a).2
    have he : finProdFinEquiv (v, j) = a := Equiv.apply_symm_apply finProdFinEquiv a
    refine ⟨v, j, Fin.ext ?_⟩
    rw [colPos_val, he]
    dsimp [a]
    omega
  · rintro ⟨v, j, rfl⟩
    have := (finProdFinEquiv (v, j)).isLt
    rw [colPos_val]
    unfold columns
    omega

private theorem topBit_inactive (g : GraphInstance) (x y : ℕ)
    (hc : activeCol g.1 x = false) : topBit g x y = false := by simp [topBit, hc]

open Classical in
private theorem topBit_colPos (g : GraphInstance) (v : Fin g.1) (j : Fin (copies g.1))
    (y : Fin (2 * halfSide g.1)) :
    topBit g (colPos g.1 v j) y =
      !decide (rowOn g.1 (label g v) y ∨ rowOn g.1 (label g v) y.rev) := by
  have hcol := (activeCol_iff g.1 _).mpr ⟨v, j, rfl⟩
  have hdiv : ((colPos g.1 v j).val - 1) / copies g.1 = v.val := by
    rw [colPos_val, Nat.add_sub_cancel]
    have h := finProdFinEquiv.symm_apply_apply (v, j)
    rw [finProdFinEquiv_symm_apply] at h
    exact congrArg (fun p : Fin g.1 × Fin (copies g.1) => p.1.val) h
  have hrep (a : Fin g.1 × Fin g.1) :
      halfIndex (rowPos g.1 a) = halfIndex y ↔ rowPos g.1 a = y ∨ rowPos g.1 a = y.rev :=
    halfIndex_eq_iff _ _
  have hy : min y.val (2 * halfSide g.1 - 1 - y.val) = halfIndex y := by
    simp only [halfIndex, Fin.val_rev]
    congr 1
    omega
  simp only [topBit, hcol, Bool.true_and, hdiv, hy]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, rowOn, ← exists_or, ← and_or_left,
    ← hrep, halfIndex_rowPos]
  by_cases h : 0 < halfIndex y ∧ halfIndex y ≤ g.1 * g.1
  · let a : Fin (g.1 * g.1) := ⟨halfIndex y - 1, by omega⟩
    rw [and_iff_right h]
    change labelBit g v (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 = true ↔ _
    rw [labelBit_iff]
    constructor
    · intro ha
      exact ⟨_, ha, by rw [Equiv.apply_symm_apply]; dsimp [a]; omega⟩
    · rintro ⟨b, hb, he⟩
      have hac : finProdFinEquiv b = a := Fin.ext (by dsimp [a]; omega)
      simpa [← hac] using hb
  · simp only [h, false_and, false_iff]
    rintro ⟨a, _, he⟩
    have := (finProdFinEquiv a).isLt
    omega

private theorem oddRow_empty_route (g : GraphInstance) (vs : List (Fin g.1))
    (y : Fin (2 * halfSide g.1)) : oddRow y (movesTo g ∅ ∅ vs) = false := by
  classical
  simp [oddRow_movesTo, rowOn]

private theorem no_column_parts {C : Type} (p : C → Bool) (xs ys : List C) (x : C)
    (hp : p x = true) (hn : ((xs ++ x :: ys).filter p).Nodup) :
    x ∉ xs ∧ x ∉ ys := by
  simp only [List.filter_append, List.filter_cons, hp] at hn
  have h := List.nodup_append.mp hn
  have hd := List.nodup_cons.mp h.2.1
  refine ⟨fun hmem => ?_, fun hy => hd.1 (List.mem_filter.mpr ⟨hy, hp⟩)⟩
  exact h.2.2 x (List.mem_filter.mpr ⟨hmem, hp⟩) x List.mem_cons_self rfl

private theorem puzzle_reachable (g : GraphInstance) (vs : List (Fin g.1))
    (hd : vs.Nodup) (hv : ∀ v, v ∈ vs) :
    play (monoConfig (2 * halfSide g.1) 0 1 2 3 4 5) (movesTo g ∅ ∅ vs) =
      config (puzzle g) := by
  classical
  let ts := movesTo g ∅ ∅ vs
  let C := monoConfig (2 * halfSide g.1) 0 1 2 3 4 5
  have hop (y : Fin (2 * halfSide g.1)) : oddRow y ts = false := oddRow_empty_route g vs y
  have hc (x : Fin (2 * halfSide g.1)) : Sum.inr x ∈ ts ↔ activeCol g.1 x = true := by
    rw [activeCol_iff, mem_col_movesTo]
    simp only [hv, true_and]
  have hcr (v : Fin g.1) (j : Fin (copies g.1)) :
      Sum.inr (colPos g.1 v j).rev ∉ ts := by
    intro h
    obtain ⟨w, _, l, he⟩ := (mem_col_movesTo g ∅ ∅ vs _).mp h
    exact colPos_ne_rev g.1 w v l j he
  have hdcol := onlyColumns_nodup g ∅ ∅ vs hd
  have hpart (x : Fin (2 * halfSide g.1)) (pre post : List (SquareMove g.1))
      (he : ts = pre ++ .inr x :: post) :
      Sum.inr x ∉ pre ∧ Sum.inr x ∉ post := by
    apply no_column_parts Sum.isRight pre post (.inr x) rfl
    rw [← he]
    exact hdcol
  have ho (x : Fin (2 * halfSide g.1)) : oddCol x ts = activeCol g.1 x := by
    cases h : activeCol g.1 x
    · apply no_oddCol
      simp only [hc, h, Bool.false_eq_true, not_false_eq_true]
    · obtain ⟨pre, post, he⟩ := List.append_of_mem ((hc x).mpr h)
      have hn := hpart x pre post he
      rw [he, oddCol_append, no_oddCol _ _ hn.1, oddCol, no_oddCol _ _ hn.2]
      simp
  have hfaces (x y : Fin (2 * halfSide g.1)) :
      ((play C ts).top x y, (play C ts).bottom x y) =
        ((topBit g x y).toNat, (!topBit g x y).toNat) := by
    by_cases hs : columnUsed x ts
    · obtain ⟨v, j, hx⟩ : ∃ v j, x = colPos g.1 v j ∨ x.rev = colPos g.1 v j := by
        rcases hs with h | h
        · obtain ⟨v, _, j, he⟩ := (mem_col_movesTo g ∅ ∅ vs _).mp h
          exact ⟨v, j, Or.inl he.symm⟩
        · obtain ⟨v, _, j, he⟩ := (mem_col_movesTo g ∅ ∅ vs _).mp h
          exact ⟨v, j, Or.inr he.symm⟩
      let c := colPos g.1 v j
      obtain ⟨prev, next, hvsplit⟩ := List.append_of_mem (hv v)
      have hmem : Sum.inr c ∈ colMoves g.1 v := by simp [c, colMoves]
      obtain ⟨cp, cq, hcsplit⟩ := List.append_of_mem hmem
      let pre := movesTo g (label g v) ∅ prev ++ cp
      let post := cq ++ movesTo g ∅ (label g v) next
      have he : ts = pre ++ .inr c :: post := by
        change movesTo g ∅ ∅ vs = _
        rw [hvsplit, movesTo_split, hcsplit]
        simp [pre, post, List.append_assoc]
      have hn := hpart c pre post he
      have hnrev := hcr v j
      rw [he] at hnrev
      simp only [List.mem_append, List.mem_cons, not_or] at hnrev
      have hpar (y : Fin (2 * halfSide g.1)) :
          oddRow y pre = decide (rowOn g.1 (label g v) y) := by
        have hcp : Sum.inl y ∉ cp := by
          intro hm
          have hh : Sum.inl y ∈ colMoves g.1 v := by rw [hcsplit]; simp [hm]
          simp [colMoves] at hh
        simp [pre, oddRow_append, oddRow_movesTo, rowOn, no_row _ _ hcp]
      have hpost : oddRow y post = oddRow y pre := by
        have h := hop y
        rw [he, oddRow_append, oddRow] at h
        exact (by simpa using h : oddRow y pre = oddRow y post).symm
      have hdisj : ¬ (rowOn g.1 (label g v) y ∧ rowOn g.1 (label g v) y.rev) := by
        rintro ⟨⟨a, _, ha⟩, ⟨b, _, hb⟩⟩
        exact rowPos_ne_rev g.1 a b (by rw [ha, hb, Fin.rev_rev])
      have hb : rowBit y pre = decide (rowOn g.1 (label g v) y ∨
          rowOn g.1 (label g v) y.rev) := by
        rw [rowBit, hpar, hpar]
        by_cases ha : rowOn g.1 (label g v) y <;>
          by_cases hr : rowOn g.1 (label g v) y.rev <;> simp_all
      have hu : rowBit y pre = false → oddRow y pre = false := by
        rw [hpar, hb]
        simp only [decide_eq_false_iff_not, not_or]
        exact And.left
      have hf := single_column_values c y (lowAxis_ne_rev _ _) 0 1 2 3 4 5
        pre post (not_or_intro hn.1 hnrev.1) (not_or_intro hn.2 hnrev.2.2) hpost hu
      change (((play C (pre ++ .inr c :: post)).top c y, _), (_, _)) = _ at hf
      rw [← he, hb] at hf
      rcases hx with rfl | hx
      · rw [topBit_colPos]
        have hp := congrArg Prod.fst hf
        by_cases hh : rowOn g.1 (label g v) y ∨ rowOn g.1 (label g v) y.rev <;>
          simpa [c, hh] using hp
      · have hx' : x = c.rev := by simpa [c] using congrArg Fin.rev hx
        rw [hx']
        have hi : activeCol g.1 c.rev = false := by
          cases h : activeCol g.1 c.rev
          · rfl
          · exact False.elim (hcr v j ((hc _).mpr h))
        rw [topBit_inactive _ _ _ hi]
        exact congrArg Prod.snd hf
    · have hs' : activeCol g.1 x = false := by
        cases h : activeCol g.1 x
        · rfl
        · exact False.elim (hs (Or.inl ((hc x).mpr h)))
      rw [no_column _ _ _ _ hs, hop, topBit_inactive _ _ _ hs']
      rfl
  have hside x y := interior_sides C x y ts (movesTo_interior g ∅ ∅ vs)
  rw [puzzle_config]
  change play C ts = _
  exact config_eq (funext fun x => funext fun y => congrArg Prod.fst (hfaces x y))
    (funext fun x => funext fun y => congrArg Prod.snd (hfaces x y))
    (funext fun y => by simpa [hop y, C, monoConfig] using congrArg Prod.fst (hside y y).1)
    (funext fun y => by simpa [hop y, C, monoConfig] using congrArg Prod.snd (hside y y).1)
    (funext fun x => by
      cases h : activeCol g.1 x <;>
        simpa [ho x, h, C, monoConfig] using congrArg Prod.fst (hside x x).2)
    (funext fun x => by
      cases h : activeCol g.1 x <;>
        simpa [ho x, h, C, monoConfig] using congrArg Prod.snd (hside x x).2)

private theorem puzzle_wellFormed (g : GraphInstance) : WellFormed (puzzle g) := by
  apply puzzle_dimensions
  refine ⟨monoConfig _ 0 1 2 3 4 5, by simp [solvedPlacements], movesTo g ∅ ∅ (List.finRange g.1),
    puzzle_reachable _ _ (List.nodup_finRange _) (fun v => List.mem_finRange v)⟩

private theorem puzzle_feasible (g : GraphInstance) (hm : 0 < g.1)
    (hf : HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible g) :
    RubiksSquareFeasible (puzzle g) := by
  obtain ⟨vs, hd, hl, hv, hc⟩ := hf
  have hb := (routeCost_budget hl hd hm).mpr (List.isChain_iff_getElem.mpr hc)
  let ts := movesTo g ∅ ∅ vs
  refine ⟨ts.reverse, ?_, ?_⟩
  · change ts.reverse.length ≤ budget g.1
    rw [List.length_reverse, movesTo_length, hl, budget, columns, Nat.mul_comm g.1]
    omega
  · change Solved (play (config (puzzle g)) ts.reverse)
    rw [← puzzle_reachable g vs hd hv]
    change Solved (play (play (monoConfig (2 * halfSide g.1) 0 1 2 3 4 5) ts) ts.reverse)
    rw [play_reverse]
    exact ⟨0, 1, 2, 3, 4, 5, by decide, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ### Reading a path from an arbitrary solution -/

private def colKey : Move n → Option ℕ
  | .inl _ => none
  | .inr c => some (halfIndex c)

private def rowKey : Move n → Option ℕ
  | .inl r => some (halfIndex r)
  | .inr _ => none

private def colTally (a : ℕ) (ts : List (Move n)) : ℕ :=
  (ts.map colKey).count (some a)

private theorem colKey_eq {c : Fin n} {t : Move n} :
    colKey t = some (halfIndex c) ↔ t = .inr c ∨ t = .inr c.rev := by
  cases t with
  | inl r => simp [colKey]
  | inr x => simp [colKey, halfIndex_eq_iff]

private theorem tally_zero (x : Fin n) (ts : List (Move n)) :
    colTally (halfIndex x) ts = 0 ↔ ¬ columnUsed x ts := by
  rw [colTally, List.count_eq_zero]
  have he : some (halfIndex x) ∈ ts.map colKey ↔ columnUsed x ts := by
    simp only [List.mem_map, colKey_eq, columnUsed]
    constructor
    · rintro ⟨u, hu, rfl | rfl⟩
      · exact Or.inl hu
      · exact Or.inr hu
    · rintro (h | h)
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
  rw [he]

private theorem tally_cons (a : ℕ) (t : Move n) (ts : List (Move n)) :
    colTally a (t :: ts) =
      (if colKey t = some a then 1 else 0) + colTally a ts := by
  by_cases h : colKey t = some a <;> simp [colTally, h, Nat.add_comm]

private theorem tally_append (a : ℕ) (ts us : List (Move n)) :
    colTally a (ts ++ us) = colTally a ts + colTally a us := by
  simp [colTally, List.count_append]

private theorem total_tally_le {α : Type} [Fintype α] (f : α → ℕ) (hf : Function.Injective f)
    (ts : List (Move n)) : (∑ a, colTally (f a) ts) ≤ (ts.map colWeight).sum := by
  classical
  induction ts with
  | nil => simp [colTally]
  | cons t ts ih =>
    simp only [tally_cons, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    cases t with
    | inl r => simp [colKey, colWeight]
    | inr c =>
      by_cases h : ∃ a, halfIndex c = f a
      · obtain ⟨a, ha⟩ := h
        simp [colKey, colWeight, ha, hf.eq_iff, Finset.sum_ite_eq]
      · have hn (a : α) : halfIndex c ≠ f a := fun he => h ⟨a, he⟩
        simp [colKey, hn]

private theorem good_column {m : ℕ} (ts : List (SquareMove m))
    (hc : ∀ v j, columnUsed (colPos m v j) ts) (hb : ts.length ≤ budget m) :
    (columns m ≤ (ts.map colWeight).sum) ∧
      ∀ v, ∃ j, colTally (halfIndex (colPos m v j)) ts = 1 := by
  classical
  let dim := Fin m × Fin (copies m)
  let f : dim → ℕ := fun a => halfIndex (colPos m a.1 a.2)
  have hinj : Function.Injective f := by
    rintro ⟨u, i⟩ ⟨v, j⟩ h
    obtain ⟨rfl, rfl⟩ := colPos_unique h
    rfl
  have ht := total_tally_le f hinj ts
  have hp (v : Fin m) (j : Fin (copies m)) : 1 ≤ colTally (f (v, j)) ts := by
    have hne := fun h => (tally_zero _ _).mp h (hc v j)
    exact Nat.one_le_iff_ne_zero.mpr hne
  rw [Fintype.sum_prod_type] at ht
  have hr (v : Fin m) : copies m ≤ ∑ j : Fin (copies m), colTally (f (v, j)) ts := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp v j)
  have hs : columns m ≤ (ts.map colWeight).sum := by
    refine le_trans ?_ ht
    simpa [columns] using Finset.sum_le_sum (s := Finset.univ) (fun v _ => hr v)
  refine ⟨hs, fun v => ?_⟩
  by_contra! h
  have hdouble : 2 * copies m ≤ ∑ j : Fin (copies m), colTally (f (v, j)) ts := by
    have hn (j : Fin (copies m)) : 2 ≤ colTally (f (v, j)) ts := by
      have hpj := hp v j
      have hj : colTally (f (v, j)) ts ≠ 1 := h j
      omega
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hn j)
  have hdiff : ∀ u : Fin m, copies m + (if u = v then copies m else 0) ≤
      ∑ j : Fin (copies m), colTally (f (u, j)) ts := by
    intro u
    by_cases he : u = v
    · subst u
      simpa [Nat.two_mul] using hdouble
    · simpa [he] using hr u
  have hsum : columns m + copies m ≤ (ts.map colWeight).sum := by
    refine le_trans ?_ ht
    simpa [columns, Finset.sum_add_distrib, Finset.sum_ite_eq'] using
      Finset.sum_le_sum (s := Finset.univ) (fun u _ => hdiff u)
  have hw := weight_sum ts
  unfold budget copies at *
  omega

private theorem unused_index {M : Type} (key : M → Option ℕ) (ts : List M)
    (lo hi : ℕ) (hb : ts.length < hi - lo) :
    ∃ j, lo ≤ j ∧ j < hi ∧ some j ∉ ts.map key := by
  classical
  by_contra! hn
  have hsub : Finset.Ico lo hi ⊆ (ts.filterMap key).toFinset := by
    intro j hj
    have h := Finset.mem_Ico.mp hj
    obtain ⟨m, hm, he⟩ := List.mem_map.mp (hn j h.1 h.2)
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨m, hm, he⟩)
  have hc : hi - lo ≤ (ts.filterMap key).toFinset.card := by
    simpa using Finset.card_le_card hsub
  exact (not_le_of_gt hb)
    (hc.trans ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _)))

private theorem puzzle_colors {g : GraphInstance} (ts : List (SquareMove g.1))
    (t b e w no so : ℕ) (hl : ts.length ≤ budget g.1)
    (hC : play (monoConfig (2 * halfSide g.1) t b e w no so) ts = config (puzzle g)) :
    t = 0 ∧ b = 1 ∧ ∀ y, oddRow y ts = false := by
  let m := g.1
  change ts.length ≤ budget m at hl
  obtain ⟨j, hj, hb, hn⟩ := unused_index colKey ts (columns m + 1) (halfSide m) (by
    apply lt_of_le_of_lt hl
    unfold halfSide
    omega)
  let x := lowAxis (halfSide m) ⟨j, hb⟩
  have hx : halfIndex x = j := halfIndex_lowAxis _ _
  have hno : ¬ columnUsed x ts := by
    intro h
    apply hn
    rw [← hx]
    rcases h with h | h
    · exact List.mem_map.mpr ⟨.inr x, h, rfl⟩
    · exact List.mem_map.mpr ⟨.inr x.rev, h, by simp [colKey, halfIndex_rev]⟩
  have hact : activeCol m x = false := by
    simp [activeCol, x, lowAxis]
    omega
  obtain ⟨j', _, hb', hn'⟩ := unused_index rowKey ts 0 (halfSide m) (by
    apply lt_of_le_of_lt hl
    unfold halfSide
    omega)
  let y := lowAxis (halfSide m) ⟨j', hb'⟩
  have hy : oddRow y ts = false := by
    apply no_row
    intro hm
    exact hn' (List.mem_map.mpr ⟨.inl y, hm, congrArg some (halfIndex_lowAxis _ _)⟩)
  have hc (y : Fin (2 * halfSide m)) :
      (0, 1) = if oddRow y ts then (b, t) else (t, b) := by
    have h := no_column (monoConfig (2 * halfSide m) t b e w no so) x y ts hno
    rw [hC, puzzle_config] at h
    simpa [monoConfig, topBit_inactive g _ _ hact] using h
  have he := hc y
  rw [hy] at he
  change (0, 1) = (t, b) at he
  have ht : t = 0 := (Prod.mk.inj he).1.symm
  have hb : b = 1 := (Prod.mk.inj he).2.symm
  refine ⟨ht, hb, fun r => ?_⟩
  have hr := hc r
  cases h : oddRow r ts with
  | false => rfl
  | true =>
    rw [h, ht, hb] at hr
    change (0, 1) = (1, 0) at hr
    exact False.elim (Nat.zero_ne_one (Prod.mk.inj hr).1)

private theorem required_column (g : GraphInstance) (ts : List (SquareMove g.1))
    (t b e w no so : ℕ)
    (hC : play (monoConfig (2 * halfSide g.1) t b e w no so) ts = config (puzzle g))
    (v : Fin g.1) (j : Fin (copies g.1)) : columnUsed (colPos g.1 v j) ts := by
  let x := colPos g.1 v j
  by_contra h
  have hn := no_column_north (monoConfig (2 * halfSide g.1) t b e w no so) x ts h no rfl rfl
  have ha := (activeCol_iff g.1 x).mpr ⟨v, j, rfl⟩
  have hb : activeCol g.1 x.rev = false := by
    cases he : activeCol g.1 x.rev
    · rfl
    · obtain ⟨u, a, hu⟩ := (activeCol_iff g.1 x.rev).mp he
      exact False.elim (colPos_ne_rev g.1 u v a j hu)
  rw [hC, puzzle_config] at hn
  change (if activeCol g.1 x then 5 else 4) = no ∧
    (if activeCol g.1 x.rev then 5 else 4) = no at hn
  rw [ha, hb] at hn
  change 5 = no ∧ 4 = no at hn
  omega

private theorem puzzle_ne_colPos (g : GraphInstance) (v : Fin g.1) (j : Fin (copies g.1))
    (a : Fin g.1 × Fin g.1) :
    let x := colPos g.1 v j
    let y := rowPos g.1 a
    (config (puzzle g)).top x y ≠ (config (puzzle g)).top x.rev y ↔ a ∉ label g v := by
  classical
  let x := colPos g.1 v j
  let y := rowPos g.1 a
  have hr : activeCol g.1 x.rev = false := by
    cases h : activeCol g.1 x.rev
    · rfl
    · obtain ⟨u, i, hi⟩ := (activeCol_iff _ _).mp h
      exact False.elim (colPos_ne_rev g.1 u v i j hi)
  have hr' : ¬ rowOn g.1 (label g v) y.rev := fun ⟨b, _, hb⟩ =>
    rowPos_ne_rev g.1 b a hb
  have hpos : rowOn g.1 (label g v) y ↔ a ∈ label g v := by
    constructor
    · rintro ⟨c, hc, he⟩
      exact rowPos_injective g.1 he ▸ hc
    · exact fun h => ⟨a, h, rfl⟩
  change (config (puzzle g)).top x y ≠ (config (puzzle g)).top x.rev y ↔ _
  rw [puzzle_config]
  change (topBit g x y).toNat ≠ (topBit g x.rev y).toNat ↔ _
  rw [topBit_colPos, topBit_inactive _ _ _ hr]
  by_cases h : a ∈ label g v <;> simp [hpos, hr', h]

private theorem state_at_column (g : GraphInstance) (pre post : List (SquareMove g.1))
    (t : SquareMove g.1) (v : Fin g.1) (j : Fin (copies g.1)) (e w no so : ℕ)
    (hC : play (monoConfig (2 * halfSide g.1) 0 1 e w no so) (pre ++ t :: post) =
      config (puzzle g))
    (hkey : colKey t = some (halfIndex (colPos g.1 v j)))
    (hone : colTally (halfIndex (colPos g.1 v j)) (pre ++ t :: post) = 1) :
    pre.foldl (rowStep g.1) ∅ = label g v := by
  let x := colPos g.1 v j
  have ht := hone
  change colTally (halfIndex x) (pre ++ t :: post) = 1 at ht
  rw [tally_append, tally_cons, ite_eq_left hkey] at ht
  have hn : ¬columnUsed x pre ∧ ¬columnUsed x post := by
    rw [← tally_zero, ← tally_zero]
    omega
  rw [rowState_fold]
  apply Finset.ext
  intro a
  simp only [rowState, Finset.mem_filter, Finset.mem_univ, true_and]
  have hgoal := puzzle_ne_colPos g v j a
  change (config (puzzle g)).top x (rowPos g.1 a) ≠
    (config (puzzle g)).top x.rev (rowPos g.1 a) ↔ a ∉ label g v at hgoal
  have hbit : rowBit (rowPos g.1 a) pre = false ↔ a ∉ label g v := by
    rcases colKey_eq.mp hkey with (rfl | rfl)
    · have h := top_ne_single_column x (rowPos g.1 a) (lowAxis_ne_rev _ _)
        0 1 e w no so (by decide) pre post hn.1 hn.2
      rw [hC] at h
      exact h.symm.trans hgoal
    · have hxr : x.rev ≠ x.rev.rev := by
        rw [Fin.rev_rev]
        exact (lowAxis_ne_rev _ _).symm
      have h := top_ne_single_column x.rev (rowPos g.1 a) hxr
        0 1 e w no so (by decide) pre post
        (fun h => hn.1 ((columnUsed_rev _ _).mp h))
        (fun h => hn.2 ((columnUsed_rev _ _).mp h))
      rw [hC, Fin.rev_rev] at h
      exact h.symm.trans (ne_comm.trans hgoal)
  rw [← not_iff_not, Bool.not_eq_true]
  exact hbit

private theorem count_marked {M V : Type} [DecidableEq V] (key : M → Option ℕ)
    (mark : M → Option V) (tag : V → ℕ) (hmark : ∀ t v, mark t = some v ↔ key t = some (tag v))
    (ts : List M) (v : V) :
    (ts.filterMap mark).count v = (ts.map key).count (some (tag v)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : mark t = some v
    · simp [h, (hmark t v).mp h, ih]
    · have hk : key t ≠ some (tag v) := fun he => h ((hmark t v).mpr he)
      cases he : mark t with
      | none => simp [he, hk, ih]
      | some u =>
        have huv : u ≠ v := fun h' => h (by simp [he, h'])
        simp [he, huv, hk, ih]

private theorem puzzle_path (g : GraphInstance) (hm : 0 < g.1)
    (hf : RubiksSquareFeasible (puzzle g)) :
    HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible g := by
  classical
  obtain ⟨ms, hl, t, b, e, w, no, so, _, ht, hb, he, hw, hn, hs⟩ := hf
  change ms.length ≤ budget g.1 at hl
  let C := monoConfig (2 * halfSide g.1) t b e w no so
  have hC : play (config (puzzle g)) ms = C :=
    config_eq (funext fun x => funext (ht x)) (funext fun x => funext (hb x))
      (funext he) (funext hw) (funext hn) (funext hs)
  let ts : List (SquareMove g.1) := ms.reverse
  have hback : play C ts = config (puzzle g) := by rw [← hC]; exact play_reverse _ _
  have hlen : ts.length ≤ budget g.1 := by
    change ms.reverse.length ≤ budget g.1
    rw [List.length_reverse]
    exact hl
  obtain ⟨rfl, rfl, hodd⟩ := puzzle_colors ts t b e w no so hlen hback
  have hfini : ts.foldl (rowStep g.1) ∅ = ∅ := by
    rw [rowState_fold]
    simp [rowState, rowBit, hodd]
  obtain ⟨hcols, hgood⟩ := good_column ts (required_column g ts 0 1 e w no so hback) hlen
  -- Mark one column pair per vertex that was flipped just once. Its stickers determine
  -- the row parity at that flip, so the marked moves give a route through the labels.
  choose pick hsingle using hgood
  let tag (v : Fin g.1) := halfIndex (colPos g.1 v (pick v))
  let mark (u : SquareMove g.1) : Option (Fin g.1) :=
    if h : ∃ v, colKey u = some (tag v) then some h.choose else none
  have hmark (u : SquareMove g.1) (v : Fin g.1) :
      mark u = some v ↔ colKey u = some (tag v) := by
    unfold mark
    split
    · rename_i h
      constructor
      · intro he
        cases Option.some.inj he
        exact h.choose_spec
      · intro he
        have hv := Option.some.inj (h.choose_spec.symm.trans he)
        exact congrArg some (colPos_unique hv).1
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      exact fun h' => h ⟨v, h'⟩
  let path := ts.filterMap mark
  have hc (v : Fin g.1) : path.count v = 1 := by
    change (ts.filterMap mark).count v = 1
    rw [count_marked colKey mark tag hmark]
    exact hsingle v
  have hd : path.Nodup := List.nodup_iff_count_le_one.mpr (fun v => (hc v).le)
  have hall (v : Fin g.1) : v ∈ path := by
    by_contra h
    have hz := List.count_eq_zero.mpr h
    rw [hc] at hz
    contradiction
  have hp : path.Perm (List.finRange g.1) :=
    List.perm_of_nodup_nodup_toFinset_eq hd (List.nodup_finRange _) (by
      ext v
      simp [hall])
  have hpl : path.length = g.1 := by simpa using hp.length_eq
  have hroute := routeCost_le rowWeight (rowStep g.1) (fun t => (mark t).map (label g))
    (changes_rowStep g.1) ∅ ts (by
      intro pre u post a he ha
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ha
      apply state_at_column g pre post u v (pick v) e w no so
      · rw [← he]
        exact hback
      · exact (hmark _ _).mp hv
      · rw [← he]
        exact hsingle v)
  have hmap : path.map (label g) = ts.filterMap (fun u => (mark u).map (label g)) := by
    simp only [path, List.map_filterMap]
  rw [hfini, ← hmap] at hroute
  change routeCost ∅ ∅ (path.map (label g)) ≤ _ at hroute
  have hwgt := weight_sum ts
  have hrb : routeCost ∅ ∅ (path.map (label g)) ≤ rowBudget g.1 := by
    unfold budget at hlen
    omega
  exact ⟨path, hd, hpl, hall,
    List.isChain_iff_getElem.mp ((routeCost_budget hpl hd hm).mp hrb)⟩

/-! ### Bitstring transducer -/

open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding
open StreamScan FrameLoop BinaryNatArith
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyEncode polyDecode)
open Computability (decodeNat)

private theorem polyNatEqual : IsPolyTime (fun p : ℕ × ℕ => p.1 == p.2) := by
  apply polyFromRaw (polyNatEq polyFirstFrame polyAfterFrame)
  rintro ⟨a, b⟩
  change decide (decodeNat (firstFrame (delimit (bitEncode a) ++ bitEncode b)) =
    decodeNat (afterFrame (delimit (bitEncode a) ++ bitEncode b))) = (a == b)
  apply Bool.eq_iff_iff.mpr
  simp [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]

private theorem polyMin {f g : List Bool → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => min (f x) (g x)) :=
  PolyTime.of_eq (PolyTime.ite (PolyTime.comp2 hf hg isPolyTime_natLe) hf hg) (by
    intro x
    by_cases h : f x ≤ g x <;> simp [h, min_def])

private def edgeFields (x : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame x), decodeNat (afterFrame x))

private theorem edgeFields_of_decode {x : List Bool} {e : ℕ × ℕ} (he : bitDecode x = some e) :
    edgeFields x = e := by
  obtain ⟨a, b⟩ := e
  have h := decode_pair_fields he
  exact Prod.ext (Option.some.inj h.1) (Option.some.inj h.2)

private theorem polyEdgeFields : IsPolyTime edgeFields :=
  PolyTime.pair (polyFirstFrame.comp PolyTime.bitsNat) (polyAfterFrame.comp PolyTime.bitsNat)

private def matchEdge (c p : List Bool) : Bool := edgeFields c == edgeFields p

private theorem polyMatchEdge :
    IsPolyTime (fun s => matchEdge (firstFrame s) (afterFrame s)) := by
  have h₁ := polyFirstFrame.comp polyEdgeFields
  have h₂ := polyAfterFrame.comp polyEdgeFields
  refine PolyTime.of_eq (PolyTime.comp2
    (PolyTime.comp2 (h₁.comp PolyTime.fst) (h₂.comp PolyTime.fst) polyNatEqual)
    (PolyTime.comp2 (h₁.comp PolyTime.snd) (h₂.comp PolyTime.snd) polyNatEqual) PolyTime.band) ?_
  intro s
  rfl

private def hasEdge (es : List Bool) (a b : ℕ) : Bool := anyF matchEdge (bitEncode (a, b)) es

private theorem polyHasEdge {f : List Bool → List Bool} {a b : List Bool → ℕ}
    (hf : IsPolyTime f) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => hasEdge (f x) (a x) (b x)) :=
  polyAnyF polyMatchEdge ((PolyTime.pair ha hb).comp polyEncode) hf

private theorem hasEdge_decode {x : List Bool} {es : List (ℕ × ℕ)} (h : bitDecode x = some es)
    (a b : ℕ) :
    hasEdge x a b = es.contains (a, b) := by
  rw [hasEdge, anyF_decode h (Q := fun e => (a, b) == e)]
  · apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true]
  · intro p e he
    rw [matchEdge, edgeFields_of_decode he, edgeFields_of_decode (bitDecode_bitEncode _)]

private def vertexCount (x : List Bool) : ℕ := decodeNat (firstFrame x)

private theorem polyVertexCount : IsPolyTime vertexCount := polyFirstFrame.comp PolyTime.bitsNat

private def edgeOK (x p : List Bool) : Bool :=
  let (a, b) := edgeFields p
  let m := vertexCount x
  decide (a < m) && decide (b < m) && !(a == b) && !hasEdge (afterFrame x) b a

private theorem polyEdgeOK : IsPolyTime (fun s => edgeOK (firstFrame s) (afterFrame s)) := by
  have ha := (polyAfterFrame.comp polyEdgeFields).comp PolyTime.fst
  have hb := (polyAfterFrame.comp polyEdgeFields).comp PolyTime.snd
  have hm := polyFirstFrame.comp polyVertexCount
  exact PolyTime.comp2
    (PolyTime.comp2
      (PolyTime.comp2 (PolyTime.comp2 ha hm isPolyTime_natLt)
        (PolyTime.comp2 hb hm isPolyTime_natLt) PolyTime.band)
      ((PolyTime.comp2 ha hb polyNatEqual).comp PolyTime.bnot) PolyTime.band)
    ((polyHasEdge (polyFirstFrame.comp polyAfterFrame) hb ha).comp PolyTime.bnot) PolyTime.band

private def validGraph (x : List Bool) : Bool :=
  (bitDecode (α := GraphInstance) x).isSome && decide (0 < vertexCount x) &&
    BanksWinner.nodupRaw false (afterFrame x) && allF edgeOK x (afterFrame x)

private theorem polyValidGraph : IsPolyTime validGraph := by
  have hdec := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      _ PolyTime.polyId
  exact PolyTime.comp2
    (PolyTime.comp2
      (PolyTime.comp2 hdec (PolyTime.comp2 (PolyTime.const 0) polyVertexCount isPolyTime_natLt)
        PolyTime.band)
      (BanksWinner.polyNodupRaw false polyAfterFrame) PolyTime.band)
    (polyAllF polyEdgeOK PolyTime.polyId polyAfterFrame) PolyTime.band

private theorem validGraph_of_decode {x : List Bool} {g : GraphInstance}
    (hg : bitDecode x = some g) :
    validGraph x = true ↔ HamiltonianPathUndirected.WellFormed g := by
  obtain ⟨m, es⟩ := g
  obtain ⟨hm, hs⟩ := decode_pair_fields hg
  have h : vertexCount x = m := Option.some.inj hm
  rw [validGraph, hg, BanksWinner.nodupRaw_pair hs, h]
  rw [allF_decode hs (Q := fun e => decide (e.1 < m) && decide (e.2 < m) &&
    !(e.1 == e.2) && !(es.contains (e.2, e.1)))]
  · simp [HamiltonianPathUndirected.WellFormed, List.all_eq_true, and_assoc]
  · rintro p ⟨a, b⟩ ha
    rw [edgeOK, edgeFields_of_decode ha]
    simp [h, hasEdge_decode hs]

-- The input vertex count is binary. Bound it even on rejected inputs so the ranges used
-- to generate the output can always be enumerated in polynomial time.
private def cap (x : List Bool) : ℕ := min (vertexCount x) (2 * x.length + 1)

private theorem cap_poly : PolyCount cap := by
  have hlen : PolyCount (fun x : List Bool => 2 * x.length + 1) :=
    ((PolyCount.const 2).mul (PolyCount.length PolyTime.polyId)).add (PolyCount.const 1)
  let test (x : List Bool) (i : ℕ) := if decide (i < vertexCount x) then [false] else []
  have ht : IsPolyTime (fun s => test (afterFrame s) (firstFrame s).length) :=
    PolyTime.ite (PolyTime.comp2 (polyFirstFrame.comp PolyTime.length)
      (polyAfterFrame.comp polyVertexCount) isPolyTime_natLt) (polyConst [false]) (polyConst [])
  apply PolyTime.of_eq (polyFlatMapRange hlen ht)
  intro x
  unfold cap
  generalize 2 * x.length + 1 = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    by_cases h : k < vertexCount x
    · have h₁ : min (vertexCount x) k = k := min_eq_right (by omega)
      simp [test, h, h₁, List.replicate_succ']
    · have h₁ : min (vertexCount x) k = vertexCount x := min_eq_left (by omega)
      have h₂ : min (vertexCount x) (k + 1) = vertexCount x := min_eq_left (by omega)
      simp [test, h, h₁, h₂]

private theorem countPred {f : List Bool → ℕ} (hf : PolyCount f) :
    PolyCount (fun x => f x - 1) := by
  unfold PolyCount at hf ⊢
  simpa [Function.comp_def, List.tail_replicate] using hf.comp polyTail

private theorem countRowBudget {f : List Bool → ℕ} (hf : PolyCount f) :
    PolyCount (fun x => rowBudget (f x)) :=
  ((PolyCount.const 2).mul hf).add
    (((PolyCount.const 2).mul (countPred hf)).mul (countPred hf))

private theorem countCopies {f : List Bool → ℕ} (hf : PolyCount f) :
    PolyCount (fun x => copies (f x)) := (countRowBudget hf).add (PolyCount.const 1)

private theorem countColumns {f : List Bool → ℕ} (hf : PolyCount f) :
    PolyCount (fun x => columns (f x)) := hf.mul (countCopies hf)

private theorem countBudget {f : List Bool → ℕ} (hf : PolyCount f) :
    PolyCount (fun x => budget (f x)) := (countColumns hf).add (countRowBudget hf)

private theorem countSide {f : List Bool → ℕ} (hf : PolyCount f) :
    PolyCount (fun x => 2 * halfSide (f x)) :=
  (PolyCount.const 2).mul
    ((((countBudget hf).add (countColumns hf)).add (hf.mul hf)).add (PolyCount.const 2))

private theorem countComp {f : List Bool → ℕ} (hf : PolyCount f)
    {c : List Bool → List Bool} (hc : IsPolyTime c) :
    PolyCount (fun x => f (c x)) := hc.comp hf

private theorem countValue {f : List Bool → ℕ} (hf : PolyCount f) : IsPolyTime f :=
  polyDecode hf.binary

private theorem polyActiveCol {m i : List Bool → ℕ} (hm : PolyCount m) (hi : IsPolyTime i) :
    IsPolyTime (fun x => activeCol (m x) (i x)) :=
  PolyTime.comp2 (PolyTime.comp2 (PolyTime.const 0) hi isPolyTime_natLt)
    (PolyTime.comp2 hi (countValue (countColumns hm)) isPolyTime_natLe) PolyTime.band

private def rawLabel (es : List Bool) (v a b : ℕ) : Bool :=
  if decide (a < b) then
    (v == a) || ((v == b) && (hasEdge es a b || hasEdge es b a))
  else
    (v == a) && !(decide (b < a) && (hasEdge es b a || hasEdge es a b))

private theorem polyRawLabel {e : List Bool → List Bool} {v a b : List Bool → ℕ}
    (he : IsPolyTime e) (hv : IsPolyTime v) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => rawLabel (e x) (v x) (a x) (b x)) := by
  have hed := polyHasEdge he ha hb
  have hrev := polyHasEdge he hb ha
  have hva := PolyTime.comp2 hv ha polyNatEqual
  have hvb := PolyTime.comp2 hv hb polyNatEqual
  exact PolyTime.ite (PolyTime.comp2 ha hb isPolyTime_natLt)
    (PolyTime.comp2 hva (PolyTime.comp2 hvb (PolyTime.comp2 hed hrev PolyTime.bor) PolyTime.band)
      PolyTime.bor)
    (PolyTime.comp2 hva ((PolyTime.comp2 (PolyTime.comp2 hb ha isPolyTime_natLt)
      (PolyTime.comp2 hrev hed PolyTime.bor) PolyTime.band).comp PolyTime.bnot) PolyTime.band)

private def rawTop (es : List Bool) (m x y : ℕ) : Bool :=
  let a := min y (2 * halfSide m - 1 - y)
  activeCol m x &&
    !(decide (0 < a ∧ a ≤ m * m) &&
      rawLabel es ((x - 1) / copies m) ((a - 1) / m) ((a - 1) % m))

private theorem polyRawTop {es : List Bool → List Bool} {m x y : List Bool → ℕ}
    (he : IsPolyTime es) (hm : PolyCount m) (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun s => rawTop (es s) (m s) (x s) (y s)) := by
  have hside := countValue (countPred (countSide hm))
  have haxis := polyMin hy (PolyTime.comp2 hside hy isPolyTime_natSub)
  have hnext := PolyTime.comp2 haxis (PolyTime.const 1) isPolyTime_natSub
  have hval := countValue hm
  have hv := PolyTime.comp2 (PolyTime.comp2 hx (PolyTime.const 1) isPolyTime_natSub)
    (countValue (countCopies hm)) isPolyTime_natDiv
  have hlabel := polyRawLabel he hv
    (PolyTime.comp2 hnext hval isPolyTime_natDiv) (PolyTime.comp2 hnext hval isPolyTime_natMod)
  have hvalid := PolyTime.comp2 (PolyTime.comp2 (PolyTime.const 0) haxis isPolyTime_natLt)
    (PolyTime.comp2 haxis (PolyTime.comp2 hval hval isPolyTime_natMul) isPolyTime_natLe)
    PolyTime.band
  exact PolyTime.comp2 (polyActiveCol hm hx)
    ((PolyTime.comp2 hvalid hlabel PolyTime.band).comp PolyTime.bnot) PolyTime.band

private theorem polyList {α : Type} [BitstringEncoding α] {n : List Bool → ℕ} (hn : PolyCount n)
    {f : List Bool → ℕ → α}
    (hf : IsPolyTime fun s => bitEncode (f (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun x => bitEncode ((List.range (n x)).map (f x)) := by
  have hp := polyFlatMapRange (f := fun x j => delimit (bitEncode (f x j))) hn
    (hf.comp polyDelimit)
  convert hp using 2 with x
  change ((((List.range (n x)).map (f x)).map bitEncode).map delimit).flatten = _
  simp only [List.flatMap_def, List.map_map, Function.comp_def]

private def face (x : List Bool) (lower : Bool) : List (List ℕ) :=
  let r := List.range (2 * halfSide (cap x))
  r.map fun y => r.map fun c => (lower ^^ rawTop (afterFrame x) (cap x) c y).toNat

private theorem polyFace (lower : Bool) : IsPolyTime (fun x => bitEncode (face x lower)) := by
  apply polyList (countSide cap_poly)
  apply polyList (countSide (countComp cap_poly polyAfterFrame))
  have hp := polyRawTop ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    (countComp cap_poly (polyAfterFrame.comp polyAfterFrame))
    (countValue (PolyCount.length polyFirstFrame))
    (countValue (PolyCount.length (polyAfterFrame.comp polyFirstFrame)))
  have hc : IsPolyTime (fun b : Bool => b.toNat) :=
    PolyTime.of_eq (PolyTime.ite PolyTime.polyId (PolyTime.const 1) (PolyTime.const 0))
      (by intro b; cases b <;> rfl)
  exact ((PolyTime.comp2 (PolyTime.const lower) hp PolyTime.bxor).comp hc).comp polyEncode

private def flatSide (x : List Bool) (c : ℕ) : List ℕ :=
  (List.range (2 * halfSide (cap x))).map fun _ => c

private theorem polyFlatSide (c : ℕ) : IsPolyTime (fun x => bitEncode (flatSide x c)) :=
  polyList (countSide cap_poly) (polyConst (bitEncode c))

private def swappedSide (x : List Bool) (c d : ℕ) : List ℕ :=
  (List.range (2 * halfSide (cap x))).map fun j => if activeCol (cap x) j then d else c

private theorem polySwappedSide (c d : ℕ) :
    IsPolyTime fun x => bitEncode (swappedSide x c d) :=
  polyList (countSide cap_poly) ((PolyTime.ite
    (polyActiveCol (countComp cap_poly polyAfterFrame)
      (countValue (PolyCount.length polyFirstFrame)))
    (PolyTime.const d) (PolyTime.const c)).comp polyEncode)

private def output (x : List Bool) : RubiksSquareInstance :=
  (2 * halfSide (cap x), face x false, face x true, flatSide x 2, flatSide x 3,
    swappedSide x 4 5, swappedSide x 5 4, budget (cap x))

private theorem polyOutput : IsPolyTime (fun x => bitEncode (output x)) :=
  polyPack (countSide cap_poly).binary
    (polyPack (polyFace false) (polyPack (polyFace true)
      (polyPack (polyFlatSide 2) (polyPack (polyFlatSide 3)
        (polyPack (polySwappedSide 4 5) (polyPack (polySwappedSide 5 4)
          (countBudget cap_poly).binary))))))

private theorem output_decode {x : List Bool} {g : GraphInstance} (h : bitDecode x = some g)
    (hc : cap x = g.1) : output x = puzzle g := by
  obtain ⟨m, es⟩ := g
  have he := (decode_pair_fields h).2
  have hf (c y : ℕ) : rawTop (afterFrame x) m c y = topBit (m, es) c y := by
    simp [rawTop, topBit, rawLabel, labelBit, edge, hasEdge_decode he]
  simp [output, puzzle, face, flatSide, swappedSide, hc, hf]

private theorem path_vertex_bound {g : GraphInstance}
    (h : HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible g) :
    g.1 ≤ 2 * g.2.length + 1 := by
  classical
  by_cases hm : g.1 ≤ 1
  · omega
  obtain ⟨path, _, hl, hv, ha⟩ := h
  let ends := g.2.flatMap (fun p => [p.1, p.2])
  have hends : ends.length = 2 * g.2.length := by
    change (g.2.flatMap (fun p => [p.1, p.2])).length = _
    induction g.2 with
    | nil => rfl
    | cons p ps ih => simp [ih, Nat.mul_succ]
  have hin (v : Fin g.1) : v.val ∈ ends := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hv v)
    have step (a b : Fin g.1) (hab : (HamiltonianPathUndirected.Graph g).Adj a b) :
        a.val ∈ ends ∧ b.val ∈ ends := by
      obtain ⟨_, hd⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hab
      rcases hd with h | h
      · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
      · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
    by_cases hj' : j + 1 < path.length
    · exact (step _ _ (ha j hj')).1
    · have he : j - 1 + 1 = j := by omega
      have ha' := ha (j - 1) (by omega)
      have hs := (step _ _ ha').2
      simpa only [he] using hs
  have hsub : Finset.univ.image (Fin.val : Fin g.1 → ℕ) ⊆ ends.toFinset := by
    intro a ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (hin v)
  have := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_univ, Fintype.card_fin,
    hends] at this
  omega

private theorem cap_of_path {x : List Bool} {g : GraphInstance} (h : bitDecode x = some g)
    (hp : HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible g) : cap x = g.1 := by
  obtain ⟨m, es⟩ := g
  obtain ⟨hm, he⟩ := decode_pair_fields h
  have h₁ : vertexCount x = m := Option.some.inj hm
  have hn : es.length ≤ (afterFrame x).length := by
    have := sum_le_of_decode (fun _ : ℕ × ℕ => 1) (fun b e hb => by
      obtain ⟨q, r, he, _, _⟩ := decoded_pair_parts hb
      rw [he, List.length_append, length_delimit]
      omega) he
    simpa using this
  have hbound := path_vertex_bound hp
  have ht := length_frames x
  simp only [cap, h₁]
  exact min_eq_left (by dsimp at hbound; omega)

private def reduceGraph (x : List Bool) : List Bool :=
  if validGraph x && (cap x == vertexCount x) then bitEncode (output x) else []

private theorem polyReduceGraph : IsPolyTime reduceGraph :=
  PolyTime.ite (PolyTime.comp2 polyValidGraph
    (PolyTime.comp2 (countValue cap_poly) polyVertexCount polyNatEqual) PolyTime.band)
    polyOutput (polyConst [])

private theorem empty_no : rubiksSquareDec [] = false := rfl

private theorem graph_correct (x : List Bool) :
    HamiltonianPathUndirected.hamiltonianPathUndirectedDec x = rubiksSquareDec (reduceGraph x) := by
  classical
  cases hg : bitDecode (α := GraphInstance) x with
  | none =>
    simp [HamiltonianPathUndirected.hamiltonianPathUndirectedDec, hg, reduceGraph, validGraph,
      empty_no]
  | some g =>
    have hn : vertexCount x = g.1 := by
      obtain ⟨m, es⟩ := g
      exact Option.some.inj (decode_pair_fields hg).1
    simp only [HamiltonianPathUndirected.hamiltonianPathUndirectedDec, hg, reduceGraph, hn]
    by_cases hw : HamiltonianPathUndirected.WellFormed g
    · have hvalid := (validGraph_of_decode hg).mpr hw
      by_cases hc : cap x = g.1
      · simp only [hvalid, hc, beq_self_eq_true, Bool.and_self, ite_true, output_decode hg hc,
          rubiksSquareDec, bitDecode_bitEncode, hw, true_and, puzzle_wellFormed]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact ⟨puzzle_feasible g hw.1, puzzle_path g hw.1⟩
      · have hf : ¬ HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible g :=
          fun h => hc (cap_of_path hg h)
        simp [hw, hf, hc, empty_no]
    · have hv : validGraph x = false := by
        exact Bool.eq_false_iff.mpr (fun h => hw ((validGraph_of_decode hg).mp h))
      simp [hw, hv, empty_no]

/-- **SAT reduces to RUBIK'S SQUARE.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Demaine, Eisenstat and Rudoy (2018), Problem 1. -/
public theorem satDec_polyManyOneRed_rubiksSquare :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rubiksSquareDec
    := by
  obtain ⟨f, hf, hcorrect⟩ :=
    HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected
  refine ⟨reduceGraph ∘ f, hf.comp polyReduceGraph, fun x => ?_⟩
  exact (hcorrect x).trans (graph_correct (f x))

end MetaMathlibExt.Complexity.NPComplete.RubiksSquare
