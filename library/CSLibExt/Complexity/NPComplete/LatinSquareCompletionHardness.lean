/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LatinSquareCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Combinatorics.Hall.FiniteBidegree
import Mathlib.Data.List.Perm.Subperm

/-!
# SAT reduces to LATIN SQUARE COMPLETION

Pass through three-colorability. Each vertex-color pair has a row whose first entries must
be either a cycle of symbols or its one-step shift. A clause row can use a symbol in its test
column just when the corresponding literal is true. Hall's theorem extends any solution of the
resulting Latin rectangle to a square, so the reduction leaves all subsequent rows blank.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LatinSquareCompletion

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open BitstringEncoding ComplexityTheory

/-! ### Extending a Latin rectangle and reading it back -/

-- Work with zero-based symbols until writing the instance.
private structure Line (n : ℕ) (f : ℕ → ℕ) : Prop where
  lt : ∀ i < n, f i < n
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j

private theorem Line.onto {n : ℕ} {f : ℕ → ℕ} (h : Line n f) (y : ℕ) (hy : y < n) :
    ∃ i < n, f i = y := by
  let g : Fin n → Fin n := fun i => ⟨f i, h.lt i i.isLt⟩
  have hg : Function.Injective g := fun i j e =>
    Fin.ext (h.inj i i.isLt j j.isLt (congrArg Fin.val e))
  obtain ⟨i, hi⟩ := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, rfl⟩ |>.2 ⟨y, hy⟩
  exact ⟨i, i.isLt, congrArg Fin.val hi⟩

private structure Rect (n s : ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  row : ∀ i < s, Line n (f i)
  col : ∀ j < n, ∀ i < s, ∀ k < s, f i j = f k j → i = k

private theorem Rect.next {n s : ℕ} {f : ℕ → ℕ → ℕ} (h : Rect n s f) (hs : s < n) :
    ∃ g, Line n g ∧ ∀ j < n, ∀ i < s, f i j ≠ g j := by
  classical
  let free (j y : Fin n) := ∀ i < s, f i j ≠ y.val
  have hall := finiteRelationHall_of_bidegree free (n - s) (by omega)
  have left (j : Fin n) : n - s ≤ (Finset.univ.filter (free j)).card := by
    let col : Fin s → Fin n := fun i => ⟨f i j, (h.row i i.isLt).lt j j.isLt⟩
    have sub : (Finset.univ.image col)ᶜ ⊆ Finset.univ.filter (free j) := by
      intro y hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi e => ?_⟩
      exact Finset.mem_compl.mp hy (Finset.mem_image.mpr
        ⟨⟨i, hi⟩, Finset.mem_univ _, Fin.ext e⟩)
    refine le_trans ?_ (Finset.card_le_card sub)
    rw [Finset.card_compl, Fintype.card_fin]
    apply Nat.sub_le_sub_left
    simpa using Finset.card_image_le (s := Finset.univ) (f := col)
  have right (y : Fin n) : (Finset.univ.filter fun j => free j y).card ≤ n - s := by
    choose p hp he using fun i : Fin s => (h.row i i.isLt).onto y y.isLt
    let pos : Fin s → Fin n := fun i => ⟨p i, hp i⟩
    have inj : Function.Injective pos := by
      intro i k e
      have e' : p i = p k := congrArg Fin.val e
      exact Fin.ext (h.col _ (hp i) _ i.isLt _ k.isLt ((he i).trans (by rw [e', he])))
    have sub : (Finset.univ.filter fun j => free j y) ⊆ (Finset.univ.image pos)ᶜ := by
      intro j hj
      apply Finset.mem_compl.mpr
      rintro hj'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj'
      exact (Finset.mem_filter.mp hj).2 i i.isLt (he i)
    simpa [Finset.card_compl, Finset.card_image_of_injective _ inj] using Finset.card_le_card sub
  obtain ⟨p, hp, he⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective free).mp
    (hall left right)
  refine ⟨fun j => if hj : j < n then (p ⟨j, hj⟩).val else 0, ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    simp [hj]
  · intro j hj k hk e
    simp only [hj, hk, ↓reduceDIte] at e
    exact congrArg Fin.val (hp (Fin.ext e))
  · intro j hj
    simpa only [hj, ↓reduceDIte] using he ⟨j, hj⟩

private theorem Rect.extend {n s : ℕ} {f : ℕ → ℕ → ℕ} (h : Rect n s f) (hs : s ≤ n) :
    ∃ g, Rect n n g ∧ ∀ i < s, g i = f i := by
  by_cases he : s = n
  · subst s
    exact ⟨f, h, fun _ _ => rfl⟩
  obtain ⟨p, hp, disj⟩ := h.next (by omega)
  let f' := fun i => if i = s then p else f i
  have h' : Rect n (s + 1) f' := by
    constructor
    · intro i hi
      unfold f'
      split
      · exact hp
      · exact h.row _ (by omega)
    · intro j hj i hi k hk e
      unfold f' at e
      split_ifs at e
      · omega
      · exact (disj j hj k (by omega) e.symm).elim
      · exact (disj j hj i (by omega) e).elim
      · exact h.col j hj i (by omega) k (by omega) e
  obtain ⟨g, hg, eq⟩ := h'.extend (by omega)
  exact ⟨g, hg, fun i hi => (eq i (by omega)).trans (ite_eq_right (by omega))⟩
termination_by n - s

private def grid (n : ℕ) (f : ℕ → ℕ → ℕ) :=
  (List.range n).map fun i => (List.range n).map (f i)

private theorem at_range {α : Type} {n j : ℕ} (f : ℕ → α) (d : α) (hj : j < n) :
    ((List.range n).map f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

private theorem line_iff {n : ℕ} {l : List ℕ} :
    l.Perm ((List.range n).map (· + 1)) ↔ l.length = n ∧
      Line n (fun j => l.getD j 0 - 1) ∧ ∀ j < n, l.getD j 0 ≠ 0 := by
  have hd : ((List.range n).map (· + 1)).Nodup := List.nodup_range.map Nat.succ_injective
  constructor
  · intro h
    have hl : l.length = n := by simpa using h.length_eq
    have mem (i : ℕ) (hi : i < n) : ∃ x < n, x + 1 = l.getD i 0 := by
      simp only [← List.mem_range, ← List.mem_map, ← h.mem_iff]
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    refine ⟨hl, ⟨fun i hi => ?_, fun i hi j hj e => ?_⟩, fun i hi => ?_⟩
    · obtain ⟨x, hx, eq⟩ := mem i hi
      omega
    · obtain ⟨x, hx, ex⟩ := mem i hi
      obtain ⟨y, hy, ey⟩ := mem j hj
      have eq : l.getD i 0 = l.getD j 0 := by omega
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at eq
      exact (h.symm.nodup hd).getElem_inj_iff.mp eq
    · obtain ⟨x, hx, ex⟩ := mem i hi
      omega
  · rintro ⟨hl, h, hn⟩
    refine ((hd.subperm fun x hx => ?_).perm_of_length_le (by simp [hl])).symm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, e⟩ := h.onto y (List.mem_range.mp hy)
    rw [show y + 1 = l.getD i 0 by have := hn i hi; omega,
      List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _

private def puzzle (n s : ℕ) (a : ℕ → ℕ → ℕ) : LatinSquareCompletionInstance :=
  (n, grid n fun i j => if i < s then a i j else 0)

private theorem puzzle_iff {n s : ℕ} {a : ℕ → ℕ → ℕ} (hn : 0 < n) (hs : s ≤ n) :
    WellFormed (puzzle n s a) ∧ LatinSquareCompletionFeasible (puzzle n s a) ↔
      ∃ f, Rect n s f ∧ ∀ i < s, ∀ j < n, a i j = 0 ∨ a i j = f i j + 1 := by
  constructor
  · rintro ⟨_, l, _, _, agree, rows, cols⟩
    let f := fun i j => (l.getD i []).getD j 0 - 1
    refine ⟨f, ⟨fun i hi => (line_iff.mp (rows i (by change i < n; omega))).2.1, ?_⟩, ?_⟩
    · intro j hj i hi k hk e
      have hc := (line_iff.mp (cols j hj)).2.1
      apply hc.inj i (by change i < n; omega) k (by change k < n; omega)
      simp only [puzzle, at_range _ _ (show i < n by omega), at_range _ _ (show k < n by omega)]
      exact e
    · intro i hi j hj
      have e := agree i (show i < n by omega) j hj
      have hp := (line_iff.mp (rows i (show i < n by omega))).2.2 j hj
      simp only [puzzle, grid, at_range _ _ (show i < n by omega), at_range _ _ hj, hi,
        ↓reduceIte] at e
      unfold f
      omega
  · rintro ⟨f, hf, ha⟩
    obtain ⟨g, hg, he⟩ := hf.extend hs
    let l := grid n (fun i j => g i j + 1)
    have len (b : ℕ → ℕ → ℕ) : ∀ row ∈ grid n b, row.length = n := by simp [grid]
    have line (p : ℕ → ℕ) (hp : Line n p) :
        ((List.range n).map fun j => p j + 1).Perm ((List.range n).map (· + 1)) := by
      apply line_iff.mpr
      refine ⟨by simp, ⟨?_, ?_⟩, ?_⟩
      · intro j hj
        rw [at_range _ _ hj, Nat.add_sub_cancel]
        exact hp.lt j hj
      · intro i hi j hj
        rw [at_range _ _ hi, at_range _ _ hj, Nat.add_sub_cancel, Nat.add_sub_cancel]
        exact hp.inj i hi j hj
      · intro j hj
        rw [at_range _ _ hj]
        omega
    refine ⟨⟨hn, by simp [puzzle, grid], len _, ?_⟩, l, by simp [puzzle, l, grid], len _,
      ?_, ?_, ?_⟩
    · simp only [puzzle, grid, List.forall_mem_map, List.mem_range]
      intro i _ j hj
      split
      · rename_i hi
        have := ha i hi j hj
        have := (hf.row i hi).lt j hj
        omega
      · omega
    · intro i hi j hj
      change i < n at hi
      change j < n at hj
      simp only [puzzle, l, grid, at_range _ _ hi, at_range _ _ hj]
      split
      · rename_i h
        rw [he i h]
        exact ha i h j hj
      · exact Or.inl rfl
    · intro i hi
      change i < n at hi
      simp only [l, grid, puzzle, at_range _ _ hi]
      exact line _ (hg.row i hi)
    · intro j hj
      change j < n at hj
      have eq : (List.range n).map (fun i => (l.getD i []).getD j 0) =
          (List.range n).map (fun i => g i j + 1) := by
        apply List.map_congr_left
        intro i hi
        simp only [l, grid, at_range _ _ (List.mem_range.mp hi), at_range _ _ hj]
      simp only [puzzle, eq]
      exact line _ ⟨fun i hi => (hg.row i hi).lt j hj, hg.col j hj⟩

/-! ### Giving each row its own supply of spare columns

The first `k` symbols are tags. In a row with private block starting at `d`, start with
`j ↦ j - d` modulo `n`, then exchange two intervals of width `w`. This moves the tags
starting at `b` into the shared columns starting at `a`. Erasing all occurrences of selected
tags lets us permute just those tags in the row. -/

private structure Strip where
  a : ℕ
  b : ℕ
  w : ℕ
  erase : ℕ → Bool

private def Strip.Uses (z : Strip) (j : ℕ) := z.a ≤ j ∧ j < z.a + z.w

private structure Fits (k : ℕ) (z : Strip) : Prop where
  shared : z.a + z.w ≤ k
  tags : z.b + z.w ≤ k
  small : ∀ t, z.erase t → t < k

private def place (n d : ℕ) (z : Strip) (j : ℕ) :=
  if z.a ≤ j ∧ j < z.a + z.w then z.b + (j - z.a)
  else if d + z.b ≤ j ∧ j < d + z.b + z.w then n - d + z.a + (j - (d + z.b))
  else if j < d then n - d + j else j - d

private def clue (n d : ℕ) (z : Strip) (j : ℕ) :=
  let t := place n d z j
  if z.erase t then 0 else t + 1

private theorem place_line {k n d : ℕ} {z : Strip} (hz : Fits k z) (hd : k ≤ d)
    (hn : d + k ≤ n) : Line n (place n d z) := by
  have := hz.shared
  have := hz.tags
  constructor
  · intro j hj
    unfold place
    split_ifs <;> omega
  · intro i hi j hj e
    unfold place at e
    split_ifs at e <;> omega

private structure Allowed (z : Strip) (p : ℕ → ℕ) : Prop where
  inj : Function.Injective p
  fix : ∀ t, z.erase t = false → p t = t

private theorem Allowed.small {k : ℕ} {z : Strip} {p : ℕ → ℕ} (hp : Allowed z p)
    (hz : Fits k z) {t : ℕ} (ht : t < k) : p t < k := by
  by_contra h
  have e := hp.fix (p t) (Bool.eq_false_iff.mpr fun he => h (hz.small _ he))
  exact h ((hp.inj e).symm ▸ ht)

private def shift (s k i : ℕ) := s * k + i * k
private def size (s k : ℕ) := 4 * (s * k)
private def board (s k : ℕ) (z : ℕ → Strip) :=
  puzzle (size s k) s fun i => clue (size s k) (shift s k i) (z i)

private theorem bounds {s k : ℕ} (hs : 0 < s) (hk : 0 < k) :
    0 < size s k ∧ s ≤ size s k ∧ k ≤ size s k := by
  have := Nat.mul_le_mul_left s hk
  have := Nat.mul_le_mul_right k hs
  unfold size
  omega

private theorem shift_bounds {s k i : ℕ} (hi : i < s) :
    s * k ≤ shift s k i ∧ shift s k i + k ≤ 2 * (s * k) := by
  have h := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul] at h
  unfold shift
  omega

-- Outside the shared windows a column collision is impossible. In a private block,
-- the displaced symbols lie between 2sk and 3sk+k, away from the other rows' entries.
private theorem place_col {m k d e j : ℕ} {z y : Strip} {p q : ℕ → ℕ}
    (hz : Fits k z) (hy : Fits k y) (hp : Allowed z p) (hq : Allowed y q)
    (hd : m ≤ d ∧ d + k ≤ 2 * m) (he : m ≤ e ∧ e + k ≤ 2 * m)
    (sep : d + k ≤ e ∨ e + k ≤ d) (hk : 0 < k) (hj : j < 4 * m)
    (eq : p (place (4 * m) d z j) = q (place (4 * m) e y j)) :
    z.Uses j ∧ y.Uses j := by
  have desc {b : ℕ} {u : Strip} {f : ℕ → ℕ} (hu : Fits k u) (hf : Allowed u f)
      (hb : m ≤ b ∧ b + k ≤ 2 * m) :
      let t := f (place (4 * m) b u j)
      (u.Uses j ∧ j < k ∧ t < k) ∨
      (b ≤ j ∧ j < b + k ∧ (t < k ∨ 4 * m - b ≤ t ∧ t < 4 * m - b + k)) ∨
      (j < b ∧ t = 4 * m - b + j) ∨ (b + k ≤ j ∧ t = j - b) := by
    have := hu.shared
    have := hu.tags
    have fix (x : ℕ) (hx : k ≤ x) : f x = x :=
      hf.fix x (Bool.eq_false_iff.mpr fun h => by have := hu.small x h; omega)
    dsimp only [place, Strip.Uses]
    split_ifs
    · exact Or.inl ⟨by omega, by omega, hf.small hu (by omega)⟩
    · rw [fix _ (by omega)]
      omega
    · rw [fix _ (by omega)]
      omega
    · by_cases h : j - b < k
      · exact Or.inr (Or.inl ⟨by omega, by omega, Or.inl (hf.small hu h)⟩)
      · rw [fix _ (by omega)]
        omega
  have h₁ := desc hz hp hd
  have h₂ := desc hy hq he
  dsimp only at h₁ h₂
  unfold Strip.Uses at *
  omega

private theorem board_of_allowed {s k : ℕ} {z : ℕ → Strip} (hs : 0 < s) (hk : 0 < k)
    (hz : ∀ i < s, Fits k (z i)) (p : ℕ → ℕ → ℕ) (hp : ∀ i < s, Allowed (z i) (p i))
    (disj : ∀ j, ∀ i < s, (z i).Uses j → ∀ l < s, (z l).Uses j →
      p i ((z i).b + (j - (z i).a)) = p l ((z l).b + (j - (z l).a)) → i = l) :
    WellFormed (board s k z) ∧ LatinSquareCompletionFeasible (board s k z) := by
  obtain ⟨hn, hsn, hkn⟩ := bounds hs hk
  apply (puzzle_iff hn hsn).mpr
  refine ⟨fun i j => p i (place (size s k) (shift s k i) (z i) j), ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    have := shift_bounds (k := k) hi
    have h := place_line (n := size s k) (d := shift s k i) (hz i hi)
      (by omega) (by unfold size; omega)
    refine ⟨fun j hj => ?_, fun u hu v hv e => h.inj u hu v hv ((hp i hi).inj e)⟩
    apply (hp i hi).small (k := size s k) _ (h.lt j hj)
    exact ⟨(hz i hi).shared.trans hkn, (hz i hi).tags.trans hkn,
      fun t ht => lt_of_lt_of_le ((hz i hi).small t ht) hkn⟩
  · intro j hj i hi l hl eq
    by_cases h : i = l
    · exact h
    have sep : shift s k i + k ≤ shift s k l ∨ shift s k l + k ≤ shift s k i := by
      unfold shift
      rcases lt_or_gt_of_ne h with h | h <;>
        have := Nat.mul_le_mul_right k h <;> rw [Nat.succ_mul] at this <;> omega
    obtain ⟨u, v⟩ := place_col (hz i hi) (hz l hl) (hp i hi) (hp l hl)
      (shift_bounds hi) (shift_bounds hl) sep hk hj eq
    unfold Strip.Uses at u v
    exact disj j i hi u l hl v (by simpa only [place, u, v, and_self, ↓reduceIte] using eq)
  · intro i hi j _
    dsimp only [clue]
    split
    · exact Or.inl rfl
    · rename_i h
      exact Or.inr (congrArg Nat.succ ((hp i hi).fix _ (Bool.eq_false_iff.mpr h)).symm)

private theorem read_board {s k : ℕ} {z : ℕ → Strip} (hs : 0 < s) (hk : 0 < k)
    (hz : ∀ i < s, Fits k (z i))
    (h : WellFormed (board s k z) ∧ LatinSquareCompletionFeasible (board s k z)) :
    ∃ f, Rect (size s k) s f ∧ ∀ i < s, ∀ j, (z i).Uses j →
      let t := (z i).b + (j - (z i).a)
      if (z i).erase t then (z i).erase (f i j) = true else f i j = t := by
  obtain ⟨hn, hsn, hkn⟩ := bounds hs hk
  obtain ⟨f, hf, ha⟩ := (puzzle_iff hn hsn).mp h
  refine ⟨f, hf, fun i hi j u => ?_⟩
  have := shift_bounds (k := k) hi
  have line := place_line (n := size s k) (d := shift s k i) (hz i hi)
    (by omega) (by unfold size; omega)
  let b := place (size s k) (shift s k i) (z i)
  have fix (x : ℕ) (hx : x < size s k) (he : (z i).erase (b x) = false) : f i x = b x := by
    have a := ha i hi x hx
    change (if (z i).erase (b x) then 0 else b x + 1) = 0 ∨
      (if (z i).erase (b x) then 0 else b x + 1) = f i x + 1 at a
    simpa [he, eq_comm] using a
  have hj := lt_of_lt_of_le u.2 ((hz i hi).shared.trans hkn)
  have bj : b j = (z i).b + (j - (z i).a) := ite_eq_left u
  dsimp only
  rw [← bj]
  split
  · rename_i he
    by_contra hn'
    obtain ⟨x, hx, ex⟩ := line.onto _ ((hf.row i hi).lt j hj)
    have hfx := fix x hx (by rw [show b x = _ from ex]; exact Bool.eq_false_iff.mpr hn')
    have ex' := (hf.row i hi).inj x hx j hj (hfx.trans ex)
    subst x
    exact hn' (by rw [← show b j = _ from ex]; exact he)
  · exact fix j hj (Bool.eq_false_iff.mpr ‹_›)

/-! ### Clauses of one polarity

A clause gives three variables (repetition is harmless) and the bit that falsifies each of
them. Column `i` tests clause `i`. With `q` two more than the clause count, neither candidate
tag at a test column wraps around. -/

private abbrev Clause := (ℕ × ℕ × ℕ) × ℕ

private abbrev member (c : Clause) (v : ℕ) : Prop := v = c.1.1 ∨ v = c.1.2.1 ∨ v = c.1.2.2

private def Valid (V : ℕ) (cs : List Clause) : Prop :=
  0 < V ∧ ∀ c ∈ cs, c.2 < 2 ∧ ∀ v, member c v → v < V

private def Satisfiable (cs : List Clause) : Prop :=
  ∃ x : ℕ → ℕ, (∀ v, x v < 2) ∧ ∀ c ∈ cs, ∃ v, member c v ∧ x v ≠ c.2

private def step (q j : ℕ) := if j + 1 < q then j + 1 else 0

private def digit (q j b : ℕ) := if b = 0 then j else step q j

private def tag (q v j : ℕ) := v * q + j

private theorem tag_div {q j : ℕ} (v : ℕ) (hj : j < q) : tag q v j / q = v := by
  rw [tag, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]

private theorem tag_mod {q j : ℕ} (v : ℕ) (hj : j < q) : tag q v j % q = j := by
  rw [tag, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]

private theorem tag_lt {q j v V : ℕ} (hv : v < V) (hj : j < q) : tag q v j < V * q := by
  rw [← Nat.div_lt_iff_lt_mul (by omega), tag_div v hj]
  exact hv

private theorem tag_eta (q t : ℕ) : tag q (t / q) (t % q) = t := by
  rw [tag, Nat.mul_comm, Nat.div_add_mod]

private def variableRow (q v : ℕ) : Strip :=
  ⟨0, v * q, q, fun t => decide (t / q = v)⟩

-- One row per tag and shared column. Leave the two possible shifts unobstructed.
private def blockRow (q t j : ℕ) : Strip :=
  ⟨j, t, if t % q = j ∨ t % q = step q j then 0 else 1, fun _ => false⟩

private def testRow (q i : ℕ) (c : Clause) : Strip :=
  ⟨i, tag q c.1.1 (i + c.2), 1, fun t =>
    decide (t % q = i + c.2 ∧ member c (t / q))⟩

private def start (V q : ℕ) := V + V * q * q

private def strips (V q : ℕ) (cs : List Clause) (r : ℕ) : Strip :=
  if r < V then variableRow q r
  else if r < start V q then blockRow q ((r - V) / q) ((r - V) % q)
  else testRow q (r - start V q) (cs.getD (r - start V q) default)

private def instanceOf (V : ℕ) (cs : List Clause) :=
  let q := cs.length + 2
  board (start V q + cs.length) (V * q) (strips V q cs)

private theorem Valid.get {V q i : ℕ} {cs : List Clause} (h : Valid V cs)
    (hq : q = cs.length + 2) (hi : i < cs.length) :
    let c := cs.getD i default
    i + c.2 < q ∧ ∀ v, member c v → v < V := by
  have hc := h.2 cs[i] (List.getElem_mem _)
  rw [List.getD_eq_getElem _ _ hi]
  exact ⟨by omega, hc.2⟩

private theorem fits_strips {V q : ℕ} {cs : List Clause} (h : Valid V cs)
    (hq : q = cs.length + 2) (r : ℕ) (hr : r < start V q + cs.length) :
    Fits (V * q) (strips V q cs r) := by
  have hq' : 0 < q := by omega
  have hk : q ≤ V * q := by simpa using Nat.mul_le_mul_right q h.1
  unfold strips
  split_ifs with hv hb
  · refine ⟨by simpa [variableRow], ?_, ?_⟩
    · simpa [variableRow, Nat.succ_mul] using Nat.mul_le_mul_right q hv
    · intro t ht
      exact (Nat.div_lt_iff_lt_mul hq').mp ((of_decide_eq_true ht) ▸ hv)
  · have ht : (r - V) / q < V * q := (Nat.div_lt_iff_lt_mul hq').mpr (by unfold start at hb; omega)
    have := Nat.mod_lt (r - V) hq'
    constructor <;> simp only [blockRow] <;> first | simp | split_ifs <;> omega
  · have hi : r - start V q < cs.length := by omega
    obtain ⟨hd, hv'⟩ := h.get hq hi
    refine ⟨by simp only [testRow]; omega, tag_lt (hv' _ (Or.inl rfl)) hd, ?_⟩
    intro t ht
    exact (Nat.div_lt_iff_lt_mul hq').mp (hv' _ (of_decide_eq_true ht).2)

-- A change from the successor to the identity would repeat a symbol. This also applies
-- across the last/first boundary.
private theorem uniform {q : ℕ} (hq : 2 ≤ q) (g : ℕ → ℕ)
    (hinj : ∀ i < q, ∀ j < q, g i = g j → i = j)
    (hg : ∀ j < q, g j = j ∨ g j = step q j) (j : ℕ) (hj : j < q) :
    g j = digit q j (if g 0 = 0 then 0 else 1) := by
  have prop (i : ℕ) (hi : i < q) (e : g i = step q i) : g (step q i) = step q (step q i) := by
    have lt : step q i < q := by unfold step; split <;> omega
    refine (hg _ lt).resolve_left fun h => ?_
    have := hinj _ hi _ lt (e.trans h.symm)
    unfold step at this
    split at this <;> omega
  have forward (i k : ℕ) (h : i ≤ k) (hk : k < q) (e : g i = step q i) : g k = step q k := by
    induction k, h using Nat.le_induction with
    | base => exact e
    | succ k _ ih =>
      have a := prop k (by omega) (ih (by omega))
      rw [show step q k = k + 1 from ite_eq_left hk] at a
      exact a
  unfold digit
  by_cases h : g 0 = 0
  · simp only [h, ↓reduceIte]
    refine (hg j hj).resolve_right fun e => ?_
    have a := prop (q - 1) (by omega) (forward j _ (by omega) (by omega) e)
    rw [show step q (q - 1) = 0 from ite_eq_right (by omega), h] at a
    unfold step at a
    split at a <;> omega
  · simp only [h, ↓reduceIte, Nat.one_ne_zero]
    exact forward 0 j (by omega) hj ((hg 0 (by omega)).resolve_left h)

private theorem test_erases {q i v : ℕ} {c : Clause} (hi : i + c.2 < q) (hv : member c v) :
    (testRow q i c).erase (tag q v (i + c.2)) = true := by
  simp only [testRow, tag_mod _ hi, tag_div _ hi, decide_eq_true_eq]
  exact ⟨trivial, hv⟩

private theorem sound {V : ℕ} {cs : List Clause} (h : Valid V cs)
    (a : WellFormed (instanceOf V cs) ∧ LatinSquareCompletionFeasible (instanceOf V cs)) :
    Satisfiable cs := by
  let q := cs.length + 2
  let s := start V q + cs.length
  have hq : q = cs.length + 2 := rfl
  have hs : 0 < s := by unfold s start; have := h.1; omega
  have hk : 0 < V * q := Nat.mul_pos h.1 (by omega)
  have hqk : q ≤ V * q := by simpa using Nat.mul_le_mul_right q h.1
  have hvs : V ≤ start V q := Nat.le_add_right _ _
  have hsn := (bounds hs hk).2.2
  obtain ⟨f, hf, read⟩ := read_board hs hk (fits_strips h hq) a
  have var (v : ℕ) (hv : v < V) (j : ℕ) (hj : j < q) : f v j / q = v := by
    have ev : strips V q cs v = variableRow q v := ite_eq_left hv
    have u := read v (by unfold s; omega) j (by simp [ev, Strip.Uses, variableRow, hj])
    rw [ev] at u
    have eq : (v * q + (j - 0)) / q = v := tag_div v hj
    simpa only [variableRow, eq, decide_true, ↓reduceIte, decide_eq_true_eq] using u
  have choices (v : ℕ) (hv : v < V) (j : ℕ) (hj : j < q) :
      f v j % q = j ∨ f v j % q = step q j := by
    by_contra bad
    let t := f v j
    let r := V + tag q t j
    have ht : t < V * q := (Nat.div_lt_iff_lt_mul (by omega)).mp
      (by rw [show t / q = v from var v hv j hj]; exact hv)
    have hr : r < start V q := Nat.add_lt_add_left (tag_lt ht hj) _
    have hr' : V ≤ r := Nat.le_add_right _ _
    have e : strips V q cs r = blockRow q t j := by
      simp only [strips, not_lt.mpr hr', hr, ↓reduceIte, r, Nat.add_sub_cancel_left,
        tag_div _ hj, tag_mod _ hj]
    have u : (strips V q cs r).Uses j := by
      rw [e]
      simp [Strip.Uses, blockRow, t, bad]
    have b := read r (by unfold s; omega) j u
    rw [e] at b
    have eq : f r j = f v j := by simpa [blockRow, t] using b
    have := hf.col j (by omega) r (by unfold s; omega) v (by unfold s; omega) eq
    omega
  let x := fun v => if f v 0 % q = 0 then 0 else 1
  have shifted (v : ℕ) (hv : v < V) (j : ℕ) (hj : j < q) :
      f v j = tag q v (digit q j (x v)) := by
    have inj (i : ℕ) (hi : i < q) (l : ℕ) (hl : l < q) (e : f v i % q = f v l % q) : i = l := by
      apply (hf.row v (by unfold s; omega)).inj i (by omega) l (by omega)
      calc
        _ = tag q v (f v i % q) := by simpa only [var v hv i hi] using (tag_eta q (f v i)).symm
        _ = _ := by rw [e]; simpa only [var v hv l hl] using tag_eta q (f v l)
    have eq := uniform (by omega : 2 ≤ q) (fun i => f v i % q) inj (choices v hv) j hj
    simpa only [var v hv j hj, eq, x] using (tag_eta q (f v j)).symm
  refine ⟨x, by intro v; unfold x; split <;> omega, fun c hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  let r := start V q + i
  have hr : start V q ≤ r := Nat.le_add_right _ _
  have er : strips V q cs r = testRow q i cs[i] := by
    simp only [strips, show ¬r < V by omega, not_lt.mpr hr, ↓reduceIte, r,
      Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hi]
  have b := read r (by unfold r s; omega) i (by rw [er]; exact ⟨le_rfl, Nat.lt_succ_self _⟩)
  have hd := h.get hq hi
  rw [List.getD_eq_getElem _ _ hi] at hd
  rw [er] at b
  have ee := test_erases hd.1 (v := cs[i].1.1) (Or.inl rfl)
  change (if (testRow q i cs[i]).erase (tag q cs[i].1.1 (i + cs[i].2) + (i - i)) then _
    else _) at b
  simp only [Nat.sub_self, Nat.add_zero, ee, ↓reduceIte] at b
  have ha : f r i % q = i + cs[i].2 ∧ member cs[i] (f r i / q) := of_decide_eq_true b
  let v := f r i / q
  have hv : v < V := hd.2 _ ha.2
  refine ⟨v, ha.2, fun e => ?_⟩
  have eq : f v i = f r i := by
    rw [shifted v hv i (by omega), e, show digit q i cs[i].2 = i + cs[i].2 by
      have := (h.2 _ (List.getElem_mem hi)).1
      unfold digit step
      split_ifs <;> omega, ← ha.1]
    exact tag_eta _ _
  have := hf.col i (by omega) v (by unfold s; omega) r (by unfold r s; omega) eq
  omega

private def rotate (q v b t : ℕ) :=
  if t / q = v then tag q v (digit q (t % q) b) else t

private theorem digit_lt {q j : ℕ} (b : ℕ) (hj : j < q) : digit q j b < q := by
  unfold digit step
  split_ifs <;> omega

private theorem rotate_allowed {q : ℕ} (hq : 0 < q) (v b : ℕ) :
    Allowed (variableRow q v) (rotate q v b) := by
  have div (t : ℕ) : rotate q v b t / q = t / q := by
    unfold rotate
    split
    · rw [tag_div _ (digit_lt _ (Nat.mod_lt t hq))]
      exact Eq.symm ‹t / q = v›
    · rfl
  constructor
  · intro t u e
    have eq : t / q = u / q := by rw [← div t, ← div u, e]
    unfold rotate at e
    rw [eq] at e
    split at e
    · have er : digit q (t % q) b = digit q (u % q) b := Nat.add_left_cancel e
      have em : t % q = u % q := by
        have := Nat.mod_lt t hq
        have := Nat.mod_lt u hq
        unfold digit step at er
        split_ifs at er <;> omega
      exact (tag_eta q t).symm.trans (by rw [eq, em, tag_eta])
    · exact e
  · intro t ht
    exact ite_eq_right (of_decide_eq_false ht)

-- Recover the unique row of a shared occurrence from its tag and column. The two
-- unblocked tags belong respectively to the variable and, possibly, the clause.
private def owner (V q : ℕ) (x : ℕ → ℕ) (j t : ℕ) :=
  if t % q = j ∨ t % q = step q j then
    if t % q = digit q j (x (t / q)) then t / q else start V q + j
  else V + tag q t j

private theorem complete {V : ℕ} {cs : List Clause} (h : Valid V cs) (a : Satisfiable cs) :
    WellFormed (instanceOf V cs) ∧ LatinSquareCompletionFeasible (instanceOf V cs) := by
  obtain ⟨x, hx, sat⟩ := a
  let q := cs.length + 2
  have hq : q = cs.length + 2 := rfl
  have hq' : 0 < q := by omega
  let z := strips V q cs
  let s := start V q + cs.length
  have chooseRow (r : ℕ) (hr : r < s) : ∃ p, Allowed (z r) p ∧ ∀ j, (z r).Uses j →
      owner V q x j (p ((z r).b + (j - (z r).a))) = r := by
    dsimp only [z, strips]
    split_ifs with hv hb
    · refine ⟨_, rotate_allowed hq' r (x r), fun j hj => ?_⟩
      have hj' : j < q := by simpa [variableRow, Strip.Uses] using hj
      change owner V q x j (rotate q r (x r) (tag q r j)) = r
      have hl := digit_lt (x r) hj'
      have hm : digit q j (x r) = j ∨ digit q j (x r) = step q j := by unfold digit; split <;> simp
      simp only [owner, rotate, tag_div _ hj', tag_mod _ hj', ↓reduceIte, tag_mod _ hl,
        tag_div _ hl, hm]
    · let t := (r - V) / q
      let i := (r - V) % q
      refine ⟨id, ⟨Function.injective_id, fun _ _ => rfl⟩, fun j hj => ?_⟩
      change i ≤ j ∧ j < i + (if t % q = i ∨ t % q = step q i then 0 else 1) at hj
      split at hj
      · omega
      · rename_i hne
        have e : j = i := by omega
        subst j
        change owner V q x i (t + (i - i)) = r
        rw [Nat.sub_self, Nat.add_zero, owner, ite_eq_right hne]
        exact (congrArg (V + ·) (tag_eta q (r - V))).trans (by omega)
    · let i := r - start V q
      have hi : i < cs.length := by unfold s at hr; unfold i; omega
      let c := cs.getD i default
      have hc : c ∈ cs := by unfold c; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
      obtain ⟨v, hv', hne⟩ := sat c hc
      have hc' := (h.2 c hc).1
      have hd : i + c.2 < q := by omega
      let t := tag q c.1.1 (i + c.2)
      let u := tag q v (i + c.2)
      change ∃ p, Allowed (testRow q i c) p ∧ _
      refine ⟨Equiv.swap t u, ⟨(Equiv.swap t u).injective, ?_⟩, ?_⟩
      · intro y hy
        apply Equiv.swap_apply_of_ne_of_ne
        · rintro rfl
          exact Bool.noConfusion (hy.symm.trans (test_erases hd (Or.inl rfl)))
        · rintro rfl
          exact Bool.noConfusion (hy.symm.trans (test_erases hd hv'))
      · intro j hj
        have e : j = i := by change i ≤ j ∧ j < i + 1 at hj; omega
        subst j
        change owner V q x i (Equiv.swap t u (t + (i - i))) = r
        have hm : i + c.2 = i ∨ i + c.2 = step q i := by unfold step; split <;> omega
        have hn : i + c.2 ≠ digit q i (x v) := by
          have := hx v
          unfold digit step
          split_ifs <;> omega
        rw [Nat.sub_self, Nat.add_zero, Equiv.swap_apply_left, owner]
        simp only [u, tag_mod _ hd, tag_div _ hd, ite_eq_left hm, ite_eq_right hn]
        unfold i
        omega
  choose! p hp own using chooseRow
  have hs : 0 < s := by have := h.1; unfold s start; omega
  refine board_of_allowed hs (Nat.mul_pos h.1 hq') (fits_strips h hq) p hp ?_
  intro j i hi u l hl v e
  exact (own i hi j u).symm.trans ((congrArg (owner V q x j) e).trans (own l hl j v))

/-! ### Three-coloring as clauses

A vertex needs at least one color, and adjacent vertices must have disjoint sets of colors.
Any choice of one of the available colors at each vertex is then proper. -/

private abbrev Edges := List (ℕ × ℕ)

private def vertex (v : ℕ) : Clause := ((v * 3, v * 3 + 1, v * 3 + 2), 0)

private def edge (e : ℕ × ℕ) (b : ℕ) : Clause :=
  ((e.1 * 3 + b, e.2 * 3 + b, e.2 * 3 + b), 1)

private def clauses (n : ℕ) (es : Edges) :=
  (List.range n).map vertex ++ es.flatMap fun e => (List.range 3).map (edge e)

private theorem clauses_valid {n : ℕ} {es : Edges} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Valid (n * 3 + 1) (clauses n es) := by
  refine ⟨by omega, ?_⟩
  simp only [clauses, List.forall_mem_append, List.forall_mem_map, List.mem_range,
    List.forall_mem_flatMap, vertex, edge, member]
  constructor
  · intro v hv
    exact ⟨by decide, fun _ _ => by omega⟩
  · intro e he b hb
    have := h e he
    exact ⟨by decide, fun _ _ => by omega⟩

private theorem clauses_iff {n : ℕ} {es : Edges} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Satisfiable (clauses n es) ↔ ∃ f, ColProper f es := by
  simp only [Satisfiable, clauses, List.forall_mem_append, List.forall_mem_map,
    List.mem_range, List.forall_mem_flatMap]
  constructor
  · rintro ⟨x, hx, hv, he⟩
    have avail (v : ℕ) : ∃ b : Fin 3, v < n → x (v * 3 + b.val) = 1 := by
      by_cases hn : v < n
      · obtain ⟨t, ht, ht'⟩ := hv v hn
        have h1 : x t = 1 := by change x t ≠ 0 at ht'; have := hx t; omega
        change t = v * 3 ∨ t = v * 3 + 1 ∨ t = v * 3 + 2 at ht
        rcases ht with rfl | rfl | rfl
        · exact ⟨0, fun _ => h1⟩
        · exact ⟨1, fun _ => h1⟩
        · exact ⟨2, fun _ => h1⟩
      · exact ⟨0, fun h' => (hn h').elim⟩
    choose f hf using avail
    refine ⟨f, fun e hem eq => ?_⟩
    obtain ⟨t, ht, ht'⟩ := he e hem _ (f e.1).isLt
    have u := hf _ (h e hem).1
    have v := hf _ (h e hem).2
    rw [← eq] at v
    simp only [edge, member, or_self] at ht ht'
    rcases ht with rfl | rfl <;> contradiction
  · rintro ⟨f, hf⟩
    let x := fun t => if (f (t / 3)).val = t % 3 then 1 else 0
    have val (v b : ℕ) (hb : b < 3) : x (v * 3 + b) = if (f v).val = b then 1 else 0 := by
      change x (tag 3 v b) = _
      simp only [x, tag_div _ hb, tag_mod _ hb]
    refine ⟨x, by intro t; unfold x; split <;> omega, fun v _ => ?_, fun e he b hb => ?_⟩
    · refine ⟨v * 3 + (f v).val, ?_, ?_⟩
      · simp only [member, vertex]
        omega
      · rw [val _ _ (f v).isLt]
        simp [vertex]
    · by_cases hu : (f e.1).val = b
      · have hv : (f e.2).val ≠ b := fun e' => hf e he (Fin.ext (hu.trans e'.symm))
        exact ⟨e.2 * 3 + b, Or.inr (Or.inl rfl), by simp [edge, val _ _ hb, hv]⟩
      · exact ⟨e.1 * 3 + b, Or.inl rfl, by simp [edge, val _ _ hb, hu]⟩

/-! ### Polynomial-time construction on canonical codes -/

section Raw

variable {α : Type} [BitstringEncoding α]

private theorem rawClue {n d a b w j : α → ℕ} {mask : α → ℕ → Bool}
    (hn : PolyRaw n) (hd : PolyRaw d) (ha : PolyRaw a) (hb : PolyRaw b)
    (hw : PolyRaw w) (hj : PolyRaw j)
    (hm : ∀ {t : α → ℕ}, PolyRaw t → PolyRaw (fun x => mask x (t x))) :
    PolyRaw (fun x => clue (n x) (d x) ⟨a x, b x, w x, mask x⟩ (j x)) := by
  have test {l : α → ℕ} (hl : PolyRaw l) :
      PolyRaw (fun x => decide (l x ≤ j x ∧ j x < l x + w x)) :=
    PolyRaw.decide_and ((hl.pair hj).comp BinaryNatArith.natLe_raw)
      ((hj.pair (hl.natAdd hw)).comp PolyRaw.natLt)
  have h : PolyRaw (fun x => place (n x) (d x) ⟨a x, b x, w x, mask x⟩ (j x)) :=
    PolyRaw.ite_comp (test ha) (hb.natAdd (hj.natSub ha))
      (PolyRaw.ite_comp (test (hd.natAdd hb))
        (((hn.natSub hd).natAdd ha).natAdd (hj.natSub (hd.natAdd hb)))
        (PolyRaw.ite_comp ((hj.pair hd).comp PolyRaw.natLt)
          ((hn.natSub hd).natAdd hj) (hj.natSub hd)))
  exact (hm h).ite (PolyRaw.const 0) (h.natAdd (PolyRaw.const 1))

private theorem rawCell {n d V q r j : α → ℕ} {cs : α → List Clause}
    (hn : PolyRaw n) (hd : PolyRaw d) (hv : PolyRaw V) (hq : PolyRaw q)
    (hc : PolyRaw cs) (hr : PolyRaw r) (hj : PolyRaw j) :
    PolyRaw (fun x => clue (n x) (d x) (strips (V x) (q x) (cs x) (r x)) (j x)) := by
  have hs := hv.natAdd ((hv.natMul hq).natMul hq)
  have h₁ : PolyRaw (fun x => clue (n x) (d x) (variableRow (q x) (r x)) (j x)) := by
    apply rawClue hn hd (PolyRaw.const 0) (hr.natMul hq) hq hj
    exact fun ht => ((ht.natDiv hq).pair hr).comp PolyRaw.natEq
  have h₂ : PolyRaw (fun x => clue (n x) (d x)
      (blockRow (q x) ((r x - V x) / q x) ((r x - V x) % q x)) (j x)) := by
    have ht := (hr.natSub hv).natDiv hq
    have hi := ((hr.natSub hv).pair hq).comp BinaryNatArith.natMod_raw
    have hl := (ht.pair hq).comp BinaryNatArith.natMod_raw
    have hi' := hi.natAdd (PolyRaw.const 1)
    have hstep := PolyRaw.ite_comp ((hi'.pair hq).comp PolyRaw.natLt) hi' (PolyRaw.const 0)
    have h := PolyRaw.boolOp Bool.or ((hl.pair hi).comp PolyRaw.natEq)
      ((hl.pair hstep).comp PolyRaw.natEq)
    refine rawClue hn hd hi ht ?_ hj ?_
    · exact (h.ite (PolyRaw.const 0) (PolyRaw.const 1)).congr fun x => by simp; rfl
    · exact fun _ => PolyRaw.const false
  have h₃ : PolyRaw (fun x => clue (n x) (d x)
      (testRow (q x) (r x - start (V x) (q x)) ((cs x).getD (r x - start (V x) (q x)) default))
      (j x)) := by
    have hi := hr.natSub hs
    have h := PolyRaw.getD_comp hc hi default
    have ha := (h.comp PolyRaw.fst).comp PolyRaw.fst
    have hb := ((h.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.fst
    have he := ((h.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.snd
    have hl := hi.natAdd (h.comp PolyRaw.snd)
    apply rawClue hn hd hi ((ha.natMul hq).natAdd hl) (PolyRaw.const 1) hj
    intro t ht
    have ht' := ht.natDiv hq
    have hm := (ht.pair hq).comp BinaryNatArith.natMod_raw
    refine PolyRaw.decide_and ((hm.pair hl).comp PolyRaw.natEq) ?_
    exact (PolyRaw.boolOp Bool.or ((ht'.pair ha).comp PolyRaw.natEq)
      (PolyRaw.boolOp Bool.or ((ht'.pair hb).comp PolyRaw.natEq)
        ((ht'.pair he).comp PolyRaw.natEq))).congr fun x => by simp [member, start]
  refine (PolyRaw.ite_comp ((hr.pair hv).comp PolyRaw.natLt) h₁
    (PolyRaw.ite_comp ((hr.pair hs).comp PolyRaw.natLt) h₂ h₃)).congr fun x => ?_
  by_cases hl : r x < V x
  · simp only [strips, hl, ↓reduceIte]
  by_cases hl' : r x < V x + V x * q x * q x <;> simp only [strips, start, hl, hl', ↓reduceIte]

private abbrev Formula := List Bool × List Clause

private def order (p : Formula) :=
  let V := p.1.length * 3 + 1
  let q := p.2.length + 2
  size (start V q + p.2.length) (V * q)

private theorem rawOrder : PolyRaw order := by
  have hn : PolyRaw (fun p : Formula => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hm : PolyRaw (fun p : Formula => p.2.length) := PolyRaw.snd.comp PolyRaw.length
  have hv := (hn.natMul (PolyRaw.const 3)).natAdd (PolyRaw.const 1)
  have hq := hm.natAdd (PolyRaw.const 2)
  have hk := hv.natMul hq
  exact (PolyRaw.const 4).natMul (((hv.natAdd (hk.natMul hq)).natAdd hm).natMul hk)

open Polynomial in
private theorem rawRange : PolyRaw (fun p : Formula => List.range (order p)) := by
  let v : Polynomial ℕ := X * C 3 + C 1
  let q : Polynomial ℕ := X + C 2
  refine rawOrder.range (C 4 * ((v + v * q * q + X) * (v * q))) fun p => ?_
  have hn := PolyRaw.length_le_encode_list p.1
  have hm := PolyRaw.length_le_encode_list p.2
  have hn' : p.1.length ≤ (bitEncode p).length := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have hm' : p.2.length ≤ (bitEncode p).length := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have hv := Nat.add_le_add_right (Nat.mul_le_mul_right 3 hn') 1
  have hq := Nat.add_le_add_right hm' 2
  have hk := Nat.mul_le_mul hv hq
  simp only [v, q, eval_mul, eval_add, eval_C, eval_X]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.add_le_add (Nat.add_le_add hv (Nat.mul_le_mul hk hq)) hm') hk)

private theorem rawInstance :
    PolyRaw (fun p : Formula => instanceOf (p.1.length * 3 + 1) p.2) := by
  let s := fun p : Formula => start (p.1.length * 3 + 1) (p.2.length + 2) + p.2.length
  let k := fun p : Formula => (p.1.length * 3 + 1) * (p.2.length + 2)
  let z := fun p : Formula => strips (p.1.length * 3 + 1) (p.2.length + 2) p.2
  let cell := fun (p : Formula) (i j : ℕ) =>
    if i < s p then clue (order p) (shift (s p) (k p) i) (z p i) j else 0
  refine rawOrder.pair (PolyRaw.listMap (f := fun p i => (List.range (order p)).map (cell p i))
    rawRange (PolyRaw.listMap (f := fun pi => cell pi.1 pi.2) (PolyRaw.fst.comp rawRange) ?_))
  have hp : PolyRaw (fun t : (Formula × ℕ) × ℕ => t.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hr : PolyRaw (fun t : (Formula × ℕ) × ℕ => t.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hn := (hp.comp PolyRaw.fst).comp PolyRaw.length
  have hc := hp.comp PolyRaw.snd
  have hm := hc.comp PolyRaw.length
  have hv := (hn.natMul (PolyRaw.const 3)).natAdd (PolyRaw.const 1)
  have hq := hm.natAdd (PolyRaw.const 2)
  have hk := hv.natMul hq
  have hs := (hv.natAdd (hk.natMul hq)).natAdd hm
  have hd := (hs.natMul hk).natAdd (hr.natMul hk)
  exact PolyRaw.ite_comp ((hr.pair hs).comp PolyRaw.natLt)
    (rawCell (hp.comp rawOrder) hd hv hq hc hr PolyRaw.snd) (PolyRaw.const 0)

private theorem rawEdge : PolyRaw (fun p : (ℕ × ℕ) × ℕ => edge p.1 p.2) := by
  have hu : PolyRaw (fun p : (ℕ × ℕ) × ℕ => p.1.1 * 3 + p.2) :=
    ((PolyRaw.fst.comp PolyRaw.fst).natMul (PolyRaw.const 3)).natAdd PolyRaw.snd
  have hv : PolyRaw (fun p : (ℕ × ℕ) × ℕ => p.1.2 * 3 + p.2) :=
    ((PolyRaw.fst.comp PolyRaw.snd).natMul (PolyRaw.const 3)).natAdd PolyRaw.snd
  unfold edge
  exact (hu.pair (hv.pair hv)).pair (PolyRaw.const 1)

private theorem rawClauses :
    PolyRaw (fun p : List Bool × Edges => (p.1, clauses p.1.length p.2)) := by
  have hv : PolyRaw vertex := by
    have t : PolyRaw (fun v : ℕ => v * 3) := PolyRaw.id.natMul (PolyRaw.const 3)
    unfold vertex
    exact (t.pair ((t.natAdd (PolyRaw.const 1)).pair (t.natAdd (PolyRaw.const 2)))).pair
      (PolyRaw.const 0)
  have he : PolyRaw (fun e : ℕ × ℕ => (List.range 3).map (edge e)) :=
    PolyRaw.listMap (f := edge) (PolyRaw.const (List.range 3)) rawEdge
  exact PolyRaw.pair PolyRaw.fst (PolyRaw.append
    (PolyRaw.listMap (f := fun _ => vertex) (PolyRaw.fst.comp PolyRaw.rangeLength)
      (PolyRaw.snd.comp hv))
    (PolyRaw.listFlatMap (f := fun _ e => (List.range 3).map (edge e)) PolyRaw.snd
      (PolyRaw.snd.comp he)))

end Raw

open GraphColoring.Hardness GraphColoring.Transducer

-- The existing graph transducer writes three extra vertices per edge. Keep two copies
-- of the unary input as a tally: each edge has at least two delimiter bits. The excess
-- vertex labels are isolated, so the edge list alone determines proper colorings.
private theorem padded_graph {n : ℕ} {es : Edges}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let m := (encodeE n es ++ encodeE n es).length
    col3Dec (encodeE n es) = latinSquareCompletionDec
      (bitEncode (instanceOf (m * 3 + 1) (clauses m (gad n es)))) := by
  intro m
  have hm : n + 3 * es.length ≤ m := by
    have len : 2 * es.length ≤ (edgeBits es).length := by
      clear he
      induction es with
      | nil => simp
      | cons e es ih =>
        simp only [edgeBits, List.flatMap_cons, List.length_cons, List.length_append] at ih ⊢
        omega
    simp only [m, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(he e h).1, (he e h).2.1⟩
  have hg : ∀ e ∈ gad n es,
      e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e h
    obtain ⟨_, hu, hv, hn, _⟩ := (gad_good n es n le_rfl hb).2 e h
    exact ⟨hu, hv, hn⟩
  have hp : ∀ e ∈ gad n es, e.1 < m ∧ e.2 < m := fun e h =>
    ⟨lt_of_lt_of_le (hg e h).1 hm, lt_of_lt_of_le (hg e h).2.1 hm⟩
  have hv := clauses_valid hp
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, ← colorable_target_iff he]
  change _ ∧ (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hg, ← clauses_iff hp]
  simp only [latinSquareCompletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun h => complete hv h.2, fun h => ⟨hb, sound hv h⟩⟩

/-- **SAT reduces to LATIN SQUARE COMPLETION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: C. J. Colbourn, "The complexity of completing partial Latin
squares" (1984). -/
public theorem satDec_polyManyOneRed_latinSquareCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec latinSquareCompletionDec := by
  have project : PolyRaw (fun p : List Bool × GraphColoring.GraphColoringInstance =>
      (p.1, p.2.2.1)) := PolyRaw.fst.pair (PolyRaw.snd_snd.comp PolyRaw.fst)
  obtain ⟨write, hw, ew⟩ := project.comp (rawClauses.comp rawInstance)
  have pad : IsPolyTime (fun x : List Bool => bitEncode (x ++ x)) := by
    simp only [PolyRaw.encode_append]
    exact StreamScan.polyAppend KeyTheorems.PHCollapse.polyEncode KeyTheorems.PHCollapse.polyEncode
  have hr := FrameLoop.polyPack pad isPolyTime_convF
  refine ⟨_, isPolyTime_reduceCol.comp (hr.comp hw), fun x => ?_⟩
  obtain ⟨n, es, eq, he⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, eq, convF_encodeE,
    ← PolyRaw.encode_pair, ew]
  exact padded_graph he

end MetaMathlibExt.Complexity.NPComplete.LatinSquareCompletion
