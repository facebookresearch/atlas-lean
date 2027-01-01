/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MagnetsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Data.List.SplitLengths
import Mathlib.Data.Nat.Count

/-!
# SAT reduces to MAGNETS

This module proves `satDec_polyManyOneRed_magnets`: SAT (`Cslib.CookLevin.satDec`) reduces to
MAGNETS (`magnetsDec`). The construction is derived here. Membership in NP is proved by
`magnets_mem_NP` in `CSLibExt.Complexity.NPComplete.MagnetsMemNP`.

Source:
J. Kölker, "The Magnets puzzle is NP-complete", Journal of Information Processing 20(3)
(2012), 707-708, doi:10.2197/ipsjjip.20.707 (Section 1, Theorem 1).
-/

namespace MetaMathlibExt.Complexity.NPComplete.Magnets

open BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

/-! ### Solutions as functions on pairs of natural numbers -/

private abbrev Domino := (ℕ × ℕ) × (ℕ × ℕ)

-- The second square is just below the first one or just to its right.
private def Next (p q : ℕ × ℕ) : Prop :=
  p.1 + 1 = q.1 ∧ p.2 = q.2 ∨ p.1 = q.1 ∧ p.2 + 1 = q.2

private theorem adj_iff {g : MagnetsInstance} {p q : Fin g.2.1 × Fin g.1} :
    (Grid g).Adj p q ↔ Next (toNatPair p) (toNatPair q) ∨ Next (toNatPair q) (toNatPair p) := by
  simp only [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff, Next, toNatPair]
  omega

private def pole (b : Bool) : SignType := if b then 1 else -1

-- The number of values `pole b` that the clue at position `k` of the list `L` asks for.
private def clue (L : List (ℕ × ℕ)) (k : ℕ) (b : Bool) : ℕ :=
  if b then (L.getD k (0, 0)).1 else (L.getD k (0, 0)).2

private theorem clue_iff (L : List (ℕ × ℕ)) (k n : ℕ) (f : ℕ → SignType) :
    ((Finset.univ.filter fun c : Fin n => f c = 1).card = (L.getD k (0, 0)).1 ∧
      (Finset.univ.filter fun c : Fin n => f c = -1).card = (L.getD k (0, 0)).2) ↔
        ∀ b, Nat.count (fun c => f c = pole b) n = clue L k b := by
  have h (s : SignType) : (Finset.univ.filter fun c : Fin n => f c = s).card =
      Nat.count (fun c => f c = s) n := by
    rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun c => if f c = s then 1 else 0),
      ← Finset.card_filter, Nat.count_eq_card_filter_range]
  rw [h, h, Bool.forall_bool, and_comm]
  rfl

private theorem feasible_iff {w h : ℕ} {D : List Domino} {R C : List (ℕ × ℕ)}
    (hD : ∀ d ∈ D, Next d.1 d.2 ∧ d.2.1 < h ∧ d.2.2 < w) :
    MagnetsFeasible (w, h, D, R, C) ↔ ∃ V : ℕ × ℕ → SignType,
      (∀ d ∈ D, V d.2 = -V d.1) ∧
      (∀ p q, Next p q → q.1 < h → q.2 < w → V p = V q → V p = 0) ∧
      (∀ r < h, ∀ b, Nat.count (fun c => V (r, c) = pole b) w = clue R r b) ∧
      ∀ c < w, ∀ b, Nat.count (fun r => V (r, c) = pole b) h = clue C c b := by
  have hz : ∀ s t : SignType, (s : ℤ) + (t : ℤ) = 0 ↔ t = -s := by decide
  have fst_lt {p q : ℕ × ℕ} (hn : Next p q) (h₁ : q.1 < h) (h₂ : q.2 < w) : p.1 < h ∧ p.2 < w := by
    unfold Next at hn
    omega
  constructor
  · rintro ⟨v, hdom, hadj, hrow, hcol⟩
    obtain ⟨V, rfl⟩ : ∃ V : ℕ × ℕ → SignType, v = fun p => V (toNatPair p) :=
      ⟨fun p => if hp : p.1 < h ∧ p.2 < w then v (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) else 0, by
        ext p; simp [toNatPair]⟩
    refine ⟨V, fun d hd => ?_, fun p q hn h₁ h₂ he => ?_,
      fun r hr => (clue_iff R r w fun c => V (r, c)).mp (hrow ⟨r, hr⟩),
      fun c hc => (clue_iff C c h fun r => V (r, c)).mp (hcol ⟨c, hc⟩)⟩
    · obtain ⟨hn, h₁, h₂⟩ := hD d hd
      obtain ⟨h₃, h₄⟩ := fst_lt hn h₁ h₂
      exact (hz _ _).mp (hdom d hd (⟨_, h₃⟩, ⟨_, h₄⟩) (⟨_, h₁⟩, ⟨_, h₂⟩) rfl rfl)
    · obtain ⟨h₃, h₄⟩ := fst_lt hn h₁ h₂
      have ha := hadj (⟨_, h₃⟩, ⟨_, h₄⟩) (⟨_, h₁⟩, ⟨_, h₂⟩) (adj_iff.mpr (.inl hn))
      exact ha.elim And.left fun hne => (hne he).elim
  · rintro ⟨V, hdom, hadj, hrow, hcol⟩
    refine ⟨fun p => V (toNatPair p), fun d hd p q hp hq => (hz _ _).mpr ?_, fun p q ha => ?_,
      fun r => (clue_iff R r w fun c => V (r, c)).mpr (hrow r r.isLt),
      fun c => (clue_iff C c h fun r => V (r, c)).mpr (hcol c c.isLt)⟩
    · simpa only [hp, hq] using hdom d hd
    · refine or_iff_not_imp_right.mpr fun he => ?_
      replace he := not_not.mp he
      rcases adj_iff.mp ha with ha | ha
      · have h0 := hadj _ _ ha q.1.isLt q.2.isLt he
        exact ⟨h0, he.symm.trans h0⟩
      · have h0 := hadj _ _ ha p.1.isLt p.2.isLt he.symm
        exact ⟨he.trans h0, h0⟩

/-! ### Ranges split into blocks -/

private theorem count_mul (p : ℕ → Prop) [DecidablePred p] (k m : ℕ) :
    Nat.count p (k * m) = ∑ t ∈ Finset.range k, Nat.count (fun i => p (k * i + t)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Nat.count_add, ih, Nat.count_eq_card_filter_range, Finset.card_filter,
      ← Finset.sum_add_distrib]
    simp only [Nat.count_succ]

private theorem flatMap_range_mul {β : Type} (f : ℕ → List β) (k m : ℕ) :
    (List.range (k * m)).flatMap f =
      (List.range m).flatMap fun i => (List.range k).flatMap fun t => f (k * i + t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, List.range_add, List.flatMap_append, ih, List.range_succ,
      List.flatMap_append, List.flatMap_map, List.flatMap_singleton]

private theorem clue_flatMap_range (f : ℕ → List (ℕ × ℕ)) {k m i t : ℕ}
    (hf : ∀ i, (f i).length = k) (hi : i < m) (ht : t < k) (b : Bool) :
    clue ((List.range m).flatMap f) (k * i + t) b = clue (f i) t b := by
  have h := congrArg (fun l => l.getD t (0, 0))
    (List.extract_flatMap_range m k f (fun i _ => hf i) hi)
  simp only [List.getD_eq_getElem?_getD, List.extract_eq_take_drop, Nat.add_sub_cancel_left,
    List.getElem?_take, ht, ite_true, List.getElem?_drop, Nat.mul_comm i] at h
  simp only [clue, List.getD_eq_getElem?_getD, h]

/-! ### The board of a 0-1 matrix

A board has a block of two rows and three columns for each entry of the matrix. -/

-- The clues leave the third column of a block blank and make the signs alternate along the first
-- one, so a solution gives each column `j` of the matrix a truth value `x j`: the sign at the top
-- of the first column of its blocks. For an entry 0 the dominoes make the second column opposite
-- to the first one, so both rows of the block have one pole of each sign. For an entry 1 they make
-- the second column blank, so the upper row has just the pole of `x j` and the lower row just the
-- opposite one.
private def block (b : Bool) (i j : ℕ) : List Domino :=
  if b then [((2 * i, 3 * j), (2 * i + 1, 3 * j)), ((2 * i, 3 * j + 1), (2 * i, 3 * j + 2)),
    ((2 * i + 1, 3 * j + 1), (2 * i + 1, 3 * j + 2))]
  else [((2 * i, 3 * j), (2 * i, 3 * j + 1)), ((2 * i + 1, 3 * j), (2 * i + 1, 3 * j + 1)),
    ((2 * i, 3 * j + 2), (2 * i + 1, 3 * j + 2))]

-- The clues for a row of the matrix with `z` zeros. They ask that `x` be true at one entry 1 of
-- the row and false at two of them.
private def rowClue (z : ℕ) : List (ℕ × ℕ) := [(z + 1, z + 2), (z + 2, z + 1)]

-- The clues for a column of the matrix with `m` entries, `z` of them zero.
private def colClue (m z : ℕ) : List (ℕ × ℕ) := [(m, m), (z, z), (0, 0)]

private def board (m n : ℕ) (a : ℕ → ℕ → Bool) : MagnetsInstance :=
  (3 * n, 2 * m,
    (List.range m).flatMap fun i => (List.range n).flatMap fun j => block (a i j) i j,
    (List.range m).flatMap fun i => rowClue (Nat.count (fun j => a i j = false) n),
    (List.range n).flatMap fun j => colClue m (Nat.count (fun i => a i j = false) m))

private theorem mem_board {m n : ℕ} {a : ℕ → ℕ → Bool} {d : Domino} :
    d ∈ (board m n a).2.2.1 ↔ ∃ i < m, ∃ j < n, d ∈ block (a i j) i j := by
  simp [board]

private theorem next_of_mem_board {m n : ℕ} {a : ℕ → ℕ → Bool} {d : Domino}
    (hd : d ∈ (board m n a).2.2.1) : Next d.1 d.2 ∧ d.2.1 < 2 * m ∧ d.2.2 < 3 * n := by
  obtain ⟨i, hi, j, hj, hd⟩ := mem_board.mp hd
  unfold block at hd
  split at hd <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hd <;>
    rcases hd with rfl | rfl | rfl <;> dsimp only [Next] <;> omega

private theorem block_perm (b : Bool) (i j : ℕ) :
    ((block b i j).flatMap fun d => [d.1, d.2]).Perm
      (([0, 1, 2].map fun k => (2 * i, 3 * j + k)) ++
        [0, 1, 2].map fun k => (2 * i + 1, 3 * j + k)) := by
  let g : ℕ → ℕ × ℕ := fun k => (2 * i + k / 3, 3 * j + k % 3)
  cases b
  · exact (show [0, 1, 3, 4, 2, 5].Perm [0, 1, 2, 3, 4, 5] by decide).map g
  · exact (show [0, 3, 1, 2, 4, 5].Perm [0, 1, 2, 3, 4, 5] by decide).map g

private theorem wellFormed_board (m n : ℕ) (a : ℕ → ℕ → Bool) : WellFormed (board m n a) := by
  refine ⟨(List.length_flatMap_range m 2 _ fun _ _ => rfl).trans (Nat.mul_comm _ _),
    (List.length_flatMap_range n 3 _ fun _ _ => rfl).trans (Nat.mul_comm _ _), fun d hd => ?_, ?_⟩
  · obtain ⟨hn, h₁, h₂⟩ := next_of_mem_board hd
    have h : d.1.1 < 2 * m ∧ d.1.2 < 3 * n := by unfold Next at hn; omega
    exact ⟨(⟨_, h.1⟩, ⟨_, h.2⟩), (⟨_, h₁⟩, ⟨_, h₂⟩), rfl, rfl, adj_iff.mpr (.inl hn)⟩
  · change (((List.range m).flatMap fun i => (List.range n).flatMap fun j =>
      block (a i j) i j).flatMap fun d => [d.1, d.2]).Perm
        ((List.range (2 * m)).flatMap fun r => (List.range (3 * n)).map fun c => (r, c))
    rw [flatMap_range_mul, List.flatMap_assoc]
    refine List.Perm.flatMap_left _ fun i _ => ?_
    simp only [List.flatMap_assoc, List.map_eq_flatMap, flatMap_range_mul]
    refine (List.Perm.flatMap_left _ fun j _ => block_perm (a i j) i j).trans ?_
    rw [show List.range 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_singleton]
    exact (List.flatMap_append_perm _ _ _).symm

private theorem row_clue {m n i t : ℕ} (a : ℕ → ℕ → Bool) (hi : i < m) (ht : t < 2) (b : Bool) :
    clue (board m n a).2.2.2.1 (2 * i + t) b =
      clue (rowClue (Nat.count (fun j => a i j = false) n)) t b :=
  clue_flatMap_range (k := 2) (fun _ => rowClue _) (fun _ => rfl) hi ht b

private theorem col_clue {m n j t : ℕ} (a : ℕ → ℕ → Bool) (hj : j < n) (ht : t < 3) (b : Bool) :
    clue (board m n a).2.2.2.2 (3 * j + t) b =
      clue (colClue m (Nat.count (fun i => a i j = false) m)) t b :=
  clue_flatMap_range (k := 3) (fun _ => colClue m _) (fun _ => rfl) hj ht b

/-! ### The filling of the board given by a 0-1 vector -/

section Fill

-- The upper row of the board for the row `u` of the matrix and the vector `y`. The lower row is
-- the upper row for the complement of `y`.
private def line (u y : ℕ → Bool) (c : ℕ) : SignType :=
  if c % 3 = 0 then pole (y (c / 3))
  else if c % 3 = 1 ∧ u (c / 3) = false then pole (!y (c / 3)) else 0

private def fill (a : ℕ → ℕ → Bool) (x : ℕ → Bool) (p : ℕ × ℕ) : SignType :=
  line (a (p.1 / 2)) (fun j => x j ^^ p.1.bodd) p.2

variable (a : ℕ → ℕ → Bool) (x u y : ℕ → Bool)

private theorem line_zero (j : ℕ) : line u y (3 * j) = pole (y j) := by
  simp [line]

private theorem line_one (j : ℕ) : line u y (3 * j + 1) = if u j then 0 else pole (!y j) := by
  have h : (3 * j + 1) / 3 = j := by omega
  cases hu : u j <;> simp [line, h, hu]

private theorem line_two (j : ℕ) : line u y (3 * j + 2) = 0 := by
  simp [line]

private theorem fill_even (i c : ℕ) : fill a x (2 * i, c) = line (a i) x c := by
  simp [fill]

private theorem fill_odd (i c : ℕ) :
    fill a x (2 * i + 1, c) = line (a i) (fun j => !x j) c := by
  simp [fill, show (2 * i + 1) / 2 = i by omega]

private theorem count_line (b : Bool) (n : ℕ) :
    Nat.count (fun c => line u y c = pole b) (3 * n) =
      Nat.count (fun j => u j = false) n + Nat.count (fun j => u j = true ∧ y j = b) n := by
  simp only [count_mul, Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, line_zero,
    line_one, line_two]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.count_succ]
    cases b <;> cases u n <;> cases y n <;> simp [pole] at ih ⊢ <;> omega

private theorem count_fill_col {t : ℕ} (ht : t < 3) (m j : ℕ) (b : Bool) :
    Nat.count (fun r => fill a x (r, 3 * j + t) = pole b) (2 * m) =
      clue (colClue m (Nat.count (fun i => a i j = false) m)) t b := by
  simp only [count_mul, Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, fill_even,
    fill_odd]
  interval_cases t <;> simp only [Nat.add_zero, line_zero, line_one, line_two]
  · cases b <;> cases x j <;> simp [pole, clue, colClue]
  · rw [show clue (colClue m (Nat.count (fun i => a i j = false) m)) 1 b =
      Nat.count (fun i => a i j = false) m by cases b <;> rfl]
    generalize x j = c
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Nat.count_succ]
      cases b <;> cases a m j <;> cases c <;> simp [pole] at ih ⊢ <;> omega
  · cases b <;> simp [pole, clue, colClue]

private theorem fill_domino (i j : ℕ) : ∀ d ∈ block (a i j) i j, fill a x d.2 = -fill a x d.1 := by
  cases h : a i j <;> cases hx : x j <;>
    simp [block, fill_even, fill_odd, line_zero, line_one, line_two, h, hx, pole]

private theorem fill_next {p q : ℕ × ℕ} (hn : Next p q) :
    fill a x p = fill a x q → fill a x p = 0 := by
  obtain ⟨r, c⟩ := p
  obtain ⟨j, hc⟩ : ∃ j, c = 3 * j ∨ c = 3 * j + 1 ∨ c = 3 * j + 2 := ⟨c / 3, by omega⟩
  rcases hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> dsimp only at h₁ h₂
  · obtain ⟨i, hr⟩ : ∃ i, r = 2 * i ∨ r = 2 * i + 1 := ⟨r / 2, by omega⟩
    rw [show q = (r + 1, c) from Prod.ext h₁.symm h₂.symm]
    rcases hr with rfl | rfl
    · rw [fill_even, fill_odd]
      rcases hc with rfl | rfl | rfl <;> simp only [line_zero, line_one, line_two] <;>
        cases x j <;> cases a i j <;> decide
    · rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, fill_odd, fill_even]
      rcases hc with rfl | rfl | rfl <;> simp only [line_zero, line_one, line_two] <;>
        cases x j <;> cases a i j <;> cases a (i + 1) j <;> decide
  · rw [show q = (r, c + 1) from Prod.ext h₁.symm h₂.symm]
    dsimp only [fill]
    generalize (fun j => x j ^^ r.bodd) = y
    rcases hc with rfl | rfl | rfl <;> simp only [line_zero, line_one, line_two, implies_true] <;>
      cases y j <;> cases a (r / 2) j <;> decide

private theorem count_sign (f : ℕ → SignType) (n : ℕ) : Nat.count (fun k => f k = pole true) n +
    Nat.count (fun k => f k = pole false) n + Nat.count (fun k => f k = 0) n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.count_succ]
    rcases (f n).trichotomy with h | h | h <;> simp [h, pole] at ih ⊢ <;> omega

private theorem feasible_board (m n : ℕ) :
    MagnetsFeasible (board m n a) ↔ ∃ x : ℕ → Bool, ∀ i < m, ∀ b,
      Nat.count (fun j => a i j = true ∧ x j = b) n = if b then 1 else 2 := by
  refine (feasible_iff (R := (board m n a).2.2.2.1) (C := (board m n a).2.2.2.2)
    fun d hd => next_of_mem_board hd).trans ⟨?_, ?_⟩
  · rintro ⟨V, hdom, hadj, hrow, hcol⟩
    let x j := decide (V (0, 3 * j) = 1)
    have hcol (j t : ℕ) (hj : j < n) (ht : t < 3) (b : Bool) :=
      (hcol (3 * j + t) (by omega) b).trans (col_clue a hj ht b)
    -- The third column of a block is blank and the first one has alternating signs.
    have blank (j : ℕ) (hj : j < n) (r : ℕ) (hr : r < 2 * m) : V (r, 3 * j + 2) = 0 := by
      rcases (V (r, 3 * j + 2)).trichotomy with h | h | h
      · exact (Nat.count_iff_forall_not.mp (hcol j 2 hj (by omega) false) r hr h).elim
      · exact h
      · exact (Nat.count_iff_forall_not.mp (hcol j 2 hj (by omega) true) r hr h).elim
    have full (j : ℕ) (hj : j < n) (r : ℕ) (hr : r < 2 * m) : V (r, 3 * j) ≠ 0 := by
      have h := count_sign (fun r => V (r, 3 * j)) (2 * m)
      have ht : Nat.count (fun r => V (r, 3 * j) = pole true) (2 * m) = m :=
        hcol j 0 hj (by omega) true
      have hf : Nat.count (fun r => V (r, 3 * j) = pole false) (2 * m) = m :=
        hcol j 0 hj (by omega) false
      exact Nat.count_iff_forall_not.mp
        (show Nat.count (fun r => V (r, 3 * j) = 0) (2 * m) = 0 by omega) r hr
    have alternate (j : ℕ) (hj : j < n) (r : ℕ) (hr : r < 2 * m) :
        V (r, 3 * j) = pole (x j ^^ r.bodd) := by
      induction r with
      | zero =>
        have h : ∀ s : SignType, s ≠ 0 → s = pole (decide (s = 1) ^^ false) := by decide
        rw [Nat.bodd_zero]
        exact h _ (full j hj 0 hr)
      | succ r ih =>
        have h : ∀ (s : SignType) (b c : Bool), s ≠ 0 → pole (b ^^ c) ≠ s →
            s = pole (b ^^ !c) := by decide
        rw [Nat.bodd_succ]
        refine h _ _ _ (full j hj _ hr) fun he => full j hj r (by omega) ?_
        exact hadj (r, 3 * j) (r + 1, 3 * j) (.inl ⟨rfl, rfl⟩) hr (by omega)
          ((ih (by omega)).trans he)
    refine ⟨x, fun i hi b => ?_⟩
    have upper (c : ℕ) (hc : c < 3 * n) : V (2 * i, c) = line (a i) x c := by
      obtain ⟨j, hcj⟩ : ∃ j, c = 3 * j ∨ c = 3 * j + 1 ∨ c = 3 * j + 2 := ⟨c / 3, by omega⟩
      have hj : j < n := by omega
      have h₀ : V (2 * i, 3 * j) = pole (x j) := by simpa using alternate j hj (2 * i) (by omega)
      have h₂ := blank j hj (2 * i) (by omega)
      have hd (d : Domino) (hd : d ∈ block (a i j) i j) : V d.2 = -V d.1 :=
        hdom d (mem_board.mpr ⟨i, hi, j, hj, hd⟩)
      rcases hcj with rfl | rfl | rfl
      · rw [h₀, line_zero]
      · rw [line_one]
        cases h : a i j
        · rw [hd ((2 * i, 3 * j), (2 * i, 3 * j + 1)) (by simp [h, block]), h₀]
          cases x j <;> rfl
        · have h₁ := hd ((2 * i, 3 * j + 1), (2 * i, 3 * j + 2)) (by simp [h, block])
          simpa [h₂] using h₁.symm
      · rw [h₂, line_two]
    have h := (hrow (2 * i + 0) (by omega) b).trans (row_clue a hi (by omega) b)
    rw [show Nat.count (fun c => V (2 * i + 0, c) = pole b) (3 * n) =
      Nat.count (fun c => line (a i) x c = pole b) (3 * n) from List.countP_congr fun c hc => by
        simp only [Nat.add_zero, upper c (List.mem_range.mp hc)], count_line] at h
    exact Nat.add_left_cancel (h.trans (by cases b <;> rfl))
  · rintro ⟨x, hx⟩
    refine ⟨fill a x, fun d hd => ?_, fun p q hn _ _ => fill_next a x hn, fun r hr b => ?_,
      fun c hc b => ?_⟩
    · obtain ⟨i, -, j, -, hd⟩ := mem_board.mp hd
      exact fill_domino a x i j d hd
    · obtain ⟨i, hi⟩ : ∃ i, r = 2 * i + 0 ∨ r = 2 * i + 1 := ⟨r / 2, by omega⟩
      have h (b : Bool) := hx i (by omega) b
      rcases hi with rfl | rfl <;> rw [row_clue a (by omega) (by omega) b] <;>
        simp only [Nat.add_zero, fill_even, fill_odd, count_line, Bool.not_eq_eq_eq_not, h] <;>
          cases b <;> rfl
    · obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 3 ∧ c = 3 * j + t := ⟨c / 3, c % 3, by omega, by omega⟩
      rw [col_clue a (by omega) ht b]
      exact count_fill_col a x ht m j b

end Fill

/-! ### The matrix of a graph -/

-- A row of the matrix, given by the columns of its three entries 1.
private abbrev Row := ℕ × ℕ × ℕ

private def Row.entry (c : Row) (j : ℕ) : Bool :=
  decide (c.1 = j) || (decide (c.2.1 = j) || decide (c.2.2 = j))

private def Row.ExactlyOne (c : Row) (x : ℕ → Bool) : Prop :=
  (x c.1).toNat + (x c.2.1).toNat + (x c.2.2).toNat = 1

private theorem count_entry {n : ℕ} {c : Row} (h : c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n ∧
    c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2) (x : ℕ → Bool) :
    (∀ b, Nat.count (fun j => c.entry j = true ∧ x j = b) n = if b then 1 else 2) ↔
      c.ExactlyOne x := by
  obtain ⟨h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := h
  have hc (b : Bool) : Nat.count (fun j => c.entry j = true ∧ x j = b) n =
      (if x c.1 = b then 1 else 0) + ((if x c.2.1 = b then 1 else 0) +
        if x c.2.2 = b then 1 else 0) := by
    have hs : (Finset.range n).filter (fun j => c.entry j = true ∧ x j = b) =
        ({c.1, c.2.1, c.2.2} : Finset ℕ).filter fun j => x j = b := by
      ext j
      simp only [Row.entry, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨-, rfl | rfl | rfl, h⟩ <;> simp [h]
      · rintro ⟨rfl | rfl | rfl, h⟩ <;> simp [*]
    rw [Nat.count_eq_card_filter_range, hs, Finset.card_filter, Finset.sum_insert (by simp [*]),
      Finset.sum_insert (by simp [*]), Finset.sum_singleton]
  simp only [hc, Bool.forall_bool, Row.ExactlyOne]
  cases x c.1 <;> cases x c.2.1 <;> cases x c.2.2 <;> decide

-- The matrix of the graph with vertices below `n` and edges `es`. Column `3 v + k` says that
-- vertex `v` has color `k`, and column `3 (n + t) + k` that no endpoint of the edge at position
-- `t` has color `k`. There is a row for each vertex and one for each edge and color.
private def rows (n : ℕ) (es : List (ℕ × ℕ)) : List Row :=
  ((List.range n).map fun v => (3 * v, 3 * v + 1, 3 * v + 2)) ++
    es.zipIdx.flatMap fun p => (List.range 3).map fun k =>
      (3 * p.1.1 + k, 3 * p.1.2 + k, 3 * (n + p.2) + k)

private theorem mem_rows {n : ℕ} {es : List (ℕ × ℕ)} {c : Row} : c ∈ rows n es ↔
    (∃ v < n, c = (3 * v, 3 * v + 1, 3 * v + 2)) ∨
      ∃ t e, es[t]? = some e ∧ ∃ k < 3, c = (3 * e.1 + k, 3 * e.2 + k, 3 * (n + t) + k) := by
  simp only [rows, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_zipIdx_iff_getElem?, Prod.exists (α := ℕ × ℕ), eq_comm (b := c)]
  exact or_congr_right exists_comm

section Graph

variable {n : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)

include hb

private theorem rows_spec {c : Row} (hc : c ∈ rows n es) :
    c.1 < 3 * (n + es.length) ∧ c.2.1 < 3 * (n + es.length) ∧ c.2.2 < 3 * (n + es.length) ∧
      c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2 := by
  rcases mem_rows.mp hc with ⟨v, hv, rfl⟩ | ⟨t, e, he, k, hk, rfl⟩
  · dsimp only
    omega
  · obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.mp he
    obtain ⟨h₁, h₂, h₃⟩ := hb _ (List.getElem_mem ht)
    dsimp only
    omega

private theorem exists_exactlyOne_iff :
    (∃ x, ∀ c ∈ rows n es, c.ExactlyOne x) ↔ ∃ f, ColProper f es := by
  constructor
  · rintro ⟨x, hx⟩
    let f (v : ℕ) : Fin 3 := if x (3 * v) then 0 else if x (3 * v + 1) then 1 else 2
    have hf (v : ℕ) (hv : v < n) : x (3 * v + (f v).val) = true := by
      have h := hx _ (mem_rows.mpr (.inl ⟨v, hv, rfl⟩))
      dsimp only [Row.ExactlyOne] at h
      cases h₀ : x (3 * v) <;> cases h₁ : x (3 * v + 1) <;> cases h₂ : x (3 * v + 2) <;>
        simp_all [f]
    refine ⟨f, fun e he hc => ?_⟩
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp he
    have h := hx _ (mem_rows.mpr (.inr ⟨t, e, ht, (f e.1).val, (f e.1).isLt, rfl⟩))
    have h₁ := hf e.1 (hb e he).1
    have h₂ := hf e.2 (hb e he).2.1
    rw [← hc] at h₂
    simp only [Row.ExactlyOne, h₁, h₂, Bool.toNat_true] at h
    omega
  · rintro ⟨f, hf⟩
    let x (i : ℕ) : Bool := if i / 3 < n then decide ((f (i / 3)).val = i % 3) else
      let e := es.getD (i / 3 - n) (0, 0)
      decide ((f e.1).val ≠ i % 3 ∧ (f e.2).val ≠ i % 3)
    have hv (v k : ℕ) (hv : v < n) (hk : k < 3) : x (3 * v + k) = decide ((f v).val = k) := by
      simp only [x, show (3 * v + k) / 3 = v by omega, show (3 * v + k) % 3 = k by omega, hv,
        ite_true]
    have he (t k : ℕ) (e : ℕ × ℕ) (he : es[t]? = some e) (hk : k < 3) :
        x (3 * (n + t) + k) = decide ((f e.1).val ≠ k ∧ (f e.2).val ≠ k) := by
      simp only [x, show (3 * (n + t) + k) / 3 = n + t by omega,
        show (3 * (n + t) + k) % 3 = k by omega, show ¬ n + t < n by omega, ite_false,
        Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, he, Option.getD_some]
    refine ⟨x, fun c hc => ?_⟩
    rcases mem_rows.mp hc with ⟨v, h, rfl⟩ | ⟨t, e, h, k, hk, rfl⟩
    · have hs : ∀ s : Fin 3, (decide (s.val = 0)).toNat + (decide (s.val = 1)).toNat +
          (decide (s.val = 2)).toNat = 1 := by decide
      have h₀ : x (3 * v) = _ := hv v 0 h (by omega)
      simpa only [Row.ExactlyOne, h₀, hv v 1 h (by omega), hv v 2 h (by omega)] using hs (f v)
    · have hm := List.mem_of_getElem? h
      have hs : ∀ s t k : Fin 3, s ≠ t → (decide (s.val = k.val)).toNat +
          (decide (t.val = k.val)).toNat +
            (decide (s.val ≠ k.val ∧ t.val ≠ k.val)).toNat = 1 := by decide
      simpa only [Row.ExactlyOne, hv _ k (hb e hm).1 hk, hv _ k (hb e hm).2.1 hk, he t k e h hk]
        using hs _ _ ⟨k, hk⟩ (hf e hm)

end Graph

/-! ### The board as a program on lists -/

-- The board of the matrix with rows `cs` and columns `J = [0, 1, ..., n - 1]`.
private def program (J : List ℕ) (cs : List Row) : MagnetsInstance :=
  (3 * J.length, 2 * cs.length,
    cs.zipIdx.flatMap fun p => J.flatMap fun j => block (p.1.entry j) p.2 j,
    cs.flatMap fun c => rowClue (J.flatMap fun j => if c.entry j then [] else [j]).length,
    J.flatMap fun j =>
      colClue cs.length (cs.flatMap fun c => if c.entry j then [] else [c]).length)

private theorem length_flatMap_ite {β : Type} (p : ℕ → Bool) (g : ℕ → β) (n : ℕ) :
    ((List.range n).flatMap fun j => if p j then [] else [g j]).length =
      Nat.count (fun j => p j = false) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Nat.count_succ]
    cases h : p n <;> simp [h]

private theorem program_eq (n : ℕ) (cs : List Row) :
    program (List.range n) cs = board cs.length n fun i j => (cs.getD i (0, 0, 0)).entry j := by
  have hz : cs.zipIdx = (List.range cs.length).map fun i => (cs.getD i (0, 0, 0), i) :=
    List.ext_getElem (by simp) fun i h _ => by
      rw [List.length_zipIdx] at h
      simp [h]
  have hc {β : Type} (f : Row → List β) : cs.flatMap f =
      (List.range cs.length).flatMap fun i => f (cs.getD i (0, 0, 0)) := by
    conv_lhs => rw [← List.zipIdx_map_fst 0 cs, hz, List.map_map, List.flatMap_map]
    rfl
  simp only [program, board, List.length_range, hz, List.flatMap_map, hc, length_flatMap_ite]

private theorem magnetsDec_program {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    magnetsDec (bitEncode (program (List.range (3 * (n + es.length))) (rows n es))) = true ↔
      ∃ f, ColProper f es := by
  simp only [magnetsDec, bitDecode_bitEncode, decide_eq_true_eq, program_eq, wellFormed_board,
    true_and, feasible_board, ← exists_exactlyOne_iff hb]
  refine exists_congr fun x => ⟨fun h c hc => ?_, fun h i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact (count_entry (rows_spec hb hc) x).mp (by simpa [hi] using h i hi)
  · have hc := List.getElem_mem hi
    simpa [hi] using (count_entry (rows_spec hb hc) x).mpr (h _ hc)

/-! ### Polynomial time -/

open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul const singleton cons length listMap
  listFlatMap listFlatMapIdx)

private theorem polyEntry : PolyRaw (fun q : Row × ℕ => q.1.entry q.2) := by
  have h {f : Row × ℕ → ℕ} (hf : PolyRaw f) : PolyRaw fun q => decide (f q = q.2) :=
    (pair hf snd).comp PolyRaw.natEq
  exact PolyRaw.boolOp or (h (fst.comp fst))
    (PolyRaw.boolOp or (h (fst.comp snd_fst)) (h (fst.comp snd_snd)))

private theorem polyBlock : PolyRaw (fun q : Bool × ℕ × ℕ => block q.1 q.2.1 q.2.2) := by
  have r : PolyRaw (fun q : Bool × ℕ × ℕ => 2 * q.2.1) := natMul (const 2) snd_fst
  have c : PolyRaw (fun q : Bool × ℕ × ℕ => 3 * q.2.2) := natMul (const 3) snd_snd
  have r₁ := natAdd r (const 1)
  have c₁ := natAdd c (const 1)
  have c₂ := natAdd c (const 2)
  exact PolyRaw.ite fst
    (cons (pair (pair r c) (pair r₁ c)) (cons (pair (pair r c₁) (pair r c₂))
      (singleton (pair (pair r₁ c₁) (pair r₁ c₂)))))
    (cons (pair (pair r c) (pair r c₁)) (cons (pair (pair r₁ c) (pair r₁ c₁))
      (singleton (pair (pair r c₂) (pair r₁ c₂)))))

private theorem polyRowClue : PolyRaw rowClue := by
  have h₁ : PolyRaw (fun z => z + 1) := natAdd PolyRaw.id (const 1)
  have h₂ : PolyRaw (fun z => z + 2) := natAdd PolyRaw.id (const 2)
  exact cons (pair h₁ h₂) (singleton (pair h₂ h₁))

private theorem polyColClue : PolyRaw (fun q : ℕ × ℕ => colClue q.1 q.2) :=
  cons (pair fst fst) (cons (pair snd snd) (const _))

private theorem polyProgram : PolyRaw (fun q : List ℕ × List Row => program q.1 q.2) := by
  have hD : PolyRaw (fun q : List ℕ × List Row =>
      q.2.zipIdx.flatMap fun p => q.1.flatMap fun j => block (p.1.entry j) p.2 j) := by
    refine listFlatMapIdx (f := fun (q : List ℕ × List Row) (p : Row × ℕ) =>
      q.1.flatMap fun j => block (p.1.entry j) p.2 j) snd ?_
    refine listFlatMap (f := fun (s : (List ℕ × List Row) × Row × ℕ) (j : ℕ) =>
      block (s.2.1.entry j) s.2.2 j) (fst.comp fst) ?_
    exact (pair ((pair (fst.comp snd_fst) snd).comp polyEntry)
      (pair (fst.comp snd_snd) snd)).comp polyBlock
  have hR : PolyRaw (fun q : List ℕ × List Row => q.2.flatMap fun c =>
      rowClue (q.1.flatMap fun j => if c.entry j then [] else [j]).length) := by
    refine listFlatMap (f := fun (q : List ℕ × List Row) (c : Row) =>
      rowClue (q.1.flatMap fun j => if c.entry j then [] else [j]).length) snd ?_
    refine (PolyRaw.comp ?_ length).comp polyRowClue
    exact listFlatMap (f := fun (s : (List ℕ × List Row) × Row) (j : ℕ) =>
      if s.2.entry j then [] else [j]) (fst.comp fst)
        (PolyRaw.ite ((pair (fst.comp snd) snd).comp polyEntry) PolyRaw.nil (singleton snd))
  have hC : PolyRaw (fun q : List ℕ × List Row => q.1.flatMap fun j =>
      colClue q.2.length (q.2.flatMap fun c => if c.entry j then [] else [c]).length) := by
    refine listFlatMap (f := fun (q : List ℕ × List Row) (j : ℕ) =>
      colClue q.2.length (q.2.flatMap fun c => if c.entry j then [] else [c]).length) fst ?_
    refine (pair ((fst.comp snd).comp length) (PolyRaw.comp ?_ length)).comp polyColClue
    exact listFlatMap (f := fun (s : (List ℕ × List Row) × ℕ) (c : Row) =>
      if c.entry s.2 then [] else [c]) (fst.comp snd)
        (PolyRaw.ite ((pair snd (fst.comp snd)).comp polyEntry) PolyRaw.nil (singleton snd))
  exact pair (natMul (const 3) (fst.comp length)) (pair (natMul (const 2) (snd.comp length))
    (pair hD (pair hR hC)))

-- A bit string, whose length is the number of vertices used, and a graph instance.
private abbrev Input := List Bool × GraphColoring.GraphColoringInstance

private theorem polyRows : PolyRaw (fun q : Input => rows q.1.length q.2.2.1) := by
  have hv : PolyRaw (fun q : Input =>
      (List.range q.1.length).map fun v => ((3 * v, 3 * v + 1, 3 * v + 2) : Row)) := by
    have h : PolyRaw (fun s : Input × ℕ => 3 * s.2) := natMul (const 3) snd
    exact listMap (f := fun _ v => ((3 * v, 3 * v + 1, 3 * v + 2) : Row))
      (fst.comp PolyRaw.rangeLength) (pair h (pair (natAdd h (const 1)) (natAdd h (const 2))))
  refine hv.append (listFlatMapIdx (f := fun (q : Input) (p : (ℕ × ℕ) × ℕ) =>
    (List.range 3).map fun k => ((3 * p.1.1 + k, 3 * p.1.2 + k, 3 * (q.1.length + p.2) + k) :
      Row)) (snd.comp snd_fst) ?_)
  refine listMap (f := fun (s : Input × (ℕ × ℕ) × ℕ) (k : ℕ) =>
    ((3 * s.2.1.1 + k, 3 * s.2.1.2 + k, 3 * (s.1.1.length + s.2.2) + k) : Row))
      (const (List.range 3)) ?_
  have he : PolyRaw (fun u : (Input × (ℕ × ℕ) × ℕ) × ℕ => u.1.2.1) := fst.comp snd_fst
  have hn : PolyRaw (fun u : (Input × (ℕ × ℕ) × ℕ) × ℕ => u.1.1.1.length) :=
    ((fst.comp fst).comp fst).comp length
  exact pair (natAdd (natMul (const 3) (he.comp fst)) snd)
    (pair (natAdd (natMul (const 3) (he.comp snd)) snd)
      (natAdd (natMul (const 3) (natAdd hn (fst.comp snd_snd))) snd))

private theorem polyColumns : PolyRaw (fun q : Input =>
    List.range (3 * (q.1.length + q.2.2.1.length))) := by
  refine PolyRaw.range (natMul (const 3) (natAdd (fst.comp length) ((snd.comp snd_fst).comp
    length))) (Polynomial.C 3 * Polynomial.X) fun q => ?_
  have h₁ := PolyRaw.length_le_encode_list q.1
  have h₂ := PolyRaw.length_le_encode_list q.2.2.1
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, PolyRaw.encode_prod,
    List.length_append, length_delimit]
  omega

/-! ### The reduction -/

open GraphColoring.Hardness GraphColoring.Transducer
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack)

-- The encoding of a 3-COLOR instance is unary, so its length bounds the vertices of the graph
-- that `convF` returns.
private theorem length_encodeE (n : ℕ) {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 ≠ e.2) :
    n + 3 * es.length ≤ (encodeE n es).length := by
  rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
  induction es with
  | nil => simp
  | cons e es ih =>
    have h := hb e List.mem_cons_self
    have := ih fun e he => hb e (List.mem_cons_of_mem _ he)
    simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil] at this ⊢
    omega

/-- **SAT reduces to MAGNETS.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Kölker (2012), Theorem 1 (membership: a solution is a
certificate; hardness: a reduction from monotone 1-in-3 satisfiability). -/
public theorem satDec_polyManyOneRed_magnets :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec magnetsDec := by
  obtain ⟨F, hF, henc⟩ := (pair polyColumns polyRows).comp polyProgram
  refine ⟨F ∘ (fun y => delimit (bitEncode y) ++ convF y) ∘ reduceCol,
    (isPolyTime_reduceCol.comp (polyPack polyEncode isPolyTime_convF)).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw := (wellFormed_target hb').2
  have hn := length_encodeE n fun e he => (hb e he).2.2
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    ← PolyRaw.encode_pair, henc, Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hb',
    ← colorable_target_iff hb]
  refine (colorable_iff_exists_colProper fun e he => ⟨(hw e he).1, (hw e he).2.1,
    (hw e he).2.2.1⟩).trans (magnetsDec_program fun e he => ?_).symm
  exact ⟨(hw e he).1.trans_le hn, (hw e he).2.1.trans_le hn, (hw e he).2.2.1⟩

end MetaMathlibExt.Complexity.NPComplete.Magnets
