/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Slots

/-!
# Rectangular arrays of clauses

Each row begins with both rails on. Appending a slot preserves the option to pass, and
creates an option to finish the clause if that literal holds. Requiring a zero boundary
forces every row to spend its pair. The top and bottom connections allow one free truth
value in each column, shared by all the rows.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Grid

@[expose] public section

/-- Optional signs at clause and variable indices. -/
abbrev Signs := ℕ → ℕ → Option Bool

/-- Some assignment matches an occupied slot in each of the first `m` rows using the
first `n` columns. -/
def Satisfied (m n : ℕ) (s : Signs) : Prop :=
  ∃ t : ℕ → Bool, ∀ i < m, ∃ j < n, s i j = some (t j)

/-- Prefix a horizontal sequence of `n` panels with `a`. -/
def row (a : Panel) (f : ℕ → Panel) : ℕ → Panel
  | 0 => a
  | n + 1 => (row a f n).right (f n)

/-- A row of slots prefixed by the two pins. -/
def clause (n : ℕ) (s : ℕ → Option Bool) := row start (fun j => slot (s j)) n

/-- The top or bottom row of paired-strand connections. -/
def border (n : ℕ) (b : Bool) := row pad (fun _ => tie b) n

/-- The top border followed by the first `m` clause rows. -/
def rows (n : ℕ) (s : Signs) : ℕ → Panel
  | 0 => border n true
  | m + 1 => (rows n s m).below (clause n (s m))

/-- Closed panel with `m` rows and `n` columns of literals. -/
def formula (m n : ℕ) (s : Signs) := (rows n s m).below (border n false)

/-- Width of a panel for `n` variable columns. -/
def width (n : ℕ) := 6 + 120 * n

/-- Height of the top border and `m` rows of slots. -/
def depth (m : ℕ) := 6 + 96 * m

end

private theorem row_size {a : Panel} {f : ℕ → Panel} (hw : a.w = 6) (ha : a.Staggered)
    (hf : ∀ j, (f j).w = 120 ∧ (f j).h = a.h ∧ (f j).Staggered) (n : ℕ) :
    (row a f n).w = width n ∧ (row a f n).h = a.h ∧ (row a f n).Staggered := by
  induction n with
  | zero => exact ⟨hw, rfl, ha⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    obtain ⟨h₄, h₅, h₆⟩ := hf n
    refine ⟨?_, h₂, h₃.right h₆ (h₂.trans h₅.symm) (by rw [h₁, width]; omega)⟩
    simp only [row, Panel.right, h₁, h₄, width, Nat.mul_succ, add_assoc]

variable (n m : ℕ) (s : Signs)

private theorem clause_size (n : ℕ) (f : ℕ → Option Bool) :
    (clause n f).w = width n ∧ (clause n f).h = 96 ∧ (clause n f).Staggered := by
  obtain ⟨a, b, c⟩ := start_size
  obtain ⟨x, y, z⟩ := row_size (f := fun j => slot (f j)) a c
    (fun j => by rw [b]; exact slot_size _) n
  exact ⟨x, y.trans b, z⟩

private theorem border_size (n : ℕ) (b : Bool) :
    (border n b).w = width n ∧ (border n b).h = 6 ∧ (border n b).Staggered := by
  obtain ⟨h₁, h₂, h₃⟩ := pad_size
  obtain ⟨x, y, z⟩ := row_size (f := fun _ => tie b) h₁ h₃
    (fun _ => by rw [h₂]; exact tie_size _) n
  exact ⟨x, y.trans h₂, z⟩

private theorem rows_size : (rows n s m).w = width n ∧ (rows n s m).h = depth m ∧
    (rows n s m).Staggered := by
  induction m with
  | zero => exact border_size n true
  | succ m ih =>
    obtain ⟨x, y, z⟩ := ih
    obtain ⟨a, b, c⟩ := clause_size n (s m)
    refine ⟨x, ?_, z.below c (x.trans a.symm) (by rw [y, depth]; omega)⟩
    change (rows n s m).h + (clause n (s m)).h = _
    rw [y, b, depth, depth, Nat.mul_succ, add_assoc]

/-- Dimensions and staggering of the panel, including the pins and the two borders. -/
public theorem formula_size : (formula m n s).w = width n ∧ (formula m n s).h = depth m + 6 ∧
    (formula m n s).Staggered := by
  obtain ⟨hw, hh, hs⟩ := rows_size n m s
  obtain ⟨hw', hh', hs'⟩ := border_size n false
  exact ⟨hw, congrArg₂ (· + ·) hh hh', hs.below hs' (hw.trans hw'.symm)
    (by rw [hh, depth]; omega)⟩

private def line (t : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => join (width n) (line t n) (strands (t n))

private theorem line_lt (t : ℕ → Bool) (n : ℕ) : line t n < 2 ^ width n := by
  induction n with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    have hb : strands (t n) + 1 ≤ 2 ^ 120 := by cases t n <;> decide +kernel
    have ht := Nat.mul_le_mul_left (2 ^ width n) hb
    rw [Nat.mul_succ] at ht
    rw [line, join, show width (n + 1) = width n + 120 by unfold width; omega, Nat.pow_add]
    omega

private theorem line_congr {t u : ℕ → Bool} {n : ℕ} (h : ∀ i < n, t i = u i) :
    line t n = line u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [line, line, ih (fun i hi => h _ (by omega)), h n (by omega)]

private theorem top (n : ℕ) (p : Profile) : (border n true).Admits p ↔
    ∃ t, p = ⟨0, 0, 0, line t n⟩ := by
  induction n generalizing p with
  | zero => simp [border, row, pad_iff, line]
  | succ n ih =>
    change ((border n true).right (tie true)).Admits p ↔ _
    obtain ⟨hw, hh, _⟩ := border_size n true
    rw [Panel.admits_right (hh.trans (tie_size true).2.1.symm), hw]
    constructor
    · rintro ⟨a, b, ha, hb, _, rfl⟩
      obtain ⟨t, rfl⟩ := (ih a).mp ha
      obtain ⟨c, rfl⟩ := (tie_top b).mp hb
      let u (i : ℕ) := if i = n then c else t i
      have eq : line u n = line t n := line_congr fun i hi => ite_eq_right (by omega)
      refine ⟨u, ?_⟩
      rw [line, eq, show u n = c by simp [u]]
      simp [Profile.right, join]
    · rintro ⟨t, rfl⟩
      exact ⟨_, _, (ih _).mpr ⟨t, rfl⟩, (tie_top _).mpr ⟨t n, rfl⟩, rfl, by
        simp [Profile.right, line, join]⟩

private theorem bottom (n : ℕ) (t : ℕ → Bool) :
    (border n false).Admits ⟨0, line t n, 0, 0⟩ := by
  induction n with
  | zero => exact (pad_iff _).mpr rfl
  | succ n ih =>
    change ((border n false).right (tie false)).Admits _
    obtain ⟨hw, hh, _⟩ := border_size n false
    rw [Panel.admits_right (hh.trans (tie_size false).2.1.symm), hw]
    exact ⟨_, _, ih, (tie_bottom _).mpr ⟨t n, rfl⟩, rfl, by simp [Profile.right, line, join]⟩

private theorem clause_iff (n : ℕ) (f : ℕ → Option Bool) (t : ℕ → Bool) (r d : ℕ) :
    (clause n f).Admits ⟨0, line t n, r, d⟩ ↔ d = line t n ∧
      (r = rails true ∨ r = 0 ∧ ∃ j < n, f j = some (t j)) := by
  induction n generalizing r d with
  | zero => simp [clause, row, start_iff, line, and_comm]
  | succ n ih =>
    change ((clause n f).right (slot (f n))).Admits _ ↔ _
    obtain ⟨hw, hh, _⟩ := clause_size n f
    rw [Panel.admits_right (hh.trans (slot_size (f n)).2.1.symm), hw, line]
    constructor
    · rintro ⟨⟨l₁, u₁, r₁, d₁⟩, ⟨l₂, u₂, r₂, d₂⟩, h₁, h₂, he, hp⟩
      obtain ⟨rfl, hu, rfl, rfl⟩ := Profile.mk.inj hp
      have hlt := h₁.bounds.2.1
      rw [hw] at hlt
      obtain ⟨rfl, rfl⟩ := (join_inj hlt (line_lt t n)).mp hu
      change r₁ = l₂ at he
      subst l₂
      obtain ⟨rfl, h | ⟨h, j, hj, he'⟩⟩ := (ih _ _).mp h₁
      · subst r₁
        obtain ⟨rfl, h | ⟨_, hm, hr⟩⟩ := (slot_iff _ true _ _ _).mp h₂
        · exact ⟨rfl, .inl h⟩
        · exact ⟨rfl, .inr ⟨hr, n, by omega, hm⟩⟩
      · subst r₁
        obtain ⟨rfl, hr | ⟨hc, _⟩⟩ := (slot_iff _ false _ _ _).mp h₂
        · exact ⟨rfl, .inr ⟨hr, j, by omega, he'⟩⟩
        · cases hc
    · have extend (a : Bool) (h₁ : a = true ∨ (a = false ∧ ∃ j < n, f j = some (t j)))
          (h₂ : r = rails a ∨ a = true ∧ f n = some (t n) ∧ r = 0)
          (hd : d = join (width n) (line t n) (strands (t n))) :
          ∃ x y, (clause n f).Admits x ∧ (slot (f n)).Admits y ∧ x.r = y.l ∧
            Profile.right (width n) x y = ⟨0, join (width n) (line t n) (strands (t n)), r, d⟩ := by
        have hl : rails a = rails true ∨ rails a = 0 ∧ ∃ j < n, f j = some (t j) := by
          rcases h₁ with rfl | ⟨rfl, h⟩
          · exact .inl rfl
          · exact .inr ⟨rfl, h⟩
        subst d
        exact ⟨_, _, (ih _ _).mpr ⟨rfl, hl⟩, (slot_iff _ a _ _ _).mpr ⟨rfl, h₂⟩, rfl, rfl⟩
      rintro ⟨hd, h | ⟨hr, j, hj, he⟩⟩
      · exact extend true (.inl rfl) (.inl h) hd
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact extend false (.inr ⟨rfl, j, h, he⟩) (.inl hr) hd
        · exact extend true (.inl rfl) (.inr ⟨rfl, he, hr⟩) hd

private theorem split_zero {i a b : ℕ} : join i a b = 0 ↔ a = 0 ∧ b = 0 := by
  simp [join]

private theorem rows_iff (m : ℕ) (n : ℕ) (s : Signs) (d : ℕ) :
    (rows n s m).Admits ⟨0, 0, 0, d⟩ ↔
      ∃ t, d = line t n ∧ ∀ i < m, ∃ j < n, s i j = some (t j) := by
  have ne : (0 : ℕ) ≠ rails true := by decide +kernel
  induction m generalizing d with
  | zero => simp [rows, top]
  | succ m ih =>
    rw [rows, Panel.admits_below ((rows_size n m s).1.trans (clause_size n (s m)).1.symm)]
    constructor
    · rintro ⟨⟨l₁, u₁, r₁, d₁⟩, ⟨l₂, u₂, r₂, d₂⟩, h₁, h₂, he, hp⟩
      obtain ⟨hl, rfl, hr, rfl⟩ := Profile.mk.inj hp
      obtain ⟨rfl, rfl⟩ := split_zero.mp hl
      obtain ⟨rfl, rfl⟩ := split_zero.mp hr
      change d₁ = u₂ at he
      subst u₂
      obtain ⟨t, rfl, ht⟩ := (ih _).mp h₁
      obtain ⟨hd, h⟩ := (clause_iff n (s m) t 0 _).mp h₂
      refine ⟨t, hd, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact ht _ h'
      · exact (h.resolve_left ne).2
    · rintro ⟨t, rfl, h⟩
      refine ⟨_, _, (ih _).mpr ⟨t, rfl, fun i hi => h i (by omega)⟩,
        (clause_iff n (s m) t 0 _).mpr ⟨rfl, .inr ⟨rfl, h m (by omega)⟩⟩, rfl, ?_⟩
      simp [Profile.below, join]

/-- A closed panel has a zero outer boundary exactly for satisfiable arrays of signs,
including zero rows or columns. -/
public theorem formula_iff (m n : ℕ) (s : Signs) :
    (formula m n s).Admits ⟨0, 0, 0, 0⟩ ↔ Satisfied m n s := by
  rw [formula, Panel.admits_below ((rows_size n m s).1.trans (border_size n false).1.symm)]
  constructor
  · rintro ⟨⟨l, u, r, d⟩, b, h, _, _, he⟩
    obtain ⟨hl, rfl, hr, _⟩ := Profile.mk.inj he
    obtain ⟨rfl, _⟩ := split_zero.mp hl
    obtain ⟨rfl, _⟩ := split_zero.mp hr
    obtain ⟨t, _, ht⟩ := (rows_iff m n s d).mp h
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨_, _, (rows_iff m n s _).mpr ⟨t, rfl, ht⟩, bottom n t, rfl, ?_⟩
    simp [Profile.below, join]

private theorem row_site {a : Panel} {f : ℕ → Panel} (hw : a.w = 6)
    (hf : ∀ i, (f i).w = 120) (n x y : ℕ) (hx : x < width n) :
    (row a f n).site x y = if x < 6 then a.site x y else
      (f ((x - 6) / 120)).site ((x - 6) % 120) y := by
  have size (k) : (row a f k).w = width k := by
    induction k with
    | zero => exact hw
    | succ k ih => simp only [row, Panel.right, ih, hf, width, Nat.mul_succ, add_assoc]
  unfold width at hx
  induction n with
  | zero => rw [row, ite_eq_left (by omega)]
  | succ n ih =>
    simp only [row, Panel.right, size, width]
    split
    · exact ih (by omega)
    · rw [ite_eq_right (by omega), show (x - 6) / 120 = n by omega,
        show (x - 6) % 120 = x - (6 + 120 * n) by omega]

private theorem rows_site (n : ℕ) (s : Signs) (m x y : ℕ) (hy : y < depth m) :
    (rows n s m).site x y = if y < 6 then (border n true).site x y else
      (clause n (s ((y - 6) / 96))).site x ((y - 6) % 96) := by
  induction m with
  | zero => rw [rows, ite_eq_left (by unfold depth at hy; omega)]
  | succ m ih =>
    simp only [rows, Panel.below, Panel.swap, Panel.right, (rows_size n m s).2.1]
    split
    · next h => exact ih h
    · next h =>
      unfold depth at h hy ⊢
      rw [ite_eq_right (by omega), show (y - 6) / 96 = m by omega,
        show (y - 6) % 96 = y - (6 + 96 * m) by omega]

/-- For any column in the panel width, including when querying beyond the bottom, the
site function uses border status, an offset, and at most one sign at quotient indices. -/
public theorem formula_site (m n : ℕ) (s : Signs) (x y : ℕ) (hx : x < width n) :
    (formula m n s).site x y =
      if y < 6 then
        if x < 6 then pad.site x y else (tie true).site ((x - 6) % 120) y
      else if y < depth m then
        if x < 6 then start.site x ((y - 6) % 96)
        else (slot (s ((y - 6) / 96) ((x - 6) / 120))).site ((x - 6) % 120) ((y - 6) % 96)
      else if x < 6 then pad.site x (y - depth m)
      else (tie false).site ((x - 6) % 120) (y - depth m) := by
  have h₁ (b y) := row_site pad_size.1 (f := fun _ => tie b) (fun _ => (tie_size b).1) n x y hx
  have h₂ (f : ℕ → Option Bool) (y) := row_site start_size.1 (f := fun i => slot (f i))
    (fun _ => (slot_size _).1) n x y hx
  simp only [formula, Panel.below, Panel.swap, Panel.right, (rows_size n m s).2.1]
  by_cases h : y < depth m
  · rw [ite_eq_left h, rows_site n s m x y h]
    simp only [border, clause, h₁, h₂, ite_eq_left h]
  · have h' : ¬y < 6 := by unfold depth at h; omega
    rw [ite_eq_right h, ite_eq_right h', ite_eq_right h]
    exact h₁ _ _

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Grid
