/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.List.Dedup
import Mathlib.Order.SuccPred.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to CLICKOMANIA (SAMEGAME)

INSTANCE: a rectangular board initially full of square blocks, each colored one of finitely many
colors. QUESTION: is the puzzle solvable, i.e., can all blocks be removed by moves, where a move
selects (clicks) any group of size at least two (a group is a maximal connected monochromatic
polyomino), the blocks of the group disappear, any blocks stacked above them fall straight down as
far as they can, and every column that becomes empty of blocks is removed, bringing its two sides
closer to each other?

These are the rules of Biedl et al., Section 1. The definitions are in
`CSLibExt.Complexity.NPComplete.ClickomaniaDefs`. `satDec_polyManyOneRed_clickomania` reduces SAT
to the decision problem `clickomaniaDec` in polynomial time, through EXACT COVER BY 3-SETS. The
reduction is derived here.

Source:
T. C. Biedl, E. D. Demaine, M. L. Demaine, R. Fleischer, L. Jacobsen and J. I. Munro, "The
complexity of Clickomania", in R. J. Nowakowski (ed.), *More Games of No Chance*, MSRI
Publications 42, Cambridge University Press (2002), 389-404, doi:10.1017/9781316135167.029,
arXiv:cs/0107031.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.Clickomania

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible)

/-! ### Groups -/

private theorem inGroup_symm {B : Board} {p q : ℕ × ℕ} (h : InGroup B p q) : InGroup B q p :=
  have : Std.Symm (SameColorAdj B) := ⟨fun _ _ ⟨h₁, h₂, h₃⟩ => ⟨h₂ ▸ h₁, h₂.symm, by omega⟩⟩
  Std.Symm.symm (r := Relation.ReflTransGen (SameColorAdj B)) _ _ h

private theorem colorAt_eq_of_inGroup {B : Board} {p q : ℕ × ℕ} (h : InGroup B p q) :
    colorAt B q = colorAt B p := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [← h.2.1, ih]

private theorem inGroup_of_path {B : Board} {x a b : ℕ} (f : ℕ → ℕ × ℕ)
    (hf : ∀ i, (f i).1 = (f (i + 1)).1 ∧ (f i).2 + 1 = (f (i + 1)).2 ∨
      (f i).2 = (f (i + 1)).2 ∧ (f i).1 + 1 = (f (i + 1)).1) (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i ≤ b → colorAt B (f i) = some x) : InGroup B (f a) (f b) := by
  refine (reflTransGen_of_succ_of_le (fun i j => SameColorAdj B (f i) (f j))
    (fun i hi => ?_) hab).lift f fun _ _ => id
  obtain ⟨h₁, h₂⟩ := Set.mem_Ico.1 hi
  have hi' := h i h₁ h₂.le
  have := hf i
  rw [Order.succ_eq_add_one]
  exact ⟨by simp [hi'], hi'.trans (h (i + 1) (by omega) h₂).symm, by omega⟩

private theorem fst_lt_of_colorAt {B : Board} {p : ℕ × ℕ} {x : ℕ} (h : colorAt B p = some x) :
    p.1 < B.length := by
  by_contra hc
  simp [colorAt, List.getElem?_eq_none (not_lt.1 hc)] at h

private theorem colorAt_eq {B : Board} {c : ℕ} (hc : c < B.length) (r : ℕ) :
    colorAt B (c, r) = B[c][r]? := by
  simp [colorAt, hc]

/-! ### Boards with some colors removed -/

-- The board left when only the blocks of the colors `x` with `S x` remain.
private def keep (S : ℕ → Bool) (B : Board) : Board :=
  (B.map (List.filter S)).filter fun col => !col.isEmpty

-- The colors in `S` other than `x`.
private def del (S : ℕ → Bool) (x : ℕ) : ℕ → Bool := fun y => S y && y != x

private theorem mem_keep {S : ℕ → Bool} {B : Board} {col : List ℕ} :
    col ∈ keep S B ↔ (∃ c ∈ B, c.filter S = col) ∧ col ≠ [] := by
  simp [keep]

private theorem keep_cons (S : ℕ → Bool) (col : List ℕ) (B : Board) :
    keep S (col :: B) = if col.filter S = [] then keep S B else col.filter S :: keep S B := by
  by_cases h : col.filter S = [] <;> simp [keep, h]

private theorem keep_keep (S : ℕ → Bool) (x : ℕ) (B : Board) :
    keep (· != x) (keep S B) = keep (del S x) B := by
  have hf (col : List ℕ) : (col.filter S).filter (· != x) = col.filter (del S x) := by
    rw [List.filter_filter]
    exact List.filter_congr fun y _ => Bool.and_comm _ _
  induction B with
  | nil => rfl
  | cons col B ih =>
    rw [keep_cons, keep_cons, ← hf]
    by_cases h : col.filter S = []
    · simp [h, ih]
    · rw [ite_eq_right h, keep_cons, ih]

private theorem mem_of_colorAt_keep {S : ℕ → Bool} {B : Board} {p : ℕ × ℕ} {x : ℕ}
    (h : colorAt (keep S B) p = some x) : S x ∧ ∃ col ∈ B, x ∈ col := by
  obtain ⟨c, r⟩ := p
  have hc := fst_lt_of_colorAt h
  rw [colorAt_eq hc] at h
  obtain ⟨⟨col, hcol, he⟩, -⟩ := mem_keep.1 (List.getElem_mem hc)
  have hx := List.mem_filter.1 (he ▸ List.mem_of_getElem? h)
  exact ⟨hx.2, col, hcol, hx.1⟩

open Classical in
-- Clicking a block whose group contains every block of its color removes that color.
private theorem click_eq {B : Board} {p : ℕ × ℕ} {x : ℕ} (hp : colorAt B p = some x)
    (h : ∀ q, colorAt B q = some x → InGroup B p q) : click B p = keep (· != x) B := by
  have hcol (c : ℕ) : ((List.range (B.getD c []).length).filter fun r =>
      decide (¬ InGroup B p (c, r))).map (fun r => (B.getD c []).getD r 0) =
        (B.getD c []).filter (· != x) := by
    have hl : (List.range (B.getD c []).length).map (fun r => (B.getD c []).getD r 0) =
        B.getD c [] := List.ext_getElem (by simp) fun i _ h₂ => by
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h₂]
    conv_rhs => rw [← hl, List.filter_map]
    congr 1
    refine List.filter_congr fun r hr => ?_
    rw [List.mem_range] at hr
    have hr' : colorAt B (c, r) = some ((B.getD c []).getD r 0) := by
      simp only [colorAt, List.getElem?_eq_getElem hr, List.getD_eq_getElem _ _ hr]
    have : InGroup B p (c, r) ↔ (B.getD c []).getD r 0 = x := by
      rw [← Option.some_inj, ← hr']
      exact ⟨fun hg => (colorAt_eq_of_inGroup hg).trans hp, h _⟩
    simp only [this, Function.comp_apply, decide_not, bne, beq_eq_decide]
  unfold click keep
  congr 1
  refine List.ext_getElem (by simp) fun c _ h₂ => ?_
  have hc : c < B.length := by simpa using h₂
  simp only [List.getElem_map, List.getElem_range, hcol, List.getD_eq_getElem _ _ hc]

/-! ### Colors whose blocks form one run in every column -/

-- In the column `col` the blocks of color `x` are those in the rows `h, …, h + m - 1`.
private def Run (x h m : ℕ) (col : List ℕ) : Prop := ∀ r, col[r]? = some x ↔ h ≤ r ∧ r < h + m

private theorem run_append {x m : ℕ} {s t : List ℕ} (hs : x ∉ s) (ht : x ∉ t) :
    Run x s.length m (s ++ (List.replicate m x ++ t)) := by
  intro r
  rcases lt_or_ge r s.length with h | h
  · rw [List.getElem?_append_left h]
    exact iff_of_false (fun h' => hs (List.mem_of_getElem? h')) (by omega)
  · rw [List.getElem?_append_right h]
    rcases lt_or_ge (r - s.length) m with h' | h'
    · rw [List.getElem?_append_left (by simpa using h'), List.getElem?_replicate_of_lt h']
      exact iff_of_true rfl (by omega)
    · rw [List.getElem?_append_right (by simpa using h')]
      exact iff_of_false (fun h' => ht (List.mem_of_getElem? h')) (by omega)

-- Every column has a run of at least two blocks of color `x`, and some row meets all of them.
private def Wide (B : Board) (x : ℕ) : Prop :=
  B ≠ [] ∧ ∃ l, ∀ col ∈ B, ∃ h m, Run x h m col ∧ h ≤ l ∧ l < h + m ∧ 2 ≤ m

private theorem Wide.inGroup {B : Board} {x : ℕ} {p q : ℕ × ℕ} (h : Wide B x)
    (hp : colorAt B p = some x) (hq : colorAt B q = some x) : InGroup B p q := by
  obtain ⟨-, l, h⟩ := h
  have hrow (c : ℕ) (hc : c < B.length) : colorAt B (c, l) = some x := by
    obtain ⟨a, m, hr, h₁, h₂, -⟩ := h _ (List.getElem_mem hc)
    rw [colorAt_eq hc, hr]
    exact ⟨h₁, h₂⟩
  have hcol {p : ℕ × ℕ} (hp : colorAt B p = some x) : InGroup B p (p.1, l) := by
    obtain ⟨c, r⟩ := p
    have hc : c < B.length := fst_lt_of_colorAt hp
    obtain ⟨a, m, hr, h₁, h₂, -⟩ := h _ (List.getElem_mem hc)
    rw [colorAt_eq hc, hr] at hp
    rcases le_total r l with hl | hl
    · exact inGroup_of_path (c, ·) (by simp) hl fun r' _ _ => by rw [colorAt_eq hc, hr]; omega
    · exact inGroup_symm (inGroup_of_path (c, ·) (by simp) hl fun r' _ _ => by
        rw [colorAt_eq hc, hr]; omega)
  have hp' := fst_lt_of_colorAt hp
  have hq' := fst_lt_of_colorAt hq
  refine (hcol hp).trans (.trans ?_ (inGroup_symm (hcol hq)))
  rcases le_total p.1 q.1 with hl | hl
  · exact inGroup_of_path (·, l) (by simp) hl fun c _ _ => hrow c (by omega)
  · exact inGroup_symm (inGroup_of_path (·, l) (by simp) hl fun c _ _ => hrow c (by omega))

private theorem Wide.click {B : Board} {x : ℕ} {p : ℕ × ℕ} (h : Wide B x)
    (hp : colorAt B p = some x) : click B p = keep (· != x) B :=
  click_eq hp fun _ => h.inGroup hp

private theorem Wide.move {B : Board} {x : ℕ} (h : Wide B x) : Move B (keep (· != x) B) := by
  have hc := List.length_pos_iff.2 h.1
  obtain ⟨-, l, hl⟩ := id h
  obtain ⟨a, m, hr, h₁, h₂, h₃⟩ := hl _ (List.getElem_mem hc)
  have ha : colorAt B (0, a) = some x := by rw [colorAt_eq hc, hr]; omega
  have ha' : colorAt B (0, a + 1) = some x := by rw [colorAt_eq hc, hr]; omega
  exact ⟨(0, a), by simp [ha], ⟨(0, a + 1), by simp, h.inGroup ha ha'⟩, (h.click ha).symm⟩

/-! ### Colors with one block in each of two consecutive columns -/

-- The blocks of color `x` are one in the row `a` of some column and one in the row `b` of the
-- next column.
private def Paired (B : Board) (x a b : ℕ) : Prop :=
  ∃ P Q L R, B = P ++ L :: R :: Q ∧ Run x a 1 L ∧ Run x b 1 R ∧ (∀ col ∈ P, x ∉ col) ∧
    ∀ col ∈ Q, x ∉ col

private theorem Paired.exists_colorAt {B : Board} {x a b : ℕ} (h : Paired B x a b) :
    ∃ c, ∀ q, colorAt B q = some x ↔ q = (c, a) ∨ q = (c + 1, b) := by
  obtain ⟨P, Q, L, R, rfl, hL, hR, hP, hQ⟩ := h
  refine ⟨P.length, fun ⟨c, r⟩ => ?_⟩
  have hnot {B : Board} (h : ∀ col ∈ B, x ∉ col) (c : ℕ) : colorAt B (c, r) ≠ some x := fun hx => by
    have hc := fst_lt_of_colorAt hx
    rw [colorAt_eq hc] at hx
    exact h _ (List.getElem_mem hc) (List.mem_of_getElem? hx)
  simp only [Prod.mk.injEq]
  rcases lt_or_ge c P.length with hc | hc
  · rw [colorAt, List.getD_append _ _ _ _ hc]
    exact iff_of_false (hnot hP c) (by omega)
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hc
    rw [colorAt, List.getD_append_right _ _ _ _ hc, Nat.add_sub_cancel_left]
    match c with
    | 0 => exact (hL r).trans (by omega)
    | 1 => exact (hR r).trans (by omega)
    | c + 2 => exact iff_of_false (hnot hQ c) (by omega)

-- The two blocks can be clicked only when they are side by side, and then both disappear.
private theorem Paired.click {B : Board} {x a b : ℕ} {p q : ℕ × ℕ} (h : Paired B x a b)
    (hp : colorAt B p = some x) (hqp : q ≠ p) (hg : InGroup B p q) :
    a = b ∧ click B p = keep (· != x) B := by
  obtain ⟨c, hc⟩ := h.exists_colorAt
  obtain h | ⟨p', hp', -⟩ := Relation.ReflTransGen.cases_head hg
  · exact absurd h.symm hqp
  have key : a = b ∧ ∀ q, colorAt B q = some x → q = p ∨ q = p' := by
    have hx : colorAt B p' = some x := hp'.2.1 ▸ hp
    have hadj := hp'.2.2
    simp only [hc] at hp hx ⊢
    rcases hp with rfl | rfl <;> rcases hx with rfl | rfl <;> dsimp only at hadj <;>
      first | omega | exact ⟨by omega, fun q hq => by tauto⟩
  refine ⟨key.1, click_eq hp fun q hq => ?_⟩
  rcases key.2 q hq with rfl | rfl
  · exact .refl
  · exact .single hp'

private theorem Paired.move {B : Board} {x a b : ℕ} (h : Paired B x a b) (hab : a = b) :
    Move B (keep (· != x) B) := by
  subst hab
  obtain ⟨c, hc⟩ := h.exists_colorAt
  have hp := (hc (c, a)).2 (.inl rfl)
  have hq := (hc (c + 1, a)).2 (.inr rfl)
  have hg : InGroup B (c, a) (c + 1, a) := .single ⟨by simp [hp], hp.trans hq.symm, by simp⟩
  have hne : (c + 1, a) ≠ (c, a) := by simp
  exact ⟨_, by simp [hp], ⟨_, hne, hg⟩, (h.click hp hne hg).2.symm⟩

private theorem paired_keep {P Q : Board} {l l' r r' : List ℕ} {S : ℕ → Bool} {x : ℕ} (hS : S x)
    (h : x ∉ l ∧ x ∉ l' ∧ x ∉ r ∧ x ∉ r') (hP : ∀ col ∈ P, x ∉ col) (hQ : ∀ col ∈ Q, x ∉ col) :
    Paired (keep S (P ++ (l ++ x :: l') :: (r ++ x :: r') :: Q)) x (l.filter S).length
      (r.filter S).length := by
  have hk {B : Board} (h : ∀ col ∈ B, x ∉ col) : ∀ col ∈ keep S B, x ∉ col := by
    intro col hcol
    obtain ⟨⟨c, hc, rfl⟩, -⟩ := mem_keep.1 hcol
    exact fun hx => h c hc (List.mem_filter.1 hx).1
  have hr {l l' : List ℕ} (hl : x ∉ l) (hl' : x ∉ l') :
      Run x (l.filter S).length 1 ((l ++ x :: l').filter S) := by
    have h := run_append (m := 1) (fun h => hl (List.mem_filter.1 h).1 : x ∉ l.filter S)
      (fun h => hl' (List.mem_filter.1 h).1 : x ∉ l'.filter S)
    simpa [List.filter_append, hS] using h
  refine ⟨keep S P, keep S Q, _, _, ?_, hr h.1 h.2.1, hr h.2.2.1 h.2.2.2, hk hP, hk hQ⟩
  simp [keep, List.filter_append, hS]

/-! ### The columns of the board -/

-- A run of color `i` with `w i` blocks for every `i < n`, from the bottom up.
private def runs (w : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i => List.replicate (w i) i

-- With `N` candidate sets, every run has at least `unit N` blocks.
private def unit (N : ℕ) : ℕ := 2 * (N + 2) * (N + 2)

-- A column of height `(N + 3) * unit N`: the runs of the colors `0, …, N` with the lengths `w`, the
-- single blocks `ts`, and a run of color `N + 1` above them.
private def column (N : ℕ) (w : ℕ → ℕ) (ts : List ℕ) : List ℕ :=
  runs w (N + 1) ++ (ts ++
    List.replicate ((N + 3) * unit N - ((runs w (N + 1)).length + ts.length)) (N + 1))

-- The runs have at least `unit N` blocks each, together with the single blocks they have fewer than
-- `unit N` blocks more than that, and no single block has the color of a run.
private def Fits (N : ℕ) (w : ℕ → ℕ) (ts : List ℕ) : Prop :=
  (∀ i < N + 1, unit N ≤ w i) ∧ (runs w (N + 1)).length + ts.length < (N + 2) * unit N ∧
    ∀ t ∈ ts, N + 1 < t

-- The colors below `n` that remain.
private def rest (n : ℕ) (S : ℕ → Bool) : List ℕ := (List.range n).filter S

section column

variable {w : ℕ → ℕ} {n N x M : ℕ} {S : ℕ → Bool} {ts : List ℕ}

private theorem lt_of_mem_runs (h : x ∈ runs w n) : x < n := by
  obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 h
  rw [List.eq_of_mem_replicate hx]
  exact List.mem_range.1 hi

private theorem mem_column (h : x ∈ column N w ts) : x ≤ N + 1 ∨ x ∈ ts := by
  simp only [column, List.mem_append] at h
  rcases h with h | h | h
  · exact .inl (lt_of_mem_runs h).le
  · exact .inr h
  · exact .inl (List.eq_of_mem_replicate h).le

private theorem length_filter_runs : ((runs w n).filter S).length = ((rest n S).map w).sum := by
  unfold runs rest
  induction List.range n with
  | nil => rfl
  | cons i l ih => cases hi : S i <;> simp [List.filter_append, hi, ih]

private theorem length_runs : (runs w n).length = ((List.range n).map w).sum := by
  simpa [rest] using length_filter_runs (w := w) (n := n) (S := fun _ => true)

private theorem length_column (h : Fits N w ts) :
    (column N w ts).length = (N + 3) * unit N := by
  have : (N + 3) * unit N = (N + 2) * unit N + unit N := by ring
  have := h.2.1
  simp only [column, List.length_append, List.length_replicate]
  omega

private theorem sum_add_le_of_sublist {l l' : List ℕ} (h : l.Sublist l') (hw : ∀ i ∈ l', M ≤ w i) :
    (l.map w).sum + M * l'.length ≤ M * l.length + (l'.map w).sum := by
  induction h with
  | slnil => simp
  | cons i _ ih =>
    have := ih fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have := hw i List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    omega
  | cons_cons i _ ih =>
    have := ih fun j hj => hw j (List.mem_cons_of_mem _ hj)
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    omega

-- Whichever colors remain, the run of a color `x ≤ N + 1` meets a row that depends only on the
-- number of colors below `x` that remain.
private theorem exists_run_column (h : Fits N w ts) (hx : x ≤ N + 1) (hS : S x) :
    ∃ a m, Run x a m ((column N w ts).filter S) ∧
      a ≤ unit N * (rest x S).length + (unit N - 1) ∧
      unit N * (rest x S).length + (unit N - 1) < a + m ∧ 2 ≤ m := by
  obtain ⟨hw, hs, hts⟩ := h
  have hM : 2 ≤ unit N := by unfold unit; nlinarith
  have hsub : (rest x S).Sublist (List.range (N + 1)) :=
    List.filter_sublist.trans (List.range_sublist.2 hx)
  have hw' : ∀ i ∈ List.range (N + 1), unit N ≤ w i := fun i hi => hw i (List.mem_range.1 hi)
  have h₁ : unit N * (rest x S).length ≤ ((runs w x).filter S).length := by
    have := List.length_nsmul_le_sum ((rest x S).map w) (unit N) fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hw' i (hsub.subset hi)
    simpa [length_filter_runs, Nat.mul_comm] using this
  have h₂ := sum_add_le_of_sublist hsub hw'
  rw [← length_runs, ← length_filter_runs, List.length_range] at h₂
  have h₃ : (N + 2) * unit N = unit N * (N + 1) + unit N := by ring
  obtain ⟨s, t, m, hc, hxs, hxt, hm, hl⟩ : ∃ s t m, column N w ts =
      s ++ (List.replicate m x ++ t) ∧ x ∉ s ∧ x ∉ t ∧ unit N ≤ m ∧
        ((runs w x).filter S).length ≤ (s.filter S).length ∧
        (s.filter S).length ≤ ((runs w x).filter S).length + ts.length := by
    rcases hx.eq_or_lt with rfl | hx
    · refine ⟨runs w (N + 1) ++ ts, [], (N + 3) * unit N - ((runs w (N + 1)).length + ts.length),
        by simp [column], fun h => ?_, by simp, ?_, ?_⟩
      · rcases List.mem_append.1 h with h | h
        · exact (lt_of_mem_runs h).false
        · exact (hts _ h).false
      · have : (N + 3) * unit N = (N + 2) * unit N + unit N := by ring
        omega
      · have := List.length_filter_le S ts
        simp only [List.filter_append, List.length_append]
        omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hx
      have hsplit : runs w (N + 1) = runs w x ++ (List.replicate (w x) x ++
          ((List.range d).map (x + 1 + ·)).flatMap fun i => List.replicate (w i) i) := by
        have : List.range (N + 1) = List.range x ++ x :: (List.range d).map (x + 1 + ·) := by
          rw [hd, Nat.add_assoc, List.range_add, List.range_succ_eq_map]
          simp [Nat.add_assoc, Nat.add_comm 1]
        simp only [runs, this, List.flatMap_append, List.flatMap_cons]
      unfold column
      generalize (N + 3) * unit N - ((runs w (N + 1)).length + ts.length) = m
      refine ⟨runs w x, _, w x, by rw [hsplit, List.append_assoc, List.append_assoc],
        fun h => (lt_of_mem_runs h).false, fun h => ?_, hw x hx, le_rfl, by omega⟩
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at h
      rcases h with ⟨_, ⟨i, -, rfl⟩, h⟩ | h | h
      · have := List.eq_of_mem_replicate h
        omega
      · have := hts _ h
        omega
      · have := List.eq_of_mem_replicate h
        omega
  refine ⟨(s.filter S).length, m, ?_, by omega, by omega, by omega⟩
  have h := run_append (m := m) (fun h => hxs (List.mem_filter.1 h).1 : x ∉ s.filter S)
    (fun h => hxt (List.mem_filter.1 h).1 : x ∉ t.filter S)
  simpa [hc, List.filter_append, List.filter_replicate, hS] using h

end column

/-! ### The board of an instance of EXACT COVER BY 3-SETS -/

-- The colors `0, …, C.length + 1` have a run in every column, and these runs are long enough to
-- stay side by side whatever is removed. Each element has two further colors, with one block each
-- in two consecutive columns, one above the other and in opposite orders.

-- The runs in the left column of the element `e`: the color `i < C.length` stands for the `i`-th
-- candidate set and has `C.length + 2` blocks more than the color `C.length`, and one more if the
-- set contains `e`.
private def leftW (C : List (List ℕ)) (e i : ℕ) : ℕ :=
  if i < C.length then unit C.length + (C.length + 2) + (C.getD i []).count e else unit C.length

-- The runs in the first column and in the right column of every element: the color `N` has
-- `(N + 2) * q` blocks more than a candidate set.
private def rightW (N q i : ℕ) : ℕ := if i < N then unit N else unit N + (N + 2) * q

-- The two colors with one block in the left and one block in the right column of `e`.
private def tok₁ (N e : ℕ) : ℕ := N + 2 + 2 * e
private def tok₂ (N e : ℕ) : ℕ := N + 3 + 2 * e

private def left (C : List (List ℕ)) (e : ℕ) : List ℕ :=
  column C.length (leftW C e) [tok₁ C.length e, tok₂ C.length e]

private def right (N q e : ℕ) : List ℕ := column N (rightW N q) [tok₂ N e, tok₁ N e]

-- A first column without single blocks, then the two columns of every element `e < 3 * q`.
private def board (q : ℕ) (C : List (List ℕ)) : Board :=
  column C.length (rightW C.length q) [] ::
    (List.range (3 * q)).flatMap fun e => [left C e, right C.length q e]

-- How often the candidate sets in `l` contain `e`.
private def hits (C : List (List ℕ)) (e : ℕ) (l : List ℕ) : ℕ :=
  (l.map fun i => (C.getD i []).count e).sum

section board

variable {N q e x : ℕ} {C : List (List ℕ)} {S : ℕ → Bool}

private theorem length_left : ((runs (leftW C e) (C.length + 1)).filter S).length =
    (unit C.length + (C.length + 2)) * (rest C.length S).length + hits C e (rest C.length S) +
      if S C.length then unit C.length else 0 := by
  have h : ((List.range C.length).filter S).map (leftW C e) = ((List.range C.length).filter S).map
      fun i => unit C.length + (C.length + 2) + (C.getD i []).count e :=
    List.map_congr_left fun i hi => ite_eq_left (List.mem_range.1 (List.mem_filter.1 hi).1)
  rw [length_filter_runs, rest, List.range_succ, List.filter_append, List.map_append,
    List.sum_append, h, List.sum_map_add]
  cases hS : S C.length <;> simp [rest, hits, hS, leftW, Nat.mul_comm]

private theorem length_right : ((runs (rightW N q) (N + 1)).filter S).length =
    unit N * (rest N S).length + if S N then unit N + (N + 2) * q else 0 := by
  have h : ((List.range N).filter S).map (rightW N q) = ((List.range N).filter S).map
      fun _ => unit N :=
    List.map_congr_left fun i hi => ite_eq_left (List.mem_range.1 (List.mem_filter.1 hi).1)
  rw [length_filter_runs, rest, List.range_succ, List.filter_append, List.map_append,
    List.sum_append, h]
  cases hS : S N <;> simp [rest, hS, rightW, Nat.mul_comm]

private theorem hits_le (hC : ∀ s ∈ C, s.Nodup) (l : List ℕ) : hits C e l ≤ l.length := by
  induction l with
  | nil => simp [hits]
  | cons i l ih =>
    have h : (C.getD i []).count e ≤ 1 := by
      refine List.nodup_iff_count_le_one.1 ?_ e
      rcases lt_or_ge i C.length with hi | hi
      · rw [List.getD_eq_getElem _ _ hi]
        exact hC _ (List.getElem_mem hi)
      · simp [List.getElem?_eq_none hi]
    simp only [hits, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem fits_of_mem (hq : q ≤ C.length) (hC : ∀ s ∈ C, s.Nodup) {col : List ℕ}
    (hcol : col ∈ board q C) : ∃ w ts, col = column C.length w ts ∧ Fits C.length w ts := by
  have hu : (C.length + 2) * C.length + C.length + 2 < unit C.length := by unfold unit; nlinarith
  have hq' := Nat.mul_le_mul_left (C.length + 2) hq
  have hM : (C.length + 2) * unit C.length = unit C.length * C.length + 2 * unit C.length := by ring
  have hr (i : ℕ) (_ : i < C.length + 1) : unit C.length ≤ rightW C.length q i := by
    unfold rightW
    split <;> omega
  have hr' : (runs (rightW C.length q) (C.length + 1)).length =
      unit C.length * C.length + (unit C.length + (C.length + 2) * q) := by
    simpa [rest] using length_right (N := C.length) (q := q) (S := fun _ => true)
  simp only [board, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hcol
  rcases hcol with rfl | ⟨e, -, rfl | rfl⟩
  · exact ⟨_, _, rfl, hr, by simp only [List.length_nil]; omega, by simp⟩
  · refine ⟨_, _, rfl, fun i _ => ?_, ?_, by simp [tok₁, tok₂]; omega⟩
    · unfold leftW
      split <;> omega
    · have hl : (runs (leftW C e) (C.length + 1)).length =
          (unit C.length + (C.length + 2)) * C.length + hits C e (List.range C.length) +
            unit C.length := by
        simpa [rest] using length_left (C := C) (e := e) (S := fun _ => true)
      have hh := hits_le (e := e) hC (List.range C.length)
      rw [List.length_range] at hh
      rw [Nat.add_mul] at hl
      simp only [List.length_cons, List.length_nil]
      omega
  · exact ⟨_, _, rfl, hr, by simp only [List.length_cons, List.length_nil]; omega,
      by simp [tok₁, tok₂]; omega⟩

private theorem wellFormed_board (hq : q ≤ C.length) (hC : ∀ s ∈ C, s.Nodup) :
    WellFormed (board q C) := by
  have h : ∀ col ∈ board q C, col.length = (C.length + 3) * unit C.length := by
    intro col hcol
    obtain ⟨w, ts, rfl, h⟩ := fits_of_mem hq hC hcol
    exact length_column h
  refine ⟨List.cons_ne_nil _ _, fun col hcol => ⟨List.ne_nil_of_length_pos ?_, ?_⟩⟩
  · rw [h col hcol]
    unfold unit
    positivity
  · rw [h col hcol]
    exact (h _ List.mem_cons_self).symm

private theorem wide_board (hq : q ≤ C.length) (hC : ∀ s ∈ C, s.Nodup) (hx : x ≤ C.length + 1)
    (hS : S x) : Wide (keep S (board q C)) x := by
  obtain ⟨l, h⟩ : ∃ l, ∀ col ∈ board q C, ∃ a m, Run x a m (col.filter S) ∧
      a ≤ l ∧ l < a + m ∧ 2 ≤ m := by
    refine ⟨unit C.length * (rest x S).length + (unit C.length - 1), fun col hcol => ?_⟩
    obtain ⟨w, ts, rfl, h⟩ := fits_of_mem hq hC hcol
    exact exists_run_column h hx hS
  refine ⟨?_, l, fun col hcol => ?_⟩
  · obtain ⟨a, m, hr, -, -, hm⟩ := h _ List.mem_cons_self
    refine List.ne_nil_of_mem (mem_keep.2 ⟨⟨_, List.mem_cons_self, rfl⟩, fun h => ?_⟩)
    simpa [h] using (hr a).2 (by omega)
  · obtain ⟨⟨c, hc, rfl⟩, -⟩ := mem_keep.1 hcol
    exact h c hc

private theorem mem_pair {col : List ℕ} (hcol : col ∈ [left C e, right C.length q e])
    (hx : x ∈ col) : x ≤ C.length + 1 ∨ x = tok₁ C.length e ∨ x = tok₂ C.length e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcol
  rcases hcol with rfl | rfl
  · simpa using mem_column hx
  · simpa [or_comm] using mem_column hx

private theorem mem_board {col : List ℕ} (hcol : col ∈ board q C) (hx : x ∈ col) :
    x ≤ C.length + 1 ∨ ∃ e < 3 * q, x = tok₁ C.length e ∨ x = tok₂ C.length e := by
  rcases List.mem_cons.1 hcol with rfl | hcol
  · exact .inl (by simpa using mem_column hx)
  · obtain ⟨e, he, hcol⟩ := List.mem_flatMap.1 hcol
    exact (mem_pair hcol hx).imp_right fun h => ⟨e, List.mem_range.1 he, h⟩

private theorem paired_board (he : e < 3 * q) :
    (S (tok₁ C.length e) → Paired (keep S (board q C)) (tok₁ C.length e)
      ((runs (leftW C e) (C.length + 1)).filter S).length
      ((runs (rightW C.length q) (C.length + 1) ++ [tok₂ C.length e]).filter S).length) ∧
    (S (tok₂ C.length e) → Paired (keep S (board q C)) (tok₂ C.length e)
      ((runs (leftW C e) (C.length + 1) ++ [tok₁ C.length e]).filter S).length
      ((runs (rightW C.length q) (C.length + 1)).filter S).length) := by
  obtain ⟨s, t, hst⟩ := List.append_of_mem (List.mem_range.2 he)
  have hnd := List.nodup_middle.1 (hst ▸ List.nodup_range (n := 3 * q))
  let f (i : ℕ) : Board := [left C i, right C.length q i]
  have hf {l : List ℕ} (hl : e ∉ l) {x : ℕ} (hx : x = tok₁ C.length e ∨ x = tok₂ C.length e) :
      ∀ col ∈ l.flatMap f, x ∉ col := by
    intro col hcol hmem
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.1 hcol
    have hie : i ≠ e := fun h => hl (h ▸ hi)
    have := mem_pair h hmem
    unfold tok₁ tok₂ at hx this
    omega
  have hs : e ∉ s := fun h => (List.nodup_cons.1 hnd).1 (List.mem_append_left _ h)
  have ht : e ∉ t := fun h => (List.nodup_cons.1 hnd).1 (List.mem_append_right _ h)
  have hs' {x : ℕ} (hx : x = tok₁ C.length e ∨ x = tok₂ C.length e) :
      ∀ col ∈ column C.length (rightW C.length q) [] :: s.flatMap f, x ∉ col := by
    refine List.forall_mem_cons.2 ⟨fun h => ?_, hf hs hx⟩
    have := mem_column h
    unfold tok₁ tok₂ at hx
    simp only [List.not_mem_nil, or_false] at this
    omega
  have hrun {w : ℕ → ℕ} {x : ℕ} (hx : C.length + 1 < x) : x ∉ runs w (C.length + 1) :=
    fun h => absurd (lt_of_mem_runs h) (by omega)
  have hrep {m x : ℕ} (hx : C.length + 1 < x) : x ∉ List.replicate m (C.length + 1) :=
    fun h => absurd (List.eq_of_mem_replicate h) (by omega)
  have h₁ : C.length + 1 < tok₁ C.length e := by unfold tok₁; omega
  have h₂ : C.length + 1 < tok₂ C.length e := by unfold tok₂; omega
  have h₁₂ : tok₁ C.length e ≠ tok₂ C.length e := by unfold tok₁ tok₂; omega
  have hb : board q C = (column C.length (rightW C.length q) [] :: s.flatMap f) ++
      left C e :: right C.length q e :: t.flatMap f := by
    simp [board, hst, f]
  obtain ⟨m, hL⟩ : ∃ m, left C e = runs (leftW C e) (C.length + 1) ++
      tok₁ C.length e :: tok₂ C.length e :: List.replicate m (C.length + 1) := ⟨_, rfl⟩
  obtain ⟨m', hR⟩ : ∃ m, right C.length q e = runs (rightW C.length q) (C.length + 1) ++
      tok₂ C.length e :: tok₁ C.length e :: List.replicate m (C.length + 1) := ⟨_, rfl⟩
  rw [hb]
  constructor <;> intro hS
  · rw [hL, hR, List.append_cons (runs (rightW C.length q) _)]
    exact paired_keep hS ⟨hrun h₁, by simp [h₁₂, hrep h₁], by simp [h₁₂, hrun h₁], hrep h₁⟩
      (hs' (.inl rfl)) (hf ht (.inl rfl))
  · rw [hL, hR, List.append_cons (runs (leftW C e) _)]
    exact paired_keep hS ⟨by simp [h₁₂.symm, hrun h₂], hrep h₂, hrun h₂,
      by simp [h₁₂.symm, hrep h₂]⟩ (hs' (.inr rfl)) (hf ht (.inr rfl))

end board

/-! ### Solutions of the board are exact covers -/

section correctness

variable {q e : ℕ} {C : List (List ℕ)} {S : ℕ → Bool}

-- If the runs below the single blocks in the two columns of `e` differ in height by one block, then
-- `q` candidate sets remain and exactly one of them contains `e`.
private theorem eq_one_of_heights (hC : ∀ s ∈ C, s.Nodup) {a b : ℕ}
    (hab : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0)
    (h : ((runs (leftW C e) (C.length + 1)).filter S).length + a =
      ((runs (rightW C.length q) (C.length + 1)).filter S).length + b) :
    (rest C.length S).length = q ∧ hits C e (rest C.length S) = 1 := by
  have h₁ := hits_le (e := e) hC (rest C.length S)
  have h₂ : (rest C.length S).length ≤ C.length := by
    simpa [rest] using List.length_filter_le S (List.range C.length)
  rw [length_left, length_right, Nat.add_mul] at h
  generalize (rest C.length S).length = k at h h₁ h₂ ⊢
  split at h
  · rcases lt_trichotomy k q with hk | rfl | hk
    · have := Nat.mul_le_mul_left (C.length + 2) hk
      rw [Nat.mul_succ] at this
      omega
    · omega
    · have := Nat.mul_le_mul_left (C.length + 2) hk
      rw [Nat.mul_succ] at this
      omega
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · omega
    · have := Nat.mul_le_mul_left (C.length + 2) hk
      omega

-- Some of the candidate sets that remain contain every element with both of its colors left exactly
-- once, and there are `q` of these sets if such an element exists.
private def Covers (q : ℕ) (C : List (List ℕ)) (S : ℕ → Bool) : Prop :=
  ∃ l : List ℕ, l.Sublist (List.range C.length) ∧ (∀ i ∈ l, S i) ∧
    ∀ e < 3 * q, S (tok₁ C.length e) → S (tok₂ C.length e) → l.length = q ∧ hits C e l = 1

private theorem covers_of_solvable (hq : q ≤ C.length) (hC : ∀ s ∈ C, s.Nodup) {B : Board}
    (h : Relation.ReflTransGen Move B []) : ∀ S, B = keep S (board q C) → Covers q C S := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine fun S hS => ⟨[], List.nil_sublist _, by simp, fun e he h _ => ?_⟩
    obtain ⟨P, Q, L, R, h, -⟩ := (paired_board he).1 h
    simp [← hS] at h
  | head hmove _ ih =>
    rintro S rfl
    obtain ⟨p, hp, ⟨p', hp', hg⟩, rfl⟩ := hmove
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hp
    obtain ⟨hS, col, hcol, hxcol⟩ := mem_of_colorAt_keep hx
    have hdel {y : ℕ} (h : del S x y) : S y := (Bool.and_eq_true_iff.1 h).1
    have hdel' {y : ℕ} (h : S y) (hy : y ≠ x) : del S x y := by simp [del, h, hy]
    rcases mem_board hcol hxcol with hxN | ⟨e, he, hxe⟩
    · obtain ⟨l, hl, hlS, h⟩ :=
        ih _ (((wide_board hq hC hxN hS).click hx).trans (keep_keep _ _ _))
      exact ⟨l, hl, fun i hi => hdel (hlS i hi), fun e he h₁ h₂ => h e he
        (hdel' h₁ (by unfold tok₁; omega)) (hdel' h₂ (by unfold tok₂; omega))⟩
    -- `y` is the other color of `e`.
    · obtain ⟨y, hy, hclick, hfirst⟩ : ∃ y, (x = tok₁ C.length e ∧ y = tok₂ C.length e ∨
          x = tok₂ C.length e ∧ y = tok₁ C.length e) ∧
          click (keep S (board q C)) p = keep (· != x) (keep S (board q C)) ∧
          (S y → (rest C.length S).length = q ∧ hits C e (rest C.length S) = 1) := by
        rcases hxe with rfl | rfl
        · obtain ⟨h, hclick⟩ := ((paired_board he).1 hS).click hx hp' hg
          exact ⟨_, .inl ⟨rfl, rfl⟩, hclick, fun hy => eq_one_of_heights hC (.inl ⟨rfl, rfl⟩)
            (by simpa [List.filter_append, hy] using h)⟩
        · obtain ⟨h, hclick⟩ := ((paired_board he).2 hS).click hx hp' hg
          exact ⟨_, .inr ⟨rfl, rfl⟩, hclick, fun hy => eq_one_of_heights hC (.inr ⟨rfl, rfl⟩)
            (by simpa [List.filter_append, hy] using h)⟩
      obtain ⟨l, hl, hlS, h⟩ := ih _ (hclick.trans (keep_keep _ _ _))
      have hne {e' : ℕ} (h' : e' ≠ e ∨ ¬ S y) (h₁ : S (tok₁ C.length e'))
          (h₂ : S (tok₂ C.length e')) : tok₁ C.length e' ≠ x ∧ tok₂ C.length e' ≠ x := by
        rcases eq_or_ne e' e with rfl | he
        · rcases hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all
        · unfold tok₁ tok₂ at hy ⊢
          omega
      by_cases hSy : S y
      · obtain ⟨hk, hh⟩ := hfirst hSy
        refine ⟨_, List.filter_sublist, fun i hi => (List.mem_filter.1 hi).2,
          fun e' he' h₁ h₂ => ⟨hk, ?_⟩⟩
        rcases eq_or_ne e' e with rfl | hee
        · exact hh
        · obtain ⟨h₃, h₄⟩ := hne (.inl hee) h₁ h₂
          obtain ⟨hlq, hh'⟩ := h e' he' (hdel' h₁ h₃) (hdel' h₂ h₄)
          have hsub := hl.filter S
          rw [List.filter_eq_self.2 fun i hi => hdel (hlS i hi)] at hsub
          rwa [← hsub.eq_of_length (hlq.trans hk.symm)]
      · refine ⟨l, hl, fun i hi => hdel (hlS i hi), fun e' he' h₁ h₂ => ?_⟩
        obtain ⟨h₃, h₄⟩ := hne (.inr hSy) h₁ h₂
        exact h e' he' (hdel' h₁ h₃) (hdel' h₂ h₄)

-- The colors `xs` can be removed one after the other if each of them can be removed whichever of
-- the others remain.
private theorem remove {B : Board} (xs : List ℕ) {S : ℕ → Bool}
    (h : ∀ x ∈ xs, ∀ S' : ℕ → Bool, (∀ y, S' y → S y) → (∀ y ∉ xs, S y → S' y) → S' x →
      Move (keep S' B) (keep (· != x) (keep S' B))) :
    Relation.ReflTransGen Move (keep S B) (keep (fun y => S y && decide (y ∉ xs)) B) := by
  induction xs generalizing S with
  | nil => simpa using .refl
  | cons x xs ih =>
    have hstep : Relation.ReflTransGen Move (keep S B) (keep (del S x) B) := by
      cases hx : S x
      · have : del S x = S := by
          funext y
          rcases eq_or_ne y x with rfl | hy <;> simp_all [del]
        rw [this]
      · rw [← keep_keep]
        exact .single (h x List.mem_cons_self S (fun _ => id) (fun _ _ => id) hx)
    have hrest := ih (S := del S x) fun x' hx' S' h₁ h₂ => h x' (List.mem_cons_of_mem _ hx') S'
      (fun y hy => (Bool.and_eq_true_iff.1 (h₁ y hy)).1) fun y hy hSy => h₂ y
        (fun h => hy (List.mem_cons_of_mem _ h)) (by simp_all [del])
    have heq : (fun y => del S x y && decide (y ∉ xs)) =
        fun y => S y && decide (y ∉ x :: xs) := by
      funext y
      by_cases h₁ : y = x <;> by_cases h₂ : y ∈ xs <;> simp [del, h₁, h₂]
    exact hstep.trans (heq ▸ hrest)

private theorem keep_true (hq : q ≤ C.length) (hC : ∀ s ∈ C, s.Nodup) :
    keep (fun _ => true) (board q C) = board q C := by
  rw [keep, List.map_congr_left fun col _ => List.filter_true col, List.map_id']
  exact List.filter_eq_self.2 fun col hcol => by
    simpa using ((wellFormed_board hq hC).2 col hcol).1

private theorem solvable_of_cover (hq : q ≤ C.length) (hC : ∀ s ∈ C, s.Nodup) {l : List ℕ}
    (hl : l.Sublist (List.range C.length)) (hlen : l.length = q)
    (hh : ∀ e < 3 * q, hits C e l = 1) : ClickomaniaFeasible (board q C) := by
  have hbound {i : ℕ} (hi : i ∈ l) : i < C.length := List.mem_range.1 (hl.subset hi)
  -- Remove the candidate sets outside `l`, the first color of every element, all runs that are
  -- left, and the second color of every element.
  let xs₁ := (List.range C.length).filter (· ∉ l)
  let xs₂ := (List.range (3 * q)).map (tok₁ C.length)
  let xs₃ := List.range (C.length + 2)
  let xs₄ := (List.range (3 * q)).map (tok₂ C.length)
  have hnone : keep (fun y => (((true && decide (y ∉ xs₁)) && decide (y ∉ xs₂)) &&
      decide (y ∉ xs₃)) && decide (y ∉ xs₄)) (board q C) = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun col hcol => ?_
    obtain ⟨⟨c, hc, he⟩, hne⟩ := mem_keep.1 hcol
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    rw [← he, List.mem_filter] at hy
    rcases mem_board hc hy.1 with h | ⟨e, he, rfl | rfl⟩
    · have : y ∈ xs₃ := List.mem_range.2 (by omega)
      simp [this] at hy
    · have : tok₁ C.length e ∈ xs₂ := List.mem_map_of_mem (List.mem_range.2 he)
      simp [this] at hy
    · have : tok₂ C.length e ∈ xs₄ := List.mem_map_of_mem (List.mem_range.2 he)
      simp [this] at hy
  unfold ClickomaniaFeasible
  rw [← keep_true hq hC, ← hnone]
  refine (remove xs₁ fun x hx S' _ _ hS => (wide_board hq hC ?_ hS).move).trans
    ((remove xs₂ fun x hx S' h₁ h₂ hS => ?_).trans
      ((remove xs₃ fun x hx S' _ _ hS => (wide_board hq hC ?_ hS).move).trans
        (remove xs₄ fun x hx S' h₁ _ hS => ?_)))
  · have := List.mem_range.1 (List.mem_filter.1 hx).1
    omega
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have h₃ {y : ℕ} (hy : y ∉ xs₁) (hy' : ∀ e', y ≠ tok₁ C.length e') : S' y := by
      refine h₂ y (fun h => ?_) (by simpa using hy)
      obtain ⟨e', -, h⟩ := List.mem_map.1 h
      exact hy' e' h.symm
    have h₄ {y : ℕ} (hy : C.length ≤ y) : y ∉ xs₁ := fun h =>
      absurd (List.mem_range.1 (List.mem_filter.1 h).1) (by omega)
    have hN : S' C.length := h₃ (h₄ le_rfl) fun e' => by unfold tok₁; omega
    have ht : S' (tok₂ C.length e) := h₃ (h₄ (by unfold tok₂; omega)) fun e' => by
      unfold tok₁ tok₂
      omega
    have hperm : (rest C.length S').Perm l := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
        (hl.nodup List.nodup_range)).2 fun i => ?_
      rw [List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨hi, hi'⟩
        by_contra hil
        simpa [xs₁, hi, hil] using h₁ i hi'
      · exact fun hi => ⟨hbound hi, h₃ (by simp [xs₁, hi]) fun e' => by
          have := hbound hi
          unfold tok₁
          omega⟩
    have hhits : hits C e (rest C.length S') = 1 :=
      (hperm.map _).sum_eq.trans (hh e (List.mem_range.1 he))
    refine ((paired_board (List.mem_range.1 he)).1 hS).move ?_
    rw [List.filter_append, List.length_append, length_left, length_right, hhits,
      hperm.length_eq, hlen, Nat.add_mul]
    simp only [hN, ht, ↓reduceIte, List.filter_cons_of_pos, List.filter_nil, List.length_cons,
      List.length_nil]
    omega
  · have := List.mem_range.1 hx
    omega
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have h₃ {w : ℕ → ℕ} : (runs w (C.length + 1)).filter S' = [] :=
      List.filter_eq_nil_iff.2 fun y hy hy' => by
        have : y ∈ xs₃ := List.mem_range.2 (by have := lt_of_mem_runs hy; omega)
        simpa [this] using h₁ y hy'
    have h₄ : ¬ S' (tok₁ C.length e) := fun h => by
      have : tok₁ C.length e ∈ xs₂ := List.mem_map_of_mem he
      simpa [this] using h₁ _ h
    refine ((paired_board (List.mem_range.1 he)).2 hS).move ?_
    simp [List.filter_append, h₃, h₄]

end correctness

/-! ### Exact covers as sublists of the candidate sets -/

section cover

variable {q : ℕ} {C : List (List ℕ)} {l : List ℕ}

private theorem hits_eq (e : ℕ) : hits C e l = (l.map fun i => C.getD i []).flatten.count e := by
  simp only [hits, List.count_flatten, List.map_map, Function.comp_def]

private theorem map_getD : (List.range C.length).map (fun i => C.getD i []) = C :=
  List.ext_getElem (by simp) fun i _ h => by simp [h]

private theorem feasible_of_hits (hl : l.Sublist (List.range C.length))
    (h : ∀ e < 3 * q, hits C e l = 1) : ExactCoverBy3SetsFeasible (q, C) := by
  refine ⟨l.map fun i => C.getD i [], ?_, fun x hx => ?_⟩
  · simpa only [map_getD] using hl.map fun i => C.getD i []
  · have hc := h x hx
    rw [hits_eq] at hc
    obtain ⟨s, hs, hxs⟩ := List.mem_flatten.1 (List.count_pos_iff.1 (hc ▸ Nat.one_pos))
    refine ⟨s, ⟨hs, hxs⟩, fun t ⟨ht, hxt⟩ => ?_⟩
    obtain ⟨L, R, he⟩ := List.append_of_mem hs
    rw [he] at hc ht
    simp only [List.flatten_append, List.flatten_cons, List.count_append] at hc
    have := List.count_pos_iff.2 hxs
    simp only [List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | ht
    · have := List.count_pos_iff.2 (List.mem_flatten_of_mem ht hxt)
      omega
    · rfl
    · have := List.count_pos_iff.2 (List.mem_flatten_of_mem ht hxt)
      omega

private theorem exists_of_feasible (hC : ExactCoverBy3Sets.WellFormed (q, C))
    (h : ExactCoverBy3SetsFeasible (q, C)) :
    ∃ l : List ℕ, l.Sublist (List.range C.length) ∧ l.length = q ∧
      ∀ e < 3 * q, hits C e l = 1 := by
  obtain ⟨sub, hsub, h⟩ := h
  have hD : sub.dedup.Sublist C := (List.dedup_sublist sub).trans hsub
  obtain ⟨l, hl, he⟩ := List.sublist_map_iff.1 ((map_getD (C := C)).symm ▸ hD)
  have hnd : sub.dedup.flatten.Nodup := by
    refine List.nodup_flatten.2 ⟨fun s hs => (hC s (hD.subset hs)).2.1, ?_⟩
    refine (List.nodup_dedup sub).imp_of_mem fun {s t} hs ht hst x hxs hxt => hst ?_
    exact (h x ((hC s (hD.subset hs)).2.2 x hxs)).unique ⟨List.mem_dedup.1 hs, hxs⟩
      ⟨List.mem_dedup.1 ht, hxt⟩
  have hmem (x : ℕ) : x ∈ sub.dedup.flatten ↔ x < 3 * q := by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨s, hs, hxs⟩ := List.mem_flatten.1 hx
      exact (hC s (hD.subset hs)).2.2 x hxs
    · obtain ⟨s, ⟨hs, hxs⟩, -⟩ := h x hx
      exact List.mem_flatten_of_mem (List.mem_dedup.2 hs) hxs
  refine ⟨l, hl, ?_, fun e hlt => ?_⟩
  · have hlen := ((List.perm_ext_iff_of_nodup hnd List.nodup_range).2 fun x =>
      (hmem x).trans List.mem_range.symm).length_eq
    rw [List.length_flatten, List.map_congr_left fun s hs => (hC s (hD.subset hs)).1,
      List.map_const', List.sum_replicate, List.length_range, he, List.length_map,
      smul_eq_mul] at hlen
    omega
  · rw [hits_eq, ← he]
    exact List.count_eq_one_of_mem hnd ((hmem e).2 hlt)

end cover

/-! ### The reduction is polynomial-time -/

section poly

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem poly_countP {l : α → List β} {t : α → β → Bool} (hl : PolyRaw l)
    (ht : PolyRaw fun p : α × β => t p.1 p.2) : PolyRaw fun a => (l a).countP (t a) := by
  refine ((PolyRaw.listFlatMap (f := fun a b => if t a b then [0] else ([] : List ℕ)) hl
    (ht.ite (.const [0]) .nil)).comp .length).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => cases h : t a b <;> simp [h, ih]

private theorem poly_all {l : α → List β} {t : α → β → Bool} (hl : PolyRaw l)
    (ht : PolyRaw fun p : α × β => t p.1 p.2) : PolyRaw fun a => (l a).all (t a) := by
  refine (((poly_countP (t := fun a b => !t a b) hl (ht.boolOp (fun b _ => !b) (.const false))).pair
    (.const 0)).comp .natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp [List.countP_eq_zero]

private theorem unit_mono {m n : ℕ} (h : m ≤ n) : unit m ≤ unit n := by
  unfold unit
  gcongr

private theorem poly_replicate {k x : α → ℕ} (hk : PolyRaw k) (hx : PolyRaw x)
    (h : ∀ a, k a ≤ ((bitEncode a).length + 3) * unit (bitEncode a).length) :
    PolyRaw fun a => List.replicate (k a) (x a) := by
  refine ((PolyRaw.range hk ((.X + 3) * (2 * (.X + 2) * (.X + 2))) fun a => ?_).listMap
    (f := fun a _ => x a) (PolyRaw.fst.comp hx)).congr fun a => ?_
  · simpa [unit] using h a
  · simp

private theorem length_fst_le (p : α × β) : (bitEncode p.1).length ≤ (bitEncode p).length := by
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

private theorem length_snd_le (p : α × β) : (bitEncode p.2).length ≤ (bitEncode p).length := by
  rw [PolyRaw.encode_prod, List.length_append]
  omega

private theorem poly_unit {N : α → ℕ} (hN : PolyRaw N) : PolyRaw fun a => unit (N a) :=
  ((PolyRaw.const 2).natMul (hN.natAdd (.const 2))).natMul (hN.natAdd (.const 2))

private theorem poly_right_runs {N q : α → ℕ} (hN : PolyRaw N) (hq : PolyRaw q)
    (hNa : ∀ a, N a ≤ (bitEncode a).length) (hqN : ∀ a, q a ≤ N a) :
    PolyRaw fun a => runs (rightW (N a) (q a)) (N a + 1) := by
  have h₁ : PolyRaw fun p : α × ℕ => List.replicate (unit (N p.1)) p.2 :=
    poly_replicate (poly_unit (PolyRaw.fst.comp hN)) .snd fun p => by
      have := unit_mono ((hNa p.1).trans (length_fst_le p))
      nlinarith
  have h₂ : PolyRaw fun a => List.replicate (unit (N a) + (N a + 2) * q a) (N a) :=
    poly_replicate ((poly_unit hN).natAdd ((hN.natAdd (.const 2)).natMul hq)) hN fun a => by
      have h₁ := unit_mono (hNa a)
      have h₂ := Nat.mul_le_mul_left (N a + 2) (hqN a)
      have h₃ : (N a + 2) * N a ≤ unit (N a) := by unfold unit; nlinarith
      nlinarith
  refine ((PolyRaw.listFlatMap (f := fun a i => List.replicate (unit (N a)) i)
    (hN.range .X fun a => by simpa using hNa a) h₁).append h₂).congr fun a => ?_
  rw [runs, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  congr 1
  · exact List.flatMap_congr fun i hi => by rw [rightW, ite_eq_left (List.mem_range.1 hi)]
  · simp [rightW]

private theorem poly_left_runs {C : α → List (List ℕ)} {e : α → ℕ} (hC : PolyRaw C)
    (he : PolyRaw e) (hCa : ∀ a, (bitEncode (C a)).length ≤ (bitEncode a).length) :
    PolyRaw fun a => runs (leftW (C a) (e a)) ((C a).length + 1) := by
  have hN : PolyRaw fun a => (C a).length := hC.comp .length
  have hNa (a : α) : (C a).length ≤ (bitEncode a).length :=
    (PolyRaw.length_le_encode_list _).trans (hCa a)
  have h₁ : PolyRaw fun p : α × (List ℕ × ℕ) => List.replicate
      (unit (C p.1).length + ((C p.1).length + 2) + p.2.1.count (e p.1)) p.2.2 := by
    refine poly_replicate (((poly_unit (PolyRaw.fst.comp hN)).natAdd
      ((PolyRaw.fst.comp hN).natAdd (.const 2))).natAdd
        (poly_countP (t := fun p x => x == e p.1) .snd_fst
          (((PolyRaw.snd.pair ((PolyRaw.fst.comp .fst).comp he)).comp .natEq).congr
            fun p => by simp only [beq_eq_decide]))) .snd_snd fun p => ?_
    have h₁ := (hNa p.1).trans (length_fst_le p)
    have h₂ := unit_mono h₁
    have h₃ := (List.count_le_length (a := e p.1) (l := p.2.1)).trans
      ((PolyRaw.length_le_encode_list _).trans ((length_fst_le p.2).trans (length_snd_le p)))
    generalize (bitEncode p).length = L at h₁ h₂ h₃ ⊢
    have : 2 * L + 2 ≤ unit L := by unfold unit; nlinarith
    nlinarith
  have h₂ : PolyRaw fun a => List.replicate (unit (C a).length) (C a).length :=
    poly_replicate (poly_unit hN) hN fun a => by
      have := unit_mono (hNa a)
      nlinarith
  refine ((PolyRaw.listFlatMapIdx (f := fun a p => List.replicate
    (unit (C a).length + ((C a).length + 2) + p.1.count (e a)) p.2) hC h₁).append h₂).congr
      fun a => ?_
  have hz : (C a).zipIdx = (List.range (C a).length).map fun i => ((C a).getD i [], i) :=
    List.ext_getElem (by simp) fun i h _ => by
      have : i < (C a).length := by simpa using h
      simp [this]
  rw [runs, List.range_succ, List.flatMap_append, List.flatMap_singleton, hz, List.flatMap_map]
  congr 1
  · exact List.flatMap_congr fun i hi => by rw [leftW, ite_eq_left (List.mem_range.1 hi)]
  · simp [leftW]

private theorem poly_column {w : α → ℕ → ℕ} {N : α → ℕ} {ts : α → List ℕ} (hN : PolyRaw N)
    (hNa : ∀ a, N a ≤ (bitEncode a).length) (hw : PolyRaw fun a => runs (w a) (N a + 1))
    (hts : PolyRaw ts) : PolyRaw fun a => column (N a) (w a) (ts a) := by
  refine hw.append (hts.append (poly_replicate (((hN.natAdd (.const 3)).natMul
    (poly_unit hN)).natSub ((hw.comp .length).natAdd (hts.comp .length)))
      (hN.natAdd (.const 1)) fun a => ?_))
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (Nat.add_le_add_right (hNa a) 3)
    (unit_mono (hNa a)))

private theorem poly_board :
    PolyRaw fun i : ExactCoverBy3SetsInstance => board (min i.1 i.2.length) i.2 := by
  have hN : PolyRaw fun i : ExactCoverBy3SetsInstance => i.2.length := PolyRaw.snd.comp .length
  have hq : PolyRaw fun i : ExactCoverBy3SetsInstance => min i.1 i.2.length :=
    (((PolyRaw.fst.pair hN).comp .natLt).ite .fst hN).congr fun i => by
      by_cases h : i.1 < i.2.length <;> simp [h] <;> omega
  have hNi (i : ExactCoverBy3SetsInstance) : i.2.length ≤ (bitEncode i).length :=
    (PolyRaw.length_le_encode_list _).trans (length_snd_le i)
  -- The two columns of the element `p.2` for the instance `p.1`.
  have hN' : PolyRaw fun p : ExactCoverBy3SetsInstance × ℕ => p.1.2.length := PolyRaw.fst.comp hN
  have hN'p (p : ExactCoverBy3SetsInstance × ℕ) : p.1.2.length ≤ (bitEncode p).length :=
    (hNi p.1).trans (length_fst_le p)
  have ht₁ : PolyRaw fun p : ExactCoverBy3SetsInstance × ℕ => tok₁ p.1.2.length p.2 :=
    (hN'.natAdd (.const 2)).natAdd ((PolyRaw.const 2).natMul .snd)
  have ht₂ : PolyRaw fun p : ExactCoverBy3SetsInstance × ℕ => tok₂ p.1.2.length p.2 :=
    (hN'.natAdd (.const 3)).natAdd ((PolyRaw.const 2).natMul .snd)
  have hleft : PolyRaw fun p : ExactCoverBy3SetsInstance × ℕ => left p.1.2 p.2 :=
    poly_column hN' hN'p (poly_left_runs (PolyRaw.fst.comp .snd) .snd fun p =>
      (length_snd_le p.1).trans (length_fst_le p)) (ht₁.cons ht₂.singleton)
  have hright : PolyRaw fun p : ExactCoverBy3SetsInstance × ℕ =>
      right p.1.2.length (min p.1.1 p.1.2.length) p.2 :=
    poly_column hN' hN'p (poly_right_runs hN' (PolyRaw.fst.comp hq) hN'p fun _ =>
      Nat.min_le_right _ _) (ht₂.cons ht₁.singleton)
  exact (poly_column hN hNi (poly_right_runs hN hq hNi fun _ => Nat.min_le_right _ _) .nil).cons
    (((PolyRaw.const 3).natMul hq).range (3 * .X) (fun i => by
      have := hNi i
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega) |>.listFlatMap (hleft.cons hright.singleton))

end poly

/-! ### The reduction from EXACT COVER BY 3-SETS -/

-- Whether an instance is well formed and has at least `q` candidate sets.
private def check (i : ExactCoverBy3SetsInstance) : Bool :=
  decide (i.1 ≤ i.2.length) && i.2.all fun s => decide (s.length = 3) &&
    s.all fun x => decide (x < 3 * i.1) && decide (s.count x = 1)

private theorem check_iff (i : ExactCoverBy3SetsInstance) :
    check i ↔ i.1 ≤ i.2.length ∧ ExactCoverBy3Sets.WellFormed i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    ExactCoverBy3Sets.WellFormed, List.nodup_iff_count_eq_one]
  refine and_congr_right fun _ => forall₂_congr fun s _ => and_congr_right fun _ => ?_
  exact ⟨fun h => ⟨fun x hx => (h x hx).2, fun x hx => (h x hx).1⟩,
    fun h x hx => ⟨h.2 x hx, h.1 x hx⟩⟩

private theorem poly_check : PolyRaw check := by
  have hle : PolyRaw fun i : ExactCoverBy3SetsInstance => decide (i.1 ≤ i.2.length) :=
    ((((PolyRaw.snd.comp .length).pair .fst).comp .natLt).boolOp (fun b _ => !b)
      (.const false)).congr fun i => by simp [← decide_not]
  have hlt : PolyRaw fun p : (ExactCoverBy3SetsInstance × List ℕ) × ℕ =>
      decide (p.2 < 3 * p.1.1.1) :=
    (PolyRaw.snd.pair ((PolyRaw.const 3).natMul ((PolyRaw.fst.comp .fst).comp .fst))).comp .natLt
  have hcount : PolyRaw fun p : (ExactCoverBy3SetsInstance × List ℕ) × ℕ => p.1.2.count p.2 :=
    poly_countP (t := fun p x => x == p.2) (PolyRaw.fst.comp .snd)
      (((PolyRaw.snd.pair (PolyRaw.fst.comp .snd)).comp .natEq).congr fun p => by
        simp only [beq_eq_decide])
  exact hle.boolOp and (poly_all .snd ((((PolyRaw.snd.comp .length).pair (.const 3)).comp
    .natEq).boolOp and (poly_all .snd (hlt.boolOp and ((hcount.pair (.const 1)).comp .natEq)))))

-- The board of an instance, or the empty board, which is not well formed, if the check fails.
private def reduce (i : ExactCoverBy3SetsInstance) : Board :=
  if check i then board (min i.1 i.2.length) i.2 else []

private theorem reduce_correct (i : ExactCoverBy3SetsInstance) :
    ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3SetsFeasible i ↔
      WellFormed (reduce i) ∧ ClickomaniaFeasible (reduce i) := by
  obtain ⟨q, C⟩ := i
  by_cases h : check (q, C)
  · obtain ⟨hq, hC⟩ := (check_iff _).1 h
    have hC' : ∀ s ∈ C, s.Nodup := fun s hs => (hC s hs).2.1
    simp only [reduce, h, ↓reduceIte, Nat.min_eq_left hq, hC, wellFormed_board hq hC', true_and]
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · obtain ⟨l, hl, hlen, hh⟩ := exists_of_feasible hC hf
      exact solvable_of_cover hq hC' hl hlen hh
    · obtain ⟨l, hl, -, h⟩ := covers_of_solvable hq hC' hf (fun _ => true) (keep_true hq hC').symm
      exact feasible_of_hits hl fun e he => (h e he rfl rfl).2
  · refine iff_of_false (fun ⟨hC, hf⟩ => h ((check_iff _).2 ⟨?_, hC⟩))
      (by simp [reduce, h, WellFormed])
    obtain ⟨l, hl, rfl, -⟩ := exists_of_feasible hC hf
    simpa using hl.length_le

private theorem poly_reduce : IsPolyTime fun x : List Bool =>
    (bitDecode (α := ExactCoverBy3SetsInstance) x).elim [] reduce :=
  PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    (poly_check.ite poly_board .nil) []

/-- **SAT reduces to CLICKOMANIA (SAMEGAME).** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Biedl, Demaine, Demaine, Fleischer, Jacobsen and Munro
(2002). -/
public theorem satDec_polyManyOneRed_clickomania :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec clickomaniaDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets
      ⟨_, poly_reduce.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  simp only [ExactCoverBy3Sets.exactCoverBy3SetsDec, clickomaniaDec, Function.comp_apply,
    bitDecode_bitEncode]
  cases bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none => simp [WellFormed]
  | some i => exact decide_eq_decide.2 (reduce_correct i)

end MetaMathlibExt.Complexity.NPComplete.Clickomania
