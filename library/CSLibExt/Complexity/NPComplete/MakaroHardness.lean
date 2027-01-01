/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MakaroDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Pairing

/-!
# SAT reduces to MAKARO

The reduction here uses a single room across the top of the board. Its largest numbers are
reserved in triples, one triple for each clause. Below it, the literal occurrences are ordered
by variable, not by clause. A strip of dominoes along the bottom synchronizes the occurrences
of each variable. Chains of arrows turn these bits into lower bounds in the top room: one
member of each triple must come from a true literal.

With `n` occurrences there are `2n` lanes, five columns each. In a pair of lanes, one chain
starts at bit `x` and the other at `3-x`, where `1` represents true. A chain of depth `t`
forces its top entry to be at least `t` plus the bit. For clause `j`, give the lane of each
literal's polarity depth `9n+3j`. If all three literals are false, the lanes for clauses `j`
and later would need more distinct large numbers than the top row has. Conversely, put a true
literal first in each triple, give the opposite lanes the preceding `n` numbers, and use the
smallest `8n` numbers in the remaining columns. The other rooms admit explicit permutations.

For the underlying hardness result: C. Iwamoto, M. Haruishi and T. Ibusuki, *Computational
complexity of Herugolf and Makaro*, IEICE Transactions on Fundamentals of Electronics,
Communications and Computer Sciences E102-A(9) (2019), 1118-1125, doi:10.1587/transfun.E102.A.1118
(not read; unverified). Conference version: *Herugolf and Makaro are NP-complete*, FUN 2018,
LIPIcs 100, 24:1-24:11, doi:10.4230/LIPIcs.FUN.2018.24 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.Makaro

open BitstringEncoding Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible monotoneThreeSatDec)

/-! ### Boards given by row and column formulas -/

private def table (h w : ℕ) (g : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range h).map fun r => (List.range w).map (g r)

private theorem table_get {h w r c : ℕ} (g : ℕ → ℕ → ℕ) (hr : r < h) (hc : c < w) :
    ((table h w g).getD r []).getD c 0 = g r c := by
  simp [table, List.getD_eq_getElem?_getD, hr, hc]

private theorem table_cols {h w : ℕ} (g : ℕ → ℕ → ℕ) (hh : 0 < h) :
    DosunFuwari.cols (table h w g) = w := by
  cases h with
  | zero => omega
  | succ h => simp [DosunFuwari.cols, table, List.headD, List.range_succ_eq_map]

private theorem table_rect {h w : ℕ} (g : ℕ → ℕ → ℕ) :
    ∀ l ∈ table h w g, l.length = w := by
  simp [table]

-- The two columns 5i+2 and 5i+3 form the spine of filler room i. The first two columns
-- join it only at even rows strictly between the top and the foot of the arrow chain.
private def gap (i : ℕ) := 2 * i + 2

-- Each 2 × 2 block contains at most one domino. At the bottom the dominoes run
-- horizontally. Two black cells interrupt the strip when the variable changes.
private def dom (r c : ℕ) := 2 * Nat.pair (r / 2) (c / 2) + 3

private def ink (n : ℕ) (t v : ℕ → ℕ) (r c : ℕ) : ℕ × ℕ :=
  if r = 0 then (1, 0)
  else if r = 20 * n + 2 then
    if v (c / 10) = v (c / 10 + 1) then (dom r c, 0)
    else if c % 10 = 6 then (0, 3)
    else if c % 10 = 7 then (0, 0)
    else (dom r c, 0)
  else if c % 5 = 4 then (0, 3)
  else if 1 < c % 5 then (gap (c / 5), 0)
  else if r < 2 * t (c / 5) then
    if r % 2 = 0 then (gap (c / 5), 0) else (0, c % 5)
  else if c % 5 = 0 then (dom r c, 0) else (0, 1)

private def draw (n : ℕ) (t v : ℕ → ℕ) : MakaroInstance :=
  (table (20 * n + 3) (10 * n) fun r c => (ink n t v r c).1,
    table (20 * n + 3) (10 * n) fun r c => (ink n t v r c).2)

private structure Plan where
  n : ℕ
  t : ℕ → ℕ
  v : ℕ → ℕ
  pos : 0 < n
  depth : ∀ i < 2 * n, 5 * n + 2 ≤ t i ∧ t i ≤ 10 * n - 3

namespace Plan

variable (a : Plan)

private abbrev board := draw a.n a.t a.v
private abbrev lab (r c : ℕ) := (ink a.n a.t a.v r c).1
private abbrev dir (r c : ℕ) := (ink a.n a.t a.v r c).2
private abbrev In (r c : ℕ) := r ≤ 20 * a.n + 2 ∧ c < 10 * a.n

private theorem rows : DosunFuwari.rows a.board.1 = 20 * a.n + 3 := by
  simp [board, draw, DosunFuwari.rows, table]

private theorem cols : DosunFuwari.cols a.board.1 = 10 * a.n := table_cols _ (by omega)

private def atRC (r c : ℕ) : Cell a.board :=
  (⟨r % DosunFuwari.rows a.board.1, Nat.mod_lt _ (by rw [a.rows]; omega)⟩,
    ⟨c % DosunFuwari.cols a.board.1, Nat.mod_lt _ (by rw [a.cols]; have := a.pos; omega)⟩)

private theorem coords {r c : ℕ} (h : a.In r c) :
    (a.atRC r c).1.val = r ∧ (a.atRC r c).2.val = c := by
  simp only [atRC, a.rows, a.cols, Nat.mod_eq_of_lt (show r < 20 * a.n + 3 by omega),
    Nat.mod_eq_of_lt h.2, and_self]

private theorem inside (p : Cell a.board) : a.In p.1 p.2 := by
  have hr := p.1.isLt
  have hc := p.2.isLt
  exact ⟨by have := a.rows; omega, by have := a.cols; omega⟩

private theorem at_coords (p : Cell a.board) : a.atRC p.1 p.2 = p :=
  Prod.ext (Fin.ext (a.coords (a.inside p)).1) (Fin.ext (a.coords (a.inside p)).2)

private theorem read_lab (p : Cell a.board) : DosunFuwari.label a.board.1 p = a.lab p.1 p.2 := by
  have h := a.inside p
  exact table_get (h := 20 * a.n + 3) (w := 10 * a.n) (fun r c => a.lab r c) (by omega) h.2

private theorem read_dir (p : Cell a.board) : arrow a.board p = a.dir p.1 p.2 := by
  have h := a.inside p
  exact table_get (h := 20 * a.n + 3) (w := 10 * a.n) (fun r c => a.dir r c) (by omega) h.2

private theorem at_lab {r c : ℕ} (h : a.In r c) :
    DosunFuwari.label a.board.1 (a.atRC r c) = a.lab r c := by
  rw [a.read_lab, (a.coords h).1, (a.coords h).2]

private def Next (r c s d : ℕ) : Prop :=
  ((r + 1 = s ∨ s + 1 = r) ∧ c = d) ∨ ((c + 1 = d ∨ d + 1 = c) ∧ r = s)

private theorem next_iff (p q : Cell a.board) :
    (DosunFuwari.grid _ _).Adj p q ↔ Next p.1 p.2 q.1 q.2 := by
  simp only [DosunFuwari.grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
    Fin.ext_iff, Next]

private def Wire (r c : ℕ) : Prop :=
  (r = 20 * a.n + 2 ∧ (c % 10 ≠ 6 ∧ c % 10 ≠ 7 ∨ a.v (c / 10) = a.v (c / 10 + 1))) ∨
  (r < 20 * a.n + 2 ∧ c % 5 = 0 ∧ 2 * a.t (c / 5) ≤ r)

private def Filler (r c : ℕ) : Prop :=
  0 < r ∧ r < 20 * a.n + 2 ∧
    (c % 5 = 2 ∨ c % 5 = 3 ∨ (c % 5 < 2 ∧ r % 2 = 0 ∧ r < 2 * a.t (c / 5)))

variable {a} {r c s d : ℕ}

private theorem white (h : a.In r c) (hw : a.lab r c ≠ 0) :
    (r = 0 ∧ a.lab r c = 1) ∨ (a.Wire r c ∧ a.lab r c = dom r c) ∨
    (a.Filler r c ∧ a.lab r c = gap (c / 5)) := by
  unfold lab ink at *
  unfold Wire Filler
  split_ifs at * <;> omega

private theorem top (a : Plan) (c : ℕ) : a.lab 0 c = 1 := by simp [lab, ink]

private theorem wire_lab (h : a.In r c) (hw : a.Wire r c) : a.lab r c = dom r c := by
  have := a.depth (c / 5) (by omega)
  unfold Wire at hw
  unfold lab ink
  split_ifs <;> first | rfl | omega

private theorem filler_lab (hf : a.Filler r c) : a.lab r c = gap (c / 5) := by
  unfold Filler at hf
  unfold lab ink
  split_ifs <;> first | rfl | omega

private theorem wire_eq (h : a.In r c) (hw : a.Wire r c) (k : a.In s d)
    (he : a.lab s d = a.lab r c) : a.Wire s d ∧ r / 2 = s / 2 ∧ c / 2 = d / 2 := by
  rw [wire_lab h hw] at he
  rcases white k (by rw [he]; unfold dom; omega) with ht | ⟨hw', h'⟩ | hf
  · unfold dom at he; omega
  · refine ⟨hw', Nat.pair_eq_pair.mp ?_⟩
    unfold dom at he h'
    omega
  · unfold dom at he; unfold gap at hf; omega

private theorem top_eq (k : a.In s d) (he : a.lab s d = 1) : s = 0 := by
  rcases white k (by omega) with ht | hw | hf
  · exact ht.1
  · unfold dom at hw; omega
  · unfold gap at hf; omega

private theorem wire_near (hw : a.Wire r c) (hw' : a.Wire s d)
    (hr : r / 2 = s / 2) (hc : c / 2 = d / 2) : (r = s ∧ c = d) ∨ Next r c s d := by
  unfold Wire at hw hw'
  unfold Next
  omega

private theorem filler_eq (hf : a.Filler r c) (k : a.In s d)
    (he : a.lab s d = a.lab r c) : a.Filler s d ∧ d / 5 = c / 5 := by
  rw [filler_lab hf] at he
  rcases white k (by rw [he]; unfold gap; omega) with ht | hw | hf'
  · unfold gap at he; omega
  · unfold gap at he; unfold dom at hw; omega
  · unfold gap at he hf'; exact ⟨hf'.1, by omega⟩

private abbrev Link (a : Plan) (r c s d : ℕ) :=
  (DosunFuwari.roomGraph a.board.1).Reachable (a.atRC r c) (a.atRC s d)

private theorem link_step (h : a.In r c) (k : a.In s d) (he : a.lab r c = a.lab s d)
    (ha : Next r c s d) : a.Link r c s d := by
  have hg : (DosunFuwari.grid _ _).Adj (a.atRC r c) (a.atRC s d) := by
    rw [a.next_iff, (a.coords h).1, (a.coords h).2, (a.coords k).1, (a.coords k).2]
    exact ha
  apply SimpleGraph.Adj.reachable
  refine ⟨hg, hg.ne, .inl ?_⟩
  simp only [a.at_lab h, a.at_lab k, he]

private theorem link_top (hc : c < 10 * a.n) : a.Link 0 0 0 c := by
  induction c with
  | zero => exact .rfl
  | succ c ih =>
    exact (ih (by omega)).trans (link_step (r := 0) (c := c) (by unfold In; omega)
      ⟨by omega, hc⟩ (by rw [a.top, a.top]) (.inr ⟨.inl rfl, rfl⟩))

private theorem link_filler (h : a.In r c) (hf : a.Filler r c) :
    a.Link 1 (5 * (c / 5) + 2) r c := by
  let b := 5 * (c / 5) + 2
  have step {x y z w : ℕ} (hy : y / 5 = c / 5) (hw : w / 5 = c / 5)
      (h₁ : a.Filler x y) (h₂ : a.Filler z w) (hn : Next x y z w) : a.Link x y z w := by
    apply link_step _ _ _ hn
    · unfold Filler at h₁; unfold In; omega
    · unfold Filler at h₂; unfold In; omega
    · rw [filler_lab h₁, filler_lab h₂, hy, hw]
  have spine (x : ℕ) (hx : 1 ≤ x) (hx' : x < 20 * a.n + 2) : a.Link 1 b x b := by
    induction x, hx using Nat.le_induction with
    | base => exact .rfl
    | succ x hx ih =>
      exact (ih (by omega)).trans (step (by unfold b; omega) (by unfold b; omega)
        ⟨hx, by omega, .inl (by unfold b; omega)⟩
        ⟨by omega, hx', .inl (by unfold b; omega)⟩ (.inl ⟨.inl rfl, rfl⟩))
  have hb : a.Filler r b := ⟨hf.1, hf.2.1, .inl (by unfold b; omega)⟩
  refine (spine r hf.1 hf.2.1).trans ?_
  by_cases he : b = c
  · rw [he]
  by_cases hz : c % 5 = 0
  · have hq : (c + 1) / 5 = c / 5 := by omega
    have hf' : a.Filler r (c + 1) := by unfold Filler at *; rw [hq]; omega
    exact (step (by unfold b; omega) hq hb hf' (by unfold b Next; omega)).trans
      (step hq rfl hf' hf (by unfold Next; omega))
  · exact step (by unfold b; omega) rfl hb hf (by unfold Filler at hf; unfold b Next; omega)

private theorem connected (h : a.In r c) (k : a.In s d) (hw : a.lab r c ≠ 0)
    (he : a.lab s d = a.lab r c) : a.Link r c s d := by
  rcases white h hw with ⟨rfl, ht⟩ | ⟨hw', -⟩ | ⟨hf, -⟩
  · have := top_eq k (he.trans ht)
    subst s
    exact (link_top h.2).symm.trans (link_top k.2)
  · obtain ⟨hw'', hr, hc⟩ := wire_eq h hw' k he
    rcases wire_near hw' hw'' hr hc with ⟨rfl, rfl⟩ | hn
    · exact .rfl
    · exact link_step h k he.symm hn
  · obtain ⟨hf', hi⟩ := filler_eq hf k he
    have h' := link_filler k hf'
    rw [hi] at h'
    exact (link_filler h hf).symm.trans h'

private theorem formed (a : Plan) : WellFormed a.board := by
  have rules (x y : ℕ) : a.dir x y < 4 ∧ (a.lab x y ≠ 0 → a.dir x y = 0) := by
    unfold lab dir ink
    split_ifs <;> omega
  refine ⟨⟨by rw [a.rows]; omega, by rw [a.cols]; have := a.pos; omega, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [a.cols]; exact table_rect _
  · intro p q hp he
    rw [a.read_lab] at hp
    rw [a.read_lab, a.read_lab] at he
    simpa only [Link, at_coords] using connected (a.inside p) (a.inside q) hp he.symm
  · rw [a.rows]; simp [board, draw, table]
  · rw [a.cols]; exact table_rect _
  · intro row hrow e he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp he
    exact (rules x y).1
  · intro p
    rw [a.read_lab, a.read_dir]
    exact (rules _ _).2

/-! ### Room sizes -/

private theorem size_le (p : Cell a.board) (f : ℕ → ℕ → ℕ) (m : ℕ)
    (bound : ∀ x y, a.In x y → a.lab x y = a.lab p.1 p.2 → f x y < m)
    (inj : ∀ x y z w, a.In x y → a.In z w → a.lab x y = a.lab p.1 p.2 →
      a.lab z w = a.lab p.1 p.2 → f x y = f z w → x = z ∧ y = w) : roomSize a.board p ≤ m := by
  unfold roomSize
  rw [← Finset.card_range m]
  apply Finset.card_le_card_of_injOn (fun q : Cell a.board => f q.1 q.2)
  · intro q hq
    exact Finset.mem_range.mpr (bound _ _ (a.inside q) (by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, a.read_lab]
        using hq))
  · intro q hq u hu he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, a.read_lab] at hq hu
    obtain ⟨hr, hc⟩ := inj _ _ _ _ (a.inside q) (a.inside u) hq hu he
    exact Prod.ext (Fin.ext hr) (Fin.ext hc)

private theorem size_top (p : Cell a.board) (hp : p.1.val = 0) :
    roomSize a.board p ≤ 10 * a.n := by
  apply size_le p (fun _ y => y) _ (fun _ _ h _ => h.2)
  intro x y z w h k hx hz he
  rw [hp, a.top] at hx hz
  exact ⟨(top_eq h hx).trans (top_eq k hz).symm, he⟩

private theorem size_wire (p : Cell a.board) (hp : a.Wire p.1 p.2) : roomSize a.board p ≤ 2 := by
  apply size_le p (fun x y => (x + y) % 2) _ (by intros; omega)
  intro x y z w h k hx hz he
  obtain ⟨hw, h₁, h₂⟩ := wire_eq (a.inside p) hp h hx
  obtain ⟨hw', h₃, h₄⟩ := wire_eq (a.inside p) hp k hz
  have := wire_near hw hw' (h₁.symm.trans h₃) (h₂.symm.trans h₄)
  unfold Next at this
  omega

private theorem size_ge (p : Cell a.board) (f : ℕ → ℕ → ℕ) (m : ℕ)
    (surj : ∀ j < m, ∃ x y, a.In x y ∧ a.lab x y = a.lab p.1 p.2 ∧ f x y = j) :
    m ≤ roomSize a.board p := by
  rw [← Finset.card_range m]
  unfold roomSize
  apply Finset.card_le_card_of_surjOn (fun q : Cell a.board => f q.1 q.2)
  intro j hj
  obtain ⟨x, y, hin, hl, he⟩ := surj j (Finset.mem_range.mp hj)
  exact ⟨a.atRC x y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [a.at_lab hin, a.read_lab, hl]⟩, by simp only [(a.coords hin).1, (a.coords hin).2, he]⟩

private theorem top_size (p : Cell a.board) (hp : p.1.val = 0) :
    10 * a.n ≤ roomSize a.board p := by
  apply size_ge p (fun _ y => y)
  exact fun j hj => ⟨0, j, ⟨by omega, hj⟩, by rw [hp, a.top, a.top], rfl⟩

private theorem wire_size (p : Cell a.board) (hp : a.Wire p.1 p.2) : 2 ≤ roomSize a.board p := by
  have hin := a.inside p
  rcases hp with ⟨he, hv⟩ | ⟨hr, hc, ht⟩
  · apply size_ge p (fun _ y => y % 2)
    intro j hj
    let y := 2 * (p.2.val / 2) + j
    have hy : y / 10 = p.2.val / 10 := by unfold y; omega
    have h : a.In p.1 y := by unfold y In; omega
    have hw : a.Wire p.1 y := .inl ⟨he, by rw [hy]; unfold y; omega⟩
    refine ⟨p.1, y, h, ?_, by unfold y; omega⟩
    rw [wire_lab h hw, wire_lab hin (.inl ⟨he, hv⟩)]
    unfold dom
    rw [show y / 2 = p.2.val / 2 by unfold y; omega]
  · apply size_ge p (fun x _ => x % 2)
    intro j hj
    let x := 2 * (p.1.val / 2) + j
    have h : a.In x p.2 := by unfold x In; omega
    have hw : a.Wire x p.2 := .inr ⟨by unfold x; omega, hc, by unfold x; omega⟩
    refine ⟨x, p.2, h, ?_, by unfold x; omega⟩
    rw [wire_lab h hw, wire_lab hin (.inr ⟨hr, hc, ht⟩)]
    unfold dom
    rw [show x / 2 = p.1.val / 2 by unfold x; omega]

private theorem filler_size (p : Cell a.board) (hp : a.Filler p.1 p.2) :
    2 * a.t (p.2 / 5) - 2 + 2 * (20 * a.n + 1) ≤ roomSize a.board p := by
  let i := p.2.val / 5
  let b := 2 * a.t i - 2
  have h := a.inside p
  have hi : i < 2 * a.n := by unfold i; omega
  have ht := a.depth i hi
  let index := fun (x y : ℕ) => if y % 5 < 2 then x - 2 + y % 5
    else if y % 5 = 2 then b + x - 1 else b + (20 * a.n + 1) + x - 1
  apply size_ge p index
  intro j hj
  have spot (x y : ℕ) (hy : y / 5 = i) (hf : a.Filler x y) (he : index x y = j) :
      ∃ x y, a.In x y ∧ a.lab x y = a.lab p.1 p.2 ∧ index x y = j := by
    refine ⟨x, y, ⟨hf.2.1.le, by omega⟩, ?_, he⟩
    rw [filler_lab hf, filler_lab hp, hy]
  change j < b + 2 * (20 * a.n + 1) at hj
  by_cases hj' : j < b
  · refine spot (2 * (j / 2) + 2) (5 * i + j % 2) (by omega) ?_ ?_
    · unfold Filler
      rw [show (5 * i + j % 2) / 5 = i by omega]
      unfold b at hj'; omega
    · unfold index; split_ifs <;> omega
  by_cases hj'' : j < b + (20 * a.n + 1)
  · exact spot (j - b + 1) (5 * i + 2) (by omega) ⟨by omega, by omega, .inl (by omega)⟩
      (by unfold index; split_ifs <;> omega)
  · exact spot (j - b - (20 * a.n + 1) + 1) (5 * i + 3) (by omega)
      ⟨by omega, by omega, .inr (.inl (by omega))⟩ (by unfold index; split_ifs <;> omega)

/-! ### Reading the bits and the top permutation from a solution -/

private def phase (x i : ℕ) := if i % 2 = 0 then x else 3 - x

private structure Fits (a : Plan) (X Y : ℕ → ℕ) : Prop where
  bits : ∀ i < a.n, 1 ≤ X i ∧ X i ≤ 2
  same : ∀ i, i + 1 < a.n → a.v i = a.v (i + 1) → X i = X (i + 1)
  bound : ∀ c < 10 * a.n, 1 ≤ Y c ∧ Y c ≤ 10 * a.n
  inj : ∀ c < 10 * a.n, ∀ d < 10 * a.n, Y c = Y d → c = d
  chain : ∀ i < 2 * a.n, a.t i + phase (X (i / 2)) i ≤ Y (5 * i)

private theorem wire_bounds {f : Cell a.board → ℕ} (hs : Solves a.board f) (h : a.In r c)
    (hw : a.Wire r c) : 1 ≤ f (a.atRC r c) ∧ f (a.atRC r c) ≤ 2 := by
  have h' := hs.1 (a.atRC r c) (by rw [a.at_lab h, wire_lab h hw]; unfold dom; omega)
  exact ⟨h'.1, h'.2.trans (size_wire _ (by rw [(a.coords h).1, (a.coords h).2]; exact hw))⟩

private theorem propagate {f : Cell a.board → ℕ} (hs : Solves a.board f)
    (h : a.In r c) (hw : a.Wire r c) (k : a.In s d) (hw' : a.Wire s d) (hn : Next r c s d) :
    phase (f (a.atRC r c)) (r + c) = phase (f (a.atRC s d)) (s + d) := by
  have hg : (DosunFuwari.grid _ _).Adj (a.atRC r c) (a.atRC s d) := by
    rw [a.next_iff, (a.coords h).1, (a.coords h).2, (a.coords k).1, (a.coords k).2]
    exact hn
  have h₁ := wire_bounds hs h hw
  have h₂ := wire_bounds hs k hw'
  have hl : DosunFuwari.label a.board.1 (a.atRC r c) ≠ 0 := by
    rw [a.at_lab h, wire_lab h hw]; unfold dom; omega
  have hl' : DosunFuwari.label a.board.1 (a.atRC s d) ≠ 0 := by
    rw [a.at_lab k, wire_lab k hw']; unfold dom; omega
  have ne : f (a.atRC r c) ≠ f (a.atRC s d) := by
    by_cases he : DosunFuwari.label a.board.1 (a.atRC r c) =
        DosunFuwari.label a.board.1 (a.atRC s d)
    · exact hs.2.1 _ _ hl he.symm hg.ne
    · exact hs.2.2.2 _ _ hg hl hl' he
  unfold Next at hn
  unfold phase; split_ifs <;> omega

private theorem climb {f : Cell a.board → ℕ} (hs : Solves a.board f) {i : ℕ} (hi : i < 2 * a.n)
    (j : ℕ) (hj : j ≤ a.t i) :
    j + f (a.atRC (2 * j) (5 * i)) ≤ f (a.atRC 0 (5 * i)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht := a.depth i hi
    have ht' : 2 * j + 1 < 2 * a.t i := by omega
    have hx : a.In (2 * j + 1) (5 * i) := by unfold In; omega
    have hy : a.In (2 * (j + 1)) (5 * i) := by unfold In; omega
    have hz : a.In (2 * j) (5 * i) := by unfold In; omega
    have hp : a.lab (2 * j + 1) (5 * i) = 0 ∧ a.dir (2 * j + 1) (5 * i) = 0 := by
      simp [lab, dir, ink, show 2 * j ≠ 20 * a.n + 1 by omega, ht']
    obtain ⟨q, hq, _, hbig⟩ := hs.2.2.1 _ ((a.at_lab hx).trans hp.1)
    rw [a.read_dir, (a.coords hx).1, (a.coords hx).2, hp.2] at hq
    have hq' : q = a.atRC (2 * j) (5 * i) := by
      unfold PointsAt at hq
      have hc := a.coords hz
      have hc' := a.coords hx
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    subst q
    have hn : (DosunFuwari.grid _ _).Adj (a.atRC (2 * j + 1) (5 * i))
        (a.atRC (2 * (j + 1)) (5 * i)) := by
      rw [a.next_iff, (a.coords hx).1, (a.coords hx).2, (a.coords hy).1, (a.coords hy).2]
      exact .inl ⟨.inl (by omega), rfl⟩
    have hne : a.atRC (2 * (j + 1)) (5 * i) ≠ a.atRC (2 * j) (5 * i) := by
      intro he
      have := (a.coords hy).1
      rw [he, (a.coords hz).1] at this
      omega
    have hl : DosunFuwari.label a.board.1 (a.atRC (2 * (j + 1)) (5 * i)) ≠ 0 := by
      rw [a.at_lab hy]
      unfold lab ink
      rw [show 5 * i / 5 = i by omega]
      split_ifs <;> simp only [gap, dom] <;> omega
    have := hbig _ hn hne hl
    specialize ih (by omega)
    omega

private theorem read_solution (a : Plan) (hs : MakaroFeasible a.board) : ∃ X Y, a.Fits X Y := by
  obtain ⟨f, hf⟩ := hs
  let b := 20 * a.n + 2
  let X := fun i => f (a.atRC b (10 * i))
  have across (i j : ℕ) (hj : j ≤ 10) (hc : 10 * i + j < 10 * a.n)
      (hv : j ≤ 5 ∨ a.v i = a.v (i + 1)) :
      X i = phase (f (a.atRC b (10 * i + j))) (b + (10 * i + j)) := by
    have wire (k : ℕ) (hk : k ≤ j) : a.Wire b (10 * i + k) := by
      refine .inl ⟨rfl, ?_⟩
      by_cases hk' : k < 10
      · rw [show (10 * i + k) / 10 = i by omega]; omega
      · exact .inl (by omega)
    induction j with
    | zero => simp [X, phase, b, show (20 * a.n + 2 + 10 * i) % 2 = 0 by omega]
    | succ j ih =>
      refine (ih (by omega) (by omega) (by omega) ?_).trans ?_
      · exact fun k hk => wire k (by omega)
      · exact propagate hf ⟨le_rfl, by omega⟩ (wire j (by omega)) ⟨le_rfl, hc⟩
          (wire _ le_rfl) (.inr ⟨.inl (by omega), rfl⟩)
  refine ⟨X, fun c => f (a.atRC 0 c), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact wire_bounds hf ⟨le_rfl, by omega⟩ (.inl ⟨rfl, .inl (by omega)⟩)
  · intro i hi he
    have h := across i 10 le_rfl (by omega) (.inr he)
    rw [phase, ite_eq_left (by unfold b; omega), show 10 * i + 10 = 10 * (i + 1) by omega] at h
    exact h
  · intro x hx
    have h : a.In 0 x := ⟨by omega, hx⟩
    have hb := hf.1 (a.atRC 0 x) (by rw [a.at_lab h, a.top]; decide)
    exact ⟨hb.1, hb.2.trans (size_top _ (a.coords h).1)⟩
  · intro x hx y hy he
    have h : a.In 0 x := ⟨by omega, hx⟩
    have k : a.In 0 y := ⟨by omega, hy⟩
    have hp : a.atRC 0 x = a.atRC 0 y := by
      by_contra hn
      exact hf.2.1 _ _ (by rw [a.at_lab h, a.top]; decide)
        (by rw [a.at_lab k, a.at_lab h, a.top, a.top]) hn he
    exact (a.coords h).2.symm.trans ((congrArg (fun p : Cell a.board => p.2.val) hp).trans
      (a.coords k).2)
  · intro i hi
    have ht := a.depth i hi
    have hor := across (i / 2) (5 * (i % 2)) (by omega) (by omega) (.inl (by omega))
    rw [show 10 * (i / 2) + 5 * (i % 2) = 5 * i by omega] at hor
    have wire (x : ℕ) (h₁ : 2 * a.t i ≤ x) (h₂ : x ≤ b) : a.Wire x (5 * i) := by
      by_cases he : x = b
      · exact .inl ⟨he, .inl (by omega)⟩
      · exact .inr ⟨by unfold b at *; omega, by omega, by rw [show 5 * i / 5 = i by omega]; omega⟩
    have vert (x : ℕ) (hx : 2 * a.t i ≤ x) (hx' : x ≤ b) :
        phase (f (a.atRC (2 * a.t i) (5 * i))) (2 * a.t i + 5 * i) =
          phase (f (a.atRC x (5 * i))) (x + 5 * i) := by
      induction x, hx using Nat.le_induction with
      | base => rfl
      | succ x hx ih =>
        exact (ih (by omega)).trans (propagate hf ⟨by unfold b at *; omega, by omega⟩
          (wire x hx (by omega)) ⟨hx', by omega⟩ (wire _ (by omega) hx') (.inl ⟨.inl rfl, rfl⟩))
    have hb : 2 * a.t i ≤ b := by unfold b; omega
    have hv := hor.trans (vert b hb le_rfl).symm
    have hh := wire_bounds hf ⟨hb, by omega⟩ (wire _ le_rfl hb)
    have := climb hf hi (a.t i) le_rfl
    rw [hv]
    unfold phase; split_ifs <;> omega

/-! ### Filling a board from the bits and the top permutation -/

-- Only the last two columns of a block of ten may belong to the next variable.
private def group (a : Plan) (c : ℕ) := min ((c + 2) / 10) (a.n - 1)

-- The chain uses x+1 through x+t-1. Its connecting cells use the remaining numbers up
-- to 2t-2. Each spine column then gets a consecutive block of 20n+1 larger numbers.
private def side (x t n r k : ℕ) :=
  if k = 0 then x + t - r / 2
  else if k = 1 then if r / 2 ≤ x then r / 2 else r / 2 + t - 1
  else if k = 2 then 2 * t - 2 + r else 2 * t - 2 + (20 * n + 1) + r

private def fill (a : Plan) (X Y : ℕ → ℕ) (r c : ℕ) :=
  if r = 0 then Y c
  else if a.lab r c = gap (c / 5) then
    side (phase (X (c / 5 / 2)) (c / 5)) (a.t (c / 5)) a.n r (c % 5)
  else phase (X (a.group c)) (r + c)

variable {X Y : ℕ → ℕ}

private theorem fill_top (a : Plan) (X Y : ℕ → ℕ) (c : ℕ) : a.fill X Y 0 c = Y c := by
  simp [fill]

private theorem fill_wire (h : a.In r c) (hw : a.Wire r c) :
    a.fill X Y r c = phase (X (a.group c)) (r + c) := by
  have := a.depth (c / 5) (by omega)
  rw [fill, wire_lab h hw]
  unfold Wire at hw
  unfold gap dom
  split_ifs <;> first | rfl | omega

private theorem fill_filler (hf : a.Filler r c) : a.fill X Y r c =
    side (phase (X (c / 5 / 2)) (c / 5)) (a.t (c / 5)) a.n r (c % 5) := by
  rw [fill, ite_eq_right (by have := hf.1; omega), filler_lab hf, ite_eq_left rfl]

private theorem phase_bounds {i x : ℕ} (hx : 1 ≤ x ∧ x ≤ 2) :
    1 ≤ phase x i ∧ phase x i ≤ 2 := by unfold phase; split <;> omega

private theorem fill_wire_bounds (e : a.Fits X Y) (h : a.In r c) (hw : a.Wire r c) :
    1 ≤ a.fill X Y r c ∧ a.fill X Y r c ≤ 2 := by
  rw [fill_wire h hw]
  exact phase_bounds (e.bits _ (by unfold group; have := a.pos; omega))

private theorem fill_filler_bounds (e : a.Fits X Y) (h : a.In r c) (hf : a.Filler r c) :
    1 ≤ a.fill X Y r c ∧ a.fill X Y r c ≤ 2 * a.t (c / 5) - 2 + 2 * (20 * a.n + 1) ∧
    (c % 5 < 2 → a.fill X Y r c ≤ 2 * a.t (c / 5) - 2) ∧
    (c % 5 = 0 → a.fill X Y r c ≤ 10 * a.n) ∧
    (2 ≤ c % 5 → 2 * a.t (c / 5) - 2 < a.fill X Y r c) := by
  have := a.depth (c / 5) (by omega)
  have hx := phase_bounds (i := c / 5) (e.bits (c / 5 / 2) (by omega))
  rw [fill_filler hf]
  unfold Filler at hf
  unfold side; split_ifs <;> omega

private theorem filler_inj (e : a.Fits X Y) (h : a.In r c) (hf : a.Filler r c)
    (hf' : a.Filler s d) (hi : d / 5 = c / 5) (he : a.fill X Y r c = a.fill X Y s d) :
    r = s ∧ c = d := by
  have := a.depth (c / 5) (by omega)
  have hx := phase_bounds (i := c / 5) (e.bits (c / 5 / 2) (by omega))
  rw [fill_filler hf, fill_filler hf', hi] at he
  unfold Filler at hf hf'
  rw [hi] at hf'
  unfold side at he
  split_ifs at he <;> omega

private theorem wire_diff (e : a.Fits X Y) (hw : a.Wire r c) (hw' : a.Wire s d)
    (h : a.In r c) (k : a.In s d) (hn : Next r c s d) : a.fill X Y r c ≠ a.fill X Y s d := by
  have shift {u v x y : ℕ} (hu : a.Wire u x) (hv : a.Wire v y) (hadj : Next u x v y)
      (hle : x ≤ y) : X (a.group x) = X (a.group y) := by
    by_cases he : a.group x = a.group y
    · rw [he]
    unfold Wire at hu hv
    unfold Next at hadj
    have hg : a.group x = x / 10 ∧ a.group y = x / 10 + 1 ∧ x % 10 = 7 ∧
        x / 10 + 1 < a.n ∧ u = 20 * a.n + 2 := by unfold group at *; omega
    rw [hg.1, hg.2.1]
    exact e.same _ hg.2.2.2.1 (by omega)
  have he : X (a.group c) = X (a.group d) := by
    rcases le_total c d with hle | hle
    · exact shift hw hw' hn hle
    · exact (shift hw' hw (by unfold Next at *; omega) hle).symm
  rw [fill_wire h hw, fill_wire k hw', he]
  have := e.bits (a.group d) (by unfold group; have := a.pos; omega)
  unfold Next at hn
  unfold phase; split_ifs <;> omega

private theorem fill_inj (e : a.Fits X Y) (h : a.In r c) (k : a.In s d)
    (hw : a.lab r c ≠ 0) (hl : a.lab s d = a.lab r c) (he : a.fill X Y r c = a.fill X Y s d) :
    r = s ∧ c = d := by
  rcases white h hw with ⟨rfl, ht⟩ | ⟨hw', -⟩ | ⟨hf, -⟩
  · have := top_eq k (hl.trans ht)
    subst s
    rw [fill_top, fill_top] at he
    exact ⟨rfl, e.inj _ h.2 _ k.2 he⟩
  · obtain ⟨hw'', hr, hc⟩ := wire_eq h hw' k hl
    exact (wire_near hw' hw'' hr hc).resolve_right fun hn => wire_diff e hw' hw'' h k hn he
  · obtain ⟨hf', hi⟩ := filler_eq hf k hl
    exact filler_inj e h hf hf' hi he

private theorem filler_border (h : a.In r c) (hf : a.Filler r c) (hn : Next r c s d)
    (ho : s = 0 ∨ a.Wire s d) : 2 ≤ c % 5 := by
  unfold Filler at hf
  unfold Next at hn
  unfold Wire at ho
  by_contra! hlt
  have hd : s = 0 ∨ s = 20 * a.n + 2 ∨ d / 5 = c / 5 := by omega
  rcases hd with h₁ | h₂ | h₃
  · omega
  · have := a.depth (c / 5) (by omega); omega
  · rw [h₃] at ho; omega

private theorem fill_adj (e : a.Fits X Y) (h : a.In r c) (k : a.In s d)
    (hw : a.lab r c ≠ 0) (hw' : a.lab s d ≠ 0) (hn : Next r c s d)
    (hl : a.lab r c ≠ a.lab s d) : a.fill X Y r c ≠ a.fill X Y s d := by
  have border {x y z w : ℕ} (h₁ : a.In x y) (h₂ : a.In z w) (hf : a.Filler x y)
      (ha : Next x y z w) (ho : z = 0 ∨ a.Wire z w) : a.fill X Y z w < a.fill X Y x y := by
    have hb := (fill_filler_bounds e h₁ hf).2.2.2.2 (filler_border h₁ hf ha ho)
    have := a.depth (y / 5) (by omega)
    rcases ho with rfl | hz
    · rw [fill_top]; have := e.bound _ h₂.2; omega
    · have := fill_wire_bounds e h₂ hz; omega
  have hn' : Next s d r c := by unfold Next at *; omega
  rcases white h hw with ⟨hr, ht⟩ | ⟨hu, -⟩ | ⟨hf, hg⟩ <;>
    rcases white k hw' with ⟨hs, ht'⟩ | ⟨hv, -⟩ | ⟨hf', hg'⟩
  · omega
  · have := a.depth (d / 5) (by omega); unfold Wire at hv; unfold Next at hn; omega
  · exact (border k h hf' hn' (.inl hr)).ne
  · have := a.depth (c / 5) (by omega); unfold Wire at hu; unfold Next at hn; omega
  · exact wire_diff e hu hv h k hn
  · exact (border k h hf' hn' (.inr hu)).ne
  · exact (border h k hf hn (.inl hs)).ne'
  · exact (border h k hf hn (.inr hv)).ne'
  · have hi : d / 5 = c / 5 := by unfold Filler at *; unfold Next at *; omega
    rw [hg, hg', hi] at hl
    contradiction

-- In a chain, row 2j has value x+t-j, except that the top can be larger.
private theorem chain_value (X Y : ℕ → ℕ) (h : a.In r c) (hc : c % 5 = 0)
    (hr : r % 2 = 0) (ht : r ≤ 2 * a.t (c / 5)) :
    a.lab r c ≠ 0 ∧ (r = 0 ∨
      a.fill X Y r c = phase (X (c / 5 / 2)) (c / 5) + a.t (c / 5) - r / 2) := by
  have hb := a.depth (c / 5) (by omega)
  by_cases hz : r = 0
  · exact ⟨by rw [hz, top]; decide, .inl hz⟩
  by_cases he : r = 2 * a.t (c / 5)
  · have hw : a.Wire r c := .inr ⟨by omega, hc, he.ge⟩
    refine ⟨by rw [wire_lab h hw]; unfold dom; omega, .inr ?_⟩
    rw [fill_wire h hw, show a.group c = c / 5 / 2 by unfold group; omega]
    unfold phase; split_ifs <;> omega
  · have hf : a.Filler r c := ⟨by omega, by omega, .inr (.inr ⟨by omega, hr, by omega⟩)⟩
    exact ⟨by rw [filler_lab hf]; unfold gap; omega, .inr (by rw [fill_filler hf, side,
      ite_eq_left hc])⟩

private def Wins (a : Plan) (X Y : ℕ → ℕ) (r c : ℕ) :=
  ∃ x y, a.In x y ∧ a.lab x y ≠ 0 ∧
    ((a.dir r c = 0 ∧ y = c ∧ x + 1 = r) ∨ (a.dir r c = 1 ∧ x = r ∧ c + 1 = y) ∨
      (a.dir r c = 3 ∧ x = r ∧ y + 1 = c)) ∧
    ∀ z w, a.In z w → Next r c z w → ¬(z = x ∧ w = y) → a.lab z w ≠ 0 →
      a.fill X Y z w < a.fill X Y x y

private theorem chain_wins (e : a.Fits X Y) (h : a.In r c) (hc : c % 5 = 0)
    (hr : r % 2 ≠ 0) (ht : r < 2 * a.t (c / 5)) (hd : a.dir r c = 0) : a.Wins X Y r c := by
  have hb := a.depth (c / 5) (by omega)
  have hu : a.In (r - 1) c := ⟨by omega, h.2⟩
  have hl : a.In (r + 1) c := ⟨by omega, h.2⟩
  obtain ⟨hw, hx⟩ := chain_value X Y hu hc (by omega) (by omega)
  refine ⟨r - 1, c, hu, hw, .inl ⟨hd, rfl, by omega⟩, ?_⟩
  intro z w hz hn hne hwhite
  unfold Next at hn
  have hdwn : z = r + 1 ∧ w = c := by
    rcases white hz hwhite with hh | ⟨hw', -⟩ | ⟨hf, -⟩
    · omega
    · unfold Wire at hw'; omega
    · unfold Filler at hf; omega
  rw [hdwn.1, hdwn.2]
  have hb' := (chain_value X Y hl hc (by omega) (by omega)).2.resolve_left (by omega)
  have hbit := phase_bounds (i := c / 5) (e.bits (c / 5 / 2) (by omega))
  rcases hx with hzero | he
  · rw [hzero, fill_top]
    have hy := e.chain (c / 5) (by omega)
    rw [show 5 * (c / 5) = c by omega] at hy
    omega
  · omega

-- A side arrow always points at the high part of a filler room. A competing cell
-- in the next room can only be in its first column, whose value is at most the width.
private theorem side_wins (e : a.Fits X Y) (h : a.In r c) (hr : 0 < r)
    (hr' : r < 20 * a.n + 2) (hdir : (c % 5 = 1 ∧ a.dir r c = 1) ∨
      (c % 5 = 4 ∧ a.dir r c = 3)) : a.Wins X Y r c := by
  let y := if c % 5 = 1 then c + 1 else c - 1
  have hy : (c % 5 = 1 ∧ y = c + 1) ∨ (c % 5 = 4 ∧ y + 1 = c) := by
    unfold y; split <;> omega
  have k : a.In r y := by unfold In; omega
  have hf : a.Filler r y := ⟨hr, hr', by omega⟩
  refine ⟨r, y, k, by rw [filler_lab hf]; unfold gap; omega, by omega, ?_⟩
  intro z w hz hn hne hwhite
  have hb := (fill_filler_bounds e k hf).2.2.2.2 (by omega)
  have ht := a.depth (y / 5) (by omega)
  rcases white hz hwhite with ⟨rfl, -⟩ | ⟨hw, -⟩ | ⟨hf', -⟩
  · rw [fill_top]; have := e.bound _ hz.2; omega
  · have := fill_wire_bounds e hz hw; omega
  · have hval := (fill_filler_bounds e hz hf').2.2
    unfold Next at hn
    unfold Filler at hf'
    by_cases hw : w % 5 = 0
    · have := hval.2.1 hw; omega
    · have := hval.1 (by omega)
      rw [show w / 5 = y / 5 by omega] at this
      omega

private theorem arrows (e : a.Fits X Y) (h : a.In r c) (hl : a.lab r c = 0) : a.Wins X Y r c := by
  have hr : 0 < r := by by_contra! hz; rw [show r = 0 by omega, top] at hl; omega
  by_cases he : r = 20 * a.n + 2
  · have hcut : a.v (c / 10) ≠ a.v (c / 10 + 1) ∧
        ((c % 10 = 6 ∧ a.dir r c = 3) ∨ (c % 10 = 7 ∧ a.dir r c = 0)) := by
      unfold lab dir ink at *; split_ifs at * <;> simp only [dom] at hl <;> omega
    have black (z w : ℕ) (hz : z = r) (hw : w / 10 = c / 10) (hm : w % 10 = 6 ∨ w % 10 = 7) :
        a.lab z w = 0 := by
      unfold lab ink; rw [hz, hw]; split_ifs <;> first | rfl | omega
    rcases hcut.2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · have k : a.In r (c - 1) := by unfold In; omega
      have hw : a.Wire r (c - 1) := .inl ⟨he, .inl (by omega)⟩
      refine ⟨r, c - 1, k, by rw [wire_lab k hw]; unfold dom; omega,
        .inr (.inr ⟨hd, rfl, by omega⟩), ?_⟩
      intro z w hz hn hne hwhite
      unfold Next at hn
      by_cases hzr : z = r
      · exact (hwhite (black _ _ hzr (by omega) (by omega))).elim
      · rcases white hz hwhite with ht | ⟨hu, -⟩ | ⟨hf, -⟩
        · omega
        · unfold Wire at hu; omega
        · unfold Filler at hf; omega
    · have k : a.In (r - 1) c := by unfold In; omega
      have hf : a.Filler (r - 1) c := ⟨by omega, by omega, .inl (by omega)⟩
      refine ⟨r - 1, c, k, by rw [filler_lab hf]; unfold gap; omega,
        .inl ⟨hd, rfl, by omega⟩, ?_⟩
      intro z w hz hn hne hwhite
      unfold Next at hn
      have hb := (fill_filler_bounds e k hf).2.2.2.2 (by omega)
      have := a.depth (c / 5) (by omega)
      rcases white hz hwhite with ht | ⟨hu, -⟩ | ⟨hf', -⟩
      · omega
      · have := fill_wire_bounds e hz hu; omega
      · unfold Filler at hf'; omega
  · have cases' : (c % 5 = 0 ∧ r % 2 ≠ 0 ∧ r < 2 * a.t (c / 5) ∧ a.dir r c = 0) ∨
        (c % 5 = 1 ∧ a.dir r c = 1) ∨ (c % 5 = 4 ∧ a.dir r c = 3) := by
      unfold lab dir ink at *; split_ifs at * <;> simp only [gap, dom] at hl <;> omega
    rcases cases' with ⟨hc, ho, ht, hd⟩ | hs
    · exact chain_wins e h hc ho ht hd
    · exact side_wins e h hr (by omega) hs

private theorem solution (e : a.Fits X Y) : MakaroFeasible a.board := by
  refine ⟨fun p => a.fill X Y p.1 p.2, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [a.read_lab] at hp
    have h := a.inside p
    rcases white h hp with ⟨ht, -⟩ | ⟨hw, -⟩ | ⟨hf, -⟩
    · have hb := e.bound _ h.2
      have hm := top_size p ht
      simp only [ht, fill_top]; omega
    · have hb := fill_wire_bounds e h hw
      exact ⟨hb.1, hb.2.trans (wire_size p hw)⟩
    · have hb := fill_filler_bounds e h hf
      exact ⟨hb.1, hb.2.1.trans (filler_size p hf)⟩
  · intro p q hp he hn heq
    rw [a.read_lab] at hp
    rw [a.read_lab, a.read_lab] at he
    have h := fill_inj e (a.inside p) (a.inside q) hp he heq
    exact hn (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · intro p hp
    rw [a.read_lab] at hp
    obtain ⟨x, y, h, hw, hd, hgt⟩ := arrows e (a.inside p) hp
    refine ⟨a.atRC x y, ?_, by rw [a.at_lab h]; exact hw, ?_⟩
    · simp only [a.read_dir, PointsAt, Fin.ext_iff, (a.coords h).1, (a.coords h).2]
      tauto
    · intro q hq hn hl
      rw [a.read_lab] at hl
      simp only [(a.coords h).1, (a.coords h).2]
      refine hgt _ _ (a.inside q) ((a.next_iff p q).mp hq) ?_ hl
      rintro ⟨hr, hc⟩
      exact hn (Prod.ext (Fin.ext (hr.trans (a.coords h).1.symm))
        (Fin.ext (hc.trans (a.coords h).2.symm)))
  · intro p q hn hp hq hl
    simp only [a.read_lab] at hp hq hl
    exact fill_adj e (a.inside p) (a.inside q) hp hq ((a.next_iff p q).mp hn) hl

end Plan

/-! ### Ordering occurrences by variable -/

private abbrev total (φ : CNF) := 3 * φ.length

private def literal (φ : CNF) (p : ℕ) : ℕ × Bool :=
  (φ.getD (p / 3) []).getD (p % 3) (0, false)

private def before (φ : CNF) (p q : ℕ) :=
  decide ((literal φ p).1 < (literal φ q).1) ||
    (decide ((literal φ p).1 = (literal φ q).1) && decide (p < q))

private def rank (φ : CNF) (p : ℕ) :=
  (List.range (total φ)).countP fun q => before φ q p

private def source (φ : CNF) (i : ℕ) :=
  ((List.range (total φ)).filter fun p => decide (rank φ p = i)).getD 0 0

private def name (φ : CNF) (i : ℕ) := (literal φ (source φ i)).1

private def live (φ : CNF) (i : ℕ) :=
  if (literal φ (source φ (i / 2))).2 then decide (i % 2 = 0) else decide (i % 2 = 1)

private def depth (φ : CNF) (i : ℕ) :=
  if live φ i then 9 * total φ + 3 * (source φ (i / 2) / 3) else 8 * total φ - 1

variable {φ : CNF} {p q i j : ℕ}

private theorem before_iff : before φ p q = true ↔
    (literal φ p).1 < (literal φ q).1 ∨ ((literal φ p).1 = (literal φ q).1 ∧ p < q) := by
  simp [before]

private theorem rank_card (φ : CNF) (p : ℕ) : rank φ p =
    ((Finset.range (total φ)).filter fun q => before φ q p).card := by
  simpa only [Nat.count, Bool.decide_eq_true, rank] using
    Nat.count_eq_card_filter_range (fun q => before φ q p = true) (total φ)

private theorem rank_lt (hp : p < total φ) : rank φ p < total φ := by
  rw [rank_card]
  apply lt_of_lt_of_eq _ (Finset.card_range (total φ))
  exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => by
    have := before_iff.mp (Finset.mem_filter.mp (h (Finset.mem_range.mpr hp))).2
    omega⟩

private theorem rank_mono (hp : p < total φ) (hb : before φ p q = true) : rank φ p < rank φ q := by
  rw [rank_card, rank_card]
  have h := before_iff.mp hb
  apply Finset.card_lt_card
  constructor
  · intro k hk
    obtain ⟨hk, hk'⟩ := Finset.mem_filter.mp hk
    have := before_iff.mp hk'
    exact Finset.mem_filter.mpr ⟨hk, before_iff.mpr (by omega)⟩
  · intro hs
    have := before_iff.mp (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hp, hb⟩))).2
    omega

private theorem rank_inj (hp : p < total φ) (hq : q < total φ) (he : rank φ p = rank φ q) :
    p = q := by
  by_contra hn
  have h : before φ p q = true ∨ before φ q p = true := by rw [before_iff, before_iff]; omega
  exact h.elim (fun h => (rank_mono hp h).ne he) (fun h => (rank_mono hq h).ne he.symm)

private theorem source_rank (hp : p < total φ) : source φ (rank φ p) = p := by
  let l := (List.range (total φ)).filter fun q => decide (rank φ q = rank φ p)
  have h : p ∈ l := by simp [l, hp]
  have hl : 0 < l.length := List.length_pos_of_mem h
  obtain ⟨hq, he⟩ := List.mem_filter.mp (List.getElem_mem hl)
  have hs := rank_inj (List.mem_range.mp hq) hp (of_decide_eq_true he)
  change l.getD 0 0 = p
  simp [List.getD_eq_getElem?_getD, hl, hs]

private theorem source_spec (hi : i < total φ) :
    source φ i < total φ ∧ rank φ (source φ i) = i := by
  have hsur := Finset.surjOn_of_injOn_of_card_le (s := Finset.range (total φ))
    (t := Finset.range (total φ)) (rank φ)
    (fun _ h => Finset.mem_range.mpr (rank_lt (Finset.mem_range.mp h)))
    (fun _ h _ k he => rank_inj (Finset.mem_range.mp h) (Finset.mem_range.mp k) he) le_rfl
  obtain ⟨p, hp, rfl⟩ := hsur (Finset.mem_range.mpr hi)
  have h := Finset.mem_range.mp hp
  rw [source_rank h]
  exact ⟨h, rfl⟩

private theorem name_mono (hij : i ≤ j) (hj : j < total φ) : name φ i ≤ name φ j := by
  obtain ⟨hi, he⟩ := source_spec (hij.trans_lt hj)
  obtain ⟨hj', he'⟩ := source_spec hj
  by_contra! hn
  have := rank_mono hj' (before_iff.mpr (.inl hn) : before φ (source φ j) (source φ i) = true)
  omega

private def plan (φ : CNF) (h : 0 < total φ) : Plan where
  n := total φ
  t := depth φ
  v := name φ
  pos := h
  depth := by
    intro i hi
    have hs := (source_spec (φ := φ) (i := i / 2) (by omega)).1
    unfold depth total at *
    split <;> omega

private def lane (φ : CNF) (p : ℕ) := 2 * rank φ p + if (literal φ p).2 then 0 else 1

private theorem lane_half (φ : CNF) (p : ℕ) : lane φ p / 2 = rank φ p := by
  unfold lane; split <;> omega

private theorem lane_lt (hp : p < total φ) : lane φ p < 2 * total φ := by
  have := lane_half φ p
  have := rank_lt hp
  omega

private theorem lane_live (hp : p < total φ) : live φ (lane φ p) = true := by
  rw [live, lane_half, source_rank hp]
  unfold lane
  split <;> simp

private theorem live_lane (hi : i < 2 * total φ) (hl : live φ i = true) :
    lane φ (source φ (i / 2)) = i := by
  rw [lane, (source_spec (φ := φ) (i := i / 2) (by omega)).2]
  unfold live at hl
  split_ifs at * <;> simp only [decide_eq_true_eq] at hl <;> omega

/-! ### Each clause gets one triple of values -/

private def TrueAt (φ : CNF) (u : ℕ → Bool) (p : ℕ) := u (literal φ p).1 = (literal φ p).2

private def Sat (φ : CNF) := ∃ u, ∀ j < φ.length, ∃ k < 3, TrueAt φ u (3 * j + k)

private theorem sat_iff {b : ℕ} (hw : MonotoneThreeSat.WellFormed (b, φ)) :
    MonotoneThreeSatFeasible (b, φ) ↔ Sat φ := by
  have get (j k : ℕ) (hj : j < φ.length) (hk : k < 3) :
      literal φ (3 * j + k) = (φ[j]).getD k (0, false) := by
    simp [literal, show (3 * j + k) / 3 = j by omega, show (3 * j + k) % 3 = k by omega,
      List.getD_eq_getElem?_getD, hj]
  constructor
  · rintro ⟨xs, _, hs⟩
    refine ⟨fun x => xs.getD x false, fun j hj => ?_⟩
    have hm := List.getElem_mem hj
    obtain ⟨l, hl, he⟩ := CNFClause.satisfies_def.mp (hs _ hm)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
    have hk' : k < 3 := (hw _ hm).1 ▸ hk
    refine ⟨k, hk', ?_⟩
    rw [TrueAt, get _ _ hj hk']
    simpa [List.getD_eq_getElem?_getD, hk] using he
  · rintro ⟨u, hu⟩
    refine ⟨List.ofFn fun x : Fin b => u x, List.length_ofFn, ?_⟩
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (show c ∈ φ from hc)
    obtain ⟨k, hk, he⟩ := hu j hj
    obtain ⟨h3, hb, _⟩ := hw _ hc
    have hk' : k < φ[j].length := by omega
    have hm := List.getElem_mem hk'
    rw [TrueAt, get _ _ hj hk] at he
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some] at he
    exact CNFClause.satisfies_def.mpr ⟨_, hm, by simp [List.getD_eq_getElem?_getD, hb _ hm, he]⟩

-- If a clause has no value at its lower endpoint, the suffix beginning at that clause
-- has to inject into a set that is one element too small.
private theorem budget (m j : ℕ) (hj : j < m) (y : ℕ → ℕ)
    (hin : ∀ p < 3 * m, ∀ q < 3 * m, y p = y q → p = q)
    (h : ∀ p < 3 * m, 27 * m + 3 * (p / 3) + 1 ≤ y p ∧ y p ≤ 30 * m) :
    ∃ k < 3, y (3 * j + k) = 27 * m + 3 * j + 1 := by
  by_contra! hn
  let f := fun p => y (3 * j + p) - (27 * m + 3 * j + 2)
  have hr (p : ℕ) (hp : p < 3 * m - 3 * j) :
      27 * m + 3 * j + 2 ≤ y (3 * j + p) ∧ y (3 * j + p) ≤ 30 * m := by
    have := h (3 * j + p) (by omega)
    by_cases hl : p < 3
    · specialize hn p hl; omega
    · omega
  have hc : (Finset.range (3 * m - 3 * j)).card ≤ (Finset.range (3 * m - 3 * j - 1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      have := hr p (Finset.mem_range.mp hp)
      exact Finset.mem_range.mpr (by unfold f; omega)
    · intro p hp q hq he
      have hp' := Finset.mem_range.mp hp
      have hq' := Finset.mem_range.mp hq
      have hp'' := hr p hp'
      have hq'' := hr q hq'
      unfold f at he
      have := hin (3 * j + p) (by omega) (3 * j + q) (by omega) (by omega)
      omega
  rw [Finset.card_range, Finset.card_range] at hc
  omega

private theorem sat_of_board (h : 0 < total φ) (hs : MakaroFeasible (plan φ h).board) : Sat φ := by
  classical
  obtain ⟨X, Y, e⟩ := (plan φ h).read_solution hs
  have same (i j : ℕ) (hij : i ≤ j) (hj : j < total φ) (he : name φ i = name φ j) : X i = X j := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      have h₁ := name_mono hij (show j < total φ by omega)
      have h₂ : name φ j ≤ name φ (j + 1) := name_mono (Nat.le_succ j) hj
      exact (ih (by omega) (by omega)).trans (e.same j hj (show name φ j = name φ (j + 1) by omega))
  let u := fun x => decide (∃ i < total φ, name φ i = x ∧ X i = 1)
  have readVar (p : ℕ) (hp : p < total φ) : u (literal φ p).1 = true ↔ X (rank φ p) = 1 := by
    have hv : name φ (rank φ p) = (literal φ p).1 := by rw [name, source_rank hp]
    simp only [u, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, hi', hxi⟩
      rcases le_total i (rank φ p) with hl | hl
      · exact (same _ _ hl (rank_lt hp) (hi'.trans hv.symm)).symm.trans hxi
      · exact (same _ _ hl hi (hv.trans hi'.symm)).trans hxi
    · exact fun he => ⟨_, rank_lt hp, hv, he⟩
  let y := fun p => Y (5 * lane φ p)
  have inj (p : ℕ) (hp : p < total φ) (q : ℕ) (hq : q < total φ) (he : y p = y q) : p = q := by
    have hp' := lane_lt hp
    have hq' := lane_lt hq
    have he' := e.inj (5 * lane φ p) (by change _ < 10 * total φ; omega) (5 * lane φ q)
      (by change _ < 10 * total φ; omega) he
    exact rank_inj hp hq (by rw [← lane_half φ p, ← lane_half φ q]; omega)
  have lim (p : ℕ) (hp : p < total φ) :
      9 * total φ + 3 * (p / 3) + Plan.phase (X (rank φ p)) (lane φ p) ≤ y p ∧
      y p ≤ 10 * total φ := by
    have hi := lane_lt hp
    have hc := e.chain (lane φ p) hi
    change depth φ (lane φ p) + Plan.phase (X (lane φ p / 2)) (lane φ p) ≤ y p at hc
    rw [depth, ite_eq_left (lane_live hp), lane_half, source_rank hp] at hc
    exact ⟨hc, (e.bound (5 * lane φ p) (by change _ < 10 * total φ; omega)).2⟩
  refine ⟨u, fun j hj => ?_⟩
  obtain ⟨k, hk, he⟩ := budget φ.length j hj y inj (fun p hp => by
    have hb := lim p hp
    have := Plan.phase_bounds (i := lane φ p) (e.bits _ (rank_lt hp))
    unfold total at hb; omega)
  refine ⟨k, hk, ?_⟩
  let p := 3 * j + k
  have hp : p < total φ := by unfold p total; omega
  have hlim := (lim p hp).1
  have hb := e.bits _ (rank_lt hp)
  have hr := readVar p hp
  change y p = _ at he
  have hj' : p / 3 = j := by unfold p; omega
  change u (literal φ p).1 = (literal φ p).2
  unfold total Plan.phase lane at hlim
  cases hpol : (literal φ p).2 <;> cases hu : u (literal φ p).1 <;> try rfl
  all_goals
    simp [hu, hpol] at hr hlim
    omega

-- Rotate each triple to put a chosen true literal first.
private def place (k : ℕ → ℕ) (p : ℕ) := 3 * (p / 3) + (p % 3 + 3 - k (p / 3)) % 3

private def crown (φ : CNF) (k : ℕ → ℕ) (i : ℕ) :=
  if live φ i then 9 * total φ + 1 + place k (source φ (i / 2)) else 8 * total φ + 1 + i / 2

private def rowZero (φ : CNF) (k : ℕ → ℕ) (c : ℕ) :=
  if c % 5 = 0 then crown φ k (c / 5) else 4 * (c / 5) + c % 5

private theorem place_lt (k : ℕ → ℕ) (hp : p < total φ) : place k p < total φ := by
  unfold total at *; unfold place; omega

private theorem place_inj {k : ℕ → ℕ} (hk : ∀ j < φ.length, k j < 3) (hp : p < total φ)
    (he : place k p = place k q) : p = q := by
  unfold place at he
  have hj : p / 3 = q / 3 := by omega
  have := hk (p / 3) (by unfold total at hp; omega)
  rw [← hj] at he
  omega

private theorem crown_bound (k : ℕ → ℕ) (hi : i < 2 * total φ) :
    8 * total φ < crown φ k i ∧ crown φ k i ≤ 10 * total φ := by
  have := place_lt k (source_spec (φ := φ) (i := i / 2) (by omega)).1
  unfold crown; split <;> omega

private theorem crown_inj {k : ℕ → ℕ} (hk : ∀ j < φ.length, k j < 3)
    (hi : i < 2 * total φ) (hj : j < 2 * total φ) (he : crown φ k i = crown φ k j) : i = j := by
  unfold crown at he
  split_ifs at he with h₁ h₂ h₃
  · have hp := (source_spec (φ := φ) (i := i / 2) (by omega)).1
    have hpq : source φ (i / 2) = source φ (j / 2) := place_inj hk hp (by omega)
    exact (live_lane hi h₁).symm.trans ((congrArg (lane φ) hpq).trans (live_lane hj h₂))
  · omega
  · omega
  · have hij : i / 2 = j / 2 := by omega
    unfold live at h₁ h₃
    rw [hij] at h₁
    split_ifs at * <;> simp only [decide_eq_true_eq] at h₁ h₃ <;> omega

private theorem board_of_sat (h : 0 < total φ) (hs : Sat φ) : MakaroFeasible (plan φ h).board := by
  obtain ⟨u, hu⟩ := hs
  have pick (j : ℕ) : ∃ k, k < 3 ∧ (j < φ.length → TrueAt φ u (3 * j + k)) := by
    by_cases hj : j < φ.length
    · obtain ⟨k, hk, ht⟩ := hu j hj
      exact ⟨k, hk, fun _ => ht⟩
    · exact ⟨0, by omega, fun h' => (hj h').elim⟩
  choose k hk htrue using pick
  let X := fun i => if u (name φ i) then 1 else 2
  apply Plan.solution (X := X) (Y := rowZero φ k)
  constructor
  · intro i _; unfold X; split <;> omega
  · intro i _ he
    change name φ i = name φ (i + 1) at he
    unfold X; rw [he]
  · intro c hc
    change c < 10 * total φ at hc
    change _ ∧ _ ≤ 10 * total φ
    have := crown_bound k (φ := φ) (i := c / 5) (by omega)
    unfold rowZero; split <;> omega
  · intro c hc d hd he
    change c < 10 * total φ at hc
    change d < 10 * total φ at hd
    have hb := crown_bound k (φ := φ) (i := c / 5) (by omega)
    have hb' := crown_bound k (φ := φ) (i := d / 5) (by omega)
    unfold rowZero at he
    split_ifs at he
    · have := crown_inj (φ := φ) (k := k) (fun j _ => hk j) (i := c / 5) (j := d / 5)
        (by omega) (by omega) he
      omega
    · omega
    · omega
    · omega
  · intro i hi
    change i < 2 * total φ at hi
    change depth φ i + Plan.phase (X (i / 2)) i ≤ rowZero φ k (5 * i)
    rw [rowZero, ite_eq_left (by omega), show 5 * i / 5 = i by omega]
    have hx : 1 ≤ X (i / 2) ∧ X (i / 2) ≤ 2 := by unfold X; split <;> omega
    have hb := Plan.phase_bounds (i := i) hx
    unfold depth crown
    split_ifs with hl
    · let p := source φ (i / 2)
      have hp : p < total φ := (source_spec (i := i / 2) (by omega)).1
      change 9 * total φ + 3 * (p / 3) + Plan.phase (X (i / 2)) i ≤ 9 * total φ + 1 + place k p
      have hk' := hk (p / 3)
      by_cases he : p % 3 = k (p / 3)
      · have ht := htrue (p / 3) (by unfold total at hp; omega)
        rw [show 3 * (p / 3) + k (p / 3) = p by omega, TrueAt] at ht
        have hv : name φ (i / 2) = (literal φ p).1 := rfl
        change (if (literal φ p).2 then decide (i % 2 = 0) else decide (i % 2 = 1)) = true at hl
        unfold Plan.phase X place
        rw [hv, ht]
        split_ifs at * <;> simp only [decide_eq_true_eq] at hl <;> omega
      · unfold place; omega
    · omega

/-! ### The reduction on decoded data -/

private def validClause (b : ℕ) (c : CNFClause) :=
  decide (c.length = 3) && c.all (fun l => decide (l.1 < b)) &&
    (c.all (fun l => l.2) || c.all (fun l => !l.2))

private def valid (i : MonotoneThreeSatInstance) := i.2.all (validClause i.1)

private theorem valid_iff (i : MonotoneThreeSatInstance) :
    valid i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp [valid, validClause, MonotoneThreeSat.WellFormed, List.all_eq_true, and_assoc]

private def yes : MakaroInstance := ([[1]], [[0]])

private def no : MakaroInstance := ([], [])

private def convert (i : MonotoneThreeSatInstance) : MakaroInstance :=
  if valid i then
    if total i.2 = 0 then yes else draw (total i.2) (depth i.2) (name i.2)
  else no

private theorem reject : ¬WellFormed no := by
  intro h
  exact Nat.lt_irrefl 0 h.1.1

private theorem accept : WellFormed yes ∧ MakaroFeasible yes := by
  have unique (p q : Cell yes) : p = q := by
    change Fin 1 × Fin 1 at p q
    exact Subsingleton.elim (α := Fin 1 × Fin 1) p q
  have white (p : Cell yes) : DosunFuwari.label yes.1 p ≠ 0 := by
    rw [unique p (show Fin 1 × Fin 1 from (0, 0))]; decide
  refine ⟨⟨⟨by decide, by decide, by decide, fun p q _ _ => ?_⟩, by decide, by decide,
    by decide, fun p _ => ?_⟩, fun _ => 1, fun p _ => ⟨le_rfl, ?_⟩, ?_, ?_, ?_⟩
  · rw [unique p q]
  · rw [unique p (show Fin 1 × Fin 1 from (0, 0))]; rfl
  · exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · exact fun p q _ _ hn => (hn (unique p q)).elim
  · exact fun p h => (white p h).elim
  · exact fun p q ha => (ha.ne (unique p q)).elim

private theorem correct (i : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSatFeasible i) ↔
      (WellFormed (convert i) ∧ MakaroFeasible (convert i)) := by
  unfold convert
  by_cases hv : valid i = true
  · rw [ite_eq_left hv]
    have hw := (valid_iff i).mp hv
    rw [and_iff_right hw, sat_iff hw]
    split_ifs with hn
    · exact ⟨fun _ => accept, fun _ => ⟨fun _ => false, fun j hj => by unfold total at hn; omega⟩⟩
    · have h : 0 < total i.2 := Nat.pos_of_ne_zero hn
      exact ⟨fun hs => ⟨(plan i.2 h).formed, board_of_sat h hs⟩, fun hs => sat_of_board h hs.2⟩
  · rw [ite_eq_right hv]
    exact ⟨fun hs => (hv ((valid_iff _).mpr hs.1)).elim, fun hs => (reject hs.1).elim⟩

/-! ### Polynomial time on the binary encoding

All ranges below are bounded by linear functions of the number of clauses, even if the
variable bound in the instance is exponentially larger.
-/

section Compiler

open PolyRaw (natAdd natMul natSub natDiv const pair fst snd)
open FrameLoop (firstFrame polyFirstFrame firstFrame_delimit)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawGet (d : β) : PolyRaw (fun p : List β × ℕ => p.1.getD p.2 d) := by
  obtain ⟨f, hf, he⟩ := PolyRaw.append (PolyRaw.dropTakeOne (β := β)) (const [d])
  refine ⟨fun x => firstFrame (f x), hf.comp polyFirstFrame, ?_⟩
  rintro ⟨l, i⟩
  simp only [he]
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases l.drop i <;> simp [PolyRaw.encode_cons, firstFrame_delimit]

private theorem rawFilter {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun p : α × β => f p.1 p.2) : PolyRaw (fun a => (l a).filter (f a)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if f a b then [b] else []) hl
    (PolyRaw.ite hf (PolyRaw.singleton snd) PolyRaw.nil)).congr fun a => ?_
  generalize l a = xs
  induction xs with
  | nil => rfl
  | cons b xs ih => cases e : f a b <;> simp [e, ih]

private theorem rawAll {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun p : α × β => f p.1 p.2) : PolyRaw (fun a => (l a).all (f a)) := by
  have h := (rawFilter (f := f) hl hf).comp PolyRaw.length
  refine ((pair h (hl.comp PolyRaw.length)).comp PolyRaw.natEq).congr fun a => ?_
  exact Bool.eq_iff_iff.mpr (by simp [List.length_filter_eq_length_iff, List.all_eq_true])

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := (pair hf hg).comp PolyRaw.natEq

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := (pair hf hg).comp PolyRaw.natLt

private theorem rawMod {f : α → ℕ} (hf : PolyRaw f) (m : ℕ) : PolyRaw (fun a => f a % m) :=
  (pair hf (const m)).comp
    (show PolyRaw (fun p : ℕ × ℕ => p.1 % p.2) from BinaryNatArith.natMod_raw)

private theorem whenEq {f g : α → ℕ} {u v : α → β} (hf : PolyRaw f) (hg : PolyRaw g)
    (hu : PolyRaw u) (hv : PolyRaw v) : PolyRaw (fun a => if f a = g a then u a else v a) :=
  (PolyRaw.ite (rawEq hf hg) hu hv).congr fun a => by simp

private theorem whenLt {f g : α → ℕ} {u v : α → β} (hf : PolyRaw f) (hg : PolyRaw g)
    (hu : PolyRaw u) (hv : PolyRaw v) : PolyRaw (fun a => if f a < g a then u a else v a) :=
  (PolyRaw.ite (rawLt hf hg) hu hv).congr fun a => by simp

private theorem rawTotal : PolyRaw total := natMul (const 3) PolyRaw.length

private theorem rawRange (a b : ℕ) : PolyRaw fun φ : CNF => List.range (a * total φ + b) := by
  refine PolyRaw.range (natAdd (natMul (const a) rawTotal) (const b))
    (Polynomial.C a * (Polynomial.C 3 * Polynomial.X) + Polynomial.C b) fun φ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact Nat.add_le_add (Nat.mul_le_mul_left a (Nat.mul_le_mul_left 3
    (PolyRaw.length_le_encode_list φ))) le_rfl

private theorem rawLiteral {g : α → CNF} {p : α → ℕ} (hg : PolyRaw g) (hp : PolyRaw p) :
    PolyRaw fun a => literal (g a) (p a) :=
  (pair ((pair hg (natDiv hp (const 3))).comp (rawGet [])) (rawMod hp 3)).comp (rawGet (0, false))

private theorem rawRank {g : α → CNF} {p : α → ℕ} (hg : PolyRaw g) (hp : PolyRaw p) :
    PolyRaw fun a => rank (g a) (p a) := by
  have hr : PolyRaw (fun φ => List.range (total φ)) := (rawRange 1 0).congr fun φ => by simp
  have hx : PolyRaw (fun z : α × ℕ => (literal (g z.1) z.2).1) :=
    (rawLiteral (fst.comp hg) snd).comp fst
  have hy : PolyRaw (fun z : α × ℕ => (literal (g z.1) (p z.1)).1) :=
    fst.comp ((rawLiteral hg hp).comp fst)
  have hb : PolyRaw (fun z : α × ℕ => before (g z.1) z.2 (p z.1)) :=
    PolyRaw.boolOp (· || ·) (rawLt hx hy)
      (PolyRaw.boolOp (· && ·) (rawEq hx hy) (rawLt snd (fst.comp hp)))
  refine ((rawFilter (f := fun a q => before (g a) q (p a)) (hg.comp hr) hb).comp
    PolyRaw.length).congr fun a => ?_
  simp only [rank, List.countP_eq_length_filter]

private theorem rawSource {g : α → CNF} {i : α → ℕ} (hg : PolyRaw g) (hi : PolyRaw i) :
    PolyRaw fun a => source (g a) (i a) := by
  have hr : PolyRaw (fun φ => List.range (total φ)) := (rawRange 1 0).congr fun φ => by simp
  have hs := rawFilter (f := fun a p => decide (rank (g a) p = i a)) (hg.comp hr)
    (rawEq (rawRank (fst.comp hg) snd) (fst.comp hi))
  exact (pair hs (const 0)).comp (rawGet 0)

private theorem rawDepth {g : α → CNF} {i : α → ℕ} (hg : PolyRaw g) (hi : PolyRaw i) :
    PolyRaw fun a => depth (g a) (i a) := by
  have hp := rawSource hg (natDiv hi (const 2))
  have hl := PolyRaw.ite ((rawLiteral hg hp).comp snd) (rawEq (rawMod hi 2) (const 0))
    (rawEq (rawMod hi 2) (const 1))
  have hn := hg.comp rawTotal
  exact PolyRaw.ite hl (natAdd (natMul (const 9) hn) (natMul (const 3) (natDiv hp (const 3))))
    (natSub (natMul (const 8) hn) (const 1))

private theorem rawDom {r c : α → ℕ} (hr : PolyRaw r) (hc : PolyRaw c) :
    PolyRaw fun a => dom (r a) (c a) := by
  have hx := natDiv hr (const 2)
  have hy := natDiv hc (const 2)
  have hp := whenLt hx hy (natAdd (natMul hy hy) hx) (natAdd (natAdd (natMul hx hx) hx) hy)
  exact natAdd (natMul (const 2) hp) (const 3)

private theorem rawInk : PolyRaw fun z : (CNF × ℕ) × ℕ =>
    ink (total z.1.1) (depth z.1.1) (name z.1.1) z.1.2 z.2 := by
  have hg : PolyRaw fun z : (CNF × ℕ) × ℕ => z.1.1 := fst.comp fst
  have hr : PolyRaw fun z : (CNF × ℕ) × ℕ => z.1.2 := fst.comp snd
  have hc : PolyRaw fun z : (CNF × ℕ) × ℕ => z.2 := snd
  have hd := pair (rawDom hr hc) (const 0)
  have hn := hg.comp rawTotal
  have hq := natDiv hc (const 10)
  have hu := (rawLiteral hg (rawSource hg hq)).comp fst
  have hv := (rawLiteral hg (rawSource hg (natAdd hq (const 1)))).comp fst
  have hi := natDiv hc (const 5)
  have hk := rawMod hc 5
  have hf := pair (natAdd (natMul (const 2) hi) (const 2)) (const 0)
  have hcut := whenEq hu hv hd (whenEq (rawMod hc 10) (const 6) (const (0, 3))
    (whenEq (rawMod hc 10) (const 7) (const (0, 0)) hd))
  have hchain := whenLt hr (natMul (const 2) (rawDepth hg hi))
    (whenEq (rawMod hr 2) (const 0) hf (pair (const 0) hk))
    (whenEq hk (const 0) hd (const (0, 1)))
  exact whenEq hr (const 0) (const (1, 0))
    (whenEq hr (natAdd (natMul (const 20) hn) (const 2)) hcut
      (whenEq hk (const 4) (const (0, 3)) (whenLt (const 1) hk hf hchain)))

private theorem rawTable (g : CNF → ℕ → ℕ → ℕ)
    (hg : PolyRaw fun z : (CNF × ℕ) × ℕ => g z.1.1 z.1.2 z.2) :
    PolyRaw fun φ => table (20 * total φ + 3) (10 * total φ) (g φ) := by
  have hc : PolyRaw fun z : CNF × ℕ => List.range (10 * total z.1) :=
    fst.comp (rawRange 10 0)
  exact PolyRaw.listMap (f := fun φ r => (List.range (10 * total φ)).map (g φ r))
    (rawRange 20 3) (PolyRaw.listMap (f := fun z c => g z.1 z.2 c) hc hg)

private theorem rawDraw : PolyRaw fun φ => draw (total φ) (depth φ) (name φ) := by
  let get := fun φ r c => ink (total φ) (depth φ) (name φ) r c
  exact pair (rawTable (fun φ r c => (get φ r c).1) (rawInk.comp fst))
    (rawTable (fun φ r c => (get φ r c).2) (rawInk.comp snd))

private theorem rawValid : PolyRaw valid := by
  have hc : PolyRaw fun z : MonotoneThreeSatInstance × CNFClause => z.2 := snd
  have hl : PolyRaw fun z : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) => z.2.2 :=
    snd.comp snd
  have hb := rawAll (f := fun z l => decide (l.1 < z.1.1)) hc
    (rawLt (snd.comp fst) (fst.comp (fst.comp fst)))
  have hp := rawAll (f := fun _ l => l.2) hc hl
  have hm := rawAll (f := fun _ l => !l.2) hc (PolyRaw.boolOp (fun a _ => !a) hl hl)
  have h3 := rawEq (hc.comp PolyRaw.length) (const 3)
  exact rawAll (l := fun i : MonotoneThreeSatInstance => i.2) (f := fun i => validClause i.1) snd
    (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) h3 hb) (PolyRaw.boolOp (· || ·) hp hm))

private theorem rawConvert : PolyRaw convert :=
  PolyRaw.ite rawValid (whenEq (snd.comp rawTotal) (const 0) (const yes) (snd.comp rawDraw))
    (const no)

end Compiler

/-- **SAT reduces to MAKARO.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Iwamoto, Haruishi and Ibusuki (2019). -/
public theorem satDec_polyManyOneRed_makaro :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec makaroDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim no convert),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_bool)))) rawConvert no).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [monotoneThreeSatDec, makaroDec, hx, bitDecode_bitEncode, reject]
  | some i =>
    simp only [monotoneThreeSatDec, makaroDec, hx, Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (correct i)

end MetaMathlibExt.Complexity.NPComplete.Makaro
