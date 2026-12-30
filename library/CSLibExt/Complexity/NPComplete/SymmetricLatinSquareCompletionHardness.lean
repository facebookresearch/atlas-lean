/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SymmetricLatinSquareCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Basic
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to symmetric Latin square completion

First encode exact cover by triples as a recoloring problem. Each vertex has to keep
its set of incident colors, but certain loops have to change color. Embed the initial
coloring in a symmetric Latin square, erase the edges, and prescribe the new loops.
Only entries incident to the original vertices need to be specified.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)
open LatinSquareCompletion (LatinSquareCompletionInstance)

-- Index a square by any type in explicit bijection with the initial segment.
private def grid (n : ℕ) (u : ℕ → ℕ → ℕ) :=
  (List.range n).map fun i => (List.range n).map (u i)

private theorem grid_row {n i : ℕ} (u : ℕ → ℕ → ℕ) (hi : i < n) :
    (grid n u).getD i [] = (List.range n).map (u i) := by
  simp [grid, hi]

private theorem grid_entry {n i j : ℕ} (u : ℕ → ℕ → ℕ) (hi : i < n) (hj : j < n) :
    entry (grid n u) i j = u i j := by
  rw [entry, grid_row u hi]
  simp [hj]

private def Latin {I : Type} (L : I → I → I) : Prop :=
  (∀ i j, L i j = L j i) ∧ ∀ i, Function.Surjective (L i)

section

variable {I : Type} {n : ℕ} (e : I ≃ Fin n) (u : ℕ → ℕ → ℕ)

private def Extends (L : I → I → I) : Prop :=
  ∀ i j, u (e i) (e j) = 0 ∨ u (e i) (e j) = (e (L i j)).val + 1

private theorem grid_complete [Finite I] {L : I → I → I} (hL : Latin L)
    (h : Extends e u L) : SymmetricLatinSquareCompletionFeasible (n, grid n u) := by
  let v (i j : ℕ) := if hi : i < n then if hj : j < n then
    (e (L (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩))).val + 1 else 0 else 0
  have val (i j : I) : v (e i) (e j) = (e (L i j)).val + 1 := by simp [v]
  have sym (i j : ℕ) (hi : i < n) (hj : j < n) : v i j = v j i := by
    simp only [v, hi, hj, ↓reduceDIte, hL.1 (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩)]
  have perm (i : ℕ) (hi : i < n) : ((List.range n).map (v i)).Perm
      ((List.range n).map (· + 1)) := by
    have hd : ((List.range n).map (v i)).Nodup := by
      apply List.nodup_range.map_on
      simp only [List.mem_range]
      intro j hj l hl he
      simp only [v, hi, hj, hl, ↓reduceDIte, Nat.add_right_cancel_iff, Fin.val_inj,
        EmbeddingLike.apply_eq_iff_eq] at he
      exact congrArg Fin.val (e.symm.injective
        (Finite.injective_iff_surjective.mpr (hL.2 _) he))
    apply (List.perm_ext_iff_of_nodup hd (List.nodup_range.map Nat.succ_injective)).mpr
    simp only [List.mem_map, List.mem_range]
    intro x
    constructor
    · rintro ⟨j, hj, rfl⟩
      simp only [v, hi, hj, ↓reduceDIte]
      exact ⟨_, Fin.isLt _, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨y, hy⟩ := hL.2 (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩)
      exact ⟨e y, (e y).isLt, by simp [v, hi, hy]⟩
  refine ⟨grid n v, by simp [grid], ?_, ?_, ?_, ?_, ?_⟩
  · simp [grid]
  · intro i hi j hj
    change entry (grid n u) i j = 0 ∨ entry (grid n u) i j = entry (grid n v) i j
    rw [grid_entry u hi hj, grid_entry v hi hj]
    simpa only [← val, Equiv.apply_symm_apply] using h (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩)
  · intro i hi
    rw [grid_row v hi]
    exact perm i hi
  · intro j hj
    refine (show (List.range n).map (fun i => entry (grid n v) i j) =
      (List.range n).map (v j) from List.map_congr_left fun i hi => ?_) ▸ ?_
    · rw [grid_entry v (List.mem_range.mp hi) hj, sym _ _ (List.mem_range.mp hi) hj]
    · exact perm j hj
  · intro i hi j hj
    rw [grid_entry v hi hj, grid_entry v hj hi, sym i j hi hj]

private theorem grid_sound (h : SymmetricLatinSquareCompletionFeasible (n, grid n u)) :
    ∃ L, Latin L ∧ Extends e u L := by
  obtain ⟨G, _, _, ha, hp, _, hs⟩ := h
  have row (i : I) : (G.getD (e i) []).length = n := (hp _ (e i).isLt).length_eq.trans (by simp)
  have mem (i j : I) : ∃ t : I, entry G (e i) (e j) = (e t).val + 1 := by
    have hj : (e j).val < (G.getD (e i) []).length := by rw [row]; exact (e j).isLt
    rw [entry, List.getD_eq_getElem _ _ hj]
    obtain ⟨x, hx, he⟩ := List.mem_map.mp ((hp _ (e i).isLt).subset (List.getElem_mem hj))
    exact ⟨e.symm ⟨x, List.mem_range.mp hx⟩, by simpa using he.symm⟩
  choose L hL using mem
  refine ⟨L, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    apply e.injective
    apply Fin.ext
    exact Nat.add_right_cancel ((hL i j).symm.trans ((hs _ (e i).isLt _ (e j).isLt).trans
      (hL j i)))
  · intro i t
    have hx := (hp _ (e i).isLt).symm.subset
      (List.mem_map_of_mem (f := (· + 1)) (List.mem_range.mpr (e t).isLt))
    obtain ⟨x, hx, he⟩ := List.mem_iff_getElem.mp hx
    let j := e.symm ⟨x, by rwa [row] at hx⟩
    refine ⟨j, e.injective (Fin.ext (Nat.succ.inj ?_))⟩
    change (e (L i j)).val + 1 = (e t).val + 1
    rw [← hL]
    simpa only [entry, j, Equiv.apply_symm_apply, List.getD_eq_getElem _ _ hx] using he
  · intro i j
    have hj : entry (grid n u) (e i) (e j) = 0 ∨
        entry (grid n u) (e i) (e j) = entry G (e i) (e j) := ha _ (e i).isLt _ (e j).isLt
    rwa [grid_entry u (e i).isLt (e j).isLt, hL] at hj

end

-- A baseline edge coloring, including loops. At a vertex there is at most one edge
-- of each color. On selected diagonals the new coloring must use the marker.
private abbrev Arcs := List (ℕ × ℕ × ℕ)

private structure Network (V C : Type) (k p : ℕ) where
  vertex : V ↪ Fin k
  color : C ↪ Fin p
  edge : V → V → C → Prop
  symm : ∀ {i j g}, edge i j g → edge j i g
  proper : ∀ {i j l g h}, edge i j g → edge i l h → (j = l ↔ g = h)
  mark : C
  pin : ℕ → Bool
  pinned : ∀ {i}, pin (vertex i) → ∃ j, edge i j mark
  arcs : Arcs
  spec : ∀ i j g, (i, j, g) ∈ arcs ↔
    ∃ a b c, edge a b c ∧ i = vertex a ∧ j = vertex b ∧ g = color c

namespace Network

variable {V C : Type} {k p : ℕ} (N : Network V C k p)

private def Available (a : V) (g : C) := ∃ b, N.edge a b g

private structure Painting (f : V → V → C) : Prop where
  symm : ∀ {a b c}, N.edge a b c → f a b = f b a
  mem : ∀ {a b c}, N.edge a b c → N.Available a (f a b)
  inj : ∀ {a b c d e}, N.edge a b c → N.edge a d e → f a b = f a d → b = d
  onto : ∀ {a b c}, N.edge a b c → ∃ d e, N.edge a d e ∧ f a d = c
  pin : ∀ {a c}, N.edge a a c → N.pin (N.vertex a) → f a a = N.mark

-- For the forward implication it suffices to give a symmetric assignment covering
-- each palette. The converse also recovers membership and uniqueness.
private structure Covering (f : V → C → C) : Prop where
  symm : ∀ {a b c}, N.edge a b c → f a c = f b c
  onto : ∀ {a b c}, N.edge a b c → ∃ d, N.Available a d ∧ f a d = c
  pin : ∀ {a c}, N.edge a a c → N.pin (N.vertex a) → f a c = N.mark

end Network

-- The auxiliary blocks are left blank off the original rows and columns. Block
-- zero contains the graph. A color g occupies block g+1, with local coordinate 0.
private def touches (es : Arcs) (i j : ℕ) :=
  es.any fun e => decide (i = e.1) && decide (j = e.2.1)

private def partners (es : Arcs) (i g : ℕ) :=
  es.flatMap fun e =>
    if decide (i = e.1) && decide (g = e.2.2) then [e.2.1] else []

private def side (k : ℕ) (es : Arcs) (i b j : ℕ) : ℕ :=
  let l := partners es i (b - 1)
  if decide (i = j) && decide (0 < l.length) then (i + l.getD 0 0) % k + 1
  else (k - j + i) % k + k * b + 1

private def clue (k : ℕ) (es : Arcs) (pin : ℕ → Bool) (mark r s : ℕ) : ℕ :=
  let i := r % k
  let j := s % k
  if r / k = 0 then
    if s / k = 0 then
      if touches es i j then
        if decide (i = j) && pin i then k * (mark + 1) + 1 else 0
      else (i + j) % k + 1
    else side k es i (s / k) j
  else if s / k = 0 then side k es j (r / k) i else 0

private abbrev Site (k p : ℕ) := Option (Fin p) × Fin k

private def number (k p : ℕ) : Site k p ≃ Fin ((p + 1) * k) :=
  (Equiv.prodCongr (finSuccEquiv p).symm (Equiv.refl _)).trans finProdFinEquiv

-- Doubling permutes the odd set of auxiliary blocks. Its inverse gives midpoints:
-- each off-diagonal block avoids both endpoints, leaving the diagonal for exchanges.
private noncomputable def doubleBlock {p : ℕ} (odd : ∃ d, p = 2 * d + 1) : Fin p ≃ Fin p :=
  Equiv.ofBijective (fun i => i + i) <| by
    suffices h : Function.Injective (fun i : Fin p => i + i) from
      ⟨h, Finite.surjective_of_injective h⟩
    intro i j hij
    obtain ⟨d, rfl⟩ := odd
    have h := congrArg Fin.val hij
    simp only [Fin.val_add_eq_ite] at h
    apply Fin.ext
    split_ifs at h <;> omega

namespace Network

variable {V C : Type} {k p : ℕ} [NeZero k] (N : Network V C k p)

private def primary (a : V) : Site k p := (none, N.vertex a)
private def token (g : C) : Site k p := (some (N.color g), 0)
private def hit (i j : Fin k) := ∃ a b c, N.edge a b c ∧ N.vertex a = i ∧ N.vertex b = j
private def used (i : Fin k) (g : Fin p) :=
  ∃ a b c, N.edge a b c ∧ N.vertex a = i ∧ N.color c = g

open scoped Classical in
private noncomputable def center (f : V → C → C) (i j : Fin k) : Site k p :=
  if h : ∃ x : V × V × C, N.edge x.1 x.2.1 x.2.2 ∧ N.vertex x.1 = i ∧ N.vertex x.2.1 = j
  then N.token (f h.choose.1 h.choose.2.2) else (none, i + j)

open scoped Classical in
private noncomputable def cross (i : Fin k) (g : Fin p) (j : Fin k) : Site k p :=
  if h : ∃ x : V × V × C, N.edge x.1 x.2.1 x.2.2 ∧ N.vertex x.1 = i ∧
      N.color x.2.2 = g ∧ i = j then (none, i + N.vertex h.choose.2.1) else (some g, i - j)

open scoped Classical in
private noncomputable def table (odd : ∃ d, p = 2 * d + 1) (f : V → C → C) :
    Site k p → Site k p → Site k p
  | (none, i), (none, j) => N.center f i j
  | (none, i), (some g, j) | (some g, j), (none, i) => N.cross i g j
  | (some g, i), (some h, j) =>
    if g = h then
      if ∃ a b c, N.edge a b c ∧ N.vertex a = i ∧ N.vertex b = j ∧ N.color c = g
      then (some g, 0) else (none, i + j)
    else (some ((doubleBlock odd).symm (g + h)), i + j)

variable {N}

private theorem center_edge (f : V → C → C) {a b : V} {c : C} (he : N.edge a b c) :
    N.center f (N.vertex a) (N.vertex b) = N.token (f a c) := by
  unfold center
  split
  · rename_i h
    obtain ⟨hd, ha, hb⟩ := h.choose_spec
    rw [N.vertex.injective ha] at hd ⊢
    rw [(N.proper hd he).mp (N.vertex.injective hb)]
  · rename_i h
    exact (h ⟨(a, b, c), he, rfl, rfl⟩).elim

private theorem center_free (f : V → C → C) {i j : Fin k} (h : ¬N.hit i j) :
    N.center f i j = (none, i + j) := by
  unfold center
  split
  · rename_i he
    exact (h ⟨_, _, _, he.choose_spec⟩).elim
  · rfl

omit [NeZero k] in
private theorem cross_edge {a b : V} {c : C} (he : N.edge a b c) :
    N.cross (N.vertex a) (N.color c) (N.vertex a) = (none, N.vertex a + N.vertex b) := by
  unfold cross
  split
  · rename_i h
    obtain ⟨hd, ha, hc, _⟩ := h.choose_spec
    rw [N.vertex.injective ha] at hd
    rw [(N.proper hd he).mpr (N.color.injective hc)]
  · rename_i h
    exact (h ⟨(a, b, c), he, rfl, rfl, rfl⟩).elim

omit [NeZero k] in
private theorem cross_free {i j : Fin k} {g : Fin p} (h : i = j → ¬N.used i g) :
    N.cross i g j = (some g, i - j) := by
  unfold cross
  split
  · rename_i he
    obtain ⟨hd, ha, hc, hij⟩ := he.choose_spec
    exact (h hij ⟨_, _, _, hd, ha, hc⟩).elim
  · rfl

-- An edge at (i, j) with color g exchanges its old symbol i+j with the token
-- (g, 0). The reverse exchange takes place at (i, j) in diagonal block g.
private theorem latin [NeZero p] (odd : ∃ d, p = 2 * d + 1) {f : V → C → C}
    (hs : ∀ {a b c}, N.edge a b c → f a c = f b c)
    (ho : ∀ {a b c}, N.edge a b c → ∃ d, N.Available a d ∧ f a d = c) :
    Latin (N.table odd f) := by
  constructor
  · rintro ⟨_ | g, i⟩ ⟨_ | h, j⟩ <;> simp only [table]
    · by_cases he : N.hit i j
      · obtain ⟨a, b, c, e, rfl, rfl⟩ := he
        rw [center_edge f e, center_edge f (N.symm e), hs e]
      · have he' : ¬N.hit j i := by
          rintro ⟨a, b, c, e, rfl, rfl⟩
          exact he ⟨_, _, _, N.symm e, rfl, rfl⟩
        rw [center_free f he, center_free f he', add_comm]
    · by_cases hg : g = h
      · subst h
        simp only [ite_true, add_comm j i]
        congr 1
        apply propext
        constructor <;> rintro ⟨a, b, c, e, ha, hb, hc⟩ <;> exact ⟨_, _, _, N.symm e, hb, ha, hc⟩
      · simp [hg, Ne.symm hg, add_comm]
  · rintro ⟨_ | g, i⟩ ⟨_ | h, t⟩
    · by_cases he : N.hit i (t - i)
      · obtain ⟨a, b, c, e, rfl, hb⟩ := he
        exact ⟨(some (N.color c), N.vertex a), by rw [table, cross_edge e, hb, add_sub_cancel]⟩
      · exact ⟨(none, t - i), by rw [table, center_free f he, add_sub_cancel]⟩
    · by_cases he : i = i - t ∧ N.used i h
      · obtain ⟨ht, a, b, c, e, rfl, rfl⟩ := he
        have ht' : t = 0 := by simpa using (sub_eq_self.mp ht.symm)
        obtain ⟨d, ⟨l, hd⟩, hf⟩ := ho e
        exact ⟨(none, N.vertex l), by rw [table, center_edge f hd, hf, ht']; rfl⟩
      · exact ⟨(some h, i - t), by
          rw [table, cross_free (fun hi hu => he ⟨hi, hu⟩), sub_sub_cancel]⟩
    · by_cases he : ∃ a b c, N.edge a b c ∧ N.vertex a = i ∧ N.vertex b = t - i ∧ N.color c = g
      · obtain ⟨a, b, c, e, rfl, hb, rfl⟩ := he
        exact ⟨(none, N.vertex a), by rw [table, cross_edge e, hb, add_sub_cancel]⟩
      · exact ⟨(some g, t - i), by rw [table, ite_eq_left rfl, ite_eq_right he, add_sub_cancel]⟩
    · by_cases hg : g = h
      · subst h
        by_cases he : t + i = i ∧ N.used (t + i) g
        · obtain ⟨ht, a, b, c, e, ha, rfl⟩ := he
          have ht' : t = 0 := add_right_cancel (ht.trans (zero_add i).symm)
          refine ⟨(some (N.color c), N.vertex b), ?_⟩
          rw [table, ite_eq_left rfl, ite_eq_left ⟨a, b, c, e, ha.trans ht, rfl, rfl⟩, ht']
        · exact ⟨(none, t + i), by
            rw [table, cross_free (fun hi hu => he ⟨hi, hu⟩), add_sub_cancel_right]⟩
      · have hh : g ≠ doubleBlock odd h - g := by
          intro he
          exact hg ((doubleBlock odd).injective (show g + g = doubleBlock odd h from
            (sub_eq_iff_eq_add.mp he.symm).symm))
        exact ⟨(some (doubleBlock odd h - g), t - i), by
          rw [table, ite_eq_right hh, add_sub_cancel, Equiv.symm_apply_apply, add_sub_cancel]⟩

end Network

namespace Network

variable {V C : Type} {k p : ℕ} [NeZero k] (N : Network V C k p)

private def cell := clue k N.arcs N.pin (N.color N.mark)
private def readCell (i j : Site k p) := N.cell (number k p i) (number k p j)
private def linked (i j : Site k p) := ∃ a b c, N.edge a b c ∧ N.primary a = i ∧ N.primary b = j
private def code (i : Site k p) := (number k p i).val + 1

private theorem read_center (i j : Fin k) :
    N.readCell (none, i) (none, j) =
      if touches N.arcs i j then
        if decide (i = j) && N.pin i then code (N.token N.mark) else 0
      else code ((none, i + j) : Site k p) := by
  simp [readCell, cell, clue, number, token, code, Nat.div_eq_of_lt, Nat.mod_eq_of_lt,
    i.isLt, j.isLt, Fin.val_add, Fin.val_inj]

private theorem read_side (i j : Fin k) (g : Fin p) :
    N.readCell (none, i) (some g, j) = code (N.cross i g j) := by
  have hp (l : ℕ) : l ∈ partners N.arcs i g ↔
      ∃ a b c, N.edge a b c ∧ N.vertex a = i ∧ N.color c = g ∧ (N.vertex b).val = l := by
    have one (P : Prop) [Decidable P] (s : ℕ) : l ∈ (if P then [s] else []) ↔ P ∧ l = s := by
      split <;> simp_all
    simp only [partners, List.mem_flatMap, Prod.exists, N.spec, one, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨r, s, t, ⟨a, b, c, e, rfl, rfl, rfl⟩, ⟨hr, ht⟩, rfl⟩
      exact ⟨a, b, c, e, Fin.ext hr.symm, Fin.ext ht.symm, rfl⟩
    · rintro ⟨a, b, c, e, rfl, rfl, rfl⟩
      exact ⟨_, _, _, ⟨a, b, c, e, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  have H : N.readCell (none, i) (some g, j) = side k N.arcs i (g.val + 1) j := by
    have hk := NeZero.pos k
    simp [readCell, cell, clue, number, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt i.isLt,
      Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
  rw [H]
  simp only [side, Nat.add_sub_cancel, Bool.and_eq_true, decide_eq_true_eq, Fin.val_inj]
  split
  · rename_i h
    obtain ⟨rfl, hl⟩ := h
    rw [List.getD_eq_getElem _ _ hl]
    obtain ⟨a, b, c, e, ha, hc, hb⟩ := (hp _).mp (List.getElem_mem hl)
    rw [← hb, ← ha, ← hc, cross_edge e]
    simp [code, number, Fin.val_add]
  · rename_i h
    have free : i = j → ¬N.used i g := by
      rintro rfl ⟨a, b, c, e, ha, hc⟩
      exact h ⟨rfl, List.length_pos_of_mem ((hp _).mpr ⟨a, b, c, e, ha, hc, rfl⟩)⟩
    rw [cross_free free]
    simp [code, number, Fin.val_sub]

omit [NeZero k] in
private theorem touched (i j : Fin k) : touches N.arcs i j ↔ N.hit i j := by
  simp only [touches, List.any_eq_true, Prod.exists, N.spec, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, s, t, ⟨a, b, c, e, rfl, rfl, rfl⟩, hr, hs⟩
    exact ⟨_, _, _, e, Fin.ext hr.symm, Fin.ext hs.symm⟩
  · rintro ⟨a, b, c, e, rfl, rfl⟩
    exact ⟨_, _, _, ⟨a, b, c, e, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem read_sym (x y : Site k p) : N.readCell x y = N.readCell y x := by
  rcases x with ⟨_ | g, i⟩ <;> rcases y with ⟨_ | h, j⟩
  · have h : N.hit i j ↔ N.hit j i := by
      constructor <;> rintro ⟨a, b, c, e, ha, hb⟩ <;> exact ⟨_, _, _, N.symm e, hb, ha⟩
    rw [read_center, read_center]
    by_cases hij : i = j
    · rw [hij]
    · have eq := Bool.eq_iff_iff.mpr (((N.touched i j).trans h).trans (N.touched j i).symm)
      simp [hij, Ne.symm hij, eq, add_comm]
  all_goals
    have hk := NeZero.pos k
    simp [readCell, cell, clue, number, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt i.isLt,
      Nat.div_eq_of_lt j.isLt]

private theorem read_edge {a b : V} {c : C} (e : N.edge a b c) :
    N.readCell (N.primary a) (N.primary b) =
      if N.vertex a = N.vertex b ∧ N.pin (N.vertex a) then code (N.token N.mark) else 0 := by
  have he := (N.touched _ _).mpr ⟨a, b, c, e, rfl, rfl⟩
  simp only [primary, read_center, he, ite_true, Bool.and_eq_true, decide_eq_true_eq]

private theorem off (odd : ∃ d, p = 2 * d + 1) (f : V → C → C) (x y : Site k p)
    (h : ¬N.linked x y) (hx : x.1 = none ∨ y.1 = none) :
    N.readCell x y = code (N.table odd f x y) := by
  rcases x with ⟨_ | g, i⟩ <;> rcases y with ⟨_ | l, j⟩
  · have he : ¬N.hit i j := by
      rintro ⟨a, b, c, e, rfl, rfl⟩
      exact h ⟨_, _, _, e, rfl, rfl⟩
    rw [read_center, ite_eq_right (mt (N.touched i j).mp he), table, center_free f he]
  · exact N.read_side i j l
  · rw [read_sym]; exact N.read_side j i g
  · simp at hx

omit [NeZero k] in
private theorem code_inj : Function.Injective (code (k := k) (p := p)) := by
  intro x y h
  exact (number k p).injective (Fin.ext (Nat.succ.inj h))

private theorem base [NeZero p] (odd : ∃ d, p = 2 * d + 1) : Latin (N.table odd fun _ c => c) :=
  latin odd (fun _ => rfl) fun e => ⟨_, ⟨_, e⟩, rfl⟩

private def puzzle : LatinSquareCompletionInstance := ((p + 1) * k, grid ((p + 1) * k) N.cell)

private theorem complete [NeZero p] (odd : ∃ d, p = 2 * d + 1) {f : V → C → C}
    (h : N.Covering f) : SymmetricLatinSquareCompletionFeasible N.puzzle := by
  apply grid_complete (number k p) N.cell (latin odd h.symm h.onto)
  intro x y
  change N.readCell x y = 0 ∨ N.readCell x y = code (N.table odd f x y)
  by_cases hl : N.linked x y
  · obtain ⟨a, b, c, e, rfl, rfl⟩ := hl
    rw [read_edge _ e]
    split
    · rename_i hp
      obtain rfl := N.vertex.injective hp.1
      right
      rw [primary, table, center_edge f e, h.pin e hp.2]
    · exact .inl rfl
  by_cases hx : x.1 = none ∨ y.1 = none
  · exact .inr (N.off odd f x y hl hx)
  rcases x with ⟨_ | g, i⟩ <;> rcases y with ⟨_ | l, j⟩ <;> simp at hx
  left
  simp [readCell, cell, clue, number, Nat.add_mul_div_left _ _ (NeZero.pos k),
    Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt j.isLt]

omit [NeZero k] in
private theorem primary_inj : Function.Injective N.primary :=
  fun _ _ h => N.vertex.injective (congrArg Prod.snd h)

private theorem token_inj : Function.Injective N.token :=
  fun _ _ h => N.color.injective (Option.some.inj (congrArg Prod.fst h))

-- The original rows agree off the graph. Comparing each row with the baseline
-- in both directions identifies the colors that must appear on the graph.
private theorem sound [NeZero p] (odd : ∃ d, p = 2 * d + 1)
    (h : SymmetricLatinSquareCompletionFeasible N.puzzle) : ∃ f, N.Painting f := by
  obtain ⟨L, hL, he⟩ := grid_sound (number k p) N.cell h
  let B := N.table odd fun _ c => c
  have hb : Latin B := N.base odd
  have agree (a : V) (y : Site k p) (hl : ¬N.linked (N.primary a) y) :
      L (N.primary a) y = B (N.primary a) y := by
    have ht : N.readCell (N.primary a) y = 0 ∨ N.readCell (N.primary a) y =
        code (L (N.primary a) y) := he _ _
    rw [N.off odd (fun _ c => c) _ _ hl (.inl rfl)] at ht
    exact code_inj (ht.resolve_left (Nat.succ_ne_zero _)).symm
  have transfer (F G : Site k p → Site k p → Site k p) (hf : Latin F) (hg : Latin G)
      (ha : ∀ a y, ¬N.linked (N.primary a) y → F (N.primary a) y = G (N.primary a) y)
      {a b c} (e : N.edge a b c) : ∃ d g, N.edge a d g ∧
        F (N.primary a) (N.primary b) = G (N.primary a) (N.primary d) := by
    obtain ⟨y, hy⟩ := hg.2 (N.primary a) (F (N.primary a) (N.primary b))
    by_cases ht : N.linked (N.primary a) y
    · obtain ⟨x, d, g, hd, hx, rfl⟩ := ht
      obtain rfl := N.primary_inj hx
      exact ⟨d, g, hd, hy.symm⟩
    have eq := Finite.injective_iff_surjective.mpr (hf.2 _) ((ha a y ht).trans hy)
    exact (ht ⟨_, _, _, e, rfl, eq.symm⟩).elim
  have pick (a b : V) : ∃ d, ∀ c, N.edge a b c → N.Available a d ∧
      L (N.primary a) (N.primary b) = N.token d := by
    by_cases hx : ∃ c, N.edge a b c
    · obtain ⟨_, e⟩ := hx
      obtain ⟨d, g, hd, hg⟩ := transfer L B hL hb agree e
      exact ⟨g, fun _ _ => ⟨⟨d, hd⟩, hg.trans (center_edge (fun _ c => c) hd)⟩⟩
    · exact ⟨N.mark, fun c e => (hx ⟨c, e⟩).elim⟩
  choose f hf using pick
  refine ⟨f, ⟨?_, fun e => (hf _ _ _ e).1, ?_, ?_, ?_⟩⟩
  · intro a b c e
    exact N.token_inj ((hf _ _ _ e).2.symm.trans ((hL.1 _ _).trans (hf _ _ _ (N.symm e)).2))
  · intro a b c d g e hd heq
    exact N.primary_inj (Finite.injective_iff_surjective.mpr (hL.2 _)
      ((hf _ _ _ e).2.trans ((congrArg N.token heq).trans (hf _ _ _ hd).2.symm)))
  · intro a b c e
    obtain ⟨d, g, hd, hg⟩ := transfer B L hb hL (fun a y hl => (agree a y hl).symm) e
    exact ⟨d, g, hd, N.token_inj ((hf _ _ _ hd).2.symm.trans
      (hg.symm.trans (center_edge (fun _ c => c) e)))⟩
  · intro a c e hp
    have ht : N.readCell (N.primary a) (N.primary a) = 0 ∨ N.readCell (N.primary a) (N.primary a) =
        code (L (N.primary a) (N.primary a)) := he _ _
    rw [read_edge _ e, ite_eq_left ⟨rfl, hp⟩, (hf _ _ _ e).2] at ht
    exact N.token_inj (code_inj (ht.resolve_left (Nat.succ_ne_zero _)).symm)

end Network

namespace Network

variable {V C : Type} {k p : ℕ} [NeZero k] [NeZero p] (N : Network V C k p)

-- Even when there is no cover the clues are legal. A new marker on a loop
-- cannot collide with an old clue: its old position was erased too.
private theorem wellFormed (odd : ∃ d, p = 2 * d + 1) : WellFormed N.puzzle := by
  let B := N.table odd fun _ c => c
  let n := (p + 1) * k
  let e := number k p
  have move (x y : Site k p) (hu : N.readCell x y ≠ 0) :
      ∃ z, N.readCell x y = code (B x z) ∧
        (N.linked x z → x = y) ∧ (¬N.linked x z → z = y) := by
    by_cases hl : N.linked x y
    · obtain ⟨a, b, c, h, rfl, rfl⟩ := hl
      rw [read_edge _ h] at hu ⊢
      split at hu
      · rename_i hp
        rw [ite_eq_left hp]
        obtain ⟨d, hd⟩ := N.pinned hp.2
        exact ⟨N.primary d, congrArg code (center_edge (fun _ c => c) hd).symm,
          fun _ => congrArg N.primary (N.vertex.injective hp.1),
          fun h' => (h' ⟨_, _, _, hd, rfl, rfl⟩).elim⟩
      · exact (hu rfl).elim
    have hx : x.1 = none ∨ y.1 = none := by
      rcases x with ⟨_ | g, i⟩
      · exact .inl rfl
      rcases y with ⟨_ | l, j⟩
      · exact .inr rfl
      exact (hu (by simp [readCell, cell, clue, number,
        Nat.add_mul_div_left _ _ (NeZero.pos k), Nat.div_eq_of_lt i.isLt,
        Nat.div_eq_of_lt j.isLt])).elim
    exact ⟨y, N.off odd _ _ _ hl hx, fun h => (hl h).elim, fun _ => rfl⟩
  have val (i j : ℕ) (hi : i < n) (hj : j < n) :
      N.cell i j = N.readCell (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) := by simp [readCell, e]
  refine ⟨⟨Nat.mul_pos (Nat.succ_pos p) (NeZero.pos k), by simp [puzzle, grid],
    by simp [puzzle, grid], ?_⟩, ?_, ?_⟩
  · simp only [puzzle, grid, List.forall_mem_map, List.mem_range]
    intro i hi j hj
    rw [val i j hi hj]
    by_cases h : N.readCell (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) = 0
    · rw [h]; exact Nat.zero_le _
    obtain ⟨z, hz, _⟩ := move _ _ h
    rw [hz]
    exact (e _).isLt
  · intro i hi j hj
    change entry (grid n N.cell) i j = entry (grid n N.cell) j i
    rw [grid_entry (n := n) _ hi hj, grid_entry (n := n) _ hj hi,
      val i j hi hj, val j i hj hi, read_sym]
  · intro i hi j hj l hl hne
    change entry (grid n N.cell) i j ≠ 0 → entry (grid n N.cell) i j ≠ entry (grid n N.cell) i l
    rw [grid_entry (n := n) _ hi hj, grid_entry (n := n) _ hi hl, val i j hi hj, val i l hi hl]
    intro h he
    obtain ⟨z, hz, hz₁, hz₂⟩ := move _ _ h
    obtain ⟨w, hw, hw₁, hw₂⟩ := move _ _ (ne_of_eq_of_ne he.symm h)
    have heq := Finite.injective_iff_surjective.mpr ((N.base odd).2 _)
      (code_inj (hz.symm.trans (he.trans hw)))
    subst w
    apply hne
    refine congrArg Fin.val (show (⟨j, hj⟩ : Fin n) = ⟨l, hl⟩ from e.symm.injective ?_)
    by_cases ht : N.linked (e.symm ⟨i, hi⟩) z
    · exact (hz₁ ht).symm.trans (hw₁ ht)
    · exact (hz₂ ht).symm.trans (hw₂ ht)

end Network

-- Each row of the exact-cover instance has a root with three gates. The gate
-- indexed by j sends its incidence color to its element in the initial coloring.
-- If the row is selected it sends the marker instead, at all three gates at once.
private inductive Node (n m : ℕ) where
  | cap (x : Fin n)
  | point (x : Fin n)
  | root (t : Fin m)
  | gate (t : Fin m) (j : Fin 3)
  | leaf (t : Fin m) (j : Fin 3)
  | tip (t : Fin m) (j : Fin 3)

private inductive Hue (m : ℕ) where
  | mark
  | spare
  | inc (t : Fin m) (j : Fin 3)

open Node Hue

private def width (n m : ℕ) := 2 * n + 10 * m + 1
private def colors (m : ℕ) := 2 * (3 * m + 2) + 1

variable {n m : ℕ}

private def nodeId : Node n m → ℕ
  | cap x => x
  | point x => n + x
  | root t => 2 * n + t
  | gate t j => 2 * n + m + 3 * t.val + j
  | leaf t j => 2 * n + 4 * m + 3 * t.val + j
  | tip t j => 2 * n + 7 * m + 3 * t.val + j

private def hueId : Hue m → ℕ
  | mark => 0
  | spare => 1
  | inc t j => 2 + 3 * t.val + j

private def vertices (n m : ℕ) : Node n m ↪ Fin (width n m) where
  toFun i := ⟨nodeId i, by cases i <;> simp only [nodeId, width] <;> omega⟩
  inj' := by
    intro i j h
    have := congrArg Fin.val h
    cases i <;> cases j <;> simp only [nodeId] at this <;> simp <;> omega

private def hues (m : ℕ) : Hue m ↪ Fin (colors m) where
  toFun i := ⟨hueId i, by cases i <;> simp only [hueId, colors] <;> omega⟩
  inj' := by
    intro i j h
    have := congrArg Fin.val h
    cases i <;> cases j <;> simp only [hueId] at this <;> simp <;> omega

private abbrev Family (n m : ℕ) := Fin m → Fin 3 → Fin n

-- At an element the marker starts on the bridge. Pinning the cap loop to the
-- marker forces the bridge to take the selected incidence color. The corresponding
-- tip absorbs the spare color displaced from the cap loop.
private inductive Edge (X : Family n m) : Node n m → Node n m → Hue m → Prop where
  | bridge (x) : Edge X (point x) (cap x) mark
  | back (x) : Edge X (cap x) (point x) mark
  | pin (x) : Edge X (cap x) (cap x) spare
  | start (t j) : Edge X (root t) (gate t j) (inc t (j + 1))
  | stop (t j) : Edge X (gate t j) (root t) (inc t (j + 1))
  | send (t j) : Edge X (gate t j) (point (X t j)) (inc t j)
  | recv (t j) : Edge X (point (X t j)) (gate t j) (inc t j)
  | out (t j) : Edge X (gate t j) (leaf t j) mark
  | ret (t j) : Edge X (leaf t j) (gate t j) mark
  | loop (t j) : Edge X (leaf t j) (leaf t j) (inc t (j + 1))
  | give (t j) : Edge X (cap (X t j)) (tip t j) (inc t j)
  | take (t j) : Edge X (tip t j) (cap (X t j)) (inc t j)
  | rest (t j) : Edge X (tip t j) (tip t j) spare

private theorem step_ne (j : Fin 3) : j + 1 ≠ j := by fin_cases j <;> decide

private theorem edge_symm {X : Family n m} {a b c} (e : Edge X a b c) : Edge X b a c := by
  cases e <;> constructor

private theorem edge_proper {X : Family n m} {a b c d g} (e : Edge X a b c)
    (h : Edge X a d g) : b = d ↔ c = g := by
  cases e
  case recv t j => generalize X t j = y at h; cases h <;> simp
  case give t j => generalize X t j = y at h; cases h <;> simp
  all_goals cases h <;> simp [Ne.symm (step_ne _)]

private def ends (n x : ℕ) : Arcs := [(n + x, x, 0), (x, n + x, 0), (x, x, 1)]

private def wires (n m t j x : ℕ) : Arcs :=
  let r := 2 * n + t
  let a := 2 * n + m + 3 * t + j
  let l := 2 * n + 4 * m + 3 * t + j
  let b := 2 * n + 7 * m + 3 * t + j
  let u := 2 + 3 * t + j
  let v := 2 + 3 * t + (j + 1) % 3
  [(r, a, v), (a, r, v), (a, n + x, u), (n + x, a, u), (a, l, 0), (l, a, 0), (l, l, v),
    (x, b, u), (b, x, u), (b, b, 1)]

private def links (n m : ℕ) (x : ℕ → ℕ → ℕ) : Arcs :=
  (List.range n).flatMap (ends n) ++ (List.range m).flatMap fun t =>
    (List.range 3).flatMap fun j => wires n m t j (x t j)

private theorem links_spec (X : Family n m) (x : ℕ → ℕ → ℕ)
    (hx : ∀ (t : Fin m) (j : Fin 3), x t.val j.val = (X t j).val) (i l g : ℕ) :
    (i, l, g) ∈ links n m x ↔
      ∃ a b c, Edge X a b c ∧ i = nodeId a ∧ l = nodeId b ∧ g = hueId c := by
  simp only [links, List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (⟨z, hz, h⟩ | ⟨t, ht, j, hj, h⟩)
    · let y : Fin n := ⟨z, hz⟩
      simp only [ends, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨_, _, _, .bridge y, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, .back y, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, .pin y, rfl, rfl, rfl⟩
    · let u : Fin m := ⟨t, ht⟩
      let v : Fin 3 := ⟨j, hj⟩
      rw [show x t j = (X u v).val from hx u v] at h
      simp only [wires, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with h | h | h | h | h | h | h | h | h | h
      all_goals rcases h with ⟨rfl, rfl, rfl⟩
      · exact ⟨_, _, _, .start u v, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, .stop u v, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, .send u v, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, .recv u v, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, .out u v, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, .ret u v, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, .loop u v, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, .give u v, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, .take u v, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, .rest u v, rfl, rfl, rfl⟩
  · rintro ⟨a, b, c, e, rfl, rfl, rfl⟩
    cases e
    all_goals first
      | rename_i y; exact .inl ⟨_, y.isLt, by simp [nodeId, hueId, ends]⟩
      | rename_i t j; exact .inr ⟨_, t.isLt, _, j.isLt, by
          rw [hx]; simp [nodeId, hueId, wires, Fin.val_add]⟩

private def network (X : Family n m) (x : ℕ → ℕ → ℕ)
    (hx : ∀ (t : Fin m) (j : Fin 3), x t.val j.val = (X t j).val) :
    Network (Node n m) (Hue m) (width n m) (colors m) where
  vertex := vertices n m
  color := hues m
  edge := Edge X
  symm := edge_symm
  proper := edge_proper
  mark := mark
  pin i := decide (i < n)
  pinned := by
    intro a ha
    have h : nodeId a < n := of_decide_eq_true ha
    cases a <;> simp only [nodeId] at h <;> first | exact ⟨_, .back _⟩ | omega
  arcs := links n m x
  spec := links_spec X x hx

private def Picks (X : Family n m) :=
  ∃ S : Fin m → Prop, ∀ y, ∃! z : Fin m × Fin 3, S z.1 ∧ X z.1 z.2 = y

section

variable {X : Family n m} {x : ℕ → ℕ → ℕ}
  {hx : ∀ (t : Fin m) (j : Fin 3), x t.val j.val = (X t j).val}

open scoped Classical in
private noncomputable def paint (S : Fin m → Prop) (owner : Fin n → Hue m) :
    Node n m → Hue m → Hue m
  | point y, mark | cap y, mark => owner y
  | cap _, spare => mark
  | cap _, inc t j => if S t then spare else inc t j
  | point _, inc t j => if S t then mark else inc t j
  | root t, inc u j => if S t then inc u (j - 1) else inc u j
  | gate t j, inc u l => if S t then (if l = j then mark else inc t j) else inc u l
  | gate t j, mark | leaf t j, mark => if S t then inc t (j + 1) else mark
  | leaf t _, inc u l => if S t then mark else inc u l
  | tip t j, spare => if S t then inc t j else spare
  | tip t _, inc u l => if S t then spare else inc u l
  | _, c => c

private theorem from_picks (h : Picks X) : ∃ f, (network X x hx).Covering f := by
  classical
  obtain ⟨S, hs⟩ := h
  choose z hz using fun y => (hs y).exists
  let owner (y : Fin n) := inc (z y).1 (z y).2
  have own (t : Fin m) (j : Fin 3) (ht : S t) : owner (X t j) = inc t j := by
    unfold owner
    have eq : z (X t j) = (t, j) := (hs _).unique (hz _) ⟨ht, rfl⟩
    rw [eq]
  refine ⟨paint S owner, ?_, ?_, ?_⟩
  · intro a b c e
    change Edge X a b c at e
    cases e <;> simp [paint]
  · intro a b c e
    change Edge X a b c at e
    change ∃ d, (∃ l, Edge X a l d) ∧ paint S owner a d = c
    cases e with
    | bridge y =>
      have he := Edge.recv (X := X) (z y).1 (z y).2
      rw [(hz y).2] at he
      exact ⟨_, ⟨_, he⟩, by simp [paint, (hz y).1]⟩
    | back y => exact ⟨_, ⟨_, .pin y⟩, rfl⟩
    | pin y =>
      have he := Edge.give (X := X) (z y).1 (z y).2
      rw [(hz y).2] at he
      exact ⟨_, ⟨_, he⟩, by simp [paint, (hz y).1]⟩
    | start t j =>
      by_cases ht : S t
      · exact ⟨_, ⟨_, .start t (j + 1)⟩, by simp [paint, ht]⟩
      · exact ⟨_, ⟨_, .start t j⟩, by simp [paint, ht]⟩
    | stop t j =>
      by_cases ht : S t
      · exact ⟨_, ⟨_, .out t j⟩, by simp [paint, ht]⟩
      · exact ⟨_, ⟨_, .stop t j⟩, by simp [paint, ht]⟩
    | send t j =>
      by_cases ht : S t
      · exact ⟨_, ⟨_, .stop t j⟩, by simp [paint, ht]⟩
      · exact ⟨_, ⟨_, .send t j⟩, by simp [paint, ht]⟩
    | recv t j =>
      by_cases ht : S t
      · exact ⟨_, ⟨_, .bridge _⟩, own t j ht⟩
      · exact ⟨_, ⟨_, .recv t j⟩, by simp [paint, ht]⟩
    | out t j =>
      by_cases ht : S t
      · exact ⟨_, ⟨_, .send t j⟩, by simp [paint, ht]⟩
      · exact ⟨_, ⟨_, .out t j⟩, by simp [paint, ht]⟩
    | ret t j =>
      by_cases ht : S t
      · exact ⟨_, ⟨_, .loop t j⟩, by simp [paint, ht]⟩
      · exact ⟨_, ⟨_, .ret t j⟩, by simp [paint, ht]⟩
    | loop t j =>
      by_cases ht : S t
      · exact ⟨_, ⟨_, .ret t j⟩, by simp [paint, ht]⟩
      · exact ⟨_, ⟨_, .loop t j⟩, by simp [paint, ht]⟩
    | give t j =>
      by_cases ht : S t
      · exact ⟨_, ⟨_, .back _⟩, own t j ht⟩
      · exact ⟨_, ⟨_, .give t j⟩, by simp [paint, ht]⟩
    | take t j =>
      by_cases ht : S t
      · exact ⟨_, ⟨_, .rest t j⟩, by simp [paint, ht]⟩
      · exact ⟨_, ⟨_, .take t j⟩, by simp [paint, ht]⟩
    | rest t j =>
      by_cases ht : S t
      · exact ⟨_, ⟨_, .take t j⟩, by simp [paint, ht]⟩
      · exact ⟨_, ⟨_, .rest t j⟩, by simp [paint, ht]⟩
  · intro a c e hp
    change Edge X a a c at e
    have h : nodeId a < n := of_decide_eq_true hp
    cases e <;> simp only [nodeId] at h <;> first | rfl | omega

private theorem to_picks (hd : ∀ t, Function.Injective (X t)) {f}
    (h : (network X x hx).Painting f) : Picks X := by
  have mem {a b c} (e : Edge X a b c) : ∃ d, Edge X a d (f a b) := h.mem e
  have inj {a b c d g} (e : Edge X a b c) (e' : Edge X a d g) : f a b = f a d → b = d :=
    h.inj e e'
  have onto {a b c} (e : Edge X a b c) : ∃ d g, Edge X a d g ∧ f a d = c := h.onto e
  have sym {a b c} (e : Edge X a b c) : f a b = f b a := h.symm e
  let onGate (t : Fin m) (j : Fin 3) := f (point (X t j)) (gate t j) = mark
  -- The gate color sent to the element is either its own incidence or the marker.
  have sends (t j) : f (gate t j) (point (X t j)) = inc t j ∨
      f (gate t j) (point (X t j)) = mark := by
    obtain ⟨d, e⟩ := mem (.send t j)
    generalize he : f (gate t j) (point (X t j)) = u at e ⊢
    cases e
    · obtain ⟨b, hb⟩ := mem (.recv t j)
      rw [sym (.recv t j), he] at hb
      generalize hy : X t j = y at hb
      cases hb
      exact (step_ne j (hd t hy.symm)).elim
    · exact .inl rfl
    · exact .inr rfl
  have input (t j) : f (root t) (gate t j) = inc t j ∨
      f (root t) (gate t j) = inc t (j + 1) := by
    obtain ⟨d, e⟩ := mem (.stop t j)
    rw [sym (.stop t j)] at e
    generalize he : f (root t) (gate t j) = u at e ⊢
    cases e
    · exact .inr rfl
    · exact .inl rfl
    · obtain ⟨b, hb⟩ := mem (.start t j)
      rw [he] at hb
      cases hb
  have chooseGate (t j) : onGate t j ↔ f (root t) (gate t j) = inc t j := by
    unfold onGate
    rw [sym (.recv t j)]
    constructor
    · intro ht
      obtain ⟨d, g, hdg, hg⟩ := onto (.send t j)
      cases hdg
      · exact (sym (.start t j)).trans hg
      · simp [ht] at hg
      · obtain ⟨l, hl⟩ := mem (.ret t j)
        rw [sym (.ret t j), hg] at hl
        generalize he : inc t j = u at hl
        cases hl <;> simp [Ne.symm (step_ne j)] at he
    · intro ht
      rcases sends t j with he | he
      · have heq := inj (.send t j) (.stop t j) (he.trans (ht.symm.trans (sym (.start t j))))
        cases heq
      · exact he
  -- A choice propagates backwards around the three gates of the root.
  have prev (t j) (hnext : onGate t (j + 1)) : onGate t j := by
    apply (chooseGate _ _).mpr
    exact (input t j).resolve_right fun he => step_ne j (Node.gate.inj
      (inj (.start t (j + 1)) (.start t j) (((chooseGate _ _).mp hnext).trans he.symm))).2
  have same (t : Fin m) (j : Fin 3) : onGate t j ↔ onGate t 0 := by
    have h0 : onGate t 1 → onGate t 0 := prev t 0
    have h1 : onGate t 2 → onGate t 1 := prev t 1
    have h2 : onGate t 0 → onGate t 2 := prev t 2
    fin_cases j
    · exact Iff.rfl
    · exact ⟨h0, fun h => h1 (h2 h)⟩
    · exact ⟨fun h => h0 (h1 h), h2⟩
  refine ⟨fun t => onGate t 0, fun y => ?_⟩
  obtain ⟨d, g, e, he⟩ := onto (.bridge y)
  cases e with
  | bridge =>
    have hp : f (cap y) (cap y) = mark := h.pin (Edge.pin y) (decide_eq_true y.isLt)
    have hne := inj (.back y) (.pin y) ((sym (.back y)).trans (he.trans hp.symm))
    cases hne
  | recv t j =>
    refine ⟨(t, j), ⟨(same t j).mp he, rfl⟩, ?_⟩
    rintro ⟨s, l⟩ ⟨hs, hl⟩
    have hl' : X s l = X t j := hl
    have es := Edge.recv (X := X) s l
    have hs' := (same s l).mpr hs
    unfold onGate at hs'
    rw [hl'] at es hs'
    obtain ⟨rfl, rfl⟩ := Node.gate.inj (inj es (.recv t j) (hs'.trans he.symm))
    rfl

end

-- An exact cover chooses list *values*. Represent each chosen value by its first
-- occurrence. In the other direction filter the input by the chosen occurrences.
private abbrev Input := ExactCoverBy3SetsInstance

private def good (n : ℕ) (s : List ℕ) :=
  let a := s.getD 0 0
  let b := s.getD 1 0
  let c := s.getD 2 0
  decide (s.length = 3) && decide (a < n) && decide (b < n) && decide (c < n) &&
    !(decide (a = b) || decide (a = c) || decide (b = c))

private def valid (I : Input) :=
  !(decide (I.2.length < I.1) || I.2.any (fun s => !good (3 * I.1) s))

private theorem good_iff (n : ℕ) (s : List ℕ) : good n s ↔
    s.length = 3 ∧ s.Nodup ∧ ∀ x ∈ s, x < n := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp [good]
  tauto

private theorem valid_iff (I : Input) :
    valid I ↔ I.1 ≤ I.2.length ∧ ExactCoverBy3Sets.WellFormed I := by
  simp [valid, ExactCoverBy3Sets.WellFormed, good_iff]

private theorem size_bound {I : Input} (h : ExactCoverBy3Sets.WellFormed I)
    (hf : ExactCoverBy3SetsFeasible I) : I.1 ≤ I.2.length := by
  obtain ⟨s, hs, hc⟩ := hf
  have sub : List.range (3 * I.1) ⊆ I.2.flatten := by
    intro y hy
    obtain ⟨l, ⟨hl, hy⟩, _⟩ := hc _ (List.mem_range.mp hy)
    exact List.mem_flatten.mpr ⟨l, hs.subset hl, hy⟩
  have len := (List.nodup_range.subperm sub).length_le
  rw [List.length_range, List.length_flatten,
    List.map_congr_left (g := fun _ => 3) (fun l hl => (h l hl).1),
    List.map_const', List.sum_replicate, smul_eq_mul] at len
  omega

section

variable {I : Input} (h : ExactCoverBy3Sets.WellFormed I)

private def value (I : Input) (t j : ℕ) := (I.2.getD t []).getD j 0

private def family (h : ExactCoverBy3Sets.WellFormed I) : Family (3 * I.1) I.2.length :=
  fun t j => ⟨value I t j, by
    have hs := h _ (List.getElem_mem t.isLt)
    rw [value, List.getD_eq_getElem _ _ t.isLt, List.getD_eq_getElem _ _ (hs.1.symm ▸ j.isLt)]
    exact hs.2.2 _ (List.getElem_mem _)⟩

private theorem family_inj (t : Fin I.2.length) : Function.Injective (family h t) := by
  have hs := h _ (List.getElem_mem t.isLt)
  intro i j he
  have eq := congrArg Fin.val he
  change value I t i = value I t j at eq
  have lt (u : Fin 3) : u.val < I.2[t.val].length := hs.1.symm ▸ u.isLt
  rw [value, value, List.getD_eq_getElem _ _ t.isLt, List.getD_eq_getElem _ _ (lt i),
    List.getD_eq_getElem _ _ (lt j)] at eq
  have hij := List.nodup_iff_injective_getElem.mp hs.2.1 (a₁ := ⟨_, lt i⟩) (a₂ := ⟨_, lt j⟩) eq
  exact Fin.ext (Fin.mk.inj hij)

private theorem appears (t : Fin I.2.length) (y : Fin (3 * I.1)) :
    y.val ∈ I.2[t.val] ↔ ∃ j, family h t j = y := by
  have hs := h _ (List.getElem_mem t.isLt)
  have lt (j : Fin 3) : j.val < I.2[t.val].length := hs.1.symm ▸ j.isLt
  have eq (j : Fin 3) : (family h t j).val = I.2[t.val][j.val]'(lt j) := by
    change value I t j = _
    rw [value, List.getD_eq_getElem _ _ t.isLt, List.getD_eq_getElem _ _ (hs.1.symm ▸ j.isLt)]
  constructor
  · intro hy
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hy
    exact ⟨⟨j, hs.1 ▸ hj⟩, Fin.ext ((eq _).trans he)⟩
  · rintro ⟨j, rfl⟩
    rw [eq]; exact List.getElem_mem _

private theorem picks_iff : Picks (family h) ↔ ExactCoverBy3SetsFeasible I := by
  classical
  constructor
  · rintro ⟨S, hs⟩
    let keep (l : List ℕ) := decide (∃ t : Fin I.2.length, S t ∧ I.2[t.val] = l)
    refine ⟨I.2.filter keep, List.filter_sublist, fun y hy => ?_⟩
    obtain ⟨⟨t, j⟩, ⟨ht, hj⟩, hu⟩ := hs ⟨y, hy⟩
    refine ⟨I.2[t.val], ⟨List.mem_filter.mpr ⟨List.getElem_mem _,
      decide_eq_true ⟨t, ht, rfl⟩⟩, (appears h t ⟨y, hy⟩).mpr ⟨j, hj⟩⟩, ?_⟩
    rintro l ⟨hl, hy'⟩
    obtain ⟨s, hS, rfl⟩ := of_decide_eq_true (List.mem_filter.mp hl).2
    obtain ⟨i, hi⟩ := (appears h s ⟨y, hy⟩).mp hy'
    have eq : s = t := congrArg Prod.fst (hu (s, i) ⟨hS, hi⟩)
    rw [eq]
  · rintro ⟨s, hs, hc⟩
    refine ⟨fun t => I.2[t.val] ∈ s ∧ I.2.idxOf I.2[t.val] = t.val, fun y => ?_⟩
    obtain ⟨l, ⟨hl, hy⟩, hu⟩ := hc _ y.isLt
    let t : Fin I.2.length := ⟨I.2.idxOf l, List.idxOf_lt_length_iff.mpr (hs.subset hl)⟩
    have ht : I.2[t.val] = l := List.getElem_idxOf t.isLt
    obtain ⟨j, hj⟩ := (appears h t y).mp (ht.symm ▸ hy)
    refine ⟨(t, j), ⟨⟨ht.symm ▸ hl, by rw [ht]⟩, hj⟩, ?_⟩
    rintro ⟨u, i⟩ ⟨⟨hmem, hidx⟩, he⟩
    have eq := hu _ ⟨hmem, (appears h u y).mpr ⟨i, he⟩⟩
    have et : u = t := Fin.ext (hidx.symm.trans (congrArg (List.idxOf · I.2) eq))
    subst u
    exact Prod.ext rfl (family_inj h t (he.trans hj.symm))

end

private def draw (I : Input) (n : ℕ) : LatinSquareCompletionInstance :=
  let k := width n I.2.length
  let size := (colors I.2.length + 1) * k
  (size, grid size (clue k (links n I.2.length (value I)) (fun i => decide (i < n)) 0))

private theorem draw_spec {I : Input} (h : ExactCoverBy3Sets.WellFormed I) :
    WellFormed (draw I (3 * I.1)) ∧
    (SymmetricLatinSquareCompletionFeasible (draw I (3 * I.1)) ↔ ExactCoverBy3SetsFeasible I) := by
  let : NeZero (width (3 * I.1) I.2.length) := ⟨Nat.succ_ne_zero _⟩
  let : NeZero (colors I.2.length) := ⟨Nat.succ_ne_zero _⟩
  let N := network (family h) (value I) (fun _ _ => rfl)
  have odd : ∃ d, colors I.2.length = 2 * d + 1 := ⟨_, rfl⟩
  refine ⟨N.wellFormed odd, ?_, ?_⟩
  · intro hf
    obtain ⟨f, hf⟩ := N.sound odd hf
    exact (picks_iff h).mp (to_picks (family_inj h) hf)
  · intro hf
    obtain ⟨f, hf⟩ := from_picks (x := value I) (hx := fun _ _ => rfl) ((picks_iff h).mpr hf)
    exact N.complete odd hf

-- No candidates for three elements is a fixed negative instance. The guard bounds
-- the order even on inputs whose universe size was supplied in binary.
private def reject := draw (1, []) 3

private def universeSize (I : Input) := if I.2.length < I.1 then 0 else 3 * I.1

private def reduce (I : Input) := if valid I then draw I (universeSize I) else reject

private theorem reject_spec :
    WellFormed reject ∧ ¬SymmetricLatinSquareCompletionFeasible reject := by
  have hw : ExactCoverBy3Sets.WellFormed (1, []) := by simp [ExactCoverBy3Sets.WellFormed]
  exact ⟨(draw_spec hw).1, fun h => (by decide : ¬1 ≤ ([] : List (List ℕ)).length)
    (size_bound hw ((draw_spec hw).2.mp h))⟩

private theorem reduce_spec (I : Input) : WellFormed (reduce I) ∧
    (SymmetricLatinSquareCompletionFeasible (reduce I) ↔
      ExactCoverBy3Sets.WellFormed I ∧ ExactCoverBy3SetsFeasible I) := by
  unfold reduce
  split
  · rename_i hv
    obtain ⟨hb, hw⟩ := (valid_iff _).mp hv
    rw [universeSize, ite_eq_right (not_lt.mpr hb), and_iff_right hw]
    exact draw_spec hw
  · rename_i hv
    exact ⟨reject_spec.1, fun h => (reject_spec.2 h).elim,
      fun ⟨hw, hf⟩ => (hv ((valid_iff _).mpr ⟨size_bound hw hf, hw⟩)).elim⟩

-- Polynomial time on the actual encoding. A lookup takes at most one item,
-- appends a default singleton, and reads the first frame of that nonempty list.
section

open FrameLoop

private theorem lookupRaw {α : Type} [BitstringEncoding α] (d : α) :
    PolyRaw (fun p : List α × ℕ => p.1.getD p.2 d) := by
  obtain ⟨f, hf, h⟩ := (PolyRaw.dropTakeOne (β := α)).append (PolyRaw.const [d])
  refine ⟨firstFrame ∘ f, hf.comp polyFirstFrame, fun p => ?_⟩
  simp only [Function.comp_apply, h, List.take_one, List.head?_drop, List.getD_eq_getElem?_getD]
  cases p.1[p.2]? <;> simp [PolyRaw.encode_cons, firstFrame_delimit]

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawEq {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => decide (a x = b x)) := (ha.pair hb).comp PolyRaw.natEq

private theorem rawLt {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => decide (a x < b x)) := (ha.pair hb).comp PolyRaw.natLt

private theorem rawMod {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => a x % b x) := (ha.pair hb).comp BinaryNatArith.natMod_raw

private theorem rawNot {b : α → Bool} (hb : PolyRaw b) : PolyRaw (fun x => !b x) :=
  PolyRaw.boolOp (fun b _ => !b) hb (PolyRaw.const false)

private theorem rawAny {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun z : α × β => p z.1 z.2)) : PolyRaw (fun x => (l x).any (p x)) := by
  have h := PolyRaw.listFlatMap (f := fun a b => if p a b then [true] else [])
    hl (hp.ite (PolyRaw.const [true]) PolyRaw.nil)
  refine (rawLt (PolyRaw.const 0) (h.comp PolyRaw.length)).congr fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.length_pos_iff, List.any_eq_true]
  simp

private theorem rawGood : PolyRaw (fun z : ℕ × List ℕ => good z.1 z.2) := by
  have get (j : ℕ) : PolyRaw (fun z : ℕ × List ℕ => z.2.getD j 0) :=
    (PolyRaw.snd.pair (PolyRaw.const j)).comp (lookupRaw 0)
  have len : PolyRaw (fun z : ℕ × List ℕ => decide (z.2.length = 3)) :=
    rawEq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3)
  have bd (j) := rawLt (get j) PolyRaw.fst
  have eq (i j) := rawEq (get i) (get j)
  have bounds := PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) len (bd 0)) (bd 1)
  have dup := PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· || ·) (eq 0 1) (eq 0 2)) (eq 1 2)
  exact PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) bounds (bd 2)) (rawNot dup)

private theorem rawCount : PolyRaw (fun I : Input => I.2.length) :=
  PolyRaw.snd.comp PolyRaw.length

private theorem rawValid : PolyRaw valid := by
  have bad : PolyRaw (fun z : Input × List ℕ => !good (3 * z.1.1) z.2) :=
    rawNot ((((PolyRaw.const 3).natMul (PolyRaw.fst.comp PolyRaw.fst)).pair PolyRaw.snd).comp
      rawGood)
  exact rawNot (PolyRaw.boolOp (· || ·) (rawLt rawCount PolyRaw.fst)
    (rawAny (p := fun I l => !good (3 * I.1) l) PolyRaw.snd bad))

private theorem rawSize : PolyRaw universeSize := by
  unfold universeSize
  simpa only [decide_eq_true_eq] using
    (rawLt rawCount PolyRaw.fst).ite (PolyRaw.const 0) ((PolyRaw.const 3).natMul PolyRaw.fst)

private theorem size_le (I : Input) : universeSize I ≤ 3 * I.2.length := by
  unfold universeSize
  split <;> omega

private theorem rawRange : PolyRaw (fun I => List.range (universeSize I)) := by
  refine PolyRaw.range rawSize (Polynomial.C 3 * Polynomial.X) fun I => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, PolyRaw.encode_prod I,
    List.length_append]
  have hm := PolyRaw.length_le_encode_list I.2
  have hn := size_le I
  omega

end

section

variable {α : Type} [BitstringEncoding α]

private theorem rawEnds {n x : α → ℕ} (hn : PolyRaw n) (hx : PolyRaw x) :
    PolyRaw (fun z => ends (n z) (x z)) := by
  have p := hn.natAdd hx
  exact (p.pair (hx.pair (PolyRaw.const 0))).cons ((hx.pair (p.pair (PolyRaw.const 0))).cons
    (hx.pair (hx.pair (PolyRaw.const 1))).singleton)

private theorem rawWires {n m t j x : α → ℕ} (hn : PolyRaw n) (hm : PolyRaw m)
    (ht : PolyRaw t) (hj : PolyRaw j) (hx : PolyRaw x) :
    PolyRaw (fun z => wires (n z) (m z) (t z) (j z) (x z)) := by
  have d := (PolyRaw.const 2).natMul hn
  have r := d.natAdd ht
  have offset := (PolyRaw.const 3).natMul ht
  have a := ((d.natAdd hm).natAdd offset).natAdd hj
  have l := ((d.natAdd ((PolyRaw.const 4).natMul hm)).natAdd offset).natAdd hj
  have b := ((d.natAdd ((PolyRaw.const 7).natMul hm)).natAdd offset).natAdd hj
  have u := ((PolyRaw.const 2).natAdd offset).natAdd hj
  have v := ((PolyRaw.const 2).natAdd offset).natAdd
    (rawMod (hj.natAdd (PolyRaw.const 1)) (PolyRaw.const 3))
  have y := hn.natAdd hx
  have arc {i j g : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) (hg : PolyRaw g) :=
    hi.pair (hj.pair hg)
  have endList := (arc hx b u).cons ((arc b hx u).cons (arc b b (PolyRaw.const 1)).singleton)
  have rest := (arc a l (PolyRaw.const 0)).cons ((arc l a (PolyRaw.const 0)).cons
    ((arc l l v).cons endList))
  exact (arc r a v).cons ((arc a r v).cons ((arc a y u).cons ((arc y a u).cons rest)))

private theorem rawLinks :
    PolyRaw (fun I : Input => links (universeSize I) I.2.length (value I)) := by
  unfold links
  refine PolyRaw.append (PolyRaw.listFlatMap (f := fun I => ends (universeSize I)) rawRange
    (rawEnds (PolyRaw.fst.comp rawSize) PolyRaw.snd)) ?_
  refine PolyRaw.listFlatMap (PolyRaw.snd.comp PolyRaw.rangeLength) ?_
  refine PolyRaw.listFlatMap (PolyRaw.const (List.range 3)) ?_
  have input : PolyRaw (fun z : (Input × ℕ) × ℕ => z.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have t : PolyRaw (fun z : (Input × ℕ) × ℕ => z.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have row := (((input.comp PolyRaw.snd).pair t).comp (lookupRaw []))
  exact rawWires (input.comp rawSize) (input.comp rawCount) t PolyRaw.snd
    ((row.pair PolyRaw.snd).comp (lookupRaw 0))

private theorem rawTouches {es : α → Arcs} {i j : α → ℕ} (he : PolyRaw es)
    (hi : PolyRaw i) (hj : PolyRaw j) : PolyRaw (fun z => touches (es z) (i z) (j z)) := by
  unfold touches
  refine rawAny he ?_
  exact PolyRaw.boolOp (· && ·) (rawEq (PolyRaw.fst.comp hi) PolyRaw.snd_fst)
    (rawEq (PolyRaw.fst.comp hj) (PolyRaw.snd_snd.comp PolyRaw.fst))

private theorem rawPartners {es : α → Arcs} {i g : α → ℕ} (he : PolyRaw es)
    (hi : PolyRaw i) (hg : PolyRaw g) : PolyRaw (fun z => partners (es z) (i z) (g z)) := by
  unfold partners
  refine PolyRaw.listFlatMap he ?_
  exact (PolyRaw.boolOp (· && ·) (rawEq (PolyRaw.fst.comp hi) PolyRaw.snd_fst)
    (rawEq (PolyRaw.fst.comp hg) (PolyRaw.snd_snd.comp PolyRaw.snd))).ite
      (PolyRaw.snd_snd.comp PolyRaw.fst).singleton PolyRaw.nil

private theorem rawSide {k i b j : α → ℕ} {es : α → Arcs} (hk : PolyRaw k) (he : PolyRaw es)
    (hi : PolyRaw i) (hb : PolyRaw b) (hj : PolyRaw j) :
    PolyRaw (fun z => side (k z) (es z) (i z) (b z) (j z)) := by
  have hl := rawPartners he hi (hb.natSub (PolyRaw.const 1))
  have tst := PolyRaw.boolOp (· && ·) (rawEq hi hj)
    (rawLt (PolyRaw.const 0) (hl.comp PolyRaw.length))
  have h := (hl.pair (PolyRaw.const 0)).comp (lookupRaw 0)
  exact tst.ite ((rawMod (hi.natAdd h) hk).natAdd (PolyRaw.const 1))
    (((rawMod ((hk.natSub hj).natAdd hi) hk).natAdd (hk.natMul hb)).natAdd (PolyRaw.const 1))

private theorem rawClue {k n r s : α → ℕ} {es : α → Arcs} (hk : PolyRaw k) (he : PolyRaw es)
    (hn : PolyRaw n) (hr : PolyRaw r) (hs : PolyRaw s) :
    PolyRaw (fun z => clue (k z) (es z) (fun i => decide (i < n z)) 0 (r z) (s z)) := by
  have i := rawMod hr hk
  have j := rawMod hs hk
  have a := hr.natDiv hk
  have b := hs.natDiv hk
  have ha := rawEq a (PolyRaw.const 0)
  have hb := rawEq b (PolyRaw.const 0)
  have pin := (PolyRaw.boolOp (· && ·) (rawEq i j) (rawLt i hn)).ite
    ((hk.natMul (PolyRaw.const (0 + 1))).natAdd (PolyRaw.const 1)) (PolyRaw.const 0)
  have mid := (rawTouches he i j).ite pin ((rawMod (i.natAdd j) hk).natAdd (PolyRaw.const 1))
  simpa only [clue, decide_eq_true_eq] using ha.ite (hb.ite mid (rawSide hk he i b j))
    (hb.ite (rawSide hk he j a i) (PolyRaw.const 0))

end

private theorem rawDraw : PolyRaw (fun I => draw I (universeSize I)) := by
  let k (I : Input) := width (universeSize I) I.2.length
  let size (I : Input) := (colors I.2.length + 1) * k I
  have hk : PolyRaw k := (((PolyRaw.const 2).natMul rawSize).natAdd
    ((PolyRaw.const 10).natMul rawCount)).natAdd (PolyRaw.const 1)
  have hc := ((PolyRaw.const 2).natMul (((PolyRaw.const 3).natMul rawCount).natAdd
    (PolyRaw.const 2))).natAdd (PolyRaw.const 1)
  have hs : PolyRaw size := (hc.natAdd (PolyRaw.const 1)).natMul hk
  have hr : PolyRaw (fun I => List.range (size I)) := by
    open Polynomial in
      refine PolyRaw.range hs ((C 6 * X + C 6) * (C 16 * X + C 1)) fun I => ?_
    have hm := PolyRaw.length_le_encode_list I.2
    have hn := size_le I
    simp only [size, k, colors, width, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, PolyRaw.encode_prod I, List.length_append]
    apply Nat.mul_le_mul <;> omega
  unfold draw grid
  refine PolyRaw.pair hs (PolyRaw.listMap hr (PolyRaw.listMap (PolyRaw.fst.comp hr) ?_))
  have inp : PolyRaw (fun z : (Input × ℕ) × ℕ => z.1.1) := PolyRaw.fst.comp PolyRaw.fst
  exact rawClue (inp.comp hk) (inp.comp rawLinks) (inp.comp rawSize)
    (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd

private def emit (x : List Bool) := bitEncode ((bitDecode (α := Input) x).elim reject reduce)

open FrameLoop in
private theorem poly_emit : IsPolyTime emit :=
  (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    (show PolyRaw reduce from rawValid.ite rawDraw (PolyRaw.const reject)) reject).comp
      KeyTheorems.PHCollapse.polyEncode

private theorem emit_correct (x : List Bool) :
    exactCoverBy3SetsDec x = symmetricLatinSquareCompletionDec (emit x) := by
  rw [Bool.eq_iff_iff]
  cases h : bitDecode (α := Input) x with
  | none => simp [exactCoverBy3SetsDec, emit, symmetricLatinSquareCompletionDec, h, reject_spec.2]
  | some I =>
    simp [exactCoverBy3SetsDec, emit, symmetricLatinSquareCompletionDec, h,
      (reduce_spec I).1, (reduce_spec I).2]

/-- **SAT reduces to SYMMETRIC LATIN SQUARE COMPLETION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Colbourn (1983). -/
public theorem satDec_polyManyOneRed_symmetricLatinSquareCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec symmetricLatinSquareCompletionDec :=
  ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans ⟨emit, poly_emit, emit_correct⟩

end MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion
