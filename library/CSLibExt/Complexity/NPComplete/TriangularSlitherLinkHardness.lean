/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TriangularSlitherLinkDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Logics.Propositional.CNF.Semantics
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.SimpleGraph.WalkPath

/-!
# SAT reduces to TRIANGULAR SLITHER LINK

Reduce from monotone 3-SAT. Each variable uses its first occurrence column. Each box
of the array requests a contact with the row above or below it. Each also requests a
horizontal contact unless its vertical choice witnesses a true literal. Neighboring boxes
cannot both claim their common contact. The negative clauses precede the positive ones,
so the vertical choices at their boundary give a single satisfying assignment.

A box is a seven-by-seven array of parts, each realized by a five-by-five array of tiles.
Use two axes along grid edges. A unit parallelogram contains two triangles, even across
changes of parity of the row. Each tile covers six by seven such parallelograms. The proof
checks explicit local paths and joins them in a single loop. Conversely, just the clues
and the zero-or-two degree condition on a loop force the contact rules.

The argument is derived here. For the underlying result: J. Kölker, *Selected Slither Link
variants are NP-complete*, Journal of Information Processing 20(3) (2012), 709–712,
doi:10.2197/ipsjjip.20.709, Theorem 2 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangularSlitherLink

private abbrev Point := ℕ × ℕ

private def ax (x y : ℕ) : Point := (x + y / 2, y)

private theorem ax_inj {x y u v : ℕ} : ax x y = ax u v ↔ x = u ∧ y = v := by
  simp only [ax, Prod.mk.injEq]
  omega

private theorem lowerFace (x y : ℕ) :
    sides y (2 * x + y) =
      [s(ax x y, ax (x + 1) y), s(ax (x + 1) y, ax x (y + 1)), s(ax x y, ax x (y + 1))] := by
  rw [sides_eq]
  split
  · simp only [ax]
    congr 1 <;> repeat' first | omega | congr 1
  · omega

private theorem upperFace (x y : ℕ) :
    sides y (2 * x + y + 1) =
      [s(ax x (y + 1), ax (x + 1) (y + 1)), s(ax (x + 1) (y + 1), ax (x + 1) y),
        s(ax x (y + 1), ax (x + 1) y)] := by
  rw [sides_eq]
  split
  · omega
  · simp only [ax]
    congr 1 <;> repeat' first | omega | congr 1

private structure Lines where
  h : ℕ → ℕ → Bool
  v : ℕ → ℕ → Bool
  d : ℕ → ℕ → Bool

private def Lines.faces (a : Lines) (x y : ℕ) (up : Bool) : List Bool :=
  if up then [a.h x (y + 1), a.v (x + 1) y, a.d x y] else [a.h x y, a.d x y, a.v x y]

private def Lines.star (a : Lines) (x y : ℕ) : List Bool :=
  [a.h x y, a.h (x - 1) y, a.v x y, a.v x (y - 1), a.d (x - 1) y, a.d x (y - 1)]

private def readLines (E : List (Sym2 Point)) : Lines where
  h x y := decide (s(ax x y, ax (x + 1) y) ∈ E)
  v x y := decide (s(ax x y, ax x (y + 1)) ∈ E)
  d x y := decide (s(ax (x + 1) y, ax x (y + 1)) ∈ E)

private theorem read_face (E : List (Sym2 Point)) (x y : ℕ) (up : Bool) :
    ((readLines E).faces x y up).countP id =
      (sides y (2 * x + y + up.toNat)).countP (· ∈ E) := by
  cases up <;> simp [Lines.faces, readLines, lowerFace, upperFace, List.countP_cons, Sym2.eq_swap]

private def around (x y : ℕ) : List Point :=
  [ax (x + 1) y, ax (x - 1) y, ax x (y + 1), ax x (y - 1), ax (x - 1) (y + 1),
    ax (x + 1) (y - 1)]

private theorem read_star (E : List (Sym2 Point)) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    ((readLines E).star x y).countP id = (around x y).countP (fun p => s(ax x y, p) ∈ E) := by
  simp [Lines.star, readLines, around, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy,
    List.countP_cons, Sym2.eq_swap]

private theorem cycle_star {i : TriangularSlitherLinkInstance} {u : Point}
    {c : (Graph i).Walk u u} (hc : c.IsCycle) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    ((readLines c.edges).star x y).countP id ∈ [0, 2] := by
  have hn : (around x y).Nodup := by
    simp [around, ax_inj]
    omega
  let N := (around x y).filter fun p => decide (s(ax x y, p) ∈ c.edges)
  have hset : (N.toFinset : Set Point) = c.toSubgraph.neighborSet (ax x y) := by
    ext p
    simp only [N, Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      SimpleGraph.Subgraph.mem_neighborSet, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
    refine and_iff_right_of_imp fun he => ?_
    have ha := c.toSubgraph.adj_sub (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he)
    rw [graph_adj_iff] at ha
    simp only [around, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff, ax] at ha ⊢
    rcases ha with ⟨_, _, _, _, (⟨_, _⟩ | ⟨_, _ | h⟩) | (⟨_, _⟩ | ⟨_, _ | h⟩)⟩ <;>
      first | omega | (by_cases h₁ : y % 2 = 0 <;> by_cases h₂ : p.2 % 2 = 0 <;>
        simp [h₁, h₂] at h <;> omega)
  rw [read_star _ hx hy, List.countP_eq_length_filter]
  change N.length ∈ [0, 2]
  rw [← List.toFinset_card_of_nodup (hn.filter _), ← Set.ncard_coe_finset, hset]
  by_cases hs : ax x y ∈ c.support
  · simp [hc.ncard_neighborSet_toSubgraph_eq_two hs]
  · have hzero : c.toSubgraph.neighborSet (ax x y) = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun _ hp =>
        hs (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hp)
    simp [hzero]

/-! ### Putting rectangular arrays of pairs of triangles on the board -/

-- Cells outside the prescribed parallelogram are left unclued. The extra margin allows
-- a path to turn around at the end of a row.
private def board (w h : ℕ) (code : ℕ → ℕ → Bool → ℕ) : TriangularSlitherLinkInstance :=
  (List.range (h + 4)).map fun y => (List.range (2 * (w + h + 8))).map fun k =>
    if 2 ≤ y ∧ y < h + 2 ∧ 4 + y ≤ k ∧ k < 2 * (w + 2) + y then
      code ((k - y) / 2 - 2) (y - 2) (decide ((k - y) % 2 = 1))
    else 0

private theorem board_size (w h : ℕ) (code : ℕ → ℕ → Bool → ℕ) :
    ((board w h code).headD []).length / 2 = w + h + 8 ∧
      (board w h code).length = h + 4 ∧ WellFormed (board w h code) := by
  have hrow : ∀ r ∈ board w h code, r.length = 2 * (w + h + 8) := by
    simp [board]
  have hh : (board w h code).length = h + 4 := by simp [board]
  have hw : ((board w h code).headD []).length / 2 = w + h + 8 := by
    obtain ⟨r, rs, he⟩ := List.exists_cons_of_length_pos
      (show 0 < (board w h code).length by simp [board])
    rw [he, List.headD_cons, hrow r (by rw [he]; simp)]
    omega
  exact ⟨hw, hh, (wellFormed_iff _).mpr (by rw [hw, hh]; exact ⟨by omega, by omega, hrow⟩)⟩

private theorem board_clue (w h : ℕ) (code : ℕ → ℕ → Bool → ℕ) {y k : ℕ}
    (hy : y < h + 4) (hk : k < 2 * (w + h + 8)) :
    ((board w h code).getD y []).getD k 0 =
      if 2 ≤ y ∧ y < h + 2 ∧ 4 + y ≤ k ∧ k < 2 * (w + 2) + y then
        code ((k - y) / 2 - 2) (y - 2) (decide ((k - y) % 2 = 1))
      else 0 := by
  simp [board, List.getD_eq_getElem?_getD, hy, hk]

private theorem board_constraints {w h : ℕ} {code : ℕ → ℕ → Bool → ℕ} {u : Point}
    (c : (Graph (board w h code)).Walk u u) :
    (∀ y < (board w h code).length, ∀ k < 2 * (((board w h code).headD []).length / 2),
        0 < ((board w h code).getD y []).getD k 0 →
        (sides y k).countP (· ∈ c.edges) + 1 = ((board w h code).getD y []).getD k 0) ↔
      ∀ x < w, ∀ y < h, ∀ b, 0 < code x y b →
        ((readLines c.edges).faces (x + 2) (y + 2) b).countP id + 1 = code x y b := by
  obtain ⟨hw, hh, _⟩ := board_size w h code
  rw [hw, hh]
  constructor
  · intro H x hx y hy b
    rw [read_face]
    have hb : b.toNat < 2 := by cases b <;> decide
    let k := 2 * (x + 2) + (y + 2) + b.toNat
    have hk : k < 2 * (w + h + 8) := by dsimp [k]; omega
    have key := H (y + 2) (by omega) k hk
    have hdec : decide ((k - (y + 2)) % 2 = 1) = b := by
      dsimp [k]
      cases b <;> simp
      omega
    rw [board_clue _ _ _ (by omega) hk, hdec, Nat.add_sub_cancel,
      show (k - (y + 2)) / 2 - 2 = x by dsimp [k]; omega] at key
    split at key
    · exact key
    · dsimp [k] at *; omega
  · intro H y hy k hk
    rw [board_clue _ _ _ hy hk]
    split
    · intro hp
      have key := H ((k - y) / 2 - 2) (by omega) (y - 2) (by omega) _ hp
      rw [read_face, show y - 2 + 2 = y by omega,
        show 2 * ((k - y) / 2 - 2 + 2) + y + (decide ((k - y) % 2 = 1)).toNat = k by
          by_cases ht : (k - y) % 2 = 1 <;> simp [ht] <;> omega] at key
      exact key
    · simp

/-! ### A rectangular array of monotone clauses -/

open Cslib.Logic.LegacyPL

-- A set bit on a horizontal seam belongs to the tile to its right. A set bit on a
-- vertical seam belongs to the tile below it. A tile must occupy either its top or
-- its bottom contact. It must also occupy one horizontal contact unless the literal
-- at this position is satisfied by the vertical contact.
private def contact (neg hit left right top bottom : Bool) : Prop :=
  (top = true ∨ bottom = true) ∧ (left = true ∨ right = true ∨
    hit = true ∧ (if neg then bottom else top) = true)

private def routed (w h k : ℕ) (hit : ℕ → ℕ → Bool) : Prop :=
  ∃ X Y : ℕ → ℕ → Bool, ∀ j < h, X 0 j = false ∧ X w j = true ∧
    ∀ i < w, contact (decide (j < k)) (hit i j) (X i j) (!X (i + 1) j) (Y i j) (!Y i (j + 1))

private theorem routed_iff {w h k : ℕ} (hk : k ≤ h) (hit : ℕ → ℕ → Bool) :
    routed w h k hit ↔ ∃ a : ℕ → Bool, ∀ j < h,
      ∃ i < w, hit i j = true ∧ a i = decide (k ≤ j) := by
  constructor
  · rintro ⟨X, Y, H⟩
    refine ⟨fun i => Y i k, fun j hj => ?_⟩
    obtain ⟨hl, hr, hrow⟩ := H j hj
    have step : ∀ n ≤ w, X n j = true → ∃ i < n, X i j = false ∧ X (i + 1) j = true := by
      intro n
      induction n with
      | zero => simp [hl]
      | succ n ih =>
        intro hn hx
        cases hn' : X n j with
        | false => exact ⟨n, by omega, hn', hx⟩
        | true =>
          obtain ⟨i, hi, he⟩ := ih (by omega) hn'
          exact ⟨i, by omega, he⟩
    obtain ⟨i, hi, h₀, h₁⟩ := step w le_rfl hr
    have mono : ∀ s t, s ≤ t → t ≤ h → Y i t = true → Y i s = true := by
      intro s t hst
      induction hst with
      | refl => exact fun _ => id
      | @step t _ ih =>
        intro hth ht
        have ho := ((H t hth).2.2 i hi).1
        exact ih (by omega) (by simpa [ht] using ho)
    have hd := (hrow i hi).2
    simp only [h₀, h₁, Bool.not_true, Bool.false_eq_true, false_or] at hd
    refine ⟨i, hi, hd.1, ?_⟩
    by_cases hn : j < k
    · have hf : Y i (j + 1) = false := by simpa [hn] using hd.2
      have hne : Y i k ≠ true := fun he => by rw [mono _ _ hn hk he] at hf; contradiction
      simp [Nat.not_le.mpr hn, hne]
    · have he : Y i j = true := by simpa [hn] using hd.2
      simp [mono k j (by omega) (by omega) he, Nat.le_of_not_gt hn]
  · rintro ⟨a, ha⟩
    classical
    let seen := fun n j => ∃ i < n, hit i j = true ∧ a i = decide (k ≤ j)
    refine ⟨fun n j => decide (seen n j), fun i _ => a i, fun j hj => ?_⟩
    refine ⟨by simp [seen], decide_eq_true (ha j hj), fun i _ => ?_⟩
    refine ⟨by cases a i <;> simp, ?_⟩
    by_cases h : seen (i + 1) j
    · obtain ⟨t, ht, hh, ht'⟩ := h
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hti | rfl
      · exact Or.inl (decide_eq_true ⟨t, hti, hh, ht'⟩)
      · exact Or.inr (Or.inr ⟨hh, by by_cases hn : j < k <;> simp [ht', hn]; omega⟩)
    · exact Or.inr (Or.inl (by simp [h]))

-- Only positions in the input matter, not the possibly much larger declared number
-- of variables. All occurrences of a variable use its first position in this list.
private def columns (φ : CNF) : List ℕ := φ.flatten.map Prod.fst

private def signedRows (φ : CNF) (b : Bool) : CNF :=
  φ.filter fun c => c.all fun l => l.2 == b

private def rows (φ : CNF) : CNF := signedRows φ false ++ signedRows φ true

private def entry (φ : CNF) (i j : ℕ) : Bool :=
  ((rows φ).getD j []).any fun l => decide ((columns φ).idxOf l.1 = i)

private theorem row_spec {φ : CNF} {j : ℕ} (hj : j < (rows φ).length) :
    (rows φ).getD j [] ∈ φ ∧ ∀ l ∈ (rows φ).getD j [],
      l.2 = decide ((signedRows φ false).length ≤ j) := by
  let m := (signedRows φ false).length
  have hm : ((rows φ).getD j []) ∈ signedRows φ (decide (m ≤ j)) := by
    unfold rows at *
    rw [List.getD_eq_getElem?_getD, List.getElem?_append]
    by_cases h : j < (signedRows φ false).length
    · simp [m, h, Nat.not_le.mpr h, List.getElem_mem]
    · have hu : j - m < (signedRows φ true).length := by
        simp only [List.length_append] at hj
        unfold m; omega
      simp [m, h, Nat.le_of_not_gt h, show j - (signedRows φ false).length < _ from hu,
        List.getElem_mem]
  simpa only [signedRows, List.mem_filter, List.all_eq_true, beq_iff_eq, m] using hm

private theorem route_formula {n : ℕ} {φ : CNF} (hw : MonotoneThreeSat.WellFormed (n, φ)) :
    MonotoneThreeSat.MonotoneThreeSatFeasible (n, φ) ↔
      routed (columns φ).length (rows φ).length (signedRows φ false).length (entry φ) := by
  rw [routed_iff (by simp [rows])]
  constructor
  · rintro ⟨a, _, ha⟩
    refine ⟨fun i => a.getD ((columns φ).getD i 0) false, fun j hj => ?_⟩
    obtain ⟨hc, hs⟩ := row_spec hj
    obtain ⟨l, hl, hp⟩ := (CNFClause.satisfies_def.mp (ha _ hc))
    have hm : l.1 ∈ columns φ := List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨_, hc, hl⟩, rfl⟩
    have hi := List.idxOf_lt_length_iff.mpr hm
    refine ⟨_, hi, List.any_eq_true.mpr ⟨l, hl, by simp⟩, ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem_idxOf] using
      hp.trans (hs l hl)
  · rintro ⟨a, ha⟩
    refine ⟨(List.range n).map fun x => a ((columns φ).idxOf x), by simp, ?_⟩
    intro c hc
    have hm : c ∈ rows φ := by
      simp only [rows, List.mem_append, signedRows, List.mem_filter, List.all_eq_true, beq_iff_eq]
      exact (hw c hc).2.2.elim (fun h => Or.inr ⟨hc, h⟩) (fun h => Or.inl ⟨hc, h⟩)
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
    have hd : (rows φ).getD j [] = c := by simp [List.getD_eq_getElem?_getD, hj, he]
    obtain ⟨i, _, hi, hp⟩ := ha j hj
    obtain ⟨l, hl, hli⟩ := List.any_eq_true.mp hi
    have hsign := (row_spec hj).2 l hl
    rw [hd] at hl
    have hlt := (hw c hc).2.1 l hl
    refine CNFClause.satisfies_def.mpr ⟨l, hl, ?_⟩
    have hidx := of_decide_eq_true hli
    simp [List.getD_eq_getElem?_getD, hlt, hidx, hp, hsign]

/-! ### Local triangular tiles

Each tile is six parallelograms wide and seven high. The four contacts, in the order
left, right, top, bottom, are numbered 0 to 3. The two edges heading from a contact
into the tile form a pair. A tile takes a contact by using both edges of the pair.
A pin takes a specified contact, and a wire takes at least one of its two contacts.
For a fork the lowercase contact is an alternative to both uppercase contacts.
-/

private inductive Tile where
  | empty | pinL | pinR | lr | ud | lu | ld | ru | rd | rud
  | lRU | lRD | rLU | rLD | lUD | rUD | uLR | dLR
  deriving DecidableEq

private def Tile.choices : Tile → List (List ℕ)
  | .empty => [[]]
  | .pinL => [[0]]
  | .pinR => [[1]]
  | .lr => [[0], [1]]
  | .ud => [[2], [3]]
  | .lu => [[0], [2]]
  | .ld => [[0], [3]]
  | .ru => [[1], [2]]
  | .rd => [[1], [3]]
  | .rud => [[1], [2], [3]]
  | .lRU => [[0], [1, 2]]
  | .lRD => [[0], [1, 3]]
  | .rLU => [[1], [0, 2]]
  | .rLD => [[1], [0, 3]]
  | .lUD => [[0], [2, 3]]
  | .rUD => [[1], [2, 3]]
  | .uLR => [[2], [0, 1]]
  | .dLR => [[3], [0, 1]]

-- Two bits per clue, in order of increasing row, column and orientation.
private def Tile.word : Tile → ℕ
  | .empty => 124714807872286994767667344634008146125250788414805
  | .pinL => 124714807874052209486807053855254790496095804151125
  | .pinR => 124714807872265732678730941754619888364103532893525
  | .lr => 124714807866480888184483800199605226439156386058581
  | .ud => 124235252843178868053011933283078403211817192341589
  | .lu => 124714807872265727141601765327233982567630503231573
  | .ld => 124235252299641565431054080317805997953823161012565
  | .ru => 124623464205641611230957017115703932625332410335317
  | .rd => 124235252843200137295314722404340752075081513260373
  | .rud => 124235252286498154725950036852358843543573566406741
  | .lRU => 124806152084936621754986721719354206013388234244181
  | .lRD => 124235252842838556867620602294913001329950111125845
  | .rLU => 124806152118369370775056796264302636480535960305749
  | .rLD => 124235252287242520278056454946281919643850271709525
  | .lUD => 124235252299662830901162849751353733991747940597845
  | .rUD => 124235252394941931116773670679613999341726118264917
  | .uLR => 124714807868586388014057443935710680154430806245461
  | .dLR => 124235252309020601508280239342941874555031985150293

-- Each path encodes (x,y) as x + 7*y. The order agrees with `choices`.
private def Tile.paths : Tile → List (List ℕ)
  | .empty =>
    [[35, 36, 37, 38, 39, 40, 41]]
  | .pinL =>
    [[35, 36, 29, 23, 22, 21, 15, 16, 10, 17, 24, 30, 37, 44, 38, 39, 40, 41]]
  | .pinR =>
    [[35, 36, 29, 23, 24, 25, 26, 27, 33, 32, 31, 30, 37, 38, 39, 40, 41]]
  | .lr =>
    [[35, 36, 30, 23, 16, 22, 21, 15, 9, 10, 17, 18, 19, 25, 24, 31, 32, 39, 40, 41],
     [35, 36, 30, 23, 22, 16, 17, 11, 18, 24, 31, 32, 25, 26, 27, 33, 39, 40, 41]]
  | .ud =>
    [[35, 36, 29, 30, 23, 22, 15, 9, 3, 10, 16, 17, 11, 18, 24, 25, 26, 33, 32, 31, 38, 39, 46,
      40, 41],
     [35, 36, 29, 30, 23, 16, 10, 17, 18, 25, 24, 31, 38, 32, 39, 45, 52, 46, 40, 41]]
  | .lu =>
    [[35, 36, 29, 23, 22, 21, 15, 16, 10, 17, 24, 30, 37, 38, 39, 40, 41],
     [35, 36, 29, 23, 22, 16, 9, 3, 10, 17, 24, 30, 37, 38, 39, 40, 41]]
  | .ld =>
    [[35, 36, 29, 23, 16, 22, 21, 15, 9, 10, 17, 11, 18, 19, 25, 31, 24, 30, 37, 44, 38, 39, 40,
      41],
     [35, 36, 37, 30, 23, 22, 16, 17, 11, 18, 25, 24, 31, 32, 38, 45, 52, 46, 40, 41]]
  | .ru =>
    [[35, 36, 30, 23, 22, 15, 16, 10, 17, 24, 31, 32, 25, 26, 27, 33, 39, 38, 45, 46, 40, 41],
     [35, 36, 29, 23, 16, 9, 3, 10, 17, 24, 30, 37, 44, 38, 31, 25, 32, 39, 46, 40, 41]]
  | .rd =>
    [[35, 36, 37, 30, 23, 22, 16, 17, 24, 18, 19, 25, 26, 27, 33, 32, 31, 38, 39, 46, 40, 41],
     [35, 36, 37, 31, 30, 23, 22, 16, 17, 24, 18, 19, 25, 26, 32, 39, 45, 52, 46, 40, 41]]
  | .rud =>
    [[35, 36, 37, 30, 23, 16, 17, 11, 18, 24, 31, 38, 32, 25, 26, 27, 33, 39, 40, 41],
     [35, 36, 37, 30, 23, 16, 15, 9, 3, 10, 17, 24, 25, 32, 31, 38, 39, 40, 41],
     [35, 36, 37, 30, 23, 16, 17, 11, 18, 24, 31, 32, 38, 45, 52, 46, 40, 41]]
  | .lRU =>
    [[35, 36, 37, 31, 30, 23, 22, 21, 15, 9, 16, 17, 11, 18, 24, 25, 32, 39, 38, 45, 46, 40, 41],
     [35, 36, 29, 23, 16, 9, 3, 10, 17, 11, 18, 24, 30, 37, 31, 25, 26, 27, 33, 39, 32, 38, 45,
      46, 40, 41]]
  | .lRD =>
    [[35, 36, 29, 23, 16, 22, 21, 15, 9, 10, 17, 24, 30, 37, 31, 38, 39, 46, 40, 41],
     [35, 36, 30, 23, 22, 16, 17, 24, 31, 37, 38, 32, 25, 26, 27, 33, 39, 45, 52, 46, 40, 41]]
  | .rLU =>
    [[35, 36, 29, 23, 16, 17, 18, 24, 30, 37, 44, 38, 31, 32, 25, 26, 27, 33, 39, 45, 46, 40,
      41],
     [35, 36, 37, 44, 38, 31, 30, 23, 22, 21, 15, 9, 3, 10, 17, 18, 19, 25, 32, 39, 45, 46, 40,
      41]]
  | .rLD =>
    [[35, 36, 29, 23, 16, 15, 9, 10, 17, 18, 24, 30, 37, 44, 38, 31, 25, 26, 27, 33, 39, 40, 41],
     [35, 36, 29, 30, 23, 22, 21, 15, 16, 9, 10, 17, 18, 24, 31, 37, 44, 38, 45, 52, 46, 40, 41]]
  | .lUD =>
    [[35, 36, 30, 23, 22, 21, 15, 9, 16, 17, 11, 18, 25, 31, 37, 44, 38, 39, 40, 41],
     [35, 36, 29, 23, 16, 9, 3, 10, 17, 18, 25, 31, 24, 30, 37, 38, 45, 52, 46, 40, 41]]
  | .rUD =>
    [[35, 36, 29, 23, 22, 15, 16, 17, 11, 18, 24, 30, 31, 25, 26, 27, 33, 39, 46, 40, 41],
     [35, 36, 29, 23, 22, 15, 9, 3, 10, 17, 18, 25, 31, 37, 44, 38, 45, 52, 46, 39, 40, 41]]
  | .uLR =>
    [[35, 36, 37, 44, 38, 31, 30, 23, 16, 15, 9, 3, 10, 17, 24, 25, 32, 39, 40, 41],
     [35, 36, 29, 23, 22, 21, 15, 16, 17, 11, 18, 24, 31, 37, 44, 38, 32, 25, 26, 27, 33, 39,
      40, 41]]
  | .dLR =>
    [[35, 36, 29, 23, 16, 15, 9, 10, 17, 24, 30, 37, 44, 38, 31, 25, 26, 32, 39, 45, 52, 46, 40,
      41],
     [35, 36, 30, 23, 22, 21, 15, 16, 9, 10, 17, 24, 18, 25, 26, 27, 33, 32, 31, 37, 44, 38, 45,
      39, 40, 41]]

private def Tile.simple : Tile → Bool
  | .rud | .lRU | .lRD | .rLU | .rLD | .lUD | .rUD | .uLR | .dLR => false
  | _ => true

private def fitsPorts (t : Tile) (avail : ℕ → Bool) : Prop :=
  ∃ ps ∈ t.choices, ∀ p ∈ ps, avail p = true

private def Lines.taken (a : Lines) : ℕ → Bool
  | 0 => a.h 0 3 && a.d 0 2
  | 1 => a.h 5 3 && a.d 5 3
  | 2 => a.d 2 0 && a.v 3 0
  | _ => a.v 3 6 && a.d 3 6

private def digit (word i : ℕ) : ℕ := word / 4 ^ i % 4

private def degreeOK (u : List Bool) : Prop := u.countP id ∈ [0, 2]

private def localLaw (a : Lines) (word i : ℕ) : Prop :=
  if i < 84 then
    (a.faces (i % 12 / 2) (i / 12) (decide (i % 2 = 1))).countP id + 1 = digit word i ∨
      digit word i = 0
  else if i < 114 then degreeOK (a.star ((i - 84) % 5 + 1) ((i - 84) / 5 + 1))
  else True

private def paired (a : Lines) : Prop :=
  a.h 0 3 = a.d 0 2 ∧ a.h 5 3 = a.d 5 3 ∧ a.d 2 0 = a.v 3 0 ∧ a.v 3 6 = a.d 3 6

private theorem selected {a : Lines} {word : ℕ} (h : ∀ i, localLaw a word i) (ids : List ℕ) :
    ∀ i ∈ ids, localLaw a word i := fun i _ => h i

private theorem one3 (x y z : Bool) :
    [x, y, z].countP id = 1 ↔ (x = true ∨ y = true ∨ z = true) ∧
      (x = false ∨ y = false) ∧ (x = false ∨ z = false) ∧ (y = false ∨ z = false) := by
  cases x <;> cases y <;> cases z <;> decide

private theorem two3 (x y z : Bool) :
    [x, y, z].countP id = 2 ↔ (x = false ∨ y = false ∨ z = false) ∧
      (x = true ∨ y = true) ∧ (x = true ∨ z = true) ∧ (y = true ∨ z = true) := by
  cases x <;> cases y <;> cases z <;> decide

private theorem six (a b c d e f : Bool) :
    degreeOK [a, b, c, d, e, f] ↔
      (a = false ∨ b ∨ c ∨ d ∨ e ∨ f) ∧ (b = false ∨ a ∨ c ∨ d ∨ e ∨ f) ∧
      (c = false ∨ a ∨ b ∨ d ∨ e ∨ f) ∧ (d = false ∨ a ∨ b ∨ c ∨ e ∨ f) ∧
      (e = false ∨ a ∨ b ∨ c ∨ d ∨ f) ∧ (f = false ∨ a ∨ b ∨ c ∨ d ∨ e) ∧
      (¬a ∨ ¬b ∨ ¬c) ∧ (¬a ∨ ¬b ∨ ¬d) ∧ (¬a ∨ ¬b ∨ ¬e) ∧ (¬a ∨ ¬b ∨ ¬f) ∧
      (¬a ∨ ¬c ∨ ¬d) ∧ (¬a ∨ ¬c ∨ ¬e) ∧ (¬a ∨ ¬c ∨ ¬f) ∧ (¬a ∨ ¬d ∨ ¬e) ∧
      (¬a ∨ ¬d ∨ ¬f) ∧ (¬a ∨ ¬e ∨ ¬f) ∧ (¬b ∨ ¬c ∨ ¬d) ∧ (¬b ∨ ¬c ∨ ¬e) ∧
      (¬b ∨ ¬c ∨ ¬f) ∧ (¬b ∨ ¬d ∨ ¬e) ∧ (¬b ∨ ¬d ∨ ¬f) ∧ (¬b ∨ ¬e ∨ ¬f) ∧
      (¬c ∨ ¬d ∨ ¬e) ∧ (¬c ∨ ¬d ∨ ¬f) ∧ (¬c ∨ ¬e ∨ ¬f) ∧ (¬d ∨ ¬e ∨ ¬f) := by
  unfold degreeOK
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp

private def axialStep (p q : ℕ × ℕ) : Prop :=
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)) ∨
  (p.2 + 1 = q.2 ∧ (p.1 = q.1 ∨ p.1 = q.1 + 1)) ∨
  (q.2 + 1 = p.2 ∧ (q.1 = p.1 ∨ q.1 = p.1 + 1))

private instance decAxialStep : DecidableRel axialStep := fun _ _ => by
  unfold axialStep
  infer_instance

private def unpack (n : ℕ) : ℕ × ℕ := (n % 7, n / 7)

private def along (l : List (ℕ × ℕ)) (p q : ℕ × ℕ) : Bool :=
  (l.zip l.tail).contains (p, q) || (l.zip l.tail).contains (q, p)

private def drawn (l : List (ℕ × ℕ)) : Lines where
  h x y := along l (x, y) (x + 1, y)
  v x y := along l (x, y) (x, y + 1)
  d x y := along l (x + 1, y) (x, y + 1)

private def allowedPoint (ps : List ℕ) (p : ℕ × ℕ) : Prop :=
  (0 < p.1 ∧ p.1 < 6 ∧ 0 < p.2 ∧ p.2 < 7) ∨ p = (0, 5) ∨ p = (6, 5) ∨
    p = (0, 3) ∧ 0 ∈ ps ∨ p = (6, 3) ∧ 1 ∈ ps ∨ p = (3, 0) ∧ 2 ∈ ps ∨ p = (3, 7) ∧ 3 ∈ ps

private instance decAllowedPoint (ps : List ℕ) : DecidablePred (allowedPoint ps) := fun _ => by
  unfold allowedPoint
  infer_instance

private def marksOK (t : Tile) (l : List (ℕ × ℕ)) (x y : ℕ) (b : Bool) : Bool :=
  let k := digit t.word (12 * y + 2 * x + b.toNat)
  k == 0 || ((drawn l).faces x y b).countP id + 1 == k

private def pathCheck (t : Tile) (ps ns : List ℕ) : Bool :=
  let l := ns.map unpack
  decide (l.head? = some (0, 5) ∧ l.getLast? = some (6, 5) ∧ l.Nodup) &&
    l.all (fun p => decide (allowedPoint ps p)) &&
    (l.zip l.tail).all (fun e => decide (axialStep e.1 e.2)) &&
    (List.range 6).all fun x => (List.range 7).all fun y =>
      marksOK t l x y false && marksOK t l x y true

set_option maxHeartbeats 3000000 in
-- The kernel checks the curves and face counts of every candidate path.
set_option maxRecDepth 8000 in
private theorem tile_paths (t : Tile) :
    (t.choices.all fun ps => t.paths.any fun ns => pathCheck t ps ns) = true := by
  cases t <;> decide +kernel

-- In each case it suffices to use a subset of the clues and degree constraints.
-- Indices below 84 denote triangles; the next 30 denote the interior vertices.
private def SoundTile (t : Tile) : Prop :=
  ∀ a : Lines, (∀ i, localLaw a t.word i) →
    (t.simple → paired a) ∧ (paired a → fitsPorts t a.taken)

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 4 local constraints on this tile.
private theorem sound_empty : SoundTile .empty := by
  intro a h
  have H := selected h [5, 25, 46, 78]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 10 local constraints on this tile.
private theorem sound_pinL : SoundTile .pinL := by
  intro a h
  have H := selected h [5, 14, 15, 16, 17, 25, 26, 28, 46, 78]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, one3, two3] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 13 local constraints on this tile.
private theorem sound_pinR : SoundTile .pinR := by
  intro a h
  have H := selected h [5, 25, 45, 46, 55, 56, 57, 65, 66, 67, 68, 69, 78]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, one3, two3] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 49 local constraints on this tile.
private theorem sound_lr : SoundTile .lr := by
  intro a h
  have H := selected h [3, 4, 6, 7, 8, 10, 13, 17, 18, 22, 26, 27, 28, 30, 33, 34, 37, 39, 40, 45,
    48, 50, 51, 52, 56, 58, 62, 64, 66, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98,
    99, 101, 102, 103, 106]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, two3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 51 local constraints on this tile.
private theorem sound_ud : SoundTile .ud := by
  intro a h
  have H := selected h [3, 7, 9, 13, 16, 17, 18, 21, 23, 24, 27, 28, 30, 31, 35, 36, 39, 40, 47,
    49, 53, 54, 57, 58, 66, 67, 69, 70, 76, 80, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99,
    101, 102, 103, 106, 107, 108, 111, 112]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, two3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 19 local constraints on this tile.
private theorem sound_lu : SoundTile .lu := by
  intro a h
  have H := selected h [3, 7, 13, 14, 15, 16, 18, 19, 26, 28, 37, 38, 46, 78, 85, 86, 89, 90, 94]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, two3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 40 local constraints on this tile.
private theorem sound_ld : SoundTile .ld := by
  intro a h
  have H := selected h [3, 4, 6, 7, 13, 17, 26, 27, 28, 29, 30, 37, 38, 39, 40, 42, 43, 44, 46, 52,
    53, 55, 56, 66, 67, 68, 76, 80, 85, 86, 89, 90, 94, 95, 96, 100, 102, 107, 111, 112]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, two3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 54 local constraints on this tile.
private theorem sound_ru : SoundTile .ru := by
  intro a h
  have H := selected h [3, 7, 14, 15, 16, 19, 24, 29, 30, 31, 32, 34, 36, 37, 38, 39, 40, 41, 43,
    45, 48, 50, 51, 54, 56, 58, 62, 70, 71, 74, 75, 77, 79, 80, 85, 86, 89, 90, 91, 94, 95, 97, 98,
    99, 101, 102, 103, 105, 106, 107, 108, 110, 111, 112]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, two3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 38 local constraints on this tile.
private theorem sound_rd : SoundTile .rd := by
  intro a h
  have H := selected h [5, 19, 25, 29, 30, 31, 32, 34, 40, 42, 45, 50, 55, 56, 57, 58, 61, 62, 63,
    65, 66, 67, 69, 70, 76, 80, 97, 98, 100, 101, 102, 103, 105, 106, 107, 108, 111, 112]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, two3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 31 local constraints on this tile.
private theorem sound_rud : SoundTile .rud := by
  intro a h
  have H := selected h [3, 7, 13, 16, 18, 25, 27, 31, 32, 34, 38, 39, 40, 42, 45, 50, 54, 55, 64,
    67, 76, 85, 89, 90, 91, 96, 97, 98, 102, 106, 111]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, two3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 24 local constraints on this tile.
private theorem sound_lRU : SoundTile .lRU := by
  intro a h
  have H := selected h [3, 7, 13, 16, 17, 26, 29, 34, 37, 38, 39, 40, 41, 43, 44, 45, 52, 53, 85,
    86, 89, 94, 98, 101]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, two3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 30 local constraints on this tile.
private theorem sound_lRD : SoundTile .lRD := by
  intro a h
  have H := selected h [26, 27, 31, 32, 34, 37, 38, 39, 40, 41, 45, 48, 50, 51, 53, 54, 55, 63, 65,
    66, 67, 76, 94, 97, 98, 99, 101, 102, 105, 111]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, two3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 25 local constraints on this tile.
private theorem sound_rLU : SoundTile .rLU := by
  intro a h
  have H := selected h [3, 7, 9, 13, 16, 19, 22, 26, 29, 33, 34, 37, 38, 39, 40, 42, 45, 85, 87,
    89, 92, 93, 94, 96, 98]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 36 local constraints on this tile.
private theorem sound_rLD : SoundTile .rLD := by
  intro a h
  have H := selected h [5, 15, 26, 27, 29, 30, 31, 32, 34, 37, 38, 40, 41, 45, 48, 49, 52, 53, 55,
    63, 64, 67, 74, 76, 85, 94, 95, 97, 98, 99, 100, 101, 102, 105, 106, 111]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, two3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 25 local constraints on this tile.
private theorem sound_lUD : SoundTile .lUD := by
  intro a h
  have H := selected h [3, 7, 13, 16, 17, 26, 37, 38, 48, 50, 51, 53, 54, 65, 67, 74, 76, 85, 86,
    89, 94, 99, 105, 110, 111]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 46 local constraints on this tile.
private theorem sound_rUD : SoundTile .rUD := by
  intro a h
  have H := selected h [3, 7, 15, 16, 18, 21, 22, 27, 29, 30, 31, 34, 37, 38, 39, 42, 43, 45, 48,
    49, 50, 52, 54, 55, 57, 62, 67, 68, 74, 76, 80, 85, 90, 91, 93, 96, 97, 98, 100, 102, 105, 106,
    107, 110, 111, 112]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, two3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 32 local constraints on this tile.
private theorem sound_uLR : SoundTile .uLR := by
  intro a h
  have H := selected h [3, 7, 13, 16, 18, 26, 27, 30, 31, 32, 34, 37, 42, 43, 45, 53, 61, 63, 64,
    65, 66, 73, 76, 85, 89, 90, 91, 94, 97, 98, 101, 109]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, two3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

set_option maxHeartbeats 3000000 in
-- Resolve the Boolean clauses from 30 local constraints on this tile.
private theorem sound_dLR : SoundTile .dLR := by
  intro a h
  have H := selected h [5, 15, 21, 22, 26, 33, 34, 37, 38, 45, 48, 50, 51, 53, 56, 64, 67, 68, 76,
    80, 85, 93, 94, 98, 99, 105, 106, 107, 111, 112]
  clear h
  simp [localLaw, digit, Tile.word, Lines.faces, Lines.star, one3, two3, six] at H
  simp [Tile.simple, paired, fitsPorts, Tile.choices, Lines.taken]
  grind (splits := 2000) only

private theorem tile_sound (t : Tile) : SoundTile t := by
  cases t
  · exact sound_empty
  · exact sound_pinL
  · exact sound_pinR
  · exact sound_lr
  · exact sound_ud
  · exact sound_lu
  · exact sound_ld
  · exact sound_ru
  · exact sound_rd
  · exact sound_rud
  · exact sound_lRU
  · exact sound_lRD
  · exact sound_rLU
  · exact sound_rLD
  · exact sound_lUD
  · exact sound_rUD
  · exact sound_uLR
  · exact sound_dLR

/-! ### Reading an array of tiles -/

private def four (l r u d : Bool) : ℕ → Bool
  | 0 => l
  | 1 => r
  | 2 => u
  | _ => d

private abbrev Tiles := ℕ → ℕ → Tile

private def tiled (m n : ℕ) (T : Tiles) : Prop :=
  ∃ X Y : ℕ → ℕ → Bool, ∀ i < m, ∀ j < n,
    fitsPorts (T i j) (four (X i j) (!X (i + 1) j) (Y i j) (!Y i (j + 1)))

-- A tile with three contacts is surrounded by wires, pins or empty tiles.
private def spaced (m n : ℕ) (T : Tiles) : Prop :=
  ∀ i < m, ∀ j < n, (T i j).simple = false →
    0 < i ∧ i + 1 < m ∧ 0 < j ∧ j + 1 < n ∧
    (T (i - 1) j).simple ∧ (T (i + 1) j).simple ∧
    (T i (j - 1)).simple ∧ (T i (j + 1)).simple

private def paint (T : Tiles) (x y : ℕ) (b : Bool) : ℕ :=
  digit (T (x / 6) (y / 7)).word (12 * (y % 7) + 2 * (x % 6) + b.toNat)

private def puzzle (m n : ℕ) (T : Tiles) := board (6 * m) (7 * n) (paint T)

private def Lines.shift (a : Lines) (x y : ℕ) : Lines where
  h i j := a.h (x + i) (y + j)
  v i j := a.v (x + i) (y + j)
  d i j := a.d (x + i) (y + j)

private def Lines.atTile (a : Lines) (i j : ℕ) := a.shift (6 * i + 2) (7 * j + 2)

private theorem shift_star (a : Lines) (x y u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    (a.shift x y).star u v = a.star (x + u) (y + v) := by
  simp only [Lines.shift, Lines.star, Nat.add_sub_assoc hu, Nat.add_sub_assoc hv]

private theorem shift_faces (a : Lines) (x y u v : ℕ) (b : Bool) :
    (a.shift x y).faces u v b = a.faces (x + u) (y + v) b := by
  simp [Lines.shift, Lines.faces, Nat.add_assoc]

private theorem paint_at (T : Tiles) {x y : ℕ} (hx : x < 6) (hy : y < 7) (i j : ℕ) (b : Bool) :
    paint T (6 * i + x) (7 * j + y) b = digit (T i j).word (12 * y + 2 * x + b.toNat) := by
  unfold paint
  rw [show (6 * i + x) / 6 = i by omega, show (7 * j + y) / 7 = j by omega,
    show (6 * i + x) % 6 = x by omega, show (7 * j + y) % 7 = y by omega]

private def Regular (a : Lines) : Prop := ∀ x y, 0 < x → 0 < y → degreeOK (a.star x y)

private theorem local_of_board {m n : ℕ} {T : Tiles} {a : Lines} (reg : Regular a)
    (hc : ∀ x < 6 * m, ∀ y < 7 * n, ∀ b, 0 < paint T x y b →
      (a.faces (x + 2) (y + 2) b).countP id + 1 = paint T x y b)
    {i j : ℕ} (hi : i < m) (hj : j < n) (k : ℕ) : localLaw (a.atTile i j) (T i j).word k := by
  unfold localLaw Lines.atTile
  split
  · rename_i hk
    rw [shift_faces]
    let x := k % 12 / 2
    let y := k / 12
    let b := decide (k % 2 = 1)
    have he : 12 * y + 2 * x + b.toNat = k := by
      dsimp [x, y, b]; by_cases h : k % 2 = 1 <;> simp [h] <;> omega
    have h := hc (6 * i + x) (by unfold x; omega) (7 * j + y) (by unfold y; omega) b
    rw [paint_at _ (by unfold x; omega) (by unfold y; omega), he,
      show 6 * i + x + 2 = 6 * i + 2 + x by omega,
      show 7 * j + y + 2 = 7 * j + 2 + y by omega] at h
    exact (Nat.eq_zero_or_pos (digit (T i j).word k)).elim Or.inr (fun hpos => Or.inl (h hpos))
  · split
    · rw [shift_star _ _ _ _ _ (by omega) (by omega)]
      exact reg _ _ (by omega) (by omega)
    · trivial

-- A zero clue forbids each edge of its triangle. Together the following clues
-- leave only a single possible edge at the points just beside each contact.
private def shield (a : Lines) : Prop :=
  (a.h 0 2 = false ∧ a.d 0 1 = false ∧ a.h 0 4 = false ∧ a.d 0 3 = false ∧
    a.v 0 1 = false ∧ a.v 0 4 = false) ∧
  (a.h 5 2 = false ∧ a.d 5 2 = false ∧ a.h 5 4 = false ∧ a.d 5 4 = false) ∧
  (a.v 2 0 = false ∧ a.d 1 0 = false ∧ a.v 4 0 = false ∧ a.d 3 0 = false ∧
    a.h 1 0 = false ∧ a.h 4 0 = false) ∧
  (a.v 2 6 = false ∧ a.d 2 6 = false ∧ a.v 4 6 = false ∧ a.d 4 6 = false)

private theorem tile_shield (t : Tile) (a : Lines) (h : ∀ i, localLaw a t.word i) : shield a := by
  let ids := [2, 3, 7, 8, 12, 13, 34, 37, 48, 58, 76, 80]
  have hz : ∀ i ∈ ids, digit t.word i = 1 := by cases t <;> decide +kernel
  have hh : ∀ i ∈ ids, (a.faces (i % 12 / 2) (i / 12) (decide (i % 2 = 1))).countP id = 0 := by
    intro i hi
    have hh : i < 84 := by simp [ids] at hi; omega
    simpa [localLaw, hh, hz i hi] using h i
  simp [ids, Lines.faces] at hh
  unfold shield
  tauto

private def meets (l r u v : Bool) : Prop :=
  (l = r ↔ u = v) ∧ ¬(l = true ∧ r = true ∧ u = true ∧ v = true)

private theorem east_meets {a : Lines} (reg : Regular a) (x y : ℕ)
    (hl : shield (a.shift x y)) (hr : shield (a.shift (x + 6) y)) :
    meets (a.h (x + 5) (y + 3)) (a.d (x + 5) (y + 3)) (a.h (x + 6) (y + 3))
      (a.d (x + 6) (y + 2)) := by
  have hu := reg (x + 6) (y + 2) (by omega) (by omega)
  have hm := reg (x + 6) (y + 3) (by omega) (by omega)
  have hd := reg (x + 6) (y + 4) (by omega) (by omega)
  have ha := hl.2.1
  have hb := hr.1
  simp [Lines.shift] at ha hb
  simp [Lines.star, six] at hu hm hd
  unfold meets
  grind only

private theorem south_meets {a : Lines} (reg : Regular a) (x y : ℕ)
    (ht : shield (a.shift x y)) (hb : shield (a.shift x (y + 7))) :
    meets (a.v (x + 3) (y + 6)) (a.d (x + 3) (y + 6)) (a.d (x + 2) (y + 7))
      (a.v (x + 3) (y + 7)) := by
  have hl := reg (x + 2) (y + 7) (by omega) (by omega)
  have hm := reg (x + 3) (y + 7) (by omega) (by omega)
  have hr := reg (x + 4) (y + 7) (by omega) (by omega)
  have ha := ht.2.2.2
  have hc := hb.2.2.1
  simp [Lines.shift] at ha hc
  simp [Lines.star, six] at hl hm hr
  unfold meets
  grind only

private theorem tile_array {m n : ℕ} {T : Tiles} (hs : spaced m n T) {a : Lines}
    (reg : Regular a)
    (laws : ∀ i < m, ∀ j < n, ∀ k, localLaw (a.atTile i j) (T i j).word k)
    (sound : ∀ t : Tile, ∀ b : Lines, (∀ k, localLaw b t.word k) →
      (t.simple → paired b) ∧ (paired b → fitsPorts t b.taken)) : tiled m n T := by
  let A := a.atTile
  have sh : ∀ i < m, ∀ j < n, shield (A i j) :=
    fun i hi j hj => tile_shield _ _ (laws i hi j hj)
  have east (i j : ℕ) (hi : i + 1 < m) (hj : j < n) :
      meets ((A i j).h 5 3) ((A i j).d 5 3) ((A (i + 1) j).h 0 3) ((A (i + 1) j).d 0 2) := by
    have hr := sh (i + 1) hi j hj
    simp only [A, Lines.atTile, Nat.mul_succ, show 6 * i + 6 + 2 = 6 * i + 2 + 6 by omega] at hr ⊢
    exact east_meets reg _ _ (sh i (by omega) j hj) hr
  have south (i j : ℕ) (hi : i < m) (hj : j + 1 < n) :
      meets ((A i j).v 3 6) ((A i j).d 3 6) ((A i (j + 1)).d 2 0) ((A i (j + 1)).v 3 0) := by
    have hb := sh i hi (j + 1) hj
    simp only [A, Lines.atTile, Nat.mul_succ, show 7 * j + 7 + 2 = 7 * j + 2 + 7 by omega] at hb ⊢
    exact south_meets reg _ _ (sh i hi j (by omega)) hb
  have pairOf (i j : ℕ) (hi : i < m) (hj : j < n) (ht : (T i j).simple) : paired (A i j) :=
    (sound _ _ (laws i hi j hj)).1 ht
  refine ⟨fun i j => decide (i < m) && (A i j).taken 0,
    fun i j => decide (j < n) && (A i j).taken 2, fun i hi j hj => ?_⟩
  have hp : paired (A i j) := by
    cases ht : (T i j).simple with
    | true => exact pairOf i j hi hj ht
    | false =>
      obtain ⟨il, ir, ju, jd, tl, tr, tu, td⟩ := hs i hi j hj ht
      have left := (east (i - 1) j (by omega) hj).1.mp (pairOf _ _ (by omega) hj tl).2.1
      have top := (south i (j - 1) hi (by omega)).1.mp (pairOf _ _ hi (by omega) tu).2.2.2
      rw [Nat.sub_add_cancel il] at left
      rw [Nat.sub_add_cancel ju] at top
      exact ⟨left, (east i j ir hj).1.mpr (pairOf _ _ ir hj tr).1, top,
        (south i j hi jd).1.mpr (pairOf _ _ hi jd td).2.2.1⟩
  obtain ⟨ps, hps, ha⟩ := (sound _ _ (laws i hi j hj)).2 hp
  refine ⟨ps, hps, fun p h => ?_⟩
  have ht := ha p h
  match p with
  | 0 => simpa [four, hi] using ht
  | 1 =>
    by_cases hr : i + 1 < m
    · have he := (east i j hr hj).2
      simp only [four, hr, decide_true, Bool.true_and, Lines.taken, Bool.and_eq_true,
        Bool.not_eq_true'] at ht ⊢
      grind
    · simp [four, hr]
  | 2 => simpa [four, hj] using ht
  | _ + 3 =>
    by_cases hb : j + 1 < n
    · have he := (south i j hi hb).2
      simp only [four, hb, decide_true, Bool.true_and, Lines.taken, Bool.and_eq_true,
        Bool.not_eq_true'] at ht ⊢
      grind
    · simp [four, hb]

private theorem puzzle_sound {m n : ℕ} {T : Tiles} (hs : spaced m n T)
    (hf : TriangularSlitherLinkFeasible (puzzle m n T)) : tiled m n T := by
  obtain ⟨u, c, hc, hcl⟩ := (triangularSlitherLinkFeasible_iff _).mp hf
  have hr : Regular (readLines c.edges) := fun _ _ hx hy => cycle_star hc hx hy
  have hm := (board_constraints (w := 6 * m) (h := 7 * n) (code := paint T) c).mp hcl
  exact tile_array hs hr (fun _ hi _ hj => local_of_board hr hm hi hj) tile_sound

/-! ### Substituting arrays of smaller tiles -/

private abbrev Rule := Bool → Bool → Bool → Bool → Prop
private abbrev Diagram := ℕ → ℕ → Rule
private abbrev Signals := ℕ → ℕ → Bool

private def realizes (m n : ℕ) (G : Diagram) (X Y : Signals) : Prop :=
  ∀ i < m, ∀ j < n, G i j (X i j) (!X (i + 1) j) (Y i j) (!Y i (j + 1))

private def consistent (m n : ℕ) (G : Diagram) := ∃ X Y, realizes m n G X Y

-- Only the middle bit of each side matters for extracting a solution. When extending a
-- solution, we use the same bit over the whole side, so adjacent squares agree on it.
private def models (s : ℕ) (G : Diagram) (R : Rule) : Prop :=
  (∀ X Y, realizes s s G X Y → R (X 0 (s / 2)) (!X s (s / 2)) (Y (s / 2) 0) (!Y (s / 2) s)) ∧
  (∀ l r u d, R l r u d → ∃ X Y, realizes s s G X Y ∧
    ∀ k < s, X 0 k = l ∧ X s k = !r ∧ Y k 0 = u ∧ Y k s = !d)

private def flattenGrid {α : Type} (s : ℕ) (F : ℕ → ℕ → ℕ → ℕ → α) (x y : ℕ) : α :=
  F (x / s) (y / s) (x % s) (y % s)

private theorem flattenGrid_eq {α : Type} {s : ℕ} (F : ℕ → ℕ → ℕ → ℕ → α)
    (i j : ℕ) {x y : ℕ} (hx : x < s) (hy : y < s) :
    flattenGrid s F (s * i + x) (s * j + y) = F i j x y := by
  have hs : 0 < s := by omega
  simp [flattenGrid, Nat.mul_add_div hs, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem block_lt {i m x s : ℕ} (hi : i < m) (hx : x < s) : s * i + x < s * m := by
  calc
    _ < s * i + s := by omega
    _ = s * (i + 1) := (Nat.mul_succ s i).symm
    _ ≤ s * m := Nat.mul_le_mul_left _ hi

private def spread (s : ℕ) (X : Signals) (B : ℕ → ℕ → Signals) (p q : ℕ) : Bool :=
  if p % s = 0 then X (p / s) (q / s) else flattenGrid s B p q

private theorem spread_eq {s : ℕ} (X : Signals) (B : ℕ → ℕ → Signals) (i j : ℕ)
    {x y : ℕ} (hx : x ≤ s) (hy : y < s)
    (h₀ : B i j 0 y = X i j) (h₁ : B i j s y = X (i + 1) j) :
    spread s X B (s * i + x) (s * j + y) = B i j x y := by
  have hs : 0 < s := by omega
  rcases hx.eq_or_lt with rfl | h
  · rw [← Nat.mul_succ]
    simp [spread, Nat.mul_add_div hs, Nat.div_eq_of_lt hy, hs, h₁]
  · rw [spread, flattenGrid_eq _ _ _ h hy, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
    split
    · subst x
      simp [Nat.mul_add_div hs, Nat.div_eq_of_lt hy, hs, h₀]
    · rfl

private theorem substitute_grid {m n s : ℕ} (hs : 0 < s) {F : ℕ → ℕ → Diagram} {G : Diagram}
    (hm : ∀ i j, models s (F i j) (G i j)) :
    consistent (s * m) (s * n) (flattenGrid s F) ↔ consistent m n G := by
  constructor
  · rintro ⟨X, Y, hr⟩
    refine ⟨fun i j => X (s*i) (s*j+s/2), fun i j => Y (s*i+s/2) (s*j), fun i hi j hj => ?_⟩
    have h := (hm i j).1 (fun x y => X (s*i+x) (s*j+y)) (fun x y => Y (s*i+x) (s*j+y))
    simp only [Nat.add_zero, Nat.mul_succ] at h ⊢
    apply h
    intro x hx y hy
    have hf := hr _ (block_lt hi hx) _ (block_lt hj hy)
    rw [flattenGrid_eq _ i j hx hy] at hf
    simpa only [Nat.add_assoc] using hf
  · rintro ⟨X, Y, hr⟩
    have localSol (i j : ℕ) : ∃ U V : Signals, i < m → j < n → realizes s s (F i j) U V ∧
        ∀ k < s, U 0 k = X i j ∧ U s k = X (i + 1) j ∧ V k 0 = Y i j ∧ V k s = Y i (j + 1) := by
      by_cases h : i < m ∧ j < n
      · obtain ⟨U, V, huv, he⟩ := (hm i j).2 _ _ _ _ (hr i h.1 j h.2)
        exact ⟨U, V, fun _ _ => ⟨huv, by simpa using he⟩⟩
      · exact ⟨X, Y, fun hi hj => (h ⟨hi, hj⟩).elim⟩
    choose U V hv using localSol
    let W := fun j i y x => V i j x y
    refine ⟨spread s X U, fun x y => spread s (flip Y) W y x, fun p hp q hq => ?_⟩
    have hi : p / s < m := (Nat.div_lt_iff_lt_mul hs).mpr (by rwa [Nat.mul_comm])
    have hj : q / s < n := (Nat.div_lt_iff_lt_mul hs).mpr (by rwa [Nat.mul_comm])
    have hx := Nat.mod_lt p hs
    have hy := Nat.mod_lt q hs
    let i := p / s
    let j := q / s
    let x := p % s
    let y := q % s
    obtain ⟨h, hb⟩ := hv i j hi hj
    have hX (k : ℕ) (hk : k ≤ s) := spread_eq X U i j hk hy (hb _ hy).1 (hb _ hy).2.1
    have hY (k : ℕ) (hk : k ≤ s) :=
      spread_eq (flip Y) W j i hk hx (hb _ hx).2.2.1 (hb _ hx).2.2.2
    have he : s * i + x = p := Nat.div_add_mod _ _
    have hf : s * j + y = q := Nat.div_add_mod _ _
    have h₀ := hX x hx.le
    have h₁ := hX (x + 1) hx
    have h₂ := hY y hy.le
    have h₃ := hY (y + 1) hy
    change spread s X U (s * i + x) (s * j + y) = _ at h₀
    change spread s X U (s * i + (x + 1)) (s * j + y) = _ at h₁
    change spread s (flip Y) W (s * j + y) (s * i + x) = _ at h₂
    change spread s (flip Y) W (s * j + (y + 1)) (s * i + x) = _ at h₃
    rw [he, hf] at h₀ h₂
    rw [← Nat.add_assoc, he, hf] at h₁
    rw [← Nat.add_assoc, hf, he] at h₃
    simp only [h₀, h₁, h₂, h₃]
    exact h x hx y hy

private abbrev BRule := Bool → Bool → Bool → Bool → Bool
private abbrev Network := ℕ → ℕ → BRule

private def ruleOf (r : BRule) : Rule := fun l r' u d => r l r' u d = true
private def asDiagram (f : Network) : Diagram := fun x y => ruleOf (f x y)

private def sideBits (s v : ℕ) (a b : Bool) (x y : ℕ) : Bool :=
  if x = 0 then a else if x = s then !b else v.testBit (s * (x - 1) + y)

-- A small certificate for the existence direction. No assumption about the internal
-- edges is needed: each pair of bitmaps is checked on all the cells of the square.
private def checkMaps (s : ℕ) (F : Network) (maps : List (ℕ × ℕ)) (l r u d : Bool) : Bool :=
  maps.any fun ab =>
    let X := sideBits s ab.1 l r
    let Y := flip (sideBits s ab.2 u d)
    (List.range s).all fun i => (List.range s).all fun j =>
      F i j (X i j) (!X (i + 1) j) (Y i j) (!Y i (j + 1))

private theorem certified {s : ℕ} (hs : 0 < s) {F : Network} {R : Rule}
    (maps : List (ℕ × ℕ))
    (h : ∀ l r u d, R l r u d → checkMaps s F maps l r u d = true)
    (e : ∀ X Y, realizes s s (asDiagram F) X Y →
      R (X 0 (s / 2)) (!X s (s / 2)) (Y (s / 2) 0) (!Y (s / 2) s)) :
    models s (asDiagram F) R := by
  refine ⟨e, fun l r u d hp => ?_⟩
  obtain ⟨⟨a, b⟩, _, hab⟩ := List.any_eq_true.mp (h l r u d hp)
  refine ⟨sideBits s a l r, flip (sideBits s b u d), fun i hi j hj => ?_, ?_⟩
  · exact List.all_eq_true.mp (List.all_eq_true.mp hab i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr hj)
  · simp [sideBits, flip, Nat.ne_of_gt hs]

private theorem five {P : ℕ → Prop} :
    (∀ i < 5, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
  constructor
  · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide)⟩
  · intro h i hi; interval_cases i <;> tauto

private theorem seven {P : ℕ → Prop} :
    (∀ i < 7, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 := by
  constructor
  · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide)⟩
  · intro h i hi; interval_cases i <;> tauto

private def triangleRule (t : Tile) : BRule :=
  fun l r u d => t.choices.any fun p => p.all (four l r u d)

private theorem triangleRule_iff (t : Tile) (l r u d : Bool) :
    triangleRule t l r u d = true ↔ fitsPorts t (four l r u d) := by
  simp only [triangleRule, fitsPorts, List.any_eq_true, List.all_eq_true]

private inductive Part where
  | node (t : Tile)
  | west

private def partRule : Part → BRule
  | .node t => triangleRule t
  | .west => fun l _ u d => l || u || d

-- A two-tile buffer in all four directions keeps neighboring junctions apart.
private def buffer (t : Tile) (x y : ℕ) : Tile :=
  if x = 2 then (if y = 2 then t else .ud) else if y = 2 then .lr else .empty

private theorem buffer_models (t : Tile) :
    models 5 (asDiagram (fun i j => triangleRule (buffer t i j))) (ruleOf (triangleRule t)) := by
  constructor
  · intro X Y h
    have hx : ∀ i < 5, triangleRule (buffer t i 2) (X i 2) (!X (i + 1) 2)
        (Y i 2) (!Y i 3) = true := fun i hi => h i hi 2 (by decide)
    have hy : ∀ j < 5, triangleRule (buffer t 2 j) (X 2 j) (!X 3 j)
        (Y 2 j) (!Y 2 (j + 1)) = true := fun j hj => h 2 (by decide) j hj
    obtain ⟨ps, hm, hp⟩ := (triangleRule_iff t (X 2 2) (!X 3 2) (Y 2 2) (!Y 2 3)).mp
      (hx 2 (by decide))
    simp [five, buffer, triangleRule, Tile.choices, four] at hx hy
    unfold ruleOf triangleRule
    refine List.any_eq_true.mpr ⟨ps, hm, List.all_eq_true.mpr fun i hi => ?_⟩
    have h' := hp i hi
    match i with
    | 0 | 1 | 2 | _ + 3 => simp [four] at h' ⊢; grind only
  · intro l r u d h
    refine ⟨fun i _ => if i ≤ 2 then l else !r, fun _ j => if j ≤ 2 then u else !d,
      fun i hi j hj => ?_, by simp⟩
    simp [ruleOf, triangleRule, Tile.choices, four] at h
    interval_cases i <;> interval_cases j <;>
      simp [asDiagram, ruleOf, buffer, triangleRule, Tile.choices, four]
    grind only

-- Turning two arms of a right-facing three-way choice around its center makes
-- the missing west-facing choice without rotating the triangular grid.
private def westTable : List (List Tile) :=
  [[.empty, .empty, .ud, .empty, .empty],
   [.empty, .empty, .ud, .empty, .empty],
   [.ld, .empty, .rud, .ld, .empty],
   [.ru, .lr, .lu, .ud, .empty],
   [.empty, .empty, .rd, .lu, .empty]]

private def inflate (c : Part) (i j : ℕ) : Tile :=
  match c with
  | .node t => buffer t i j
  | .west => (westTable.getD j []).getD i .empty

private theorem inflate_models (p : Part) :
    models 5 (asDiagram (fun i j => triangleRule (inflate p i j))) (ruleOf (partRule p)) := by
  cases p with
  | node t => exact buffer_models t
  | west =>
    apply certified (by decide) [(16384, 4096), (4096, 274564), (4360, 271360)]
    · intro l r u d
      cases l <;> cases r <;> cases u <;> cases d <;> unfold ruleOf <;> decide +kernel
    · intro X Y h
      simp [realizes, five, asDiagram, ruleOf, triangleRule, inflate, westTable, Tile.choices,
        List.getD_eq_getElem?_getD, four] at h
      simp [ruleOf, partRule]
      grind only

private inductive Box where
  | empty | left | right | cross | positive | negative

private def boxRule : Box → Rule
  | .empty => fun _ _ _ _ => True
  | .left => fun l _ _ _ => l = true
  | .right => fun _ r _ _ => r = true
  | .cross => contact false false
  | .positive => contact false true
  | .negative => contact true true

-- Two central choices select a corner. Each fork there makes a demand at each of
-- its two adjacent sides. For a hit in a positive (negative) clause, the upper
-- (lower) corners have no horizontal demand. The forks at the midpoints of the
-- sides transfer requests from either corner to the corresponding external port.
private def crossTable : List (List Part) :=
  [[.node .empty, .node .rd, .node .lr, .node .uLR, .node .lr, .node .ld, .node .empty],
   [.node .rd, .node .rLU, .node .ld, .node .empty, .node .rd, .node .lRU, .node .ld],
   [.node .ud, .node .empty, .node .ud, .node .empty, .node .ud, .node .empty, .node .ud],
   [.node .lUD, .node .empty, .node .rud, .node .lr, .west, .node .empty, .node .rUD],
   [.node .ud, .node .empty, .node .ud, .node .empty, .node .ud, .node .empty, .node .ud],
   [.node .ru, .node .rLD, .node .lu, .node .empty, .node .ru, .node .lRD, .node .lu],
   [.node .empty, .node .ru, .node .lr, .node .dLR, .node .lr, .node .lu, .node .empty]]

private def positiveTable : List (List Part) :=
  [[.node .empty, .node .rd, .node .lr, .node .uLR, .node .lr, .node .ld, .node .empty],
   [.node .empty, .node .ru, .node .ld, .node .empty, .node .rd, .node .lu, .node .empty],
   [.node .empty, .node .empty, .node .ud, .node .empty, .node .ud, .node .empty, .node .empty],
   [.node .ld, .node .empty, .node .rud, .node .lr, .west, .node .empty, .node .rd],
   [.node .ud, .node .empty, .node .ud, .node .empty, .node .ud, .node .empty, .node .ud],
   [.node .ru, .node .rLD, .node .lu, .node .empty, .node .ru, .node .lRD, .node .lu],
   [.node .empty, .node .ru, .node .lr, .node .dLR, .node .lr, .node .lu, .node .empty]]

private def negativeTable : List (List Part) :=
  [[.node .empty, .node .rd, .node .lr, .node .uLR, .node .lr, .node .ld, .node .empty],
   [.node .rd, .node .rLU, .node .ld, .node .empty, .node .rd, .node .lRU, .node .ld],
   [.node .ud, .node .empty, .node .ud, .node .empty, .node .ud, .node .empty, .node .ud],
   [.node .lu, .node .empty, .node .rud, .node .lr, .west, .node .empty, .node .ru],
   [.node .empty, .node .empty, .node .ud, .node .empty, .node .ud, .node .empty, .node .empty],
   [.node .empty, .node .rd, .node .lu, .node .empty, .node .ru, .node .ld, .node .empty],
   [.node .empty, .node .ru, .node .lr, .node .dLR, .node .lr, .node .lu, .node .empty]]

private def scheme (b : Box) (x y : ℕ) : Part :=
  match b with
  | .empty => .node .empty
  | .left => if x = 0 ∧ y = 3 then .node .pinL else .node .empty
  | .right => if x = 6 ∧ y = 3 then .node .pinR else .node .empty
  | .cross => (crossTable.getD y []).getD x (.node .empty)
  | .positive => (positiveTable.getD y []).getD x (.node .empty)
  | .negative => (negativeTable.getD y []).getD x (.node .empty)

private def boxNetwork (b : Box) : Network := fun i j => partRule (scheme b i j)

set_option maxHeartbeats 2000000 in
-- Verify full seven-by-seven layouts for the possible boundary signals.
set_option maxRecDepth 6000 in
private theorem models_empty : models 7 (asDiagram (boxNetwork .empty)) (boxRule .empty) := by
  apply certified (by decide)
    [(0, 0)]
  · intro l r u d
    cases l <;> cases r <;> cases u <;> cases d <;>
      simp only [boxRule] <;> decide +kernel
  · exact fun _ _ _ => trivial

set_option maxHeartbeats 2000000 in
-- Verify full seven-by-seven layouts for the possible boundary signals.
set_option maxRecDepth 6000 in
private theorem models_left : models 7 (asDiagram (boxNetwork .left)) (boxRule .left) := by
  apply certified (by decide)
    [(0, 0)]
  · intro l r u d
    cases l <;> cases r <;> cases u <;> cases d <;>
      simp only [boxRule] <;> decide +kernel
  · intro X Y h
    have he := h 0 (by decide) 3 (by decide)
    simpa [boxRule, asDiagram, boxNetwork, ruleOf, scheme, partRule, triangleRule, Tile.choices,
      four] using he

set_option maxHeartbeats 2000000 in
-- Verify full seven-by-seven layouts for the possible boundary signals.
set_option maxRecDepth 6000 in
private theorem models_right : models 7 (asDiagram (boxNetwork .right)) (boxRule .right) := by
  apply certified (by decide)
    [(0, 0)]
  · intro l r u d
    cases l <;> cases r <;> cases u <;> cases d <;>
      simp only [boxRule] <;> decide +kernel
  · intro X Y h
    have he := h 6 (by decide) 3 (by decide)
    simpa [boxRule, asDiagram, boxNetwork, ruleOf, scheme, partRule, triangleRule, Tile.choices,
      four] using he

set_option maxHeartbeats 2000000 in
-- Verify full seven-by-seven layouts for the possible boundary signals.
set_option maxRecDepth 6000 in
private theorem models_cross : models 7 (asDiagram (boxNetwork .cross)) (boxRule .cross) := by
  apply certified (by decide)
    [(17850974336, 18396233856), (4311459147357, 4397774855679), (4397774921471,
      4310930470237), (1177375875330, 1173642879490)]
  · intro l r u d
    cases l <;> cases r <;> cases u <;> cases d <;>
      simp only [boxRule, contact] <;> decide +kernel
  · intro X Y h
    simp [realizes, seven, asDiagram, ruleOf, boxNetwork, scheme, crossTable, partRule,
      triangleRule, Tile.choices, List.getD_eq_getElem?_getD, four] at h
    simp [boxRule, contact]
    grind only

set_option maxHeartbeats 2000000 in
-- Verify full seven-by-seven layouts for the possible boundary signals.
set_option maxRecDepth 6000 in
private theorem models_positive :
    models 7 (asDiagram (boxNetwork .positive)) (boxRule .positive) := by
  apply certified (by decide)
    [(4380195532639, 4380461891583), (17850974336, 18396217344), (4397774921471,
      4310930486749)]
  · intro l r u d
    cases l <;> cases r <;> cases u <;> cases d <;>
      simp only [boxRule, contact] <;> decide +kernel
  · intro X Y h
    simp [realizes, seven, asDiagram, ruleOf, boxNetwork, scheme, positiveTable, partRule,
      triangleRule, Tile.choices, List.getD_eq_getElem?_getD, four] at h
    simp [boxRule, contact]
    grind only

set_option maxHeartbeats 2000000 in
-- Verify full seven-by-seven layouts for the possible boundary signals.
set_option maxRecDepth 6000 in
private theorem models_negative :
    models 7 (asDiagram (boxNetwork .negative)) (boxRule .negative) := by
  apply certified (by decide)
    [(4397774921469, 4328244573661), (8861523968, 1173642037408), (77864247554,
      1173642879490)]
  · intro l r u d
    cases l <;> cases r <;> cases u <;> cases d <;>
      simp only [boxRule, contact] <;> decide +kernel
  · intro X Y h
    simp [realizes, seven, asDiagram, ruleOf, boxNetwork, scheme, negativeTable, partRule,
      triangleRule, Tile.choices, List.getD_eq_getElem?_getD, four] at h
    simp [boxRule, contact]
    grind only

private theorem box_models (b : Box) : models 7 (asDiagram (boxNetwork b)) (boxRule b) := by
  cases b
  · exact models_empty
  · exact models_left
  · exact models_right
  · exact models_cross
  · exact models_positive
  · exact models_negative

private def expand (G : ℕ → ℕ → Box) : Tiles :=
  let P := flattenGrid 7 fun i j => scheme (G i j)
  flattenGrid 5 fun i j => inflate (P i j)

private theorem expand_spaced (G : ℕ → ℕ → Box) (m n : ℕ) :
    spaced (5 * (7 * m)) (5 * (7 * n)) (expand G) := by
  have h (p : Part) (x y : ℕ) (hx : x < 5) (hy : y < 5) (hn : (inflate p x y).simple = false) :
      x = 2 ∧ y = 2 := by
    cases p with
    | node t =>
      simp only [inflate, buffer] at hn
      split_ifs at hn <;> simp_all [Tile.simple]
    | west =>
      interval_cases x <;> interval_cases y <;> first | contradiction | exact ⟨rfl, rfl⟩
  have center (i j : ℕ) (ht : ((expand G) i j).simple = false) : i % 5 = 2 ∧ j % 5 = 2 :=
    h _ _ _ (by omega) (by omega) ht
  have away (i j : ℕ) (hh : i % 5 ≠ 2 ∨ j % 5 ≠ 2) : ((expand G) i j).simple := by
    cases he : ((expand G) i j).simple
    · obtain ⟨_, _⟩ := center i j he
      omega
    · rfl
  intro i hi j hj ht
  obtain ⟨_, _⟩ := center i j ht
  exact ⟨by omega, by omega, by omega, by omega, away _ _ (by omega), away _ _ (by omega),
    away _ _ (by omega), away _ _ (by omega)⟩

private theorem expand_iff (G : ℕ → ℕ → Box) (m n : ℕ) :
    tiled (5 * (7 * m)) (5 * (7 * n)) (expand G) ↔ consistent m n (fun i j => boxRule (G i j)) := by
  let P := flattenGrid 7 fun i j => scheme (G i j)
  have h := substitute_grid (s := 5) (m := 7 * m) (n := 7 * n) (by decide)
    (F := fun i j => asDiagram (fun x y => triangleRule (inflate (P i j) x y)))
    (G := fun i j => ruleOf (partRule (P i j))) (fun i j => inflate_models (P i j))
  have h' := substitute_grid (s := 7) (m := m) (n := n) (by decide)
    (F := fun i j => asDiagram (boxNetwork (G i j)))
    (G := fun i j => boxRule (G i j)) (fun i j => box_models (G i j))
  refine Iff.trans ?_ (h.trans h')
  simp only [tiled, consistent, realizes, expand, P, flattenGrid, asDiagram, ruleOf,
    triangleRule_iff]

private def chooseBox (neg hit : Bool) : Box :=
  if hit then if neg then .negative else .positive else .cross

private theorem box_contact (neg hit : Bool) : boxRule (chooseBox neg hit) = contact neg hit := by
  cases neg <;> cases hit <;> funext l r u d <;> simp [chooseBox, boxRule, contact]

-- Pin the left and right ends of each row, and leave a blank row at top and bottom.
private def layout (w h k : ℕ) (hit : ℕ → ℕ → Bool) (x y : ℕ) : Box :=
  if y = 0 ∨ h < y then .empty else if x = 0 then .right else if w < x then .left
  else chooseBox (decide (y - 1 < k)) (hit (x - 1) (y - 1))

private theorem layout_iff (w h k : ℕ) (hit : ℕ → ℕ → Bool) :
    consistent (w + 2) (2 * (h + 1)) (fun x y => boxRule (layout w h k hit x y)) ↔
      routed w h k hit := by
  constructor
  · rintro ⟨X, Y, H⟩
    refine ⟨fun x y => X (x + 1) (y + 1), fun x y => Y (x + 1) (y + 1), fun j hj => ?_⟩
    have h₀ := H 0 (by omega) (j + 1) (by omega)
    have h₁ := H (w + 1) (by omega) (j + 1) (by omega)
    have hn : ¬h < j + 1 := by omega
    refine ⟨by simpa [layout, boxRule, hn] using h₀, by simpa [layout, boxRule, hn] using h₁,
      fun i hi => ?_⟩
    have hc := H (i + 1) (by omega) (j + 1) (by omega)
    simpa [layout, hn, show ¬w < i + 1 by omega, box_contact] using hc
  · rintro ⟨X, Y, H⟩
    refine ⟨fun i j => X (i - 1) (j - 1), fun i j => Y (i - 1) (j - 1), fun i hi j hj => ?_⟩
    dsimp only [layout]
    split
    · trivial
    · rename_i hn
      have hs := H (j - 1) (by omega)
      split
      · subst i; simpa [boxRule] using hs.1
      · split
        · rw [show i - 1 = w by omega]
          exact hs.2.1
        · rw [box_contact, show i + 1 - 1 = i - 1 + 1 by omega,
            show j + 1 - 1 = j - 1 + 1 by omega]
          exact hs.2.2 _ (by omega)

/-! ### Joining paths in the axial grid -/

open SimpleGraph

-- Only edges with both endpoints between the left and right boundaries are recorded.
-- All connecting turns run outside this strip, so they have an empty record.
private def insideX (w : ℕ) (a : Point) := 2 ≤ a.1 ∧ a.1 ≤ w

private abbrev Record := Point → Point → Prop
private abbrev Region := Point → Prop

private def Span (G : SimpleGraph Point) (w : ℕ) (u v : Point) (S : Region) (E : Record) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ (∀ a ∈ p.support, S a) ∧
    ∀ a b, insideX w a → insideX w b → (s(a, b) ∈ p.edges ↔ E a b)

private def outer : Record := fun _ _ => False

private theorem Span.join {G : SimpleGraph Point} {w : ℕ} {u v z : Point}
    {S T U : Region} {E F H : Record} (p : Span G w u v S E) (q : Span G w v z T F)
    (hd : ∀ a, S a → T a → a = v) (hu : ∀ a, S a ∨ T a → U a)
    (he : ∀ a b, E a b ∨ F a b ↔ H a b) : Span G w u z U H := by
  obtain ⟨p, hp, sp, ep⟩ := p
  obtain ⟨q, hq, sq, eq⟩ := q
  refine ⟨p.append q, Walk.isPath_append_of_isPath hp hq (fun a h k => hd _ (sp a h) (sq a k)),
    fun a h => hu a (((Walk.mem_support_append_iff p q).mp h).imp (sp a) (sq a)),
    fun a b ha hb => ?_⟩
  rw [Walk.edges_append, List.mem_append, ep a b ha hb, eq a b ha hb, he]

private theorem Span.rev {G : SimpleGraph Point} {w : ℕ} {u v : Point}
    {S : Region} {E : Record} (p : Span G w u v S E) : Span G w v u S E := by
  obtain ⟨p, hp, sp, ep⟩ := p
  refine ⟨p.reverse, by simpa using hp, ?_, ?_⟩
  · simpa using sp
  · simpa using ep

private theorem outer_edge {G : SimpleGraph Point} {w : ℕ} {u v : Point} (huv : G.Adj u v)
    (h : ¬insideX w u ∨ ¬insideX w v) : Span G w u v (fun a => a = u ∨ a = v) outer := by
  refine ⟨huv.toWalk, by simp [huv.ne], by simp, fun a b ha hb => ?_⟩
  simp [outer]
  grind

private def Admits (G : SimpleGraph Point) (w h : ℕ) : Prop :=
  ∀ a b : Point, a.1 ≤ w + 1 → b.1 ≤ w + 1 → a.2 ≤ h → b.2 ≤ h → axialStep a b → G.Adj a b

private def stripGraph (m n : ℕ) (T : Tiles) :=
  (Graph (puzzle m n T)).comap (fun p : Point => ax p.1 p.2)

private theorem strip_admits (m n : ℕ) (T : Tiles) :
    Admits (stripGraph m n T) (6 * m + 2) (7 * n + 2) := by
  intro a b ha hb hc hd he
  change (Graph (puzzle m n T)).Adj (ax a.1 a.2) (ax b.1 b.2)
  obtain ⟨hw, hh, _⟩ := board_size (6 * m) (7 * n) (paint T)
  rw [graph_adj_iff, puzzle, hw, hh]
  simp only [ax]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rcases he with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;>
    by_cases h₁ : a.2 % 2 = 0 <;> by_cases h₂ : b.2 % 2 = 0 <;>
    simp [h₁, h₂] <;> omega

private def post (x y z : ℕ) : Region := fun p => p.1 = x ∧ y ≤ p.2 ∧ p.2 ≤ z

private theorem outer_post {G : SimpleGraph Point} {w h x y z : ℕ} (hG : Admits G w h)
    (hx : x ≤ w + 1) (ho : x < 2 ∨ w < x) (hy : y ≤ z) (hz : z ≤ h) :
    Span G w (x, y) (x, z) (post x y z) outer := by
  induction hy with
  | refl =>
    exact ⟨.nil, by simp, by simp [post], by simp [outer]⟩
  | @step z hy ih =>
    have he : G.Adj (x, z) (x, z + 1) := hG _ _ hx hx (by omega) hz (by simp [axialStep])
    apply (ih (by omega)).join (outer_edge he (Or.inl (by simp [insideX]; omega)))
    · simp [post, Prod.ext_iff]; grind
    · simp [post, Prod.ext_iff]; grind
    · simp [outer]

private def turn (x r y z : ℕ) : Region := fun p =>
  (p.1 = x ∧ (p.2 = y ∨ p.2 = z)) ∨ post r y z p

private theorem outer_turn {G : SimpleGraph Point} {w h x r y z : ℕ} (hG : Admits G w h)
    (hx : x ≤ w + 1) (hr : r ≤ w + 1) (hd : x + 1 = r ∨ r + 1 = x) (ho : r < 2 ∨ w < r)
    (hy : y < z) (hz : z ≤ h) : Span G w (x, y) (x, z) (turn x r y z) outer := by
  have edge (t : ℕ) (ht : t ≤ h) :
      Span G w (x, t) (r, t) (fun a => a = (x, t) ∨ a = (r, t)) outer := by
    exact outer_edge (hG _ _ hx hr ht ht (by simp [axialStep, hd]))
      (Or.inr (by simp [insideX]; omega))
  have first : Span G w (x, y) (r, z) (fun a => a = (x, y) ∨ post r y z a) outer := by
    apply (edge y (by omega)).join (outer_post hG hr ho hy.le hz)
    · simp [post, Prod.ext_iff]; grind
    · simp [post, Prod.ext_iff]; grind
    · simp [outer]
  apply first.join (edge z hz).rev
  · simp [post, Prod.ext_iff]; grind
  · simp [turn, post, Prod.ext_iff]; grind
  · simp [outer]

private def move (i j : ℕ) (p : Point) : Point := (6 * i + 2 + p.1, 7 * j + 2 + p.2)

private theorem move_inj (i j : ℕ) : Function.Injective (move i j) := by
  intro a b h
  simpa [move, Prod.ext_iff] using h

private theorem move_step (i j : ℕ) {p q : Point} (h : axialStep p q) :
    axialStep (move i j p) (move i j q) := by
  simp only [move, axialStep] at *
  omega

private theorem along_zip (l : List Point) (a b : Point) :
    s(a, b) ∈ List.zipWith (fun p q => s(p, q)) l l.tail ↔ along l a b = true := by
  suffices ∀ r : List Point, s(a, b) ∈ List.zipWith (fun p q => s(p, q)) l r ↔
      (a, b) ∈ l.zip r ∨ (b, a) ∈ l.zip r by
    simpa [along] using this l.tail
  induction l with
  | nil => simp
  | cons p l ih =>
    rintro (_ | ⟨q, r⟩)
    · simp
    · simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.mem_cons, Sym2.eq_iff,
        Prod.mk.injEq, ih]
      tauto

private theorem chain_zip {α : Type} {R : α → α → Prop} (l : List α) :
    l.IsChain R ↔ ∀ e ∈ l.zip l.tail, R e.1 e.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simp [List.isChain_cons_cons, ih]

private theorem zip_move (i j : ℕ) (l : List Point) :
    (l.map (move i j)).zip (l.map (move i j)).tail =
      (l.zip l.tail).map (fun e => (move i j e.1, move i j e.2)) := by
  suffices ∀ r : List Point, (l.map (move i j)).zip (r.map (move i j)) =
      (l.zip r).map (fun e => (move i j e.1, move i j e.2)) by
    rw [← List.map_tail]; exact this _
  induction l with
  | nil => simp
  | cons a l ih => rintro (_ | ⟨b, r⟩) <;> simp [ih]

private theorem along_move (i j : ℕ) (l : List Point) (a b : Point) :
    along (l.map (move i j)) (move i j a) (move i j b) = along l a b := by
  rw [Bool.eq_iff_iff]
  simp [along, zip_move, (move_inj i j).eq_iff]

private structure Patch (t : Tile) (avail : ℕ → Bool) (l : List Point) : Prop where
  first : l.head? = some (0, 5)
  last : l.getLast? = some (6, 5)
  nodup : l.Nodup
  loc : ∀ p ∈ l, allowedPoint (List.range 4 |>.filter avail) p
  steps : ∀ e ∈ l.zip l.tail, axialStep e.1 e.2
  marks : ∀ x < 6, ∀ y < 7, ∀ b, marksOK t l x y b

private theorem patch_of_check (t : Tile) (av : ℕ → Bool) (h : fitsPorts t av)
    (hp : (t.choices.all fun ps => t.paths.any fun ns => pathCheck t ps ns) = true) :
    ∃ l, Patch t av l := by
  obtain ⟨ps, hm, ha⟩ := h
  obtain ⟨ns, _, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hp ps hm)
  simp only [pathCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at he
  obtain ⟨⟨⟨⟨hl, hr, hn⟩, hs⟩, hstep⟩, hc⟩ := he
  refine ⟨ns.map unpack, hl, hr, hn, fun p hq => ?_, hstep, fun x hx y hy b => ?_⟩
  · specialize hs p hq
    simp only [allowedPoint, List.mem_filter, List.mem_range] at hs ⊢
    grind
  · cases b
    · exact (hc x hx y hy).1
    · exact (hc x hx y hy).2

private theorem tile_span {m n i j : ℕ} {G : SimpleGraph Point}
    (hG : Admits G (6 * m + 2) (7 * n + 2)) (hi : i < m) (hj : j < n)
    {t : Tile} {av : ℕ → Bool} {l : List Point} (hp : Patch t av l) :
    Span G (6 * m + 2) (move i j (0, 5)) (move i j (6, 5))
      (fun a => a ∈ l.map (move i j)) (fun a b => along (l.map (move i j)) a b) := by
  let f := move i j
  have hb (p : Point) (h : p ∈ l) : (f p).1 ≤ 6 * m + 2 + 1 ∧ (f p).2 ≤ 7 * n + 2 := by
    have hs := hp.loc p h
    simp only [allowedPoint, f, move, Prod.ext_iff] at hs ⊢
    omega
  have hc : (l.map f).IsChain G.Adj := by
    rw [chain_zip, zip_move]
    intro e he
    obtain ⟨⟨p, q⟩, h, rfl⟩ := List.mem_map.mp he
    obtain ⟨hp', hq'⟩ := List.of_mem_zip h
    obtain ⟨h₁, h₂⟩ := hb p hp'
    obtain ⟨h₃, h₄⟩ := hb q (List.mem_of_mem_tail hq')
    exact hG _ _ h₁ h₃ h₂ h₄ (move_step i j (hp.steps _ h))
  have hne : l.map f ≠ [] := by
    have := hp.first
    cases l <;> simp_all
  have hl : (l.map f).head hne = f (0, 5) := by
    apply Option.some.inj
    rw [← List.head?_eq_some_head hne, List.head?_map, hp.first]; rfl
  have hr : (l.map f).getLast hne = f (6, 5) := by
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast hne, List.getLast?_map, hp.last]; rfl
  let p := (Walk.ofSupport _ hne hc).copy hl hr
  have hs : p.support = l.map f := (Walk.support_copy _ _ _).trans (Walk.support_ofSupport _ _)
  refine ⟨p, Walk.IsPath.mk' (hs.symm ▸ hp.nodup.map (move_inj i j)), ?_, ?_⟩
  · rw [hs]; exact fun _ => id
  · intro a b _ _
    rw [Walk.edges_eq_zipWith_support, hs]
    exact along_zip _ _ _

private abbrev Pieces := ℕ → ℕ → List Point
private def seats (X Y : Signals) (i j : ℕ) :=
  four (X i j) (!X (i + 1) j) (Y i j) (!Y i (j + 1))

private def Packed (m n : ℕ) (T : Tiles) (L : Pieces) : Prop :=
  ∃ X Y : Signals, ∀ i < m, ∀ j < n, Patch (T i j) (seats X Y i j) (L i j)

private def piece (L : Pieces) (i j : ℕ) := (L i j).map (move i j)

private def hull (i j : ℕ) (p : Point) : Prop :=
  6 * i + 2 ≤ p.1 ∧ p.1 ≤ 6 * i + 8 ∧ 7 * j + 2 ≤ p.2 ∧ p.2 ≤ 7 * j + 9

private def inner (i j : ℕ) (p : Point) : Prop :=
  6 * i + 2 < p.1 ∧ p.1 < 6 * i + 8 ∧ 7 * j + 2 < p.2 ∧ p.2 < 7 * j + 9

private def plot (X Y : Signals) (i j : ℕ) (p : Point) : Prop :=
  inner i j p ∨ p = (6 * i + 2, 7 * j + 7) ∨ p = (6 * i + 8, 7 * j + 7) ∨
  p = (6 * i + 2, 7 * j + 5) ∧ X i j = true ∨ p = (6 * i + 8, 7 * j + 5) ∧ X (i + 1) j = false ∨
  p = (6 * i + 5, 7 * j + 2) ∧ Y i j = true ∨ p = (6 * i + 5, 7 * j + 9) ∧ Y i (j + 1) = false

private theorem plot_of_patch {X Y : Signals} {i j : ℕ} {t : Tile} {L : Pieces}
    (hp : Patch t (seats X Y i j) (L i j)) {p : Point} (h : p ∈ piece L i j) : plot X Y i j p := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  have ha := hp.loc q hq
  simp only [allowedPoint, List.mem_filter] at ha
  unfold plot
  rcases ha with ha | rfl | rfl | ⟨rfl, _, ha⟩ | ⟨rfl, _, ha⟩ | ⟨rfl, _, ha⟩ | ⟨rfl, _, ha⟩
  · left; simp only [inner, move]; omega
  · simp [move]
  · simp [move]
  all_goals simp [seats, four] at ha; simp [move, ha]

private theorem plot_hull {X Y : Signals} {i j : ℕ} {p : Point} (h : plot X Y i j p) :
    hull i j p := by
  simp only [plot, inner, hull, Prod.ext_iff] at *
  omega

private theorem plot_touch {X Y : Signals} {i j u v : ℕ} {p : Point}
    (h : plot X Y i j p) (g : plot X Y u v p) (hij : i ≠ u ∨ j ≠ v) :
    j = v ∧ (p.2 = 7*j+7 ∧ ((i+1 = u ∧ p.1 = 6*u+2) ∨ (u+1 = i ∧ p.1 = 6*i+2))) := by
  have h₁ := plot_hull h
  have h₂ := plot_hull g
  unfold hull at h₁ h₂
  simp only [plot, inner, Prod.ext_iff] at h g
  grind (splits := 100)

private theorem plot_near {X Y : Signals} {i j : ℕ} {p q : Point}
    (hp : plot X Y i j p) (hq : plot X Y i j q) (he : axialStep p q) :
    inner i j p ∨ inner i j q := by
  rcases hp with hp | hp
  · exact Or.inl hp
  rcases hq with hq | hq
  · exact Or.inr hq
  simp only [axialStep, Prod.ext_iff] at hp hq he
  exfalso
  omega

private theorem along_points {l : List Point} {p q : Point} (h : along l p q = true) :
    p ∈ l ∧ q ∈ l := by
  simp only [along, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact ⟨(List.of_mem_zip h).1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩
  · exact ⟨List.mem_of_mem_tail (List.of_mem_zip h).2, (List.of_mem_zip h).1⟩

private theorem patch_inside {m n i j : ℕ} {T : Tiles} {L : Pieces} {p q : Point}
    (hl : Packed m n T L) (hi : i < m) (hj : j < n) (he : along (piece L i j) p q = true) :
    inner i j p ∨ inner i j q := by
  obtain ⟨X, Y, H⟩ := hl
  have hp := H i hi j hj
  obtain ⟨h₁, h₂⟩ := along_points he
  apply plot_near (plot_of_patch hp h₁) (plot_of_patch hp h₂)
  simp only [along, piece, zip_move, Bool.or_eq_true, List.contains_iff_mem] at he
  rcases he with h | h
  · obtain ⟨⟨x, y⟩, hm, h⟩ := List.mem_map.mp h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact move_step i j (hp.steps _ hm)
  · obtain ⟨⟨x, y⟩, hm, h⟩ := List.mem_map.mp h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    have hh := move_step i j (hp.steps _ hm)
    simp only [axialStep] at hh ⊢
    omega

private def ink (L : Pieces) (m n : ℕ) : Record := fun p q =>
  ∃ i < m, ∃ j < n, along (piece L i j) p q = true

private theorem inner_unique {i j u v : ℕ} {p : Point} (hp : inner i j p) (hq : hull u v p) :
    i = u ∧ j = v := by
  unfold inner at hp
  unfold hull at hq
  omega

private theorem ink_local {m n i j : ℕ} {T : Tiles} {L : Pieces} (hl : Packed m n T L)
    (hi : i < m) (hj : j < n) {p q : Point} (hp : hull i j p) (hq : hull i j q) :
    ink L m n p q ↔ along (piece L i j) p q = true := by
  refine ⟨?_, fun h => ⟨i, hi, j, hj, h⟩⟩
  rintro ⟨u, hu, v, hv, h⟩
  have h' := (patch_inside hl hu hv h).elim (fun z => inner_unique z hp)
    (fun z => inner_unique z hq)
  rwa [h'.1, h'.2] at h

private def rowSites (L : Pieces) (w j : ℕ) : Region := fun p => ∃ i < w, p ∈ piece L i j

private def rowInk (L : Pieces) (w j : ℕ) : Record := fun p q =>
  ∃ i < w, along (piece L i j) p q = true

private theorem row_bounds {m n j : ℕ} {T : Tiles} {L : Pieces} (hl : Packed m n T L)
    (hj : j < n) {p : Point} (h : rowSites L m j p) : insideX (6 * m + 2) p ∧
      7*j+2 ≤ p.2 ∧ p.2 ≤ 7*j+9 ∧ (p.1 = 2 ∨ p.1 = 6*m+2 → p.2 = 7*j+5 ∨ p.2 = 7*j+7) := by
  obtain ⟨X, Y, H⟩ := hl
  obtain ⟨i, hi, h⟩ := h
  have ht := plot_of_patch (H i hi j hj) h
  simp only [plot, inner, Prod.ext_iff] at ht
  unfold insideX
  omega

private theorem row_disjoint {m n j k : ℕ} {T : Tiles} {L : Pieces} (hl : Packed m n T L)
    (hj : j < n) (hk : k < n) (hne : j ≠ k) {p : Point}
    (h : rowSites L m j p) (g : rowSites L m k p) : False := by
  obtain ⟨X, Y, H⟩ := hl
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨u, hu, g⟩ := g
  exact hne (plot_touch (plot_of_patch (H i hi j hj) h)
    (plot_of_patch (H u hu k hk) g) (Or.inr hne)).1

private theorem build_row {G : SimpleGraph Point} {m n j : ℕ} {T : Tiles} {L : Pieces}
    (hG : Admits G (6 * m + 2) (7 * n + 2)) (hl : Packed m n T L) (hj : j < n) :
    ∀ k, 0 < k → k ≤ m → Span G (6 * m + 2) (2, 7 * j + 7) (6 * k + 2, 7 * j + 7)
      (rowSites L k j) (rowInk L k j) := by
  obtain ⟨X, Y, H⟩ := hl
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro hm
    have h := tile_span hG (show 0 < m by omega) hj (H 0 (by omega) j hj)
    rw [show move 0 j (0, 5) = (2, 7 * j + 7) by simp [move, Nat.add_assoc],
      show move 0 j (6, 5) = (8, 7 * j + 7) by simp [move, Nat.add_assoc]] at h
    unfold rowSites rowInk
    simpa only [Nat.lt_one_iff, exists_eq_left, piece] using h
  | succ k hk ih =>
    intro hm
    have h := tile_span hG hm hj (H k hm j hj)
    apply (ih (by omega)).join h
    · rintro p ⟨i, hi, hp⟩ hq
      have h₁ := plot_of_patch (H i (by omega) j hj) hp
      have h₂ := plot_of_patch (H k hm j hj) hq
      have := (plot_touch h₁ h₂ (Or.inl (by omega))).2
      rw [Prod.ext_iff]; dsimp; omega
    · rintro p (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, by omega, hp⟩
      · exact ⟨k, by omega, hp⟩
    · intro a b
      simp only [rowInk, piece]
      constructor
      · rintro (⟨i, hi, hp⟩ | hp)
        · exact ⟨i, by omega, hp⟩
        · exact ⟨k, by omega, hp⟩
      · rintro ⟨i, hi, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with ht | rfl
        · exact Or.inl ⟨i, ht, hp⟩
        · exact Or.inr hp

private def twoRows (L : Pieces) (m k : ℕ) : Region := fun p =>
  rowSites L m k p ∨ rowSites L m (k + 1) p ∨ post (6 * m + 3) (7 * k + 7) (7 * k + 14) p

private theorem build_two {G : SimpleGraph Point} {m n k : ℕ} {T : Tiles} {L : Pieces}
    (hG : Admits G (6 * m + 2) (7 * n + 2)) (hl : Packed m n T L) (hm : 0 < m) (hk : k + 1 < n) :
    Span G (6 * m + 2) (2, 7 * k + 7) (2, 7 * k + 14) (twoRows L m k)
      (fun a b => rowInk L m k a b ∨ rowInk L m (k + 1) a b) := by
  have hk' : k < n := by omega
  have hmid : Span G (6 * m + 2) (6 * m + 2, 7 * k + 7) (6 * m + 2, 7 * k + 14)
      (turn (6 * m + 2) (6 * m + 3) (7 * k + 7) (7 * k + 14)) outer :=
    outer_turn hG (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hfirst : Span G (6 * m + 2) (2, 7 * k + 7) (6 * m + 2, 7 * k + 14)
      (fun p => rowSites L m k p ∨ turn (6*m+2) (6*m+3) (7*k+7) (7*k+14) p) (rowInk L m k) := by
    apply (build_row hG hl hk' m hm le_rfl).join hmid
    · intro p hp ht
      have hb := row_bounds hl hk' hp
      simp only [insideX, turn, post, Prod.ext_iff] at hb ht ⊢
      omega
    · exact fun _ h => h
    · simp [outer]
  apply hfirst.join (build_row hG hl hk m hm le_rfl).rev
  · rintro p (hp | ht) hq
    · exact (row_disjoint hl hk' hk (by omega) hp hq).elim
    · have hb := row_bounds hl hk hq
      simp only [insideX, turn, post, Prod.ext_iff] at hb ht ⊢
      omega
  · rintro p ((h | ht) | h)
    · exact Or.inl h
    · rcases ht with ⟨hx, hy | hy⟩ | ht
      · left
        have hp := build_row hG hl hk' m hm le_rfl
        obtain ⟨p', _, h', _⟩ := hp
        rw [show p = (6 * m + 2, 7 * k + 7) from Prod.ext hx hy]
        exact h' _ p'.end_mem_support
      · right; left
        obtain ⟨p', _, h', _⟩ := build_row hG hl hk m hm le_rfl
        rw [show p = (6 * m + 2, 7 * (k + 1) + 7) from Prod.ext hx (by omega)]
        exact h' _ p'.end_mem_support
      · exact Or.inr (Or.inr ht)
    · exact Or.inr (Or.inl h)
  · exact fun _ _ => Iff.rfl

-- Traverse successive pairs of rows in opposite directions. The right turns use
-- column 6*m+3; the left ones use column 1 and stay away from the end points.
private def snake (L : Pieces) (m k : ℕ) : Region := fun p =>
  (∃ j < k, rowSites L m j p) ∨ post (6 * m + 3) 7 (7 * k) p ∨ post 1 14 (7 * k - 7) p

private theorem snake_step {G : SimpleGraph Point} {m n k : ℕ} {T : Tiles} {L : Pieces}
    (hG : Admits G (6 * m + 2) (7 * n + 2)) (hl : Packed m n T L) (hm : 0 < m) (hk : k + 2 ≤ n)
    (hk' : 2 ≤ k) (ih : Span G (6 * m + 2) (2, 7) (2, 7 * k) (snake L m k) (ink L m k)) :
    Span G (6 * m + 2) (2, 7) (2, 7 * (k + 2)) (snake L m (k + 2)) (ink L m (k + 2)) := by
  have mid : Span G (6 * m + 2) (2, 7 * k) (2, 7 * k + 7) (turn 2 1 (7 * k) (7 * k + 7)) outer :=
    outer_turn hG (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hpre : Span G (6 * m + 2) (2, 7) (2, 7 * k + 7)
      (fun p => snake L m k p ∨ turn 2 1 (7 * k) (7 * k + 7) p) (ink L m k) := by
    apply ih.join mid
    · rintro p (⟨j, hj, hp⟩ | hr | hl') ht
      · have hb := row_bounds hl (by omega : j < n) hp
        simp only [insideX, turn, post, Prod.ext_iff] at hb ht ⊢
        omega
      · simp only [turn, post, Prod.ext_iff] at hr ht ⊢
        omega
      · simp only [turn, post, Prod.ext_iff] at hl' ht ⊢
        omega
    · exact fun _ h => h
    · simp [outer]
  have htwo := build_two hG hl hm (show k + 1 < n by omega)
  rw [show 7 * (k + 2) = 7 * k + 14 by omega]
  apply hpre.join htwo
  · rintro p ((hp | ht)) hg
    · rcases hp with ⟨j, hj, hjp⟩ | hr | hl'
      · rcases hg with h | h | h
        · exact (row_disjoint hl (by omega) (by omega) (by omega) hjp h).elim
        · exact (row_disjoint hl (by omega) (by omega) (by omega) hjp h).elim
        · have hb := row_bounds hl (by omega : j < n) hjp
          simp only [insideX, post] at hb h
          omega
      · change post _ _ _ _ at hr
        rcases hg with h | h | h
        · have hb := row_bounds hl (by omega : k < n) h
          simp only [insideX, post] at hb hr
          omega
        · have hb := row_bounds hl (by omega : k + 1 < n) h
          simp only [insideX, post] at hb hr
          omega
        · unfold post at hr h; omega
      · rcases hg with h | h | h
        · have hb := row_bounds hl (by omega : k < n) h
          unfold post at hl'; omega
        · have hb := row_bounds hl (by omega : k + 1 < n) h
          unfold post at hl'; omega
        · unfold post at hl' h; omega
    · rcases hg with h | h | h
      · have hb := row_bounds hl (by omega : k < n) h
        simp only [insideX, turn, post, Prod.ext_iff] at hb ht ⊢
        omega
      · have hb := row_bounds hl (by omega : k + 1 < n) h
        simp only [insideX, turn, post] at hb ht
        omega
      · simp only [turn, post] at ht h
        omega
  · rintro p ((hp | ht) | hg)
    · rcases hp with ⟨j, hj, hjp⟩ | hr | hleft
      · exact Or.inl ⟨j, by omega, hjp⟩
      · exact Or.inr (Or.inl (by unfold post at *; omega))
      · exact Or.inr (Or.inr (by unfold post at *; omega))
    · rcases ht with ⟨hx, hy | hy⟩ | ht
      · obtain ⟨s, _, hs, _⟩ := build_row hG hl (show k - 1 < n by omega) m hm le_rfl
        rw [show p = (2, 7 * (k - 1) + 7) from Prod.ext hx (by omega)]
        exact Or.inl ⟨k - 1, by omega, hs _ s.start_mem_support⟩
      · obtain ⟨s, _, hs, _⟩ := build_row hG hl (show k < n by omega) m hm le_rfl
        rw [show p = (2, 7 * k + 7) from Prod.ext hx hy]
        exact Or.inl ⟨k, by omega, hs _ s.start_mem_support⟩
      · exact Or.inr (Or.inr (by unfold post at *; omega))
    · rcases hg with h | h | h
      · exact Or.inl ⟨k, by omega, h⟩
      · exact Or.inl ⟨k + 1, by omega, h⟩
      · exact Or.inr (Or.inl (by unfold post at *; omega))
  · intro a b
    constructor
    · rintro (⟨i, hi, j, hj, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨i, hi, j, by omega, h⟩
      · exact ⟨i, hi, k, by omega, h⟩
      · exact ⟨i, hi, k + 1, by omega, h⟩
    · rintro ⟨i, hi, j, hj, h⟩
      rcases (show j < k ∨ j = k ∨ j = k + 1 by omega) with hj' | rfl | rfl
      · exact Or.inl ⟨i, hi, j, hj', h⟩
      · exact Or.inr (Or.inl ⟨i, hi, h⟩)
      · exact Or.inr (Or.inr ⟨i, hi, h⟩)

private theorem build_snake {G : SimpleGraph Point} {m n : ℕ} {T : Tiles} {L : Pieces}
    (hG : Admits G (6 * m + 2) (7 * n + 2)) (hl : Packed m n T L) (hm : 0 < m) :
    ∀ k : ℕ, 2 * (k + 1) ≤ n → Span G (6 * m + 2) (2, 7) (2, 7 * (2 * (k + 1)))
      (snake L m (2 * (k + 1))) (ink L m (2 * (k + 1))) := by
  intro k
  induction k with
  | zero =>
    intro hk
    obtain ⟨p, hp, hs, he⟩ := build_two hG hl hm (by omega : 0 + 1 < n)
    refine ⟨p, hp, fun a ha => ?_, fun a b ha hb => ?_⟩
    · rcases hs a ha with h | h | h
      · exact Or.inl ⟨0, by decide, h⟩
      · exact Or.inl ⟨1, by decide, h⟩
      · exact Or.inr (Or.inl h)
    · rw [he a b ha hb]
      constructor
      · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
        · exact ⟨i, hi, 0, by decide, h⟩
        · exact ⟨i, hi, 1, by decide, h⟩
      · rintro ⟨i, hi, j, hj, h⟩
        interval_cases j
        · exact Or.inl ⟨i, hi, h⟩
        · exact Or.inr ⟨i, hi, h⟩
  | succ k ih =>
    intro hk
    exact snake_step (k := 2 * (k + 1)) hG hl hm hk (by omega) (ih (by omega))

private def margin (n : ℕ) : Region := fun a =>
  a.1 = 0 ∨ a.1 ≤ 2 ∧ (a.2 = 7 ∨ a.2 = 7 * n)

private theorem close_path {G : SimpleGraph Point} {m n : ℕ} (hG : Admits G (6 * m + 2) (7 * n + 2))
    (hn : 2 ≤ n) : Span G (6 * m + 2) (2, 7 * n) (2, 7) (margin n) outer := by
  have side (y : ℕ) (hy : y ≤ 7 * n) :
      Span G (6 * m + 2) (2, y) (1, y) (fun p => p = (2, y) ∨ p = (1, y)) outer := by
    exact outer_edge (hG _ _ (by simp) (by simp) (by dsimp; omega) (by dsimp; omega)
      (by simp [axialStep])) (Or.inr (by simp [insideX]))
  have mid : Span G (6 * m + 2) (1, 7) (1, 7 * n) (turn 1 0 7 (7 * n)) outer :=
    outer_turn hG (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hfirst : Span G (6 * m + 2) (2, 7) (1, 7 * n)
      (fun p => p = (2, 7) ∨ turn 1 0 7 (7 * n) p) outer := by
    apply (side 7 (by omega)).join mid
    · simp [turn, post, Prod.ext_iff]; grind
    · simp [turn, post, Prod.ext_iff]; grind
    · simp [outer]
  apply (side (7 * n) le_rfl).join hfirst.rev
  · simp [turn, post, Prod.ext_iff]; grind
  · simp [turn, post, margin, Prod.ext_iff]; grind
  · simp [outer]

private theorem draw_cycle {m n : ℕ} {T : Tiles} {L : Pieces} (hl : Packed m n T L)
    (hm : 0 < m) (hn : ∃ k, n = 2 * (k + 1)) :
    ∃ c : (stripGraph m n T).Walk (2, 7) (2, 7), c.IsCycle ∧
      ∀ a b, insideX (6*m+2) a → insideX (6*m+2) b → (s(a,b) ∈ c.edges ↔ ink L m n a b) := by
  have hg := strip_admits m n T
  have h₁ : Span (stripGraph m n T) (6 * m + 2) (2, 7) (2, 7 * n) (snake L m n) (ink L m n) := by
    obtain ⟨k, rfl⟩ := hn
    exact build_snake hg hl hm k le_rfl
  have hn' : 2 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  obtain ⟨p, hp, hs, he⟩ := h₁
  obtain ⟨q, hq, ht, hf⟩ := close_path hg hn'
  have hd : p.support.tail.Disjoint q.support.tail := by
    rw [List.disjoint_left]
    intro a ha hb
    have hpa := hp.support_nodup
    have hqa := hq.support_nodup
    rw [← p.cons_tail_support, List.nodup_cons] at hpa
    rw [← q.cons_tail_support, List.nodup_cons] at hqa
    have hx : a ≠ (2, 7) := fun h => hpa.1 (h ▸ ha)
    have hy : a ≠ (2, 7 * n) := fun h => hqa.1 (h ▸ hb)
    have ht' := ht a (List.mem_of_mem_tail hb)
    simp only [margin, ne_eq, Prod.ext_iff] at hx hy ht'
    rcases hs a (List.mem_of_mem_tail ha) with ⟨j, hj, h⟩ | h | h
    · have hmin := (row_bounds hl hj h).1.1
      omega
    · unfold post at h; omega
    · unfold post at h; omega
  have len : 1 < p.length := by
    by_contra! hh
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hh with h | h
    · have e := congrArg Prod.snd (Walk.eq_of_length_eq_zero h)
      dsimp at e; omega
    · have e := Walk.adj_of_length_eq_one h
      change (Graph (puzzle m n T)).Adj (ax 2 7) (ax 2 (7 * n)) at e
      rw [graph_adj_iff] at e
      simp only [ax] at e
      omega
  refine ⟨p.append q, hp.isCycle_append hq hd (Or.inl len), fun a b ha hb => ?_⟩
  rw [Walk.edges_append, List.mem_append, he _ _ ha hb, hf _ _ ha hb]
  simp [outer]

private def place (p : Point) := ax p.1 p.2

private theorem place_inj : Function.Injective place := by
  intro p q h
  exact Prod.ext (ax_inj.mp h).1 (ax_inj.mp h).2

private theorem ink_cycle {m n : ℕ} {T : Tiles} {L : Pieces} (hl : Packed m n T L)
    (hm : 0 < m) (hn : ∃ k, n = 2 * (k + 1)) :
    ∃ u, ∃ c : (Graph (puzzle m n T)).Walk u u, c.IsCycle ∧
      ∀ a b, insideX (6 * m + 2) a → insideX (6 * m + 2) b →
        (s(place a, place b) ∈ c.edges ↔ ink L m n a b) := by
  obtain ⟨c, hc, he⟩ := draw_cycle hl hm hn
  let f : stripGraph m n T →g Graph (puzzle m n T) := Hom.comap place _
  have hf : Function.Injective f := place_inj
  refine ⟨_, c.map f, (Walk.isCycle_map_iff_of_injective hf).2 hc, fun a b ha hb => ?_⟩
  rw [Walk.edges_map]
  change Sym2.map f s(a, b) ∈ c.edges.map (Sym2.map f) ↔ _
  rw [List.mem_map_of_injective (Sym2.map.injective hf)]
  exact he a b ha hb

private def Inked (m n : ℕ) (L : Pieces) (E : List (Sym2 Point)) : Prop :=
  ∀ a b, insideX (6 * m + 2) a → insideX (6 * m + 2) b → (s(place a, place b) ∈ E ↔ ink L m n a b)

private theorem inked_edge {m n i j : ℕ} {T : Tiles} {L : Pieces} {E : List (Sym2 Point)}
    (hl : Packed m n T L) (he : Inked m n L E) (hi : i < m) (hj : j < n)
    (p q : Point) (px : p.1 ≤ 6) (py : p.2 ≤ 7) (qx : q.1 ≤ 6) (qy : q.2 ≤ 7) :
    decide (s(place (move i j p), place (move i j q)) ∈ E) = along (L i j) p q := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq,
    he _ _ (by unfold insideX move; dsimp; omega) (by unfold insideX move; dsimp; omega),
    ink_local hl hi hj (by unfold hull move; dsimp; omega) (by unfold hull move; dsimp; omega),
    piece, along_move]

private theorem inked_face {m n i j : ℕ} {T : Tiles} {L : Pieces} {E : List (Sym2 Point)}
    (hl : Packed m n T L) (he : Inked m n L E) (hi : i < m) (hj : j < n)
    {x y : ℕ} (hx : x < 6) (hy : y < 7) (b : Bool) :
    (readLines E).faces (6 * i + x + 2) (7 * j + y + 2) b = (drawn (L i j)).faces x y b := by
  have H (u v t r : ℕ) (hu : u ≤ 6) (hv : v ≤ 7) (ht : t ≤ 6) (hr : r ≤ 7) :=
    inked_edge hl he hi hj (u, v) (t, r) hu hv ht hr
  have h₁ := H x y (x + 1) y (by omega) (by omega) hx (by omega)
  have h₂ := H x y x (y + 1) (by omega) (by omega) (by omega) hy
  have h₃ := H (x + 1) y x (y + 1) hx (by omega) (by omega) hy
  have h₄ := H x (y + 1) (x + 1) (y + 1) (by omega) hy hx hy
  have h₅ := H (x + 1) y (x + 1) (y + 1) hx (by omega) hx hy
  simp only [place, move, Nat.add_assoc] at h₁ h₂ h₃ h₄ h₅
  rw [show 6 * i + x + 2 = 6 * i + (2 + x) by omega, show 7 * j + y + 2 = 7 * j + (2 + y) by omega]
  simp only [Lines.faces, drawn, readLines, Nat.add_assoc, h₁, h₂, h₃, h₄, h₅]

private theorem puzzle_complete {m n : ℕ} {T : Tiles} (hm : 0 < m) (hn : ∃ k, n = 2 * (k + 1))
    (ht : tiled m n T)
    (paths : ∀ t : Tile, (t.choices.all fun ps => t.paths.any fun ns => pathCheck t ps ns) = true) :
    TriangularSlitherLinkFeasible (puzzle m n T) := by
  obtain ⟨X, Y, H⟩ := ht
  have hL (i j : ℕ) : ∃ l, i < m → j < n → Patch (T i j) (seats X Y i j) l := by
    by_cases hb : i < m ∧ j < n
    · obtain ⟨l, hl⟩ := patch_of_check _ _ (H i hb.1 j hb.2) (paths _)
      exact ⟨l, fun _ _ => hl⟩
    · exact ⟨[], fun hi hj => (hb ⟨hi, hj⟩).elim⟩
  choose L hL using hL
  have hl : Packed m n T L := ⟨X, Y, fun i hi j hj => hL i j hi hj⟩
  obtain ⟨u, c, hc, he⟩ := ink_cycle hl hm hn
  apply (triangularSlitherLinkFeasible_iff _).mpr
  refine ⟨u, c, hc, (board_constraints (w := 6 * m) (h := 7 * n) (code := paint T) c).mpr ?_⟩
  intro x hx y hy b hp
  have hi : x / 6 < m := by omega
  have hj : y / 7 < n := by omega
  have h := (hL (x / 6) (y / 7) hi hj).marks (x % 6) (by omega) (y % 7) (by omega) b
  rw [← Nat.div_add_mod x 6, ← Nat.div_add_mod y 7] at hp ⊢
  rw [paint_at _ (by omega) (by omega)] at hp ⊢
  erw [inked_face (x := x % 6) (y := y % 7) (E := c.edges) hl he hi hj (by omega) (by omega) b]
  simpa [marksOK, Nat.ne_of_gt hp] using h

/-! ### Reduction on decoded formulas -/

private def cols (φ : CNF) := 5 * (7 * ((columns φ).length + 2))
private def strips (φ : CNF) := 5 * (7 * (2 * ((rows φ).length + 1)))

private def matrix (φ : CNF) :=
  layout (columns φ).length (rows φ).length (signedRows φ false).length (entry φ)

private def instanceOf (φ : CNF) := puzzle (cols φ) (strips φ) (expand (matrix φ))

private theorem correct {n : ℕ} {φ : CNF} (hw : MonotoneThreeSat.WellFormed (n, φ)) :
    MonotoneThreeSat.MonotoneThreeSatFeasible (n, φ) ↔
      WellFormed (instanceOf φ) ∧ TriangularSlitherLinkFeasible (instanceOf φ) := by
  have hl : MonotoneThreeSat.MonotoneThreeSatFeasible (n, φ) ↔
      tiled (cols φ) (strips φ) (expand (matrix φ)) := by
    rw [route_formula hw, cols, strips, expand_iff, matrix, layout_iff]
  rw [hl]
  constructor
  · intro ht
    have hm : 0 < cols φ := by unfold cols; omega
    have hn : ∃ k, strips φ = 2 * (k + 1) := by
      exact ⟨35 * (rows φ).length + 34, by unfold strips; omega⟩
    exact ⟨(board_size _ _ _).2.2, puzzle_complete hm hn ht tile_paths⟩
  · exact fun h => puzzle_sound (expand_spaced _ _ _) h.2

/-! ### Computing the clue array in polynomial time -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MonotoneThreeSat (MonotoneThreeSatInstance monotoneThreeSatDec)

private def valid (i : MonotoneThreeSatInstance) : Bool :=
  i.2.all fun c => decide (c.length = 3) && (c.all fun l => decide (l.1 < i.1)) &&
    ((c.all fun l => l.2 == true) || (c.all fun l => l.2 == false))

private theorem valid_iff (i : MonotoneThreeSatInstance) :
    valid i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp only [valid, MonotoneThreeSat.WellFormed, List.all_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

private def reduceInstance (i : MonotoneThreeSatInstance) : TriangularSlitherLinkInstance :=
  if valid i then instanceOf i.2 else []

section

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawFilter {l : α → List β} {f : α × β → Bool} (hl : PolyRaw l) (hf : PolyRaw f) :
    PolyRaw (fun a => (l a).filter fun b => f (a, b)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if f (a, b) then [b] else []) hl
    (PolyRaw.ite hf (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih => cases h : f (a, b) <;> simp [h, ih]

private theorem rawAny {l : α → List β} {f : α × β → Bool} (hl : PolyRaw l) (hf : PolyRaw f) :
    PolyRaw (fun a => (l a).any fun b => f (a, b)) := by
  have hc := (rawFilter hl hf).comp PolyRaw.length
  refine (((PolyRaw.const 0).pair hc).comp PolyRaw.natLt).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp

private theorem rawAll {l : α → List β} {f : α × β → Bool} (hl : PolyRaw l) (hf : PolyRaw f) :
    PolyRaw (fun a => (l a).all fun b => f (a, b)) := by
  have h := rawAny hl (PolyRaw.boolOp (fun x _ => !x) hf (PolyRaw.const false))
  refine (PolyRaw.boolOp (fun x _ => !x) h (PolyRaw.const false)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih => cases he : f (a, b) <;> simp [he, ih]

private theorem rawHead : PolyRaw (fun p : List α × α => p.1.headD p.2) := by
  refine ⟨fun s => if (firstFrame s).isEmpty then afterFrame s else firstFrame (firstFrame s),
    polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame
      (polyFirstFrame.comp polyFirstFrame), ?_⟩
  rintro ⟨l, d⟩
  cases l with
  | nil => simp [PolyRaw.encode_pair, PolyRaw.encode_nil]
  | cons a l =>
    have ne : delimit (bitEncode a) ≠ [] := by
      intro he
      simpa [length_delimit] using congrArg List.length he
    simp [PolyRaw.encode_pair, PolyRaw.encode_cons, ne]

private theorem rawRow : PolyRaw (fun p : CNF × ℕ => p.1.getD p.2 []) :=
  ((PolyRaw.dropTakeOne.pair (PolyRaw.const ([] : CNFClause))).comp rawHead).congr
    fun ⟨l, j⟩ => by
      simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop,
        List.getD_eq_getElem?_getD]

private theorem rawIndex : PolyRaw (fun p : List ℕ × ℕ => p.1.idxOf p.2) := by
  have he : PolyRaw (fun p : (List ℕ × ℕ) × (ℕ × ℕ) => p.2.1 == p.1.2) := by
    refine (((PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.fst.comp PolyRaw.snd)).comp
      PolyRaw.natEq).congr ?_
    intro p; simp [beq_eq_decide]
  have hf := rawFilter (PolyRaw.fst.comp PolyRaw.zipIdx) he
  have hm := PolyRaw.listMap (f := fun _ p => p.2) hf (PolyRaw.snd.comp PolyRaw.snd)
  exact ((hm.pair (PolyRaw.fst.comp PolyRaw.length)).comp rawHead).congr fun ⟨l, a⟩ => by
    simp [List.headD_eq_head?_getD, List.idxOf, List.findIdx_eq_getD_findIdx?,
      List.findIdx?_eq_fst_find?_zipIdx]

private theorem rawPolarity (b : Bool) :
    PolyRaw (fun c : CNFClause => c.all fun l => l.2 == b) := by
  exact rawAll PolyRaw.id (f := fun p : CNFClause × (ℕ × Bool) => p.2.2 == b)
    (PolyRaw.boolOp (· == ·) PolyRaw.snd_snd (PolyRaw.const b))

private theorem rawValid : PolyRaw valid := by
  let check := fun q : MonotoneThreeSatInstance × CNFClause =>
    decide (q.2.length = 3) && (q.2.all fun l => decide (l.1 < q.1.1)) &&
    ((q.2.all fun l => l.2 == true) || (q.2.all fun l => l.2 == false))
  have hbound : PolyRaw fun p : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) =>
      decide (p.2.1 < p.1.1.1) :=
    ((PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))).comp
      PolyRaw.natLt
  have hcheck : PolyRaw check := PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and
      (((PolyRaw.snd.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq)
      (rawAll PolyRaw.snd hbound))
    (PolyRaw.boolOp Bool.or (PolyRaw.snd.comp (rawPolarity true))
      (PolyRaw.snd.comp (rawPolarity false)))
  exact rawAll PolyRaw.snd hcheck

private theorem rawColumns : PolyRaw columns :=
  PolyRaw.listMap (f := fun _ (p : ℕ × Bool) => p.1) PolyRaw.flatten PolyRaw.snd_fst

private theorem rawSignedRows (b : Bool) : PolyRaw (fun φ => signedRows φ b) :=
  rawFilter PolyRaw.id (PolyRaw.snd.comp (rawPolarity b))

private theorem rawRows : PolyRaw rows :=
  PolyRaw.append (rawSignedRows false) (rawSignedRows true)

private theorem rawEntry : PolyRaw fun p : CNF × ℕ × ℕ => entry p.1 p.2.1 p.2.2 := by
  have hr : PolyRaw (fun p : CNF × ℕ × ℕ => (rows p.1).getD p.2.2 []) :=
    ((PolyRaw.fst.comp rawRows).pair PolyRaw.snd_snd).comp rawRow
  have he : PolyRaw (fun q : (CNF × ℕ × ℕ) × (ℕ × Bool) =>
      decide ((columns q.1.1).idxOf q.2.1 = q.1.2.1)) :=
    ((((PolyRaw.fst.comp (PolyRaw.fst.comp rawColumns)).pair PolyRaw.snd_fst).comp rawIndex).pair
      (PolyRaw.fst.comp PolyRaw.snd_fst)).comp PolyRaw.natEq
  exact rawAny hr he

-- These are unary bounds, not just binary arithmetic. The two dimensions are
-- constant multiples of lengths, so concatenating ranges suffices to build them.
private def Small (f : α → ℕ) := PolyRaw (fun a => List.range (f a))

private theorem Small.raw {f : α → ℕ} (h : Small f) : PolyRaw f :=
  (PolyRaw.comp h PolyRaw.length).congr fun _ => List.length_range

private theorem Small.add {f g : α → ℕ} (hf : Small f) (hg : Small g) :
    Small (fun a => f a + g a) :=
  ((PolyRaw.append hf hg).comp PolyRaw.rangeLength).congr fun a => by simp

private theorem Small.const (n : ℕ) : Small (fun _ : α => n) := PolyRaw.const (List.range n)

private theorem Small.scale {f : α → ℕ} (hf : Small f) (n : ℕ) : Small (fun a => n * f a) := by
  induction n with
  | zero => simpa using (Small.const (α := α) 0)
  | succ n ih => simpa only [Nat.succ_mul] using ih.add hf

private theorem smallCols : Small cols :=
  (show Small (fun φ => (columns φ).length) from rawColumns.comp PolyRaw.rangeLength).add
    (.const 2) |>.scale 7 |>.scale 5

private theorem smallStrips : Small strips :=
  (show Small (fun φ => (rows φ).length) from rawRows.comp PolyRaw.rangeLength).add
    (.const 1) |>.scale 2 |>.scale 7 |>.scale 5

private theorem rawEQ {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := (hf.pair hg).comp PolyRaw.natEq

private theorem rawLT {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := (hf.pair hg).comp PolyRaw.natLt

private theorem rawRem {f : α → ℕ} (hf : PolyRaw f) (k : ℕ) :
    PolyRaw (fun a => f a % k) := (hf.pair (PolyRaw.const k)).comp BinaryNatArith.natMod_raw

-- Case analysis on an index confined to a fixed finite range is polynomial-time.
private theorem rawCases {f : α → ℕ} (hf : PolyRaw f) {n : ℕ} (bound : ∀ a, f a < n)
    (F : ℕ → α → ℕ) (hF : ∀ k, PolyRaw (F k)) : PolyRaw (fun a => F (f a) a) := by
  suffices ∀ m, PolyRaw (fun a => if f a < m then F (f a) a else 0) from
    (this n).congr fun a => by simp [bound a]
  intro m
  induction m with
  | zero => simpa using (PolyRaw.const (α := α) 0)
  | succ m ih =>
    refine (PolyRaw.ite (rawEQ hf (.const m)) (hF m) ih).congr fun a => ?_
    simp only [decide_eq_true_eq]
    split_ifs <;> first | omega | (congr 1; omega)

-- Handle the surrounding frame, then choose a fixed output for each kind of box.
private theorem rawMatrix {f : α → CNF} {x y : α → ℕ} (hf : PolyRaw f)
    (hx : PolyRaw x) (hy : PolyRaw y) (g : Box → ℕ) :
    PolyRaw (fun a => g (matrix (f a) (x a) (y a))) := by
  have hi := hx.natSub (.const 1)
  have hj := hy.natSub (.const 1)
  have hn := rawLT hj (hf.comp ((rawSignedRows false).comp PolyRaw.length))
  have hh := (hf.pair (hi.pair hj)).comp rawEntry
  have hc := PolyRaw.ite hh (PolyRaw.ite hn (.const (g .negative)) (.const (g .positive)))
    (.const (g .cross))
  have hl := rawLT (hf.comp (rawColumns.comp PolyRaw.length)) hx
  have hz := rawEQ hx (.const 0)
  have hb := PolyRaw.boolOp Bool.or (rawEQ hy (.const 0))
    (rawLT (hf.comp (rawRows.comp PolyRaw.length)) hy)
  refine (PolyRaw.ite hb (.const (g .empty)) (PolyRaw.ite hz (.const (g .right))
    (PolyRaw.ite hl (.const (g .left)) hc))).congr fun a => ?_
  simp only [matrix, layout, chooseBox, Bool.or_eq_true, decide_eq_true_eq]
  split_ifs <;> rfl

private def pixel (b : Box) (s t u v k : ℕ) := digit (inflate (scheme b s t) u v).word k

private theorem rawPaint {f : α → CNF} {x y : α → ℕ} {b : α → Bool}
    (hf : PolyRaw f) (hx : PolyRaw x) (hy : PolyRaw y) (hb : PolyRaw b) :
    PolyRaw (fun a => paint (expand (matrix (f a))) (x a) (y a) (b a)) := by
  have hx' := hx.natDiv (.const 6)
  have hy' := hy.natDiv (.const 7)
  have hx'' := hx'.natDiv (.const 5)
  have hy'' := hy'.natDiv (.const 5)
  have ht : PolyRaw (fun a => (b a).toNat) :=
    (PolyRaw.ite hb (.const 1) (.const 0)).congr fun a => by cases h : b a <;> rfl
  have hk := (((PolyRaw.const 12).natMul (rawRem hy 7)).natAdd
    ((PolyRaw.const 2).natMul (rawRem hx 6))).natAdd ht
  have hk' (a : α) : 12 * (y a % 7) + 2 * (x a % 6) + (b a).toNat < 84 := by
    cases b a <;> simp <;> omega
  refine rawCases hk hk' (fun k a => pixel (matrix (f a) (x a / 6 / 5 / 7) (y a / 7 / 5 / 7))
    (x a / 6 / 5 % 7) (y a / 7 / 5 % 7) (x a / 6 % 5) (y a / 7 % 5) k) fun k => ?_
  refine rawCases (rawRem hx'' 7) (fun _ => Nat.mod_lt _ (by decide : 0 < 7))
    (fun s a => pixel (matrix (f a) (x a / 6 / 5 / 7) (y a / 7 / 5 / 7))
      s (y a / 7 / 5 % 7) (x a / 6 % 5) (y a / 7 % 5) k) fun s => ?_
  refine rawCases (rawRem hy'' 7) (fun _ => Nat.mod_lt _ (by decide : 0 < 7))
    (fun t a => pixel (matrix (f a) (x a / 6 / 5 / 7) (y a / 7 / 5 / 7))
      s t (x a / 6 % 5) (y a / 7 % 5) k) fun t => ?_
  refine rawCases (rawRem hx' 5) (fun _ => Nat.mod_lt _ (by decide : 0 < 5))
    (fun u a => pixel (matrix (f a) (x a / 6 / 5 / 7) (y a / 7 / 5 / 7))
      s t u (y a / 7 % 5) k) fun u => ?_
  refine rawCases (rawRem hy' 5) (fun _ => Nat.mod_lt _ (by decide : 0 < 5))
    (fun v a => pixel (matrix (f a) (x a / 6 / 5 / 7) (y a / 7 / 5 / 7)) s t u v k) fun v => ?_
  exact rawMatrix hf (hx''.natDiv (.const 7)) (hy''.natDiv (.const 7))
    (fun B => pixel B s t u v k)

private def render (φ : CNF) (y k : ℕ) : ℕ :=
  if 2 ≤ y ∧ y < 7 * strips φ + 2 ∧ 4 + y ≤ k ∧ k < 2 * (6 * cols φ + 2) + y then
    paint (expand (matrix φ)) ((k - y) / 2 - 2) (y - 2) (decide ((k - y) % 2 = 1))
  else 0

private theorem rawRender : PolyRaw (fun p : (CNF × ℕ) × ℕ => render p.1.1 p.1.2 p.2) := by
  have hf : PolyRaw (fun p : (CNF × ℕ) × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hy : PolyRaw (fun p : (CNF × ℕ) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hk : PolyRaw (fun p : (CNF × ℕ) × ℕ => p.2) := PolyRaw.snd
  have hw := (PolyRaw.const 6).natMul (hf.comp smallCols.raw)
  have hh := (PolyRaw.const 7).natMul (hf.comp smallStrips.raw)
  have h₁ := rawLT (.const 1) hy
  have h₂ := rawLT hy (hh.natAdd (.const 2))
  have h₃ := rawLT ((PolyRaw.const 3).natAdd hy) hk
  have h₄ := rawLT hk (((PolyRaw.const 2).natMul (hw.natAdd (.const 2))).natAdd hy)
  have guard := PolyRaw.boolOp Bool.and h₁
    (PolyRaw.boolOp Bool.and h₂ (PolyRaw.boolOp Bool.and h₃ h₄))
  have diff := hk.natSub hy
  have cell := rawPaint hf ((diff.natDiv (.const 2)).natSub (.const 2)) (hy.natSub (.const 2))
    (rawEQ (rawRem diff 2) (.const 1))
  refine (PolyRaw.ite guard cell (.const 0)).congr fun p => ?_
  simp only [render, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

private theorem rawInstance : PolyRaw instanceOf := by
  have hw := smallCols.scale 6
  have hh := smallStrips.scale 7
  have widthBound := ((hw.add hh).add (.const 8)).scale 2
  have heightBound := hh.add (.const 4)
  let span := fun φ => List.range (2 * (6 * cols φ + 7 * strips φ + 8))
  have hw' : PolyRaw (fun p : CNF × ℕ => span p.1) :=
    PolyRaw.fst.comp (show PolyRaw span from widthBound)
  have hrow : PolyRaw (fun p : CNF × ℕ => (span p.1).map (render p.1 p.2)) :=
    PolyRaw.listMap (f := fun (p : CNF × ℕ) (k : ℕ) => render p.1 p.2 k) hw' rawRender
  have hh' : PolyRaw (fun φ => List.range (7 * strips φ + 4)) := heightBound
  exact PolyRaw.listMap (f := fun φ y => (span φ).map (render φ y)) hh' hrow

private theorem rawReduce : PolyRaw reduceInstance :=
  PolyRaw.ite rawValid (PolyRaw.snd.comp rawInstance) PolyRaw.nil

end

private theorem accepted (i : TriangularSlitherLinkInstance) :
    triangularSlitherLinkDec (bitEncode i) = true ↔
      WellFormed i ∧ TriangularSlitherLinkFeasible i := by
  simp [triangularSlitherLinkDec_eq_true_iff, bitDecode_bitEncode]

private theorem reduce_correct (i : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSat.MonotoneThreeSatFeasible i) ↔
      WellFormed (reduceInstance i) ∧ TriangularSlitherLinkFeasible (reduceInstance i) := by
  obtain ⟨n, φ⟩ := i
  by_cases hw : MonotoneThreeSat.WellFormed (n, φ)
  · simpa only [reduceInstance, (valid_iff _).mpr hw, ↓reduceIte, hw, true_and] using correct hw
  · simp [reduceInstance, valid_iff, hw, wellFormed_iff]

/-- **SAT reduces to TRIANGULAR SLITHER LINK.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Kölker (2012), Theorem 2. -/
public theorem satDec_polyManyOneRed_triangularSlitherLink :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec triangularSlitherLinkDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim [] reduceInstance),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (polyDecodable_prod polyDecodable_nat (polyDecodable_list
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_bool))))
        rawReduce []).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      fun x => ?_⟩
  rw [Bool.eq_iff_iff, accepted]
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [monotoneThreeSatDec, hx, wellFormed_iff]
  | some i =>
    simp only [monotoneThreeSatDec, hx, Option.elim_some, decide_eq_true_eq]
    exact reduce_correct i

end MetaMathlibExt.Complexity.NPComplete.TriangularSlitherLink
