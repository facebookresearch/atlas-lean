/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KingdominoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.SuccPred.Int

/-!
# KINGDOMINO belongs to NP

The certificate records the moves and all prefix boards. A legal placement in round `k`
is within `2 * (k + 1)` of the tower in each coordinate. Thus a polynomial square suffices
both to record moves and to check that discarded dominoes really could not be placed.

Count each crown once per cell reachable from its cell. The certificate lists distinct
ordered pairs, with a decreasing rank witnessing reachability, and the crown count for
each pair. Omitting pairs can only decrease the certified score. For completeness use
all reachable pairs with graph distance as rank.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded

private abbrev Bits := List Bool
private abbrev Point := ℤ × ℤ
private abbrev Placement := Option (Point × Point)
private abbrev Pair := ℕ × ℕ
private abbrev Cell := Pair × Pair
private abbrev Board := List Cell
-- Zero means a discard; otherwise the two pairs give the shifted positions.
private abbrev Move := ℕ × Pair × Pair
private abbrev Trace := List Move × List Board
-- Ordered pair of board indices and its rank. The parallel list stores the value of each pair.
private abbrev Row := Pair × ℕ
private abbrev Claims := List Row × List ℕ
-- One list supplies the domain for every loop. `Every` checks coverage at each use.
private abbrev Cert := List ℕ × Trace × Claims

/-! ### The finite square -/

private def inside (r : ℕ) (u : Point) : Prop :=
  -(r : ℤ) ≤ u.1 ∧ u.1 ≤ r ∧ -(r : ℤ) ≤ u.2 ∧ u.2 ≤ r

private theorem step_inside {r : ℕ} {u v : Point} (h : boardGraph.Adj u v) (hv : inside r v) :
    inside (r + 1) u := by
  simp only [boardGraph, SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj,
    Order.covBy_iff_add_one_eq] at h
  unfold inside at *
  omega

private theorem place_inside {B : List PlacedCell} {r : ℕ} {d : Domino} {u v : Point}
    (hb : ∀ c ∈ B, inside r c.1) (h : CanPlace B d u v) :
    inside (r + 2) u ∧ inside (r + 2) v := by
  have ht {p : Point} {a : ℕ} (hp : Touches B p a) : inside (r + 1) p := by
    rcases hp with h | ⟨c, hc, h, -⟩
    · exact step_inside h (by simp [inside, tower])
    · exact step_inside h (hb c hc)
  rcases h.2.2.2.2 with hu | hv
  · have := ht hu
    exact ⟨by unfold inside at *; omega, step_inside h.1.symm this⟩
  · have := ht hv
    exact ⟨step_inside h.1 this, by unfold inside at *; omega⟩

private def pos (r : ℕ) (u : Pair) : Point := ((u.1 : ℤ) - r, (u.2 : ℤ) - r)
private def code (r : ℕ) (u : Point) : Pair := ((u.1 + r).toNat, (u.2 + r).toNat)
private def cell (r : ℕ) (c : Cell) : PlacedCell := (pos r c.1, c.2)
private def move (r : ℕ) (m : Move) : Placement :=
  if m.1 = 0 then none else some (pos r m.2.1, pos r m.2.2)

private theorem pos_code {r : ℕ} {u : Point} (h : inside r u) : pos r (code r u) = u := by
  unfold inside at h
  ext <;> simp only [pos, code] <;> omega

private theorem code_le {r : ℕ} {u : Point} (h : inside r u) :
    (code r u).1 ≤ r + r ∧ (code r u).2 ≤ r + r := by
  unfold inside at h
  simp only [code]; omega

private def put (d : Domino) : Placement → List PlacedCell
  | some (u, v) => [(u, d.1), (v, d.2)]
  | none => []

private theorem placed_succ {τ : List Domino} {pl : List Placement} (hl : pl.length = τ.length)
    {k : ℕ} (hk : k < τ.length) : placedCells τ pl (k + 1) = placedCells τ pl k ++
      put (τ.getD k default) (pl.getD k none) := by
  have h : k < (τ.zip pl).length := by simpa [hl]
  rw [placedCells, List.take_succ_eq_append_getElem h, List.flatMap_append, List.getElem_zip,
    List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (show k < pl.length by omega)]
  simp only [List.flatMap_singleton, placedCells]
  cases pl[k] <;> rfl

/-! ### Prefix boards and moves -/

private def can (r : ℕ) (B : Board) (d : Domino) (u v : Pair) : Prop :=
  CanPlace (B.map (cell r)) d (pos r u) (pos r v)

private def legal (D : List ℕ) (r : ℕ) (B : Board) (d : Domino) (m : Move) : Prop :=
  (m.1 = 0 → ∀ a ∈ D, ∀ b ∈ D, ∀ x ∈ D, ∀ y ∈ D, ¬can r B d (a, b) (x, y)) ∧
  (m.1 ≠ 0 → can r B d m.2.1 m.2.2)

private def extra (d : Domino) (m : Move) : Board :=
  if m.1 = 0 then [] else [(m.2.1, d.1), (m.2.2, d.2)]

private def advance (D : List ℕ) (B C : Board) (d : Domino) (m : Move) : Prop :=
  (Every D B.length fun j => C.getD j default = B.getD j default) ∧
  (m.1 = 0 → C.length = B.length) ∧
  (m.1 ≠ 0 → C.length = B.length + 2 ∧ C.getD B.length default = (m.2.1, d.1) ∧
    C.getD (B.length + 1) default = (m.2.2, d.2))

private theorem advance_iff {D : List ℕ} {B C : Board} {d : Domino} {m : Move} :
    advance D B C d m ↔ (∀ i ≤ B.length, i ∈ D) ∧ C = B ++ extra d m := by
  constructor
  · rintro ⟨⟨hd, h⟩, hz, hs⟩
    refine ⟨hd, ?_⟩
    have len : C.length = (B ++ extra d m).length := by
      by_cases hm : m.1 = 0
      · simpa [extra, hm] using hz hm
      · simpa [extra, hm] using (hs hm).1
    refine List.ext_getElem len fun j hj hj' => ?_
    rw [← List.getD_eq_getElem _ default hj]
    by_cases hjb : j < B.length
    · rw [List.getElem_append_left hjb, h j hjb, List.getD_eq_getElem _ _ hjb]
    rw [List.getElem_append_right (by omega)]
    have hm : m.1 ≠ 0 := fun hm => by have := hz hm; omega
    obtain ⟨hl, h₁, h₂⟩ := hs hm
    rcases show j = B.length ∨ j = B.length + 1 by omega with rfl | rfl
    · rw [h₁]; simp [extra, hm]
    · rw [h₂]; simp [extra, hm]
  · rintro ⟨hd, rfl⟩
    refine ⟨⟨hd, fun j hj => ?_⟩, fun hm => by simp [extra, hm], fun hm => ?_⟩
    · dsimp only
      rw [List.getD_eq_getElem _ _ (show j < (B ++ extra d m).length by simp; omega),
        List.getElem_append_left hj, List.getD_eq_getElem _ _ hj]
    · simp [extra, hm, List.getD]

private def board (T : Trace) (k : ℕ) := T.2.getD k []

private def play (D : List ℕ) (τ : List Domino) (T : Trace) : Prop :=
  T.1.length = τ.length ∧ (board T 0).length = 0 ∧
  Every D (4 * τ.length) fun k => k < τ.length →
    let m := T.1.getD k default
    let d := τ.getD k default
    legal D (2 * τ.length) (board T k) d m ∧ advance D (board T k) (board T (k + 1)) d m

private theorem play_sound {D : List ℕ} {τ : List Domino} {T : Trace} (h : play D τ T) :
    ∃ pl, IsKTiling τ pl ∧ (board T τ.length).map (cell (2 * τ.length)) =
      placedCells τ pl τ.length := by
  let r := 2 * τ.length
  let pl := T.1.map (move r)
  have hl : pl.length = τ.length := (List.length_map _).trans h.1
  have step (k : ℕ) (hk : k < τ.length) := h.2.2.2 k (by omega) hk
  have hm (k : ℕ) : pl.getD k none = move r (T.1.getD k default) :=
    List.getD_map T.1 default (move r)
  have aux (k : ℕ) (hk : k ≤ τ.length) :
      (board T k).map (cell r) = placedCells τ pl k ∧
      ∀ c ∈ placedCells τ pl k, inside (2 * k) c.1 := by
    induction k with
    | zero => simp [List.eq_nil_of_length_eq_zero h.2.1, placedCells]
    | succ k ih =>
      obtain ⟨he, hb⟩ := ih (by omega)
      obtain ⟨hu, hv⟩ := step k hk
      rw [(advance_iff.mp hv).2, List.map_append, he, placed_succ hl hk, hm]
      by_cases hz : (T.1.getD k default).1 = 0
      · simp only [extra, move, hz, ↓reduceIte, put, List.map_nil, List.append_nil, true_and]
        intro c hc
        have := hb c hc
        unfold inside at *; omega
      have hp := hu.2 hz
      unfold can at hp
      rw [he] at hp
      obtain ⟨ha, hb'⟩ := place_inside hb hp
      simp only [extra, move, hz, ↓reduceIte, put, List.map_cons, List.map_nil, cell,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, true_and]
      rintro c (hc | rfl | rfl)
      · have := hb c hc; unfold inside at *; omega
      · rwa [Nat.mul_succ]
      · rwa [Nat.mul_succ]
  refine ⟨pl, ⟨hl, fun k hk => ?_⟩, (aux _ le_rfl).1⟩
  obtain ⟨he, hb⟩ := aux k hk.le
  have hu := (step k hk).1
  rw [hm, ← he]
  by_cases hz : (T.1.getD k default).1 = 0
  · simp only [move, hz, ↓reduceIte, reduceCtorEq, false_implies, implies_true, true_and]
    intro _ u v hp
    rw [← he] at hb
    obtain ⟨ha, hb'⟩ := place_inside hb hp
    have haux {w : Point} (hw : inside (2 * k + 2) w) : inside r w := by
      dsimp [r, inside] at *; omega
    have mem {w : Point} (hw : inside r w) : (code r w).1 ∈ D ∧ (code r w).2 ∈ D := by
      have := code_le hw
      exact ⟨h.2.2.1 _ (by unfold r at *; omega), h.2.2.1 _ (by unfold r at *; omega)⟩
    have a := mem (haux ha)
    have b := mem (haux hb')
    apply hu.1 hz _ a.1 _ a.2 _ b.1 _ b.2
    change can r (board T k) (τ.getD k default) (code r u) (code r v)
    unfold can
    rwa [pos_code (haux ha), pos_code (haux hb')]
  · simp only [move, hz, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_implies, and_true]
    rintro u v heq
    cases heq
    exact hu.2 hz

/-! ### The score as a sum over ordered pairs -/

open Classical in
private noncomputable def pairs (B : List PlacedCell) : Finset Pair :=
  (Finset.univ.filter fun p : Fin B.length × Fin B.length =>
    (regionGraph B).Reachable p.1 p.2).image fun p => (p.1.val, p.2.val)

private theorem mem_pairs {B : List PlacedCell} {p : Pair} :
    p ∈ pairs B ↔ ∃ (i : p.1 < B.length) (j : p.2 < B.length),
      (regionGraph B).Reachable ⟨p.1, i⟩ ⟨p.2, j⟩ := by
  classical
  rw [pairs, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, h, rfl⟩
    exact ⟨i.isLt, j.isLt, (Finset.mem_filter.mp h).2⟩
  · rintro ⟨i, j, h⟩
    exact ⟨(⟨_, i⟩, ⟨_, j⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

private def value (r : ℕ) (B : List PlacedCell) (p : Pair) : ℕ :=
  (B.getD p.2 (cell r default)).2.2

private theorem score_eq (r : ℕ) (B : List PlacedCell) :
    score B = ∑ p ∈ pairs B, value r B p := by
  classical
  let G := regionGraph B
  let f := fun i : Fin B.length => ∑ j : Fin B.length,
    if G.Reachable i j then (B.get j).2.2 else 0
  have aux : ∑ p ∈ pairs B, value r B p = ∑ i, f i := by
    rw [pairs, Finset.sum_image, Finset.sum_filter, Fintype.sum_prod_type]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [value]
      rw [List.getD_eq_getElem _ _ j.isLt]
      rfl
    · intro a _ b _ h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  rw [aux, ← Finset.sum_fiberwise Finset.univ G.connectedComponentMk f, score]
  refine Finset.sum_congr rfl fun C _ => ?_
  have card : C.supp.ncard = (Finset.univ.filter fun i => G.connectedComponentMk i = C).card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext i
    simp [SimpleGraph.ConnectedComponent.mem_supp_iff, G]
  rw [card, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he := (Finset.mem_filter.mp hi).2
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, ← he,
    ← SimpleGraph.ConnectedComponent.eq, G, eq_comm (a := (regionGraph B).connectedComponentMk j)]

private def edge (r : ℕ) (B : List PlacedCell) (i j : ℕ) : Prop :=
  let u := B.getD i (cell r default)
  let v := B.getD j (cell r default)
  boardGraph.Adj u.1 v.1 ∧ u.2.1 = v.2.1

private theorem edge_iff {r : ℕ} {B : List PlacedCell} {i j : Fin B.length} :
    edge r B i.val j.val ↔ (regionGraph B).Adj i j := by
  simp only [edge, List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt,
    regionGraph, SimpleGraph.inf_adj, SimpleGraph.comap_adj, SimpleGraph.fromRel_adj,
    List.get_eq_getElem]
  exact ⟨fun h => ⟨h.1, fun e => h.1.ne (by rw [e]), .inl h.2⟩,
    fun h => ⟨h.1, h.2.2.elim id Eq.symm⟩⟩

private def ranked (r : ℕ) (B : List PlacedCell) (L : List Row) : Prop :=
  ∀ a ∈ L, a.1.1 < B.length ∧ a.1.2 < B.length ∧ (a.1.1 = a.1.2 ∨
    ∃ b ∈ L, b.1.2 = a.1.2 ∧ b.2 < a.2 ∧ edge r B a.1.1 b.1.1)

private theorem ranked_sound {r : ℕ} {B : List PlacedCell} {L : List Row} (h : ranked r B L)
    (a : Row) (ha : a ∈ L) : a.1 ∈ pairs B := by
  induction e : a.2 using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    obtain ⟨hi, hj, he⟩ := h _ ha
    refine mem_pairs.mpr ⟨hi, hj, ?_⟩
    rcases he with he | ⟨b, hb, he, hd, hadj⟩
    · exact (Fin.ext he : (⟨_, hi⟩ : Fin B.length) = ⟨_, hj⟩) ▸ SimpleGraph.Reachable.rfl
    obtain ⟨hu, hv, hr⟩ := mem_pairs.mp (ih b.2 (hd.trans_eq e) b hb rfl)
    have hab : (regionGraph B).Adj ⟨_, hi⟩ ⟨_, hu⟩ := (edge_iff (r := r)).mp hadj
    rw [← (Fin.ext he : (⟨_, hv⟩ : Fin B.length) = ⟨_, hj⟩)]
    exact hab.reachable.trans hr

private def tally (D : List ℕ) (r : ℕ) (B : List PlacedCell) (C : Claims) : Prop :=
  ranked r B C.1 ∧ (C.1.map Prod.fst).Nodup ∧
  C.2 = (C.1.map Prod.fst).map (value r B) ∧ ∀ k ≤ C.1.length, k ∈ D

private theorem tally_sound {D : List ℕ} {r : ℕ} {B : List PlacedCell} {C : Claims}
    (h : tally D r B C) : C.2.sum ≤ score B := by
  rw [h.2.2.1, ← List.sum_toFinset _ h.2.1, score_eq r]
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact ranked_sound h.1 _ ha

open Classical in
private noncomputable def rank (B : List PlacedCell) (p : Pair) : ℕ :=
  if h : p.1 < B.length ∧ p.2 < B.length then
    (regionGraph B).dist ⟨_, h.1⟩ ⟨_, h.2⟩ else 0

private noncomputable def claims (r : ℕ) (B : List PlacedCell) : Claims :=
  ((pairs B).toList.map fun p => (p, rank B p), (pairs B).toList.map (value r B))

private theorem pairs_card (B : List PlacedCell) : (pairs B).card ≤ B.length * B.length := by
  classical
  exact Finset.card_image_le.trans (Finset.card_filter_le _ _ |>.trans (by simp))

private theorem tally_complete {D : List ℕ} {r : ℕ} {B : List PlacedCell}
    (hd : ∀ k ≤ B.length * B.length, k ∈ D) :
    tally D r B (claims r B) ∧ (claims r B).2.sum = score B := by
  classical
  have he : ((claims r B).1.map Prod.fst) = (pairs B).toList := by
    simp [claims, Function.comp_def]
  refine ⟨⟨?_, he.symm ▸ (pairs B).nodup_toList, by rw [he]; rfl, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi, hj, hr⟩ := mem_pairs.mp (Finset.mem_toList.mp hp)
    refine ⟨hi, hj, or_iff_not_imp_left.mpr fun hn => ?_⟩
    have step {i j : Fin B.length} (h : (regionGraph B).Reachable i j) (hne : i.val ≠ j.val) :
        ∃ k, (regionGraph B).Adj i k ∧ (regionGraph B).Reachable k j ∧
          (regionGraph B).dist k j < (regionGraph B).dist i j := by
      obtain ⟨w, -, hw⟩ := h.exists_path_of_dist
      cases w with
      | nil => exact (hne rfl).elim
      | @cons _ k _ h w =>
        rw [← hw, SimpleGraph.Walk.length_cons]
        exact ⟨k, h, w.reachable, Nat.lt_succ_of_le (SimpleGraph.dist_le w)⟩
    obtain ⟨k, h, hr', hlt⟩ := step hr hn
    let q := (k.val, p.2)
    have hq : q ∈ pairs B := mem_pairs.mpr ⟨k.isLt, hj, hr'⟩
    refine ⟨(q, rank B q), List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩, rfl,
      ?_, (edge_iff (i := ⟨_, hi⟩) (j := k)).mpr h⟩
    dsimp only [rank, q]
    rw [dite_eq_left ⟨k.isLt, hj⟩, dite_eq_left ⟨hi, hj⟩]
    exact hlt
  · intro k hk
    simp only [claims, List.length_map, Finset.length_toList] at hk
    exact hd k (hk.trans (pairs_card B))
  · rw [score_eq r]
    simp only [claims, ← List.sum_toFinset _ (pairs B).nodup_toList, Finset.toList_toFinset]

private def check (i : KingdominoInstance) (c : Cert) : Prop :=
  let r := 2 * i.1.length
  play c.1 i.1 c.2.1 ∧
    tally c.1 r ((board c.2.1 i.1.length).map (cell r)) c.2.2 ∧ i.2 ≤ c.2.2.2.sum

private theorem sound {i : KingdominoInstance} {c : Cert} (h : check i c) :
    KingdominoFeasible i := by
  obtain ⟨pl, hp, he⟩ := play_sound h.1
  exact ⟨pl, hp, he ▸ (h.2.2.trans (tally_sound h.2.1))⟩

/-! ### Polynomial-time tests -/

private theorem tally_iff (D : List ℕ) (r : ℕ) (B : List PlacedCell) (C : Claims) :
    tally D r B C ↔ ranked r B C.1 ∧ C.2.length = C.1.length ∧
      Every D C.1.length fun i =>
        C.2.getD i 0 = value r B (C.1.getD i default).1 ∧
        Every D C.1.length fun j => (C.1.getD i default).1 = (C.1.getD j default).1 → i = j := by
  unfold tally
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hn, he, hd⟩
    refine ⟨by simp [he], hd, fun i hi => ?_⟩
    dsimp only
    rw [he, List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
      List.getElem_map, List.getElem_map]
    refine ⟨rfl, hd, fun j hj => ?_⟩
    dsimp only
    rw [List.getD_eq_getElem _ _ hj]
    intro h
    have h' := List.nodup_iff_injective_get.mp hn
    exact congrArg Fin.val (@h' ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
      (by simpa [List.get_eq_getElem] using h))
  · rintro ⟨hl, hd, h⟩
    refine ⟨List.nodup_iff_injective_get.mpr ?_, ?_, hd⟩
    · intro i j he
      have hi : i.val < C.1.length := by simpa using i.isLt
      have hj : j.val < C.1.length := by simpa using j.isLt
      apply Fin.ext
      apply (h i hi).2.2 j hj
      simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      simpa only [List.get_eq_getElem, List.getElem_map] using he
    · refine List.ext_getElem (by simp [hl]) fun i hi _ => ?_
      rw [hl] at hi
      simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (show i < C.2.length by
        omega), List.getElem_map] using (h i hi).1

section

variable {Γ : Type} [BitstringEncoding Γ] {u v : Γ → Pair} {r : Γ → ℕ}
  {D : Γ → List ℕ} {B C : Γ → Board} {d : Γ → Domino} {m : Γ → Move}

private theorem testPair (hu : Readable u) (hv : Readable v) : Test fun x => u x = v x := by
  simp only [Prod.ext_iff]
  exact (Test.eq hu.fst hv.fst).and (Test.eq hu.snd hv.snd)

private theorem testCell {a b : Γ → Cell} (ha : Readable a) (hb : Readable b) :
    Test fun x => a x = b x := by
  simp only [Prod.ext_iff]
  exact ((Test.eq ha.fst.fst hb.fst.fst).and (Test.eq ha.fst.snd hb.fst.snd)).and
    ((Test.eq ha.snd.fst hb.snd.fst).and (Test.eq ha.snd.snd hb.snd.snd))

private theorem testAdj (r : Γ → ℕ) (hu : Readable u) (hv : Readable v) :
    Test fun x => boardGraph.Adj (pos (r x) (u x)) (pos (r x) (v x)) := by
  have aux (r : ℕ) (u v : Pair) : boardGraph.Adj (pos r u) (pos r v) ↔
      ((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∧ u.2 = v.2) ∨
      ((u.2 + 1 = v.2 ∨ v.2 + 1 = u.2) ∧ u.1 = v.1) := by
    simp only [boardGraph, SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj,
      Order.covBy_iff_add_one_eq, pos]
    omega
  simp only [aux]
  exact (((Test.eq (hu.fst.add (.const 1)) hv.fst).or
    (Test.eq (hv.fst.add (.const 1)) hu.fst)).and (Test.eq hu.snd hv.snd)).or
    (((Test.eq (hu.snd.add (.const 1)) hv.snd).or
      (Test.eq (hv.snd.add (.const 1)) hu.snd)).and (Test.eq hu.fst hv.fst))

private theorem testPos (r : Γ → ℕ) (hu : Readable u) (hv : Readable v) :
    Test fun x => pos (r x) (u x) = pos (r x) (v x) := by
  simpa [pos, Prod.ext_iff] using testPair hu hv

private theorem tower_eq (r : ℕ) : tower = pos r (r, r) := by simp [tower, pos]

private theorem testTouch {a : Γ → ℕ} (hr : Readable r) (hb : Readable B) (hu : Readable u)
    (ha : Readable a) :
    Test fun x => Touches ((B x).map (cell (r x))) (pos (r x) (u x)) (a x) := by
  have aux (r : ℕ) (B : Board) (u : Pair) (a : ℕ) :
      Touches (B.map (cell r)) (pos r u) a ↔ boardGraph.Adj (pos r u) (pos r (r, r)) ∨
        ∃ c ∈ B, boardGraph.Adj (pos r u) (pos r c.1) ∧ c.2.1 = a := by
    rw [Touches, tower_eq r]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨c, hc, h⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      exact ⟨w, hw, h⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨_, List.mem_map_of_mem (f := cell r) hc, h⟩
  simp only [aux]
  have c : Readable (fun z : Γ × Cell => z.2) := Readable.input.snd
  exact (testAdj r hu (hr.pair hr)).or (Test.ex hb
    ((testAdj (fun z => r z.1) hu.lift c.fst).and (Test.eq c.snd.fst ha.lift)))

private theorem testCan (hr : Readable r) (hb : Readable B) (hd : Readable d)
    (hu : Readable u) (hv : Readable v) : Test fun x => can (r x) (B x) (d x) (u x) (v x) := by
  simp only [can, CanPlace, List.forall_mem_map, ne_eq]
  have c : Readable (fun z : Γ × Cell => z.2) := Readable.input.snd
  have ht := hr.pair hr
  refine (testAdj r hu hv).and (Test.and ?_ (Test.and ?_ (Test.and (Test.all hb ?_) ?_)))
  · simpa [pos, tower] using (testPos r hu ht).not
  · simpa [pos, tower] using (testPos r hv ht).not
  · exact (testPos (fun z => r z.1) c.fst hu.lift).not.and
      (testPos (fun z => r z.1) c.fst hv.lift).not
  · exact (testTouch hr hb hu hd.fst.fst).or (testTouch hr hb hv hd.snd.fst)

private theorem testLegal (hD : Readable D) (hr : Readable r) (hb : Readable B)
    (hd : Readable d) (hm : Readable m) : Test fun x => legal (D x) (r x) (B x) (d x) (m x) := by
  have hz := Test.eq hm.fst (.const 0)
  unfold legal
  refine Test.and (hz.imp (Test.all hD (Test.all hD.lift (Test.all hD.lift.lift
    (Test.all hD.lift.lift.lift ?_))))) (hz.not.imp (testCan hr hb hd hm.snd.fst hm.snd.snd))
  have p := Readable.input (Γ := (((Γ × ℕ) × ℕ) × ℕ) × ℕ)
  exact (testCan hr.lift.lift.lift.lift hb.lift.lift.lift.lift hd.lift.lift.lift.lift
    (p.fst.fst.fst.snd.pair p.fst.fst.snd) (p.fst.snd.pair p.snd)).not

private theorem testAdvance (hD : Readable D) (hb : Readable B) (hc : Readable C)
    (hd : Readable d) (hm : Readable m) : Test fun x => advance (D x) (B x) (C x) (d x) (m x) := by
  have hz := Test.eq hm.fst (.const 0)
  have j : Readable (fun z : Γ × ℕ => z.2) := Readable.input.snd
  exact (Test.every hD hb.len (testCell (hc.lift.get j default) (hb.lift.get j default))).and
    ((hz.imp (Test.eq hc.len hb.len)).and (hz.not.imp ((Test.eq hc.len (hb.len.add (.const 2))).and
      ((testCell (hc.get hb.len default) (hm.snd.fst.pair hd.fst)).and
        (testCell (hc.get (hb.len.add (.const 1)) default) (hm.snd.snd.pair hd.snd))))))

private theorem testPlay {τ : Γ → List Domino} {T : Γ → Trace} (hD : Readable D)
    (ht : Readable τ) (hT : Readable T) : Test fun x => play (D x) (τ x) (T x) := by
  have k : Readable (fun z : Γ × ℕ => z.2) := Readable.input.snd
  have h2 : Readable (fun x => 2 * (τ x).length) := by simpa [two_mul] using ht.len.add ht.len
  have h4 : Readable (fun x => 4 * (τ x).length) := by
    simpa only [← Nat.add_mul] using h2.add h2
  have m := hT.fst.lift.get k default
  have d := ht.lift.get k default
  have b := hT.snd.lift.get k []
  have c := hT.snd.lift.get (k.add (.const 1)) []
  unfold play board
  exact (Test.eq hT.fst.len ht.len).and ((Test.eq (hT.snd.get (.const 0) []).len (.const 0)).and
    (Test.every hD h4 ((Test.lt k ht.len.lift).imp ((testLegal hD.lift h2.lift b d m).and
      (testAdvance hD.lift b c d m)))))

private theorem testRanked {L : Γ → List Row} (r : Γ → ℕ) (hb : Readable B)
    (hl : Readable L) : Test fun x => ranked (r x) ((B x).map (cell (r x))) (L x) := by
  have a : Readable (fun z : Γ × Row => z.2) := Readable.input.snd
  have b : Readable (fun z : (Γ × Row) × Row => z.2) := Readable.input.snd
  have u := hb.lift.lift.get (a.fst.fst.lift (β := Row)) default
  have v := hb.lift.lift.get b.fst.fst default
  simp only [ranked, edge, List.length_map, List.getD_map]
  refine Test.all hl ((Test.lt a.fst.fst hb.len.lift).and ((Test.lt a.fst.snd hb.len.lift).and
    ((Test.eq a.fst.fst a.fst.snd).or (Test.ex hl.lift ?_))))
  exact (Test.eq b.fst.snd a.fst.snd.lift).and ((Test.lt b.snd a.snd.lift).and
    ((testAdj (fun z : (Γ × Row) × Row => r z.1.1) u.fst v.fst).and
      (Test.eq u.snd.fst v.snd.fst)))

private theorem testTally {A : Γ → Claims} (hD : Readable D) (r : Γ → ℕ) (hb : Readable B)
    (hc : Readable A) : Test fun x => tally (D x) (r x) ((B x).map (cell (r x))) (A x) := by
  have i : Readable (fun z : Γ × ℕ => z.2) := Readable.input.snd
  have j : Readable (fun z : (Γ × ℕ) × ℕ => z.2) := Readable.input.snd
  have a := hc.fst.lift.get i default
  have b := hc.fst.lift.lift.get j default
  simp only [tally_iff, value, List.getD_map]
  refine (testRanked r hb hc.fst).and ((Test.eq hc.snd.len hc.fst.len).and
    (Test.every hD hc.fst.len ?_))
  exact (Test.eq (hc.snd.lift.get i 0) (hb.lift.get a.fst.snd default).snd.snd).and
    (Test.every hD.lift hc.fst.len.lift ((testPair a.fst.lift b.fst).imp (Test.eq i.lift j)))

end

private theorem testCheck : Test fun z : KingdominoInstance × Cert => check z.1 z.2 := by
  have h := Readable.input (Γ := KingdominoInstance × Cert)
  have ht := h.snd.snd.fst
  have hc := h.snd.snd.snd
  exact (testPlay h.snd.fst h.fst.fst ht).and ((testTally h.snd.fst (fun z => 2 * z.1.1.length)
    (ht.snd.get h.fst.fst.len []) hc).and (Test.le h.fst.snd hc.snd.sum))

/-! ### Building a certificate -/

private def encCell (r : ℕ) (c : PlacedCell) : Cell := (code r c.1, c.2)

private def encMove (r : ℕ) : Placement → Move
  | none => default
  | some (u, v) => (1, code r u, code r v)

private def traceOf (τ : List Domino) (pl : List Placement) : Trace :=
  let r := 2 * τ.length
  (pl.map (encMove r), List.ofFn fun k : Fin (τ.length + 1) =>
    (placedCells τ pl k).map (encCell r))

private theorem board_trace {τ : List Domino} {pl : List Placement} {k : ℕ} (hk : k ≤ τ.length) :
    board (traceOf τ pl) k = (placedCells τ pl k).map (encCell (2 * τ.length)) := by
  unfold board traceOf
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]

private def bounded (N : ℕ) (c : Pair) := c.1.size ≤ N + 1 ∧ c.2.size ≤ N + 1

private def fits (N : ℕ) (τ : List Domino) :=
  τ.length ≤ N ∧ ∀ d ∈ τ, bounded N d.1 ∧ bounded N d.2

private theorem fits_decode {x : Bits} {i : KingdominoInstance} (h : bitDecode x = some i) :
    fits x.length i.1 := by
  have num {s : Bits} {n : ℕ} (hn : bitDecode s = some n) : n.size ≤ s.length + 1 := by
    have he := Cslib.Complexity.FramedCNF.length_normalizeNat_le s
    rwa [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hn] at he
  have pair {s : Bits} {p : Pair} (hp : bitDecode s = some p) : bounded s.length p := by
    obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts hp
    have := num hu
    have := num hv
    simp only [bounded, List.length_append, length_delimit]; omega
  let f := fun d : Domino => max (max d.1.1.size d.1.2.size) (max d.2.1.size d.2.2.size) - 1
  have hf (s : Bits) (d : Domino) (hd : bitDecode s = some d) : f d ≤ s.length := by
    obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts hd
    have h₁ := pair hu
    have h₂ := pair hv
    simp only [bounded, f, List.length_append, length_delimit] at *; omega
  refine ⟨decoded_fst_list_length_le h, fun d hd => ?_⟩
  have := (List.le_sum_of_mem (List.mem_map_of_mem (f := f) hd)).trans
    (sum_le_of_decode f hf (decode_pair_fields h).1)
  have := length_frames x
  unfold bounded; dsimp only [f] at *; omega

section

variable {N k : ℕ} {τ : List Domino} {pl : List Placement}

private theorem prefix_bounds (hf : fits N τ) (hp : IsKTiling τ pl) (hk : k ≤ τ.length) :
    (placedCells τ pl k).length ≤ 2 * k ∧
    ∀ c ∈ placedCells τ pl k, inside (2 * k) c.1 ∧ bounded N c.2 := by
  induction k with
  | zero => simp [placedCells]
  | succ k ih =>
    obtain ⟨hl, hb⟩ := ih (by omega)
    have hd := hf.2 _ (List.getElem_mem (l := τ) hk)
    rw [placed_succ hp.1 hk, List.getD_eq_getElem _ _ hk, Nat.mul_succ]
    constructor
    · rw [List.length_append]
      cases pl.getD k none with
      | none => simp [put]; omega
      | some p => simp [put]; omega
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨h, h'⟩ := hb c hc
      exact ⟨by unfold inside at h ⊢; omega, h'⟩
    cases hm : pl.getD k none with
    | none => rw [hm] at hc; simp [put] at hc
    | some p =>
      have ht := (hp.2 k hk).1 p.1 p.2 hm
      obtain ⟨hu, hv⟩ := place_inside (fun c h => (hb c h).1) ht
      simp only [hm, put, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨hu, hd.1⟩
      · exact ⟨hv, hd.2⟩

private theorem move_bounds (hf : fits N τ) (hp : IsKTiling τ pl) (hk : k < τ.length)
    {u v : Point} (he : pl.getD k none = some (u, v)) :
    inside (2 * τ.length) u ∧ inside (2 * τ.length) v := by
  have hb := (prefix_bounds hf hp hk.le).2
  have := place_inside (fun c h => (hb c h).1) ((hp.2 k hk).1 u v he)
  unfold inside at *; omega

private theorem decode_trace (hf : fits N τ) (hp : IsKTiling τ pl) (hk : k ≤ τ.length) :
    (board (traceOf τ pl) k).map (cell (2 * τ.length)) = placedCells τ pl k := by
  rw [board_trace hk, List.map_map]
  refine (List.map_congr_left (g := id) fun c hc => ?_).trans (List.map_id _)
  have hw := ((prefix_bounds hf hp hk).2 c hc).1
  have h : inside (2 * τ.length) c.1 := by unfold inside at *; omega
  simp only [Function.comp_apply, cell, encCell, pos_code h, Prod.mk.eta, id]

private theorem play_complete {D : List ℕ} (hf : fits N τ) (hp : IsKTiling τ pl)
    (hd : ∀ i ≤ 4 * τ.length, i ∈ D) : play D τ (traceOf τ pl) := by
  refine ⟨(List.length_map _).trans hp.1, ?_, hd, fun k _ hk => ?_⟩
  · rw [board_trace (Nat.zero_le _)]
    simp [placedCells]
  dsimp only
  have hm : (traceOf τ pl).1.getD k default = encMove (2 * τ.length) (pl.getD k none) :=
    List.getD_map pl none _
  rw [hm, advance_iff]
  refine ⟨?_, ?_, ?_⟩
  · unfold legal can
    rw [decode_trace hf hp hk.le]
    cases he : pl.getD k none with
    | none => exact ⟨fun _ _ _ _ _ _ _ _ _ => (hp.2 k hk).2 he _ _, fun h => (h rfl).elim⟩
    | some p =>
      obtain ⟨hu, hv⟩ := move_bounds hf hp hk (u := p.1) (v := p.2) he
      refine ⟨fun h => (one_ne_zero h).elim, fun _ => ?_⟩
      simp only [encMove, pos_code hu, pos_code hv]
      exact (hp.2 k hk).1 _ _ he
  · rw [board_trace hk.le, List.length_map]
    intro i hi
    have := (prefix_bounds hf hp hk.le).1
    exact hd i (by omega)
  · rw [board_trace hk, board_trace hk.le, placed_succ hp.1 hk, List.map_append]
    cases pl.getD k none <;> rfl

end

private def limit {R : Type} [Semiring R] (n : R) := 4 * n + (2 * n) * (2 * n)

private noncomputable def cert (N : ℕ) (τ : List Domino) (pl : List Placement) : Cert :=
  (List.range (limit N + 1), traceOf τ pl, claims (2 * τ.length) (placedCells τ pl τ.length))

private theorem complete {N : ℕ} {i : KingdominoInstance} {pl : List Placement}
    (hf : fits N i.1) (hp : IsKTiling i.1 pl) (hs : i.2 ≤ score (placedCells i.1 pl i.1.length)) :
    check i (cert N i.1 pl) := by
  have ht := hf.1
  have hb := (prefix_bounds hf hp le_rfl).1.trans (Nat.mul_le_mul_left 2 ht)
  have hl := Nat.mul_le_mul hb hb
  have hd (k : ℕ) (hk : k ≤ limit N) : k ∈ List.range (limit N + 1) :=
    List.mem_range.mpr (by omega)
  obtain ⟨hc, he⟩ := tally_complete (r := 2 * i.1.length) (B := placedCells i.1 pl i.1.length)
    (fun k hk => hd k (by unfold limit; omega))
  unfold check cert
  dsimp only
  rw [decode_trace hf hp le_rfl, he]
  exact ⟨play_complete hf hp (fun k hk => hd k (by unfold limit; omega)), hc, hs⟩

/-! ### Size of the certificate -/

-- Only indices in the common loop domain can reach `limit n`. All other fields fit
-- in `4 * n + 1` bits: in particular crowns and colours need not be small in value.
private def width {R : Type} [Semiring R] (n : R) := 4 * n + 1
private def pairWidth {R : Type} [Semiring R] (n : R) := pairSize (width n) (width n)
private def doubleWidth {R : Type} [Semiring R] (n : R) := pairSize (pairWidth n) (pairWidth n)
private def traceSize {R : Type} [Semiring R] (n : R) :=
  pairSize (listSize n (pairSize (width n) (doubleWidth n)))
    (listSize (n + 1) (listSize (2 * n) (doubleWidth n)))
private def claimsSize {R : Type} [Semiring R] (n : R) :=
  pairSize (listSize ((2 * n) * (2 * n)) (pairSize (pairWidth n) (width n)))
    (listSize ((2 * n) * (2 * n)) (width n))
private def certSize {R : Type} [Semiring R] (n : R) :=
  pairSize (listSize (limit n + 1) (limit n)) (pairSize (traceSize n) (claimsSize n))

private theorem field_size {k n : ℕ} (hk : k ≤ 4 * n + 1) : (bitEncode k).length ≤ width n := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hk

private theorem code_size {n r : ℕ} {u : Point} (hr : r ≤ 2 * n) (hu : inside r u) :
    (bitEncode (code r u)).length ≤ pairWidth n := by
  obtain ⟨h₁, h₂⟩ := code_le hu
  have h : r + r ≤ 4 * n + 1 := by omega
  exact pair_bound (field_size (h₁.trans h)) (field_size (h₂.trans h))

private theorem trace_size {N : ℕ} {τ : List Domino} {pl : List Placement}
    (hf : fits N τ) (hp : IsKTiling τ pl) : (bitEncode (traceOf τ pl)).length ≤ traceSize N := by
  have hr := Nat.mul_le_mul_left 2 hf.1
  refine pair_bound (list_bound ?_ ?_) (list_bound ?_ ?_)
  · rw [List.length_map, hp.1]; exact hf.1
  · intro m hm
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hm
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hp'
    have h : pl.getD k none = p := (List.getD_eq_getElem _ _ hk).trans he
    rw [hp.1] at hk
    cases p with
    | none =>
      have hz : (bitEncode (0 : ℕ)).length ≤ width N := field_size (by omega)
      exact pair_bound hz (pair_bound (pair_bound hz hz) (pair_bound hz hz))
    | some p =>
      obtain ⟨hu, hv⟩ := move_bounds hf hp hk (u := p.1) (v := p.2) h
      exact pair_bound (field_size (k := 1) (by omega))
        (pair_bound (code_size hr hu) (code_size hr hv))
  · rw [List.length_ofFn]; exact Nat.succ_le_succ hf.1
  · intro B hB
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hB
    obtain ⟨hl, hb⟩ := prefix_bounds hf hp (show k.val ≤ τ.length from Nat.le_of_lt_succ k.isLt)
    refine list_bound (by rw [List.length_map]; omega) ?_
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hi, h₁, h₂⟩ := hb a ha
    refine pair_bound (code_size hr (u := a.1) (by unfold inside at *; omega))
      (pair_bound (a := a.2.1) (b := a.2.2) ?_ ?_)
    all_goals rw [BinaryNatEncoding.length_bitEncode, width]; omega

private theorem claims_size {N r : ℕ} {B : List PlacedCell} (hl : B.length ≤ 2 * N)
    (hb : ∀ c ∈ B, bounded N c.2) : (bitEncode (claims r B)).length ≤ claimsSize N := by
  have hlen : (pairs B).toList.length ≤ (2 * N) * (2 * N) := by
    rw [Finset.length_toList]
    exact (pairs_card B).trans (Nat.mul_le_mul hl hl)
  refine pair_bound (list_bound (by rwa [List.length_map]) ?_)
    (list_bound (by rwa [List.length_map]) ?_)
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi, hj, hr⟩ := mem_pairs.mp (Finset.mem_toList.mp hp)
    obtain ⟨w, hw, he⟩ := hr.exists_path_of_dist
    have hdist : rank B p < B.length := by
      rw [rank, dite_eq_left ⟨hi, hj⟩, ← he]
      simpa using hw.length_lt
    exact pair_bound (pair_bound (field_size (by omega)) (field_size (by omega)))
      (field_size (by omega))
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, hj, _⟩ := mem_pairs.mp (Finset.mem_toList.mp hp)
    rw [value, List.getD_eq_getElem _ _ hj, BinaryNatEncoding.length_bitEncode, width]
    have := (hb _ (List.getElem_mem hj)).2
    omega

private theorem cert_size {N : ℕ} {τ : List Domino} {pl : List Placement}
    (hf : fits N τ) (hp : IsKTiling τ pl) : (bitEncode (cert N τ pl)).length ≤ certSize N := by
  obtain ⟨hl, hb⟩ := prefix_bounds hf hp le_rfl
  refine pair_bound ?_ (pair_bound (trace_size hf hp) (claims_size
    (hl.trans (Nat.mul_le_mul_left 2 hf.1)) fun c hc => (hb c hc).2))
  refine list_bound (by rw [List.length_range]) fun k hk => ?_
  rw [BinaryNatEncoding.length_bitEncode]
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_of_lt_succ (List.mem_range.mp hk))

/-! ### Raw bit strings -/

/-- **KINGDOMINO (K-TILING) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kingdomino_mem_NP : kingdominoDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have h₂ := polyDecodable_prod hn hn
  have h₄ := polyDecodable_prod h₂ h₂
  have hi : PolyDecodable KingdominoInstance := polyDecodable_prod (polyDecodable_list h₄) hn
  have ht : PolyDecodable Trace := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod hn h₄)) (polyDecodable_list (polyDecodable_list h₄))
  have ha : PolyDecodable Claims := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod h₂ hn)) (polyDecodable_list hn)
  have hc : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list hn) (polyDecodable_prod ht ha)
  obtain ⟨V, hV, hv⟩ := Test.verifier (R := check) testCheck hi hc
  refine ⟨certSize Polynomial.X, V, hV, fun x => ?_⟩
  constructor
  · intro hy
    cases hx : bitDecode (α := KingdominoInstance) x with
    | none => simp [kingdominoDec, hx] at hy
    | some i =>
      simp only [kingdominoDec, hx, decide_eq_true_eq] at hy
      obtain ⟨-, pl, hp, hs⟩ := hy
      have hf := fits_decode hx
      refine ⟨bitEncode (cert x.length i.1 pl), ?_, (hv _ _).mpr
        ⟨i, _, hx, bitDecode_bitEncode _, complete hf hp hs⟩⟩
      simpa [certSize, limit, traceSize, claimsSize, doubleWidth, pairWidth, width, pairSize,
        listSize] using cert_size hf hp
  · rintro ⟨w, -, hw⟩
    obtain ⟨i, c, hx, -, hc⟩ := (hv x w).mp hw
    simpa [kingdominoDec, hx, WellFormed] using sound hc

end MetaMathlibExt.Complexity.NPComplete.Kingdomino
