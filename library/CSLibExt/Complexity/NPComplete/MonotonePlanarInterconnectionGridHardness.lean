/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGridDefs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsExactCoverBy3SetsMemNP
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Internal.Raw
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Arith.Tuple
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hardness of horizontally monotone grid interconnection

There is a polynomial-time map from SAT inputs to grid instances encoded as bit strings
that preserves the decision on every input. The reduction factors through exact cover by
triples and a packing problem with polynomially bounded integer weights.

* In the layout `grid n ws ps`, suppose every item has weight at most `n`. Given a valid
  routing, `slots_of_grid` assigns distinct center-column slots below `n` to the item tracks.
  Disjoint rightward tracks preserve their vertical order on common columns, so the tracks
  of each bundle lie on the same side of each separator pin. Conversely, if the pins are
  distinct and below `n`, and the bundles occupy disjoint blocks of consecutive slots below
  `n` that avoid the pins, `grid_of_slots` constructs a valid routing.
* For a well-formed exact cover instance `(q, rows)` with `q ≤ rows.length`, `buildGrid_iff`
  shows that the grid admits a valid routing exactly when an exact cover exists. Each row
  consists of three distinct elements below `3 * q`. There is one bin per row and one per
  element. In an exact packing, the second digit of a row bin forces three non-fillers.
  The low digit counts real items plus three times the number of fillers, so the bin holds
  three real items or three copies and one filler. The first three power sums identify
  the triple of values. An element bin has low digit zero and cannot contain a real item.
* `poly_convertBits` constructs the terminal list using unary loop bounds, with the binary
  input values capped before expansion. `correct` handles all bit strings, including failures
  of decoding and of the well-formedness check.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGrid

open StatMech.Lattice PlanarInterconnectionGrid

private abbrev Point := Site 2
private abbrev Route := (hypercubicLattice 2).Walk

private theorem point_ext {a b : Point} (hx : a 0 = b 0) (hy : a 1 = b 1) : a = b := by
  funext i
  fin_cases i
  · exact hx
  · exact hy

private theorem step {a b : Point} (w : Route a b) {k : ℕ} (hk : k < w.length) :
    (w.getVert k 0 - w.getVert (k + 1) 0).natAbs +
      (w.getVert k 1 - w.getVert (k + 1) 1).natAbs = 1 := by
  simpa only [hypercubicLattice_adj, Fin.sum_univ_two] using w.adj_getVert_succ hk

private theorem forward {a b : Point} {w : Route a b} (hm : IsHorizontallyMonotone w)
    (hab : a 0 ≤ b 0) : Monotone (fun k => w.getVert k 0) := by
  rcases hm with h | h
  · exact h
  intro i j _
  change w.getVert i 0 ≤ w.getVert j 0
  have hi : w.getVert i 0 ≤ a 0 := by simpa using h (Nat.zero_le i)
  apply hi.trans (hab.trans _)
  rcases le_total j w.length with hj | hj
  · simpa using h hj
  · rw [w.getVert_of_length_le hj]

-- Discrete intermediate values along either coordinate.
private theorem hit {a b : Point} (w : Route a b) (d : Fin 2) {l r : ℕ} {z : ℤ}
    (hlr : l ≤ r) (hr : r ≤ w.length) (hl : w.getVert l d ≤ z) (hu : z ≤ w.getVert r d) :
    ∃ k, l ≤ k ∧ k ≤ r ∧ w.getVert k d = z := by
  induction r, hlr using Nat.le_induction with
  | base => exact ⟨l, le_rfl, le_rfl, by omega⟩
  | succ r h ih =>
    by_cases hz : z ≤ w.getVert r d
    · obtain ⟨k, h₁, h₂, h₃⟩ := ih (by omega) hz
      exact ⟨k, h₁, by omega, h₃⟩
    have hs := step w (show r < w.length by omega)
    exact ⟨r + 1, by omega, le_rfl, by fin_cases d <;> simp at * <;> omega⟩

private theorem crosses {a b : Point} (w : Route a b) (d : Fin 2) {z : ℤ}
    (ha : a d ≤ z) (hb : z ≤ b d) : ∃ k, k ≤ w.length ∧ w.getVert k d = z := by
  obtain ⟨k, _, hk, he⟩ := hit w d (Nat.zero_le w.length) le_rfl
    (by simpa using ha : w.getVert 0 d ≤ z) (by simpa using hb)
  exact ⟨k, hk, he⟩

-- Trace the two walks back from a common column. Undo a vertical step if possible,
-- and otherwise undo two horizontal steps. Only an intersection could reverse the order.
private theorem order {a b c d : Point} (w : Route a b) (v : Route c d)
    (hw : Monotone (fun k => w.getVert k 0)) (hv : Monotone (fun k => v.getVert k 0))
    (hd : w.support.Disjoint v.support) {i j : ℕ} (hij : w.getVert i 0 = v.getVert j 0)
    (hlt : w.getVert i 1 < v.getVert j 1) {u z : ℕ} (hi : i ≤ u) (hj : j ≤ z)
    (hu : u ≤ w.length) (hz : z ≤ v.length) (he : w.getVert u 0 = v.getVert z 0) :
    w.getVert u 1 < v.getVert z 1 := by
  have hne : w.getVert u 1 ≠ v.getVert z 1 := fun h =>
    hd (w.getVert_mem_support u) ((point_ext he h).symm ▸ v.getVert_mem_support z)
  by_cases h₁ : i < u ∧ w.getVert (u - 1) 0 = w.getVert u 0
  · have ih := order w v hw hv hd hij hlt (show i ≤ u - 1 by omega) hj (by omega) hz
      (h₁.2.trans he)
    have hs := step w (show u - 1 < w.length by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at hs
    omega
  by_cases h₂ : j < z ∧ v.getVert (z - 1) 0 = v.getVert z 0
  · have ih := order w v hw hv hd hij hlt hi (show j ≤ z - 1 by omega) hu (by omega)
      (he.trans h₂.2.symm)
    have hs := step v (show z - 1 < v.length by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z)] at hs
    omega
  have hprev : ∀ {p q : Point} (r : Route p q) (m : Monotone (fun k => r.getVert k 0))
      {k l : ℕ}, l ≤ k → k ≤ r.length → ¬(l < k ∧ r.getVert (k - 1) 0 = r.getVert k 0) →
      (k = l ∧ r.getVert k 0 = r.getVert l 0) ∨
        (l < k ∧ r.getVert l 0 < r.getVert k 0 ∧
          r.getVert (k - 1) 0 + 1 = r.getVert k 0 ∧ r.getVert (k - 1) 1 = r.getVert k 1) := by
    intro p q r m k l hl hk h
    rcases hl.eq_or_lt with rfl | hlt'
    · exact Or.inl ⟨rfl, rfl⟩
    have h₃ := m (show l ≤ k - 1 by omega)
    have h₄ := m (show k - 1 ≤ k by omega)
    have hs := step r (show k - 1 < r.length by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hs
    exact Or.inr (by dsimp at h₃ h₄; omega)
  rcases hprev w hw hi hu h₁ with ⟨rfl, _⟩ | ⟨hi', hx, hx', hy⟩ <;>
    rcases hprev v hv hj hz h₂ with ⟨rfl, _⟩ | ⟨hj', hx₂, hx₂', hy₂⟩
  · exact hlt
  · omega
  · omega
  rw [← hy, ← hy₂]
  exact order w v hw hv hd hij hlt (by omega) (by omega) (by omega) (by omega) (by omega)
termination_by u + z
decreasing_by all_goals omega

-- A walk moving only to the right or vertically can be shortened to a path in the same region.
private def Link (S : Point → Prop) (a b : Point) : Prop :=
  ∃ w : Route a b, w.support.Pairwise (fun u v => u 0 ≤ v 0) ∧ ∀ z ∈ w.support, S z

private theorem Link.path {S : Point → Prop} {a b : Point} (h : Link S a b) :
    ∃ w : Route a b, w.IsPath ∧ IsHorizontallyMonotone w ∧ ∀ z ∈ w.support, S z := by
  classical
  obtain ⟨v, hv, hs⟩ := h
  refine ⟨v.bypass, v.bypass_isPath, Or.inl ?_,
    fun z hz => hs z (v.support_bypass_subset_support hz)⟩
  have hm := hv.sublist v.support_bypass_sublist_support
  generalize v.bypass = w at *
  intro i j hij
  change w.getVert i 0 ≤ w.getVert j 0
  have aux : ∀ k, w.getVert k = w.support[min k w.length]'(by simp) := by
    intro k
    rcases le_total k w.length with hk | hk
    · simpa [min_eq_left hk] using w.getVert_eq_support_getElem hk
    · simp [min_eq_right hk, w.getVert_of_length_le hk, ← w.getVert_eq_support_getElem]
  rw [aux, aux]
  rcases (min_le_min_right w.length hij).eq_or_lt with he | hl
  · exact le_of_eq (congrArg (fun k : Fin w.support.length => w.support.get k 0)
      (show (⟨min i w.length, by simp⟩ : Fin w.support.length) =
        ⟨min j w.length, by simp⟩ from Fin.ext he))
  · exact List.pairwise_iff_getElem.mp hm _ _ _ _ hl

private theorem Link.trans {S : Point → Prop} {a b c : Point} (h : Link S a b) (g : Link S b c) :
    Link S a c := by
  obtain ⟨w, hw, hs⟩ := h
  obtain ⟨v, hv, ht⟩ := g
  refine ⟨w.append v, ?_, ?_⟩ <;> rw [SimpleGraph.Walk.support_append]
  · apply List.pairwise_append.mpr
    refine ⟨hw, hv.sublist (List.tail_sublist _), ?_⟩
    intro u hu z hz
    have ub : u 0 ≤ b 0 := by
      obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu
      rcases hi.eq_or_lt with rfl | hl
      · simp
      have h := List.pairwise_iff_getElem.mp hw i w.length (by simp; omega) (by simp) hl
      simpa only [← w.getVert_eq_support_getElem hi, ← w.getVert_eq_support_getElem le_rfl,
        SimpleGraph.Walk.getVert_length] using h
    apply ub.trans
    cases v with
    | nil => simp at hz
    | cons e v => exact (List.pairwise_cons.mp hv).1 _ hz
  · intro z hz
    exact (List.mem_append.mp hz).elim (hs z) (fun h => ht z (List.mem_of_mem_tail h))

private theorem linkStep {S : Point → Prop} {a b : Point} (ha : S a) (hb : S b)
    (h : a 0 ≤ b 0) (he : (a 0 - b 0).natAbs + (a 1 - b 1).natAbs = 1) : Link S a b := by
  have adj : (hypercubicLattice 2).Adj a b := by
    simpa only [hypercubicLattice_adj, Fin.sum_univ_two] using he
  exact ⟨.cons adj .nil, by simp [h], by simp [ha, hb]⟩

private abbrev xy (x y : ℕ) : Point := ![(x : ℤ), (y : ℤ)]

private theorem vertical {S : Point → Prop} {x a b : ℕ}
    (hs : ∀ y, min a b ≤ y → y ≤ max a b → S (xy x y)) : Link S (xy x a) (xy x b) := by
  have ha := hs a (min_le_left ..) (le_max_left ..)
  rcases lt_trichotomy a b with h | rfl | h
  · have hb := hs (a + 1) (by omega) (by omega)
    exact (linkStep ha hb le_rfl (by simp [xy])).trans
      (vertical (a := a + 1) (b := b) fun y hy hz => hs y (by omega) (by omega))
  · exact ⟨.nil, by simp, by simpa using ha⟩
  · have hb := hs (a - 1) (by omega) (by omega)
    exact (linkStep ha hb le_rfl (by simp [xy]; omega)).trans
      (vertical (a := a - 1) (b := b) fun y hy hz => hs y (by omega) (by omega))
termination_by (a - b) + (b - a)
decreasing_by all_goals omega

private theorem sweep {S : Point → Prop} {l r : ℕ} (h : l ≤ r) (f : ℕ → ℕ)
    (hs : ∀ x, l ≤ x → x ≤ r → ∀ y, min (f x) (f (x + 1)) ≤ y →
      y ≤ max (f x) (f (x + 1)) → S (xy x y)) : Link S (xy l (f l)) (xy r (f (r + 1))) := by
  induction r, h using Nat.le_induction with
  | base => exact vertical (hs _ le_rfl le_rfl)
  | succ r h ih =>
    have h₁ := hs r h (by omega) _ (min_le_right ..) (le_max_right ..)
    have h₂ := hs (r + 1) (by omega) le_rfl _ (min_le_left ..) (le_max_left ..)
    exact ((ih (fun x hx hy => hs x hx (by omega))).trans
      (linkStep h₁ h₂ (by simp [xy]) (by simp [xy]))).trans
        (vertical (hs _ (by omega) le_rfl))

-- Near an event, raise each row by the same amount. A higher row rises earlier and
-- descends later. This keeps even the vertical parts of different tracks disjoint.
private def event (n i : ℕ) := i * (2 * n + 4)

private def rise (n m : ℕ) (s : ℕ → ℕ) (r x : ℕ) : ℕ :=
  (Finset.range (2 * m + 2)).sup fun i =>
    if event n i ≤ x + r + 1 ∧ x ≤ event n i + r + 1 then s i else 0

private theorem rise_le {n m : ℕ} {s : ℕ → ℕ} (hs : ∀ i, s i ≤ n) (r x : ℕ) :
    rise n m s r x ≤ n := by
  apply Finset.sup_le
  intro i _
  split
  · exact hs _
  · exact Nat.zero_le _

private theorem rise_mono {n m : ℕ} (s : ℕ → ℕ) {r t x y : ℕ} (hr : r < t)
    (hx : x ≤ y + 1) (hy : y ≤ x + 1) : rise n m s r x ≤ rise n m s t y := by
  unfold rise
  refine Finset.sup_le fun i hi => le_trans ?_ (Finset.le_sup (f := _) hi)
  split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | omega

private theorem event_gap {n i j : ℕ} (h : i < j) : event n i + 2 * n + 4 ≤ event n j := by
  unfold event
  have hh := Nat.mul_le_mul_right (2 * n + 4) h
  rw [Nat.succ_mul] at hh
  omega

private theorem rise_event {n m r i x : ℕ} (s : ℕ → ℕ) (hr : r < n) (hi : i < 2 * m + 2)
    (hx : event n i ≤ x) (hy : x ≤ event n i + 1) : rise n m s r x = s i := by
  unfold rise
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    split
    · rcases lt_trichotomy i j with h | rfl | h
      · have := event_gap (n := n) h
        omega
      · exact le_rfl
      · have := event_gap (n := n) h
        omega
    · exact Nat.zero_le _
  · refine le_trans ?_ (Finset.le_sup (f := _) (Finset.mem_range.mpr hi))
    rw [ite_eq_left (by omega)]

private def level (n m : ℕ) (s : ℕ → ℕ) (r x : ℕ) := r + 2 + rise n m s r x

private def band (n m : ℕ) (s : ℕ → ℕ) (r : ℕ) (z : Point) : Prop :=
  ∃ x y : ℕ, z = xy x y ∧ min (level n m s r x) (level n m s r (x + 1)) ≤ y ∧
    y ≤ max (level n m s r x) (level n m s r (x + 1))

private theorem band_order {n m r t : ℕ} {s : ℕ → ℕ} {z : Point} (hr : r < t)
    (h : band n m s r z) (g : band n m s t z) : False := by
  obtain ⟨x, y, rfl, _, h₁⟩ := h
  obtain ⟨u, v, he, h₂, _⟩ := g
  have hu := congrFun he 0
  have hv := congrFun he 1
  simp only [xy, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at hu hv
  subst u v
  have aux : ∀ a b, a ≤ b + 1 → b ≤ a + 1 → level n m s r a < level n m s t b := by
    intro a b ha hb
    exact Nat.add_lt_add_of_lt_of_le (by omega) (rise_mono s hr ha hb)
  exact (not_lt_of_ge (h₂.trans h₁)) (max_lt (lt_min (aux _ _ (by omega) (by omega))
    (aux _ _ (by omega) (by omega))) (lt_min (aux _ _ (by omega) (by omega))
      (aux _ _ (by omega) (by omega))))

private inductive Demand
  | item (i t : ℕ)
  | pin (j : ℕ)
  | floor (x : ℕ)
  | roof (x : ℕ)

private abbrev Pair := EncodedPoint × EncodedPoint
private def point (x y : ℕ) : EncodedPoint := ((x, 0), (y, 0))
private def center (n m : ℕ) := event n (m + 1)
private def ceiling (n m x : ℕ) := if x = center n m then n + 2 else 2 * n + 2

private def ends (n m : ℕ) : Demand → Pair
  | .item i t => (point (event n (i + 1)) (n + t + 2), point (event n (m + i + 2)) (n + t + 2))
  | .pin j => (point 0 (j + 2), point (center n m) (j + 2))
  | .floor x => (point x 0, point x 1)
  | .roof x => (point x (ceiling n m x), point x (2 * n + 3))

private def demands (n : ℕ) (ws ps : List ℕ) : List Demand :=
  (ws.zipIdx.flatMap fun p => (List.range p.1).map (Demand.item p.2)) ++
  (ps.map Demand.pin ++ ((List.range (center n ws.length + 1)).map Demand.floor ++
    (List.range (center n ws.length + 1)).map Demand.roof))

private def grid (n : ℕ) (ws ps : List ℕ) : PlanarInterconnectionGridInstance :=
  (demands n ws ps).map (ends n ws.length)

@[simp] private theorem site_point (x y : ℕ) : toSite (point x y) = xy x y := by
  simp [toSite, point, xy]

private theorem mem_item {n i t : ℕ} {ws ps : List ℕ} : .item i t ∈ demands n ws ps ↔
    ∃ h : i < ws.length, t < ws[i] := by
  simp [demands, List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]

private theorem demands_nodup (n : ℕ) (ws ps : List ℕ) (hp : ps.Nodup) :
    (demands n ws ps).Nodup := by
  have h : ws.zipIdx.Pairwise (fun a b => a.2 ≠ b.2) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp [hij.ne]
  have ht : (ws.zipIdx.flatMap fun p => (List.range p.1).map (Demand.item p.2)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun x _ => List.nodup_range.map (by intro a b; simp), ?_⟩
    apply h.imp
    intro x y hne
    simp [Function.onFun, List.disjoint_iff_ne, hne]
  simp only [demands, List.nodup_append, ht, hp.map (show Function.Injective Demand.pin by
    intro a b; simp),
    List.nodup_range.map (show Function.Injective Demand.floor by intro a b; simp),
    List.nodup_range.map (show Function.Injective Demand.roof by intro a b; simp)]
  simp
  grind

private def Valid (g : PlanarInterconnectionGridInstance) :=
  WellFormed g ∧ MonotonePlanarInterconnectionGridFeasible g

private abbrev A (p : Pair) := toSite p.1
private abbrev B (p : Pair) := toSite p.2

private theorem valid_of_link {α : Type} {l : List α} {e : α → Pair} (hl : l.Nodup)
    (S : α → Point → Prop) (hne : ∀ i ∈ l, A (e i) ≠ B (e i))
    (hs : ∀ i ∈ l, Link (S i) (A (e i)) (B (e i)))
    (hd : ∀ i ∈ l, ∀ j ∈ l, ∀ z, S i z → S j z → i = j) : Valid (l.map e) := by
  have ha (i) (h : i ∈ l) : S i (A (e i)) ∧ S i (B (e i)) := by
    obtain ⟨w, _, hw⟩ := hs i h
    exact ⟨hw _ w.start_mem_support, hw _ w.end_mem_support⟩
  constructor
  · rw [WellFormed, List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun i hi => by simpa [Function.comp, A, B] using hne i hi, ?_⟩
    apply List.pairwise_iff_get.mpr
    intro i j hij
    have aux := hd _ (l.get_mem i) _ (l.get_mem j)
    have hi := ha _ (l.get_mem i)
    have hj := ha _ (l.get_mem j)
    intro z hz hz'
    apply hij.ne
    apply hl.get_inj_iff.mp
    apply aux z
    · rcases List.mem_cons.mp hz with rfl | h
      · exact hi.1
      · rw [List.mem_singleton.mp h]; exact hi.2
    · rcases List.mem_cons.mp hz' with rfl | h
      · exact hj.1
      · rw [List.mem_singleton.mp h]; exact hj.2
  · let idx (i : Fin (l.map e).length) : Fin l.length := ⟨i, by simpa using i.isLt⟩
    have he (i) : (l.map e).get i = e (l.get (idx i)) := by simp [idx]
    have hw (i : Fin (l.map e).length) : ∃ w : Route (A ((l.map e).get i)) (B ((l.map e).get i)),
        w.IsPath ∧ IsHorizontallyMonotone w ∧ ∀ z ∈ w.support, S (l.get (idx i)) z := by
      rw [he]
      exact (hs _ (l.get_mem _)).path
    choose w hw using hw
    refine ⟨w, fun i => ⟨(hw i).1, (hw i).2.1⟩, ?_⟩
    intro i j hij z hz hz'
    have hij' := hd _ (l.get_mem _) _ (l.get_mem _) z ((hw i).2.2 _ hz) ((hw j).2.2 _ hz')
    have heq := congrArg Fin.val (hl.get_inj_iff.mp hij')
    exact hij (Fin.ext heq)

private theorem get_routes {α : Type} {l : List α} {e : α → Pair} (h : Valid (l.map e)) :
    ∃ w : ∀ i, i ∈ l → Route (A (e i)) (B (e i)),
      (∀ i hi, IsHorizontallyMonotone (w i hi)) ∧
      ∀ i hi j hj, i ≠ j → (w i hi).support.Disjoint (w j hj).support := by
  obtain ⟨v, hv, hd⟩ := h.2
  have hidx (i : α) (hi : i ∈ l) : ∃ k : Fin (l.map e).length,
      (l.map e).get k = e i ∧ l[k.val]? = some i := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
    exact ⟨⟨k, by simpa using hk⟩, by simp, List.getElem?_eq_getElem hk⟩
  choose k hk using hidx
  have aux (i : α) (hi : i ∈ l) : ∃ w : Route (A (e i)) (B (e i)),
      IsHorizontallyMonotone w ∧ w.support = (v (k i hi)).support := by
    have eq := (hk i hi).1
    generalize e i = p at eq ⊢
    subst p
    exact ⟨v (k i hi), (hv _).2, rfl⟩
  choose w hw using aux
  refine ⟨w, fun i hi => (hw i hi).1, fun i hi j hj hne => ?_⟩
  rw [(hw i hi).2, (hw j hj).2]
  apply hd
  intro he
  have hh := (hk i hi).2
  rw [he, (hk j hj).2] at hh
  exact hne (Option.some.inj hh.symm)

private def offset (m n : ℕ) (b : ℕ → ℕ) (k : ℕ) :=
  if k = 0 ∨ k = m + 1 then 0 else n - b (if k ≤ m then k - 1 else k - (m + 2))

private def zone (n m : ℕ) (b : ℕ → ℕ) : Demand → Point → Prop
  | .item i t => band n m (offset m n b) (b i + t)
  | .pin j => band n m (offset m n b) j
  | .floor x => fun z => z 0 = x ∧ z 1 ≤ 1
  | .roof x => fun z => z 0 = x ∧ ceiling n m x ≤ z 1

private theorem band_clear {n m r : ℕ} {b : ℕ → ℕ} {z : Point} (hr : r < n)
    (h : band n m (offset m n b) r z) (x : ℕ) (hx : z 0 = x) :
    1 < z 1 ∧ z 1 < ceiling n m x := by
  obtain ⟨u, y, rfl, hlo, hhi⟩ := h
  have hu : u = x := by simpa [xy] using hx
  subst u
  change 1 < (y : ℤ) ∧ (y : ℤ) < ↑(ceiling n m x)
  have hs : ∀ i, offset m n b i ≤ n := by intro i; unfold offset; split <;> omega
  unfold level at hlo hhi
  have h₁ := rise_le (m := m) hs r x
  have h₂ := rise_le (m := m) hs r (x + 1)
  unfold ceiling
  split
  · subst x
    unfold center at hhi
    rw [rise_event _ hr (show m + 1 < 2 * m + 2 by omega) le_rfl (by omega),
      rise_event _ hr (show m + 1 < 2 * m + 2 by omega) (by omega) le_rfl] at hhi
    simp [offset] at hhi
    omega
  · omega

private theorem track {n m r a b : ℕ} {s : ℕ → ℕ} (hr : r < n)
    (hab : a < b) (hb : b < 2 * m + 2) :
    Link (band n m s r) (xy (event n a) (r + 2 + s a)) (xy (event n b) (r + 2 + s b)) := by
  have h := sweep (S := band n m s r) (show event n a ≤ event n b by
    have := event_gap (n := n) hab; omega) (level n m s r)
    (fun x _ _ y h₁ h₂ => ⟨x, y, rfl, h₁, h₂⟩)
  unfold level at h
  rw [rise_event _ hr (show a < 2 * m + 2 by omega) le_rfl (by omega),
    rise_event _ hr hb (by omega) le_rfl] at h
  exact h

private def Starts (ws : List ℕ) (i t : ℕ) := ∃ h : i < ws.length, t < ws[i]

private theorem grid_of_slots {n : ℕ} {ws ps : List ℕ} (hp : ps.Nodup)
    (hpn : ∀ j ∈ ps, j < n) (b : ℕ → ℕ)
    (hb : ∀ i t, Starts ws i t → b i + t < n)
    (havoid : ∀ i t, Starts ws i t → b i + t ∉ ps)
    (hinj : ∀ i t, Starts ws i t → ∀ j u, Starts ws j u → b i + t = b j + u → i = j) :
    Valid (grid n ws ps) := by
  let m := ws.length
  have hm : m = ws.length := rfl
  have hor (i : ℕ) := event_gap (n := n) (show i + 1 < m + i + 2 by omega)
  have hc := event_gap (n := n) (Nat.zero_lt_succ m)
  refine valid_of_link (demands_nodup n ws ps hp) (zone n m b) ?_ ?_ ?_
  · intro i _
    cases i with
    | item i t =>
      intro he
      have := congrFun he 0
      simp [A, B, ends, xy, ← hm] at this
      specialize hor i
      omega
    | pin j =>
      intro he
      have hpos : 0 < center n ws.length := by
        change 0 < event n m.succ
        omega
      exact hpos.ne (by simpa only [A, B, ends, site_point, xy, Matrix.cons_val_zero,
        Nat.cast_inj] using congrFun he 0)
    | floor x => intro he; simpa [A, B, ends, xy] using congrFun he 1
    | roof x =>
      intro he
      have := congrFun he 1
      simp [A, B, ends, xy, ceiling] at this
      split at this <;> omega
  · intro i hi
    cases i with
    | item i t =>
      have hh := hb _ _ (mem_item.mp hi)
      obtain ⟨hi, _⟩ := mem_item.mp hi
      have h := track (m := m) (s := offset m n b) hh (show i + 1 < m + i + 2 by omega) (by omega)
      have h₁ : offset m n b (i + 1) = n - b i := by
        simp [offset, show i ≠ m by omega, show i + 1 ≤ m by omega]
      have h₂ : offset m n b (m + i + 2) = n - b i := by
        simp [offset, show m + i + 2 ≠ m + 1 by omega, show ¬m + i + 2 ≤ m by omega,
          show m + i + 2 - (m + 2) = i by omega]
      rw [h₁, h₂, show b i + t + 2 + (n - b i) = n + t + 2 by omega] at h
      simpa only [zone, ends, A, B, site_point, ← hm] using h
    | pin j =>
      have hj : j ∈ ps := by simpa [demands] using hi
      have h := track (m := m) (s := offset m n b) (hpn j hj) (Nat.zero_lt_succ m) (by omega)
      simpa [zone, ends, A, B, offset, center, event, ← hm] using h
    | floor x =>
      simp only [A, B, ends, site_point, zone]
      apply vertical
      intro y _ hy
      simp [xy]; omega
    | roof x =>
      simp only [A, B, ends, site_point, zone, ← hm]
      apply vertical
      intro y hy _
      simp [xy, ceiling] at *
      split_ifs at * <;> omega
  · intro i hi j hj z h g
    cases i <;> cases j <;> simp only [zone] at h g
    all_goals
      try first
        | exact congrArg Demand.floor (by omega)
        | exact congrArg Demand.roof (by omega)
    all_goals
      try have ht := hb _ _ (mem_item.mp hi)
    all_goals
      try have hu := hb _ _ (mem_item.mp hj)
    all_goals
      try have ht := hpn _ (by simpa [demands] using hi)
    all_goals
      try have hu := hpn _ (by simpa [demands] using hj)
    all_goals
      try first
        | have := band_clear ht h _ g.1; omega
        | have := band_clear hu g _ h.1; omega
        | simp only [ceiling] at h g; split_ifs at * <;> omega
    all_goals
      have he := le_antisymm (le_of_not_gt (fun he => band_order he g h))
        (le_of_not_gt (fun he => band_order he h g))
    · rename_i a t c u
      have hac := hinj _ _ (mem_item.mp hi) _ _ (mem_item.mp hj) he
      subst c
      exact congrArg (Demand.item a) (Nat.add_left_cancel he)
    · exact (havoid _ _ (mem_item.mp hi) (he.symm ▸ (by simpa [demands] using hj))).elim
    · exact (havoid _ _ (mem_item.mp hj) (he ▸ (by simpa [demands] using hi))).elim
    · exact congrArg Demand.pin he

private theorem wall {a b : Point} {w : Route a b} (hm : IsHorizontallyMonotone w)
    (ha : a 0 = b 0) {z : Point} (hx : z 0 = a 0) (hy : a 1 ≤ z 1) (hz : z 1 ≤ b 1) :
    z ∈ w.support := by
  obtain ⟨i, hi, he⟩ := crosses w 1 hy hz
  have h := forward hm ha.le
  have h₁ : a 0 ≤ w.getVert i 0 := by simpa using h (Nat.zero_le i)
  have h₂ : w.getVert i 0 ≤ b 0 := by simpa using h hi
  rw [← point_ext (show w.getVert i 0 = z 0 by omega) he]
  exact w.getVert_mem_support i

private theorem confined {a b : Point} (w : Route a b) (hm : Monotone (fun k => w.getVert k 0))
    {n m : ℕ} (ha : 0 ≤ a 0) (hy : 2 ≤ a 1) (hz : a 1 ≤ 2 * (n : ℤ) + 1)
    (hf : ∀ z ∈ w.support, ∀ x : ℕ, x ≤ center n m → z 0 = x → z 1 ≠ 1 ∧
      ¬(ceiling n m x ≤ z 1 ∧ z 1 ≤ 2 * (n : ℤ) + 3)) {k : ℕ}
    (hk : k ≤ w.length) (he : w.getVert k 0 = center n m) :
    2 ≤ w.getVert k 1 ∧ w.getVert k 1 < (n : ℤ) + 2 := by
  have aux (i : ℕ) (hi : i ≤ k) : 2 ≤ w.getVert i 1 ∧ w.getVert i 1 ≤ 2 * (n : ℤ) + 1 := by
    induction i with
    | zero => simpa using And.intro hy hz
    | succ i ih =>
      specialize ih (by omega)
      have hs := step w (show i < w.length by omega)
      have hl : a 0 ≤ w.getVert (i + 1) 0 := by simpa using hm (Nat.zero_le (i + 1))
      have hu : w.getVert (i + 1) 0 ≤ w.getVert k 0 := hm hi
      have h := hf _ (w.getVert_mem_support (i + 1)) (w.getVert (i + 1) 0).toNat
        (by omega) (by omega)
      unfold ceiling at h
      split at h <;> omega
  have hh := aux k le_rfl
  have h := hf _ (w.getVert_mem_support k) _ le_rfl he
  simp only [ceiling, ↓reduceIte] at h
  omega

-- Each track gets a distinct row in the center column. At the start of a bundle
-- the pin path is either below all its consecutive terminals or above all of them.
private theorem slots_of_grid {n : ℕ} {ws ps : List ℕ} (hw : ∀ a ∈ ws, a ≤ n)
    (h : Valid (grid n ws ps)) :
    ∃ f : ℕ → ℕ → ℕ, (∀ i t, Starts ws i t → f i t < n) ∧
      (∀ i t, Starts ws i t → ∀ j u, Starts ws j u → f i t = f j u → i = j ∧ t = u) ∧
      ∀ i, ∀ j ∈ ps, (∀ t, Starts ws i t → f i t < j) ∨ (∀ t, Starts ws i t → j < f i t) := by
  obtain ⟨v, hv, hd⟩ := get_routes h
  let m := ws.length
  let C := center n m
  let w (i t) (hi : Starts ws i t) := v (.item i t) (mem_item.mpr hi)
  have hstart (i t) (hi : Starts ws i t) : (w i t hi).getVert 0 =
      xy (event n (i + 1)) (n + t + 2) := by rw [SimpleGraph.Walk.getVert_zero]; simp [A, ends]
  have hbound (i t) (hi : Starts ws i t) : event n (i + 1) ≤ C ∧ C ≤ event n (m + i + 2) := by
    obtain ⟨hi, _⟩ := hi
    have hm : m = ws.length := rfl
    have h₁ := event_gap (n := n) (show i + 1 < m + 1 by omega)
    have h₂ := event_gap (n := n) (show m + 1 < m + i + 2 by omega)
    unfold C center
    omega
  have mono (i t) (hi : Starts ws i t) : Monotone (fun k => (w i t hi).getVert k 0) := by
    apply forward (hv _ _)
    simpa [A, B, ends, xy, m] using (hbound i t hi).1.trans (hbound i t hi).2
  have mid (i t) (hi : Starts ws i t) : ∃ k, k ≤ (w i t hi).length ∧
      (w i t hi).getVert k 0 = C := by
    apply crosses
    · simpa [A, ends, xy] using (hbound i t hi).1
    · simpa [B, ends, xy, m] using (hbound i t hi).2
  choose! k hk using mid
  have bounds (i t) (hi : Starts ws i t) : 2 ≤ (w i t hi).getVert (k i t) 1 ∧
      (w i t hi).getVert (k i t) 1 < (n : ℤ) + 2 := by
    have ht : t < n := by
      obtain ⟨hi, ht⟩ := hi
      exact ht.trans_le (hw _ (List.getElem_mem hi))
    refine confined (w i t hi) (mono _ _ hi) (by simp [A, ends, xy])
      (by simp [A, ends, xy]; omega) (by simp [A, ends, xy]; omega) ?_ (hk i t hi).1 (hk i t hi).2
    intro z hz x hx he
    have hf : .floor x ∈ demands n ws ps := by simpa [demands] using hx
    have hr : .roof x ∈ demands n ws ps := by simpa [demands] using hx
    constructor
    · intro hy
      apply hd _ (mem_item.mpr hi) _ hf (by simp) hz
      have hh : z = B (ends n ws.length (.floor x)) := by
        apply point_ext <;> simp [B, ends, xy, he, hy]
      rw [hh]
      exact (v _ hf).end_mem_support
    · rintro ⟨hy, hz'⟩
      apply hd _ (mem_item.mpr hi) _ hr (by simp) hz
      apply wall (hv _ hr) <;> simp [A, B, ends, xy, he] <;> omega
  have rows (i t) (hi : Starts ws i t) : ∃ r : ℕ, r < n ∧
      (w i t hi).getVert (k i t) 1 = (r : ℤ) + 2 := by
    have := bounds i t hi
    exact ⟨((w i t hi).getVert (k i t) 1 - 2).toNat, by omega, by omega⟩
  choose! f hf using rows
  refine ⟨f, fun i t hi => (hf i t hi).1, ?_, ?_⟩
  · intro i t hi j u hj he
    by_contra hne
    have neq : Demand.item i t ≠ .item j u := by simpa using hne
    have hh := point_ext ((hk i t hi).2.trans (hk j u hj).2.symm)
      (show (w i t hi).getVert (k i t) 1 = (w j u hj).getVert (k j u) 1 by
        rw [(hf i t hi).2, (hf j u hj).2, he])
    apply hd _ (mem_item.mpr hi) _ (mem_item.mpr hj) neq ((w i t hi).getVert_mem_support (k i t))
    rw [hh]
    exact (w j u hj).getVert_mem_support _
  intro i j hj
  by_cases h : i < ws.length
  case neg => exact Or.inl fun t ht => (h ht.choose).elim
  have hp : .pin j ∈ demands n ws ps := by simpa [demands] using hj
  let p := v _ hp
  have pm : Monotone (fun k => p.getVert k 0) := forward (hv _ hp) (by simp [A, B, ends, xy])
  have pe : p.getVert p.length = xy C (j + 2) := by
    rw [SimpleGraph.Walk.getVert_length]; simp [B, ends, C, m]
  obtain ⟨a, ha, ax⟩ := crosses p 0 (z := (event n (i + 1) : ℤ)) (by simp [A, ends, xy]) (by
    have hh := event_gap (n := n) (show i + 1 < ws.length + 1 by omega)
    simp [B, ends, xy, center]; omega)
  have neq (t) (ht : Starts ws i t) : p.getVert a 1 ≠ (n : ℤ) + t + 2 := by
    intro he
    apply hd _ hp _ (mem_item.mpr ht) (by simp) (p.getVert_mem_support a)
    have hh : p.getVert a = (w i t ht).getVert 0 := by
      rw [hstart _ _ ht]
      exact point_ext ax (by simpa [xy] using he)
    rw [hh]
    exact (w i t ht).getVert_mem_support _
  by_cases lo : p.getVert a 1 < (n : ℤ) + 2
  · right
    intro t ht
    have hh := order p (w i t ht) pm (mono _ _ ht) (hd _ hp _ (mem_item.mpr ht) (by simp))
      (i := a) (j := 0) (by rw [hstart _ _ ht]; exact ax) (by rw [hstart _ _ ht]; simp [xy]; omega)
      ha (Nat.zero_le (k i t)) le_rfl (hk i t ht).1 (by rw [pe, (hk i t ht).2]; rfl)
    rw [pe, (hf i t ht).2] at hh
    simp [xy] at hh
    omega
  · left
    intro t ht
    have hi : (n : ℤ) + t + 2 < p.getVert a 1 := by
      by_contra! hle
      let u := (p.getVert a 1 - n - 2).toNat
      have hu : u ≤ t := by unfold u; omega
      obtain ⟨_, hh⟩ := ht
      have := neq u ⟨h, by omega⟩
      unfold u at this
      omega
    have hh := order (w i t ht) p (mono _ _ ht) pm (hd _ (mem_item.mpr ht) _ hp (by simp))
      (i := 0) (j := a) (by rw [hstart _ _ ht]; exact ax.symm)
      (by rw [hstart _ _ ht]; simpa [xy] using hi)
      (Nat.zero_le (k i t)) ha (hk i t ht).1 le_rfl (by rw [pe, (hk i t ht).2]; rfl)
    rw [pe, (hf i t ht).2] at hh
    simp [xy] at hh
    omega

-- A pin directly follows each bin. Its rank is the sum of the preceding widths,
-- counting both the tracks and the earlier pins.
private def pins (d : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs => (d + c) :: pins (d + c + 1) cs

private def height (cs : List ℕ) := cs.sum + cs.length

private theorem pins_bounds (cs : List ℕ) (d : ℕ) :
    (pins d cs).Nodup ∧ ∀ j ∈ pins d cs, d ≤ j ∧ j < d + height cs := by
  induction cs generalizing d with
  | nil => simp [pins]
  | cons c cs ih =>
    obtain ⟨hn, hb⟩ := ih (d + c + 1)
    rw [pins, List.nodup_cons]
    refine ⟨⟨fun h => by have := hb _ h; omega, hn⟩, ?_⟩
    intro j hj
    simp only [height, List.sum_cons, List.length_cons]
    rcases List.mem_cons.mp hj with rfl | h
    · omega
    · have := hb _ h
      unfold height at this
      omega

private def Packed {α : Type} (w : α → ℕ) (xs : List α) (cs : List ℕ) :=
  ∃ bags : List (List α), bags.flatten.Perm xs ∧ bags.map (fun l => (l.map w).sum) = cs

private def tally {α : Type} (w : α → ℕ) (l : List (α × List ℕ)) := (l.map (w ∘ Prod.fst)).sum

private theorem tally_eq {α : Type} {w : α → ℕ} {l : List (α × List ℕ)}
    (h : ∀ x ∈ l, x.2.length = w x.1) : tally w l = (l.flatMap Prod.snd).length := by
  rw [List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun x hx => (h x hx).symm)

private theorem unpack {α : Type} (w : α → ℕ) (l : List (α × List ℕ)) (cs : List ℕ) (d : ℕ)
    (hw : ∀ x ∈ l, x.2.length = w x.1 ∧ 0 < w x.1) (hn : (l.flatMap Prod.snd).Nodup)
    (hb : ∀ x ∈ l, ∀ r ∈ x.2, d ≤ r ∧ r < d + height cs)
    (hp : ∀ x ∈ l, ∀ j ∈ pins d cs, (∀ r ∈ x.2, r < j) ∨ (∀ r ∈ x.2, j < r)) :
    tally w l ≤ cs.sum ∧ (tally w l = cs.sum → Packed w (l.map Prod.fst) cs) := by
  induction cs generalizing d l with
  | nil =>
    have he : l = [] := by
      by_contra h
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
      have hpos : 0 < x.2.length := (hw x hx).1.symm ▸ (hw x hx).2
      have := hb _ hx _ (List.getElem_mem hpos)
      simp [height] at this
      omega
    subst l
    exact ⟨le_rfl, fun _ => ⟨[], .nil, rfl⟩⟩
  | cons c cs ih =>
    let p (x : α × List ℕ) := x.2.all (fun r => decide (r < d + c))
    let a := l.filter p
    let b := l.filter fun x => !p x
    have hperm : (a ++ b).Perm l := List.filter_append_perm p l
    have hsub : b.Sublist l := List.filter_sublist
    have hd := (hsub.flatMap Prod.snd).nodup hn
    have ht := ih b (d + c + 1) (fun x hx => hw _ (hsub.subset hx)) hd (by
      intro x hx r hr
      obtain ⟨hl, hn⟩ := List.mem_filter.mp hx
      have hhigh := (hb x hl r hr).2
      simp only [height, List.sum_cons, List.length_cons] at hhigh ⊢
      rcases hp x hl _ (List.mem_cons_self (a := d + c) (l := pins (d + c + 1) cs)) with h | h
      · have hall : p x = true := List.all_eq_true.mpr fun u hu => decide_eq_true (h u hu)
        simp [hall] at hn
      · have := h r hr
        omega) (fun x hx j hj => hp x (hsub.subset hx) j (List.mem_cons_of_mem _ hj))
    have ha : tally w a ≤ c := by
      have has : a.Sublist l := List.filter_sublist
      rw [tally_eq fun x hx => (hw x (has.subset hx)).1]
      have hs : a.flatMap Prod.snd ⊆ List.range' d c := by
        intro r hr
        obtain ⟨x, hx, hr⟩ := List.mem_flatMap.mp hr
        obtain ⟨hl, hh⟩ := List.mem_filter.mp hx
        have hlo := (hb _ hl _ hr).1
        have hhi : r < d + c := of_decide_eq_true (List.all_eq_true.mp hh r hr)
        exact List.mem_range'.mpr ⟨r - d, by omega, by omega⟩
      simpa using ((has.flatMap Prod.snd).nodup hn).length_le_of_subset hs
    have he : tally w a + tally w b = tally w l := by
      simpa only [tally, List.map_append, List.sum_append] using (hperm.map (w ∘ Prod.fst)).sum_eq
    have hle := ht.1
    rw [List.sum_cons]
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨bags, hbag, heq⟩ := ht.2 (by omega)
    refine ⟨a.map Prod.fst :: bags, ?_, ?_⟩
    · rw [List.flatten_cons]
      exact (hbag.append_left _).trans (by simpa using hperm.map Prod.fst)
    · rw [List.map_cons, heq, List.map_map]
      exact congrArg (· :: cs) (show tally w a = c by omega)

private theorem packed_of_grid {α : Type} (w : α → ℕ) (xs : List α) (cs : List ℕ)
    (hw : ∀ x ∈ xs, 0 < w x) (hs : (xs.map w).sum = cs.sum)
    (h : Valid (grid (height cs) (xs.map w) (pins 0 cs))) : Packed w xs cs := by
  have hbound (a) (ha : a ∈ xs.map w) : a ≤ height cs := by
    have := List.single_le_sum (fun x _ => Nat.zero_le x) _ ha
    unfold height
    omega
  obtain ⟨f, hf, hi, hp⟩ := slots_of_grid hbound h
  let l := List.ofFn fun i : Fin xs.length => (xs.get i, (List.range (w (xs.get i))).map (f i))
  have he : l.map Prod.fst = xs := by simp [l, Function.comp_def]
  have ha (i : Fin xs.length) (t : ℕ) (ht : t < w (xs.get i)) : Starts (xs.map w) i t := by
    exact ⟨by simp, by simpa using ht⟩
  have hw' : ∀ x ∈ l, x.2.length = w x.1 ∧ 0 < w x.1 := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨by simp, hw _ (xs.get_mem _)⟩
  have hn : (l.flatMap Prod.snd).Nodup := by
    rw [List.nodup_flatMap]
    constructor
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact List.nodup_range.map_on fun a ha' b hb' h =>
        (hi _ _ (ha i _ (List.mem_range.mp ha')) _ _ (ha i _ (List.mem_range.mp hb')) h).2
    apply List.pairwise_iff_getElem.mpr
    intro i j h₁ h₂ hij
    simp only [l, List.getElem_ofFn, Function.onFun]
    intro r hr hs
    obtain ⟨a, h₃, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, h₄, h₅⟩ := List.mem_map.mp hs
    exact hij.ne (hi _ _ (ha ⟨i, by simpa [l] using h₁⟩ a (List.mem_range.mp h₃))
      _ _ (ha ⟨j, by simpa [l] using h₂⟩ b (List.mem_range.mp h₄)) h₅.symm).1
  have hu := unpack w l cs 0 hw' hn (by
    intro x hx r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hr
    exact ⟨Nat.zero_le _, by simpa using hf _ _ (ha i a (List.mem_range.mp ha'))⟩) (by
    intro x hx j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rcases hp i j hj with ht | ht
    · left; intro r hr
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hr
      exact ht _ (ha i a (List.mem_range.mp ha'))
    · right; intro r hr
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hr
      exact ht _ (ha i a (List.mem_range.mp ha')))
  rw [he] at hu
  apply hu.2
  simpa only [tally, ← List.map_map, he] using (show ((l.map Prod.fst).map w).sum = cs.sum by
    rw [he, hs])

private def block {α : Type} (w : α → ℕ) (x : α × ℕ) := List.range' x.2 (w x.1)

private theorem fill {α : Type} (w : α → ℕ) (xs : List α) (d : ℕ) :
    ∃ l : List (α × ℕ), l.map Prod.fst = xs ∧
      l.flatMap (block w) = List.range' d (xs.map w).sum := by
  induction xs generalizing d with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a xs ih =>
    obtain ⟨l, he, h⟩ := ih (d + w a)
    refine ⟨(a,d) :: l, by simp [he], ?_⟩
    rw [List.flatMap_cons, h, List.map_cons, List.sum_cons, ← List.range'_append]
    simp [block]

private theorem arrange {α : Type} (w : α → ℕ) (bags : List (List α)) (d : ℕ) :
    let cs := bags.map fun l => (l.map w).sum
    ∃ l : List (α × ℕ), l.map Prod.fst = bags.flatten ∧ (l.flatMap (block w)).Nodup ∧
      ∀ r ∈ l.flatMap (block w), d ≤ r ∧ r < d + height cs ∧ r ∉ pins d cs := by
  induction bags generalizing d with
  | nil => exact ⟨[], rfl, .nil, by simp⟩
  | cons a bags ih =>
    let c := (a.map w).sum
    let cs := bags.map fun l => (l.map w).sum
    obtain ⟨l, hl, hn, hb⟩ := ih (d + c + 1)
    obtain ⟨k, hk, hr⟩ := fill w a d
    refine ⟨k ++ l, by simp [hk, hl], ?_⟩
    simp only [List.flatMap_append, hr, List.map_cons, pins, List.nodup_append]
    have hlo (r) (h : r ∈ List.range' d c) : d ≤ r ∧ r < d + c := by
      obtain ⟨i, hi, he⟩ := List.mem_range'.mp h
      omega
    refine ⟨⟨List.nodup_range', hn, fun i hi j hj => ?_⟩, fun r rmem => ?_⟩
    · have := hlo i hi
      have := (hb j hj).1
      omega
    · change d ≤ r ∧ r < d + height (c :: cs) ∧ r ∉ (d + c) :: pins (d + c + 1) cs
      have he : height (c :: cs) = c + 1 + height cs := by simp [height]; omega
      rw [he, List.mem_cons]
      rcases List.mem_append.mp rmem with h | h
      · have := hlo r h
        have hh := (pins_bounds cs (d + c + 1)).2 r
        exact ⟨by omega, by omega, fun hc => hc.elim (by omega) (fun hm => by
          have := hh hm
          omega)⟩
      · have hh : d + c + 1 ≤ r ∧ r < d + c + 1 + height cs ∧ r ∉ pins (d + c + 1) cs := hb r h
        exact ⟨by omega, by omega, fun ht => ht.elim (by omega) hh.2.2⟩

-- Carry the start ranks back to the original list, keeping repeated items separate.
private theorem reorder {α : Type} {l : List (α × ℕ)} {xs : List α}
    (h : (l.map Prod.fst).Perm xs) : ∃ k : List (α × ℕ), k.Perm l ∧ k.map Prod.fst = xs := by
  induction xs generalizing l with
  | nil =>
    have : l = [] := by simpa using h.length_eq
    exact ⟨l, .refl _, by simp [this]⟩
  | cons a xs ih =>
    obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_cons_self ..))
    obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hx
    have hh : ((x,i) :: (p ++ q)).Perm (p ++ (x,i) :: q) := List.perm_middle.symm
    obtain ⟨k, hk, he⟩ := ih ((hh.map Prod.fst).trans h).cons_inv
    exact ⟨(x,i) :: k, (hk.cons _).trans hh, by simp [he]⟩

private theorem grid_of_packed {α : Type} {w : α → ℕ} {xs : List α} {cs : List ℕ}
    (h : Packed w xs cs) : Valid (grid (height cs) (xs.map w) (pins 0 cs)) := by
  obtain ⟨bags, hperm, rfl⟩ := h
  let cs := bags.map (fun l => (l.map w).sum)
  obtain ⟨l, he, hn, hb⟩ := arrange w bags 0
  obtain ⟨k, hk, rfl⟩ := reorder (by rw [he]; exact hperm : (l.map Prod.fst).Perm xs)
  let b (i : ℕ) := (k.map Prod.snd).getD i 0
  have aux (i t) (hi : Starts ((k.map Prod.fst).map w) i t) :
      ∃ h : i < k.length, b i + t ∈ block w k[i] := by
    obtain ⟨hi, ht⟩ := hi
    have hi' : i < k.length := by simpa using hi
    refine ⟨hi', List.mem_range'.mpr ⟨t, by simpa using ht, ?_⟩⟩
    simp [b, List.getElem?_eq_getElem hi']
  have mem (i t) (hi : Starts ((k.map Prod.fst).map w) i t) : b i + t ∈ l.flatMap (block w) := by
    obtain ⟨hi, ht⟩ := aux i t hi
    exact List.mem_flatMap.mpr ⟨_, hk.mem_iff.mp (List.getElem_mem hi), ht⟩
  have hdis := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp
    ((hk.flatMap_right (block w)).nodup_iff.mpr hn)).2
  refine grid_of_slots (pins_bounds cs 0).1 (fun j hj => by
    simpa using ((pins_bounds cs 0).2 j hj).2) b (fun i t hi => by
      simpa using (hb _ (mem i t hi)).2.1) (fun i t hi => (hb _ (mem i t hi)).2.2) ?_
  intro i t hi j u hj he
  obtain ⟨hi, ht⟩ := aux i t hi
  obtain ⟨hj, hu⟩ := aux j u hj
  rw [he] at ht
  exact le_antisymm (le_of_not_gt fun h => hdis _ _ hj hi h hu ht)
    (le_of_not_gt fun h => hdis _ _ hi hj h ht hu)

-- The low two digits record how many real elements are used (or a filler worth three)
-- and the number of elements. The next three record their first three power sums.
private inductive Chip
  | real (v : ℕ)
  | copy (v : ℕ)
  | fill

private def values : Chip → List ℕ
  | .real v | .copy v => [v]
  | .fill => []

private def live : Chip → List ℕ
  | .real v => [v]
  | _ => []

private def pad : Chip → ℕ
  | .fill => 1
  | _ => 0

private def radix (m : ℕ) := 30 * (m + 1) + 4 * (3 * m + 1) ^ 3
private def digit (R v : ℕ) := v + R * (v ^ 2 + R * v ^ 3)
private def base (R v : ℕ) := R * (1 + R * digit R v)

private def weight (R : ℕ) : Chip → ℕ
  | .real v => 1 + base R v
  | .copy v => base R v
  | .fill => 3

private def price (R : ℕ) (row : List ℕ) := 3 + (row.map (base R)).sum

private def stock (q : ℕ) (rows : List (List ℕ)) : List Chip :=
  rows.flatten.map Chip.copy ++ (List.range (3 * q)).map Chip.real ++
    List.replicate (rows.length - q) Chip.fill

private def capacities (q : ℕ) (rows : List (List ℕ)) :=
  let R := radix rows.length
  rows.map (price R) ++ (List.range (3 * q)).map (base R)

open MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith (digit_unique)

private theorem moments (a b c x y z : ℕ) (h₁ : a + b + c = x + y + z)
    (h₂ : a ^ 2 + b ^ 2 + c ^ 2 = x ^ 2 + y ^ 2 + z ^ 2)
    (h₃ : a ^ 3 + b ^ 3 + c ^ 3 = x ^ 3 + y ^ 3 + z ^ 3) :
    a = x ∨ a = y ∨ a = z := by
  suffices ∀ a b c x y z : ℤ, a + b + c = x + y + z →
      a ^ 2 + b ^ 2 + c ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 →
      a ^ 3 + b ^ 3 + c ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 → a = x ∨ a = y ∨ a = z by
    exact_mod_cast this a b c x y z (by exact_mod_cast h₁) (by exact_mod_cast h₂)
      (by exact_mod_cast h₃)
  intro a b c x y z h₁ h₂ h₃
  have he : a * b + a * c + b * c = x * y + x * z + y * z := by
    nlinarith [congrArg (fun t : ℤ => t ^ 2) h₁]
  have ht := congrArg (fun t : ℤ => t ^ 3) h₁
  have hr := congrArg₂ (fun i j : ℤ => i * j) h₁ he
  have hp : a * b * c = x * y * z := by linarith
  have hh : (a - x) * (a - y) * (a - z) = 0 := by
    calc
      _ = a ^ 3 - (x + y + z) * a ^ 2 + (x * y + x * z + y * z) * a - x * y * z := by ring
      _ = _ := by rw [← h₁, ← he, ← hp]; ring
  simpa [mul_eq_zero, sub_eq_zero, or_assoc] using hh

private theorem match_three {m a b c x y z : ℕ}
    (h₁ : a ≤ 3 * m ∧ b ≤ 3 * m ∧ c ≤ 3 * m) (h₂ : x ≤ 3 * m ∧ y ≤ 3 * m ∧ z ≤ 3 * m)
    (he : digit (radix m) a + digit (radix m) b + digit (radix m) c =
      digit (radix m) x + digit (radix m) y + digit (radix m) z) : a = x ∨ a = y ∨ a = z := by
  let R := radix m
  have hR : 3 * (3 * m) ^ 2 + 9 * m < R := by unfold R radix; nlinarith
  have split (u v w) : digit R u + digit R v + digit R w =
      u + v + w + R * (u ^ 2 + v ^ 2 + w ^ 2 + R * (u ^ 3 + v ^ 3 + w ^ 3)) := by unfold digit; ring
  rw [split, split] at he
  obtain ⟨h, h'⟩ := digit_unique (by omega) (by omega) he
  have hs (u v w) (hu : u ≤ 3 * m ∧ v ≤ 3 * m ∧ w ≤ 3 * m) : u ^ 2 + v ^ 2 + w ^ 2 < R := by
    have := Nat.pow_le_pow_left hu.1 2
    have := Nat.pow_le_pow_left hu.2.1 2
    have := Nat.pow_le_pow_left hu.2.2 2
    omega
  obtain ⟨h2, h3⟩ := digit_unique (hs _ _ _ h₁) (hs _ _ _ h₂) h'
  exact moments _ _ _ _ _ _ h h2 h3

private theorem base_sum (R : ℕ) (vs : List ℕ) :
    (vs.map (base R)).sum = R * (vs.length + R * (vs.map (digit R)).sum) := by
  induction vs with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, base]; ring

private def low (l : List Chip) := (l.flatMap live).length + 3 * (l.map pad).sum

private theorem weight_sum (R : ℕ) (l : List Chip) :
    (l.map (weight R)).sum = low l + ((l.flatMap values).map (base R)).sum := by
  induction l with
  | nil => simp [low]
  | cons a l ih =>
    unfold low at *
    rw [List.map_cons, List.sum_cons, ih]
    cases a <;> simp [weight, live, values, pad] <;> omega

private theorem bag_bounds (l : List Chip) : low l ≤ 3 * l.length ∧
    (l.flatMap values).length ≤ l.length ∧ (l.flatMap live).Sublist (l.flatMap values) := by
  induction l with
  | nil => simp [low]
  | cons a l ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    refine ⟨?_, ?_, List.Sublist.append ?_ h₃⟩
    · unfold low at *
      cases a <;> simp only [List.flatMap_cons, List.map_cons, List.sum_cons, live, pad,
        List.length_append, List.length_cons, List.length_nil] <;> omega
    · cases a <;> simp only [List.flatMap_cons, values, List.length_append, List.length_cons,
        List.length_nil] <;> omega
    · cases a <;> simp [values, live]

private theorem read_bin {m : ℕ} {l : List Chip} {s : List ℕ} {a : ℕ}
    (hl : l.length ≤ 7 * m) (hs : s.length ≤ 3) (ha : a ≤ 3)
    (he : (l.map (weight (radix m))).sum = a + (s.map (base (radix m))).sum) :
    low l = a ∧ (l.flatMap values).length = s.length ∧
      ((l.flatMap values).map (digit (radix m))).sum = (s.map (digit (radix m))).sum := by
  have hr : 21 * m + 3 < radix m := by unfold radix; omega
  have hb := bag_bounds l
  rw [weight_sum, base_sum, base_sum] at he
  obtain ⟨h, h'⟩ := digit_unique (by omega) (by omega) he
  exact ⟨h, digit_unique (by omega) (by omega) h'⟩

private theorem read_row {m : ℕ} {l : List Chip} {s : List ℕ}
    (hl : l.length ≤ 7 * m) (hv : ∀ v ∈ l.flatMap values, v ≤ 3 * m)
    (hs : s.length = 3) (hn : s.Nodup) (hr : ∀ v ∈ s, v ≤ 3 * m)
    (he : (l.map (weight (radix m))).sum = price (radix m) s) :
    l.flatMap live = [] ∨ (l.flatMap live).Perm s := by
  obtain ⟨h, hlen, hd⟩ := read_bin (s := s) (a := 3) hl hs.le le_rfl he
  have hsub := (bag_bounds l).2.2
  have hle := hsub.length_le
  unfold low at h
  by_cases hnil : (l.flatMap live).length = 0
  · exact Or.inl (List.eq_nil_of_length_eq_zero hnil)
  right
  rw [hsub.eq_of_length_le (by omega)]
  apply List.Perm.symm
  refine (hn.subperm ?_).perm_of_length_le hlen.le
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hs
  obtain ⟨x, y, z, hxyz⟩ := List.length_eq_three.mp (hlen.trans hs)
  rw [hxyz] at hv hd ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    ← Nat.add_assoc] at hv hr hd
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
  rcases ht with rfl | rfl | rfl
  · exact match_three hr hv hd.symm
  · exact match_three ⟨hr.2.1, hr.1, hr.2.2⟩ hv (by rw [hd]; ac_rfl)
  · exact match_three ⟨hr.2.2, hr.1, hr.2.1⟩ hv (by rw [hd]; ac_rfl)

private theorem read_trash {m : ℕ} {l : List Chip} {v : ℕ} (hl : l.length ≤ 7 * m)
    (he : (l.map (weight (radix m))).sum = base (radix m) v) : l.flatMap live = [] := by
  have h := (read_bin (s := [v]) (a := 0) hl (by simp) (by omega) (by simpa using he)).1
  unfold low at h
  exact List.eq_nil_of_length_eq_zero (by omega)

private theorem choose_rows {m : ℕ} {bags : List (List Chip)} {rows : List (List ℕ)}
    (hb : ∀ l ∈ bags, l.length ≤ 7 * m ∧ ∀ v ∈ l.flatMap values, v ≤ 3 * m)
    (hr : ∀ s ∈ rows, s.length = 3 ∧ s.Nodup ∧ ∀ v ∈ s, v ≤ 3 * m)
    (he : bags.map (fun l => (l.map (weight (radix m))).sum) = rows.map (price (radix m))) :
    ∃ sub, List.Sublist sub rows ∧ (bags.flatten.flatMap live).Perm sub.flatten := by
  induction rows generalizing bags with
  | nil =>
    rw [List.map_nil, List.map_eq_nil_iff] at he
    subst bags
    exact ⟨[], .slnil, .nil⟩
  | cons s rows ih =>
    rw [List.map_cons, List.map_eq_cons_iff] at he
    obtain ⟨l, rest, rfl, hl, he⟩ := he
    obtain ⟨sub, hsub, hp⟩ := ih (fun a ha => hb _ (List.mem_cons_of_mem _ ha))
      (fun t ht => hr _ (List.mem_cons_of_mem _ ht)) he
    obtain ⟨h₁, h₂⟩ := hb l (by simp)
    obtain ⟨h₃, h₄, h₅⟩ := hr s (by simp)
    rw [List.flatten_cons, List.flatMap_append]
    rcases read_row h₁ h₂ h₃ h₄ h₅ hl with h | h
    · exact ⟨sub, hsub.cons _, by simpa [h] using hp⟩
    · exact ⟨s :: sub, hsub.cons_cons _, h.append hp⟩

open ExactCoverBy3Sets (ExactCoverBy3SetsFeasible exactCoverBy3SetsDec ExactCoverBy3SetsInstance
  length_flatten_triples)

private theorem cover_of_packed {q : ℕ} {rows : List (List ℕ)} (hq : q ≤ rows.length)
    (hw : ExactCoverBy3Sets.WellFormed (q, rows))
    (h : Packed (weight (radix rows.length)) (stock q rows) (capacities q rows)) :
    ExactCoverBy3SetsFeasible (q, rows) := by
  change ∀ s ∈ rows, s.length = 3 ∧ s.Nodup ∧ ∀ v ∈ s, v < 3 * q at hw
  obtain ⟨bags, hp, he⟩ := h
  have hlen := hp.length_eq
  simp only [stock, List.length_append, List.length_map, List.length_range, List.length_replicate,
    length_flatten_triples (fun s hs => (hw s hs).1)] at hlen
  have hb (l) (hl : l ∈ bags) : l.length ≤ 7 * rows.length ∧
      ∀ v ∈ l.flatMap values, v ≤ 3 * rows.length := by
    constructor
    · have hh : l.length ≤ bags.flatten.length := by
        obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hl
        simp; omega
      omega
    intro v hv
    obtain ⟨x, hx, hv⟩ := List.mem_flatMap.mp hv
    have hg := hp.mem_iff.mp (List.mem_flatten.mpr ⟨l, hl, hx⟩)
    simp only [stock, List.mem_append, List.mem_map, List.mem_replicate, List.mem_range,
      List.mem_flatten] at hg
    rcases hg with ((⟨u, ⟨s, hs, hu⟩, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨_, rfl⟩)
    · have := (hw s hs).2.2 u hu
      simp [values] at hv; omega
    · simp [values] at hv; omega
    · simp [values] at hv
  unfold capacities at he
  obtain ⟨a, b, rfl, ha, he⟩ := List.map_eq_append_iff.mp he
  obtain ⟨sub, hs, hsub⟩ := choose_rows (fun l hl => hb _ (by simp [hl])) (fun s hs =>
    ⟨(hw s hs).1, (hw s hs).2.1, fun v hv => by have := (hw s hs).2.2 v hv; omega⟩) ha
  have ht : b.flatten.flatMap live = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨x, hx, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
    have hmem := List.mem_map_of_mem
      (f := fun l => (List.map (weight (radix rows.length)) l).sum) hl
    rw [he] at hmem
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hmem
    have hnil := read_trash (hb l (by simp [hl])).1 hu.symm
    exact List.not_mem_nil (hnil ▸ (List.mem_flatMap.mpr ⟨x, hx, hv⟩ : v ∈ l.flatMap live))
  have hp' := hp.flatMap_right live
  have hstock : (stock q rows).flatMap live = List.range (3 * q) := by
    simp only [stock, List.flatMap_append, List.flatMap_map, live,
      List.flatMap_replicate, List.flatten_replicate_nil]
    simp
  rw [List.flatten_append, List.flatMap_append, ht, List.append_nil, hstock] at hp'
  have hperm := hsub.symm.trans hp'
  have hn := List.nodup_flatten.mp (hperm.nodup_iff.mpr List.nodup_range)
  refine ⟨sub, hs, fun v hv => ?_⟩
  obtain ⟨s, hs, hvs⟩ := List.mem_flatten.mp (hperm.mem_iff.mpr (List.mem_range.mpr hv))
  refine ⟨s, ⟨hs, hvs⟩, fun t ht => ?_⟩
  by_contra hne
  exact hn.2.forall ht.1 hs hne ht.2 hvs

private theorem clean_cover {q : ℕ} {rows : List (List ℕ)}
    (hw : ExactCoverBy3Sets.WellFormed (q, rows)) (h : ExactCoverBy3SetsFeasible (q, rows)) :
    ∃ sub, List.Sublist sub rows ∧ sub.length = q ∧ sub.flatten.Perm (List.range (3 * q)) := by
  obtain ⟨l, hl, hc⟩ := h
  let sub := l.dedup
  have hs : sub.Sublist rows := (List.dedup_sublist l).trans hl
  have hn : sub.flatten.Nodup := by
    apply List.nodup_flatten.mpr
    refine ⟨fun s h => (hw _ (hs.subset h)).2.1, ?_⟩
    apply (List.nodup_dedup l).pairwise_of_forall_ne
    intro a ha b hb hne v hva hvb
    have hv := (hw a (hs.subset ha)).2.2 v hva
    exact hne ((hc v hv).unique ⟨List.mem_dedup.mp ha, hva⟩ ⟨List.mem_dedup.mp hb, hvb⟩)
  have hp : sub.flatten.Perm (List.range (3 * q)) := by
    apply (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr
    intro v
    rw [List.mem_flatten, List.mem_range]
    constructor
    · rintro ⟨s, h, hv⟩
      exact (hw s (hs.subset h)).2.2 v hv
    · intro hv
      obtain ⟨s, ⟨h, hv⟩, _⟩ := hc v hv
      exact ⟨s, List.mem_dedup.mpr h, hv⟩
  have he := hp.length_eq
  rw [List.length_range, length_flatten_triples (fun s h => (hw _ (hs.subset h)).1)] at he
  exact ⟨sub, hs, by omega, hp⟩

-- Place reals in selected rows, setting aside their copies for the singletons.
private theorem fill_rows (R : ℕ) {sub rows : List (List ℕ)} (hs : sub.Sublist rows)
    (hw : ∀ s ∈ rows, s.length = 3) :
    ∃ bags : List (List Chip), bags.map (fun l => (l.map (weight R)).sum) = rows.map (price R) ∧
      (bags.flatten ++ sub.flatten.map Chip.copy).Perm
        (rows.flatten.map Chip.copy ++ sub.flatten.map Chip.real ++
          List.replicate (rows.length - sub.length) Chip.fill) := by
  classical
  induction hs with
  | slnil => exact ⟨[], rfl, .nil⟩
  | @cons l rows s h ih =>
    obtain ⟨bags, hb, hp⟩ := ih (fun t ht => hw _ (List.mem_cons_of_mem _ ht))
    refine ⟨(Chip.fill :: s.map Chip.copy) :: bags, ?_, ?_⟩
    · simp only [List.map_cons, hb, List.sum_cons, List.map_map, price]
      rfl
    · have he : (s :: rows).length - l.length = (rows.length - l.length) + 1 := by
        have := h.length_le
        simp; omega
      apply List.perm_iff_count.mpr
      intro x
      have hx := List.perm_iff_count.mp hp x
      rw [he, List.replicate_succ]
      simp only [List.flatten_cons, List.map_append, List.cons_append, List.count_cons,
        List.count_append] at hx ⊢
      omega
  | @cons_cons l rows s _ ih =>
    obtain ⟨bags, hb, hp⟩ := ih (fun t ht => hw _ (List.mem_cons_of_mem _ ht))
    refine ⟨s.map Chip.real :: bags, ?_, ?_⟩
    · have he : ((s.map Chip.real).map (weight R)).sum = price R s := by
        obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp (hw s (by simp))
        simp [weight, price]; omega
      rw [List.map_cons, he, hb, List.map_cons]
    · apply List.perm_iff_count.mpr
      intro x
      have hx := List.perm_iff_count.mp hp x
      simp only [List.flatten_cons, List.map_append, List.count_append, List.length_cons,
        Nat.succ_sub_succ_eq_sub] at hx ⊢
      omega

private theorem packed_of_cover {q : ℕ} {rows : List (List ℕ)}
    (hw : ExactCoverBy3Sets.WellFormed (q, rows)) (h : ExactCoverBy3SetsFeasible (q, rows)) :
    Packed (weight (radix rows.length)) (stock q rows) (capacities q rows) := by
  obtain ⟨sub, hs, hlen, hp⟩ := clean_cover hw h
  obtain ⟨bags, hb, ht⟩ := fill_rows (radix rows.length) hs (fun s h => (hw _ h).1)
  let vs := List.range (3 * q)
  refine ⟨bags ++ vs.map (fun v => [Chip.copy v]), ?_, ?_⟩
  · have he (vs : List ℕ) : (vs.map (fun v => [Chip.copy v])).flatten = vs.map Chip.copy := by
      induction vs <;> simp_all only [List.map_nil, List.flatten_nil, List.map_cons,
        List.flatten_cons, List.singleton_append]
    rw [List.flatten_append, he]
    rw [hlen] at ht
    apply ((hp.symm.map Chip.copy).append_left bags.flatten).trans
    apply ht.trans
    exact ((hp.map Chip.real).append_left _).append_right _
  · rw [List.map_append, hb, List.map_map]
    simp [Function.comp_def, capacities, weight, vs]

private theorem total_eq {q : ℕ} {rows : List (List ℕ)} (hq : q ≤ rows.length) :
    ((stock q rows).map (weight (radix rows.length))).sum = (capacities q rows).sum := by
  let R := radix rows.length
  have hrow (ls : List (List ℕ)) : (ls.map (price R)).sum =
      3 * ls.length + (ls.flatten.map (base R)).sum := by
    induction ls with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, List.flatten_cons,
        List.map_append, List.sum_append, price]
      omega
  have hreals (vs : List ℕ) : ((vs.map Chip.real).map (weight R)).sum =
      vs.length + (vs.map (base R)).sum := by
    induction vs with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_cons, List.map_cons,
        List.sum_cons, weight]
      omega
  change ((stock q rows).map (weight R)).sum = (rows.map (price R) ++
    (List.range (3 * q)).map (base R)).sum
  simp only [stock, List.map_append, List.sum_append, hrow, hreals, List.length_range,
    List.map_replicate, List.sum_replicate, smul_eq_mul, weight]
  rw [List.map_map]
  change ((rows.flatten.map (base R)).sum + _ + _) = _
  omega

private def buildGrid (q : ℕ) (rows : List (List ℕ)) :=
  let cs := capacities q rows
  grid (height cs) ((stock q rows).map (weight (radix rows.length))) (pins 0 cs)

private theorem buildGrid_iff {q : ℕ} {rows : List (List ℕ)} (hq : q ≤ rows.length)
    (hw : ExactCoverBy3Sets.WellFormed (q, rows)) :
    Valid (buildGrid q rows) ↔ ExactCoverBy3SetsFeasible (q, rows) := by
  have hpos (x : Chip) : 0 < weight (radix rows.length) x := by
    have hr : 0 < radix rows.length := by unfold radix; omega
    cases x <;> simp only [weight, base] <;> positivity
  exact ⟨fun h => cover_of_packed hq hw (packed_of_grid _ _ _ (fun x _ => hpos x) (total_eq hq) h),
    fun h => grid_of_packed (packed_of_cover hw h)⟩

open MetaMathlibExt BitstringEncoding ComplexityTheory
open FirefighterMaxDegreeThreeTree.Construction.Raw (repeats)
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The operations below keep a unary copy of loop bounds. Even on malformed
-- inputs the loops cannot run up to a number given only in binary.
private abbrev Bits := List Bool
private def units (n : ℕ) := List.replicate n false
private def Small {α : Type} [BitstringEncoding α] (f : α → ℕ) := PolyRaw (fun a => units (f a))

section
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
variable {f g : α → ℕ}

private theorem Small.const (c : ℕ) : Small (fun _ : α => c) := PolyRaw.const _

private theorem Small.add (hf : Small f) (hg : Small g) : Small (fun a => f a + g a) :=
  (PolyRaw.append hf hg).congr fun _ => (List.replicate_add ..).symm

private theorem Small.mul (hf : Small f) (hg : Small g) : Small (fun a => f a * g a) := by
  apply (PolyRaw.listFlatMap (f := fun a _ => units (g a)) hf (PolyRaw.fst.comp hg)).congr
  intro a
  simp [units, List.flatMap_replicate]

private theorem Small.range (hf : Small f) : PolyRaw (fun a => List.range (f a)) :=
  (PolyRaw.comp hf PolyRaw.rangeLength).congr fun a => by simp [units]

private theorem Small.raw (hf : Small f) : PolyRaw f :=
  (PolyRaw.comp hf PolyRaw.length).congr fun a => by simp [units]

private theorem Small.pre {p : β → α} (hf : Small f) (hp : PolyRaw p) :
    Small (fun b => f (p b)) := hp.comp hf

private theorem Small.min (hf : Small f) (hg : PolyRaw g) : Small (fun a => min (f a) (g a)) := by
  let body (a : α) (i : ℕ) : Bits := if decide (i < g a) then [false] else []
  have ht : PolyRaw (fun p : α × ℕ => body p.1 p.2) :=
    PolyRaw.ite ((PolyRaw.snd.pair (PolyRaw.fst.comp hg)).comp PolyRaw.natLt)
      (PolyRaw.const _) PolyRaw.nil
  apply (PolyRaw.listFlatMap (f := body) hf.range ht).congr
  intro a
  change (List.range (f a)).flatMap (body a) = units (Min.min (f a) (g a))
  generalize f a = n
  induction n with
  | zero => simp [units]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
    by_cases h : n < g a
    · rw [min_eq_left h.le, min_eq_left (show n + 1 ≤ g a from h)]
      simp [body, h, units, List.replicate_succ']
    · rw [min_eq_right (show g a ≤ n by omega), min_eq_right (show g a ≤ n + 1 by omega)]
      simp [body, h]

private theorem Small.sub (hf : Small f) (hg : PolyRaw g) : Small (fun a => f a - g a) := by
  have h := hf.min (hf.raw.natSub hg)
  exact PolyRaw.congr h fun a => by simp

private theorem Small.radixRaw (hf : Small f) : Small (fun a => radix (f a)) := by
  have h := ((Small.const 3).mul hf).add (Small.const 1)
  apply PolyRaw.congr (((Small.const 30).mul (hf.add (Small.const 1))).add
    ((Small.const 4).mul ((h.mul h).mul h)))
  intro a
  simp [radix, pow_succ]

private theorem Small.baseRaw (hf : Small f) (hg : Small g) :
    Small (fun a => base (f a) (g a)) := by
  have d := hg.add (hf.mul ((hg.mul hg).add (hf.mul ((hg.mul hg).mul hg))))
  exact PolyRaw.congr (hf.mul ((Small.const 1).add (hf.mul d))) fun a => by
    simp [base, digit, pow_succ]

private theorem Small.sum {l : α → List β} {s : α → β → ℕ} (hl : PolyRaw l)
    (hs : Small (fun p : α × β => s p.1 p.2)) : Small (fun a => ((l a).map (s a)).sum) := by
  apply (PolyRaw.listFlatMap (f := fun a b => units (s a b)) hl hs).congr
  intro a
  change (l a).flatMap (fun b => units (s a b)) = units ((l a).map (s a)).sum
  induction l a with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, ih, List.map_cons, List.sum_cons]
    exact (List.replicate_add ..).symm

end

private abbrev Source := ExactCoverBy3SetsInstance

private def distinct (l : List ℕ) :=
  l.zipIdx.all fun x => l.zipIdx.all fun y =>
    if decide (x.1 = y.1) then decide (x.2 = y.2) else true

private theorem distinct_iff (l : List ℕ) : distinct l = true ↔ l.Nodup := by
  simp only [distinct, List.all_eq_true, Prod.forall, List.mk_mem_zipIdx_iff_getElem?,
    List.getElem?_eq_some_iff, decide_eq_true_eq, ite_eq_right_iff]
  constructor
  · intro h
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    exact hij.ne (h _ i ⟨hi, rfl⟩ _ j ⟨hj, rfl⟩ he)
  · rintro h _ i ⟨hi, rfl⟩ _ j ⟨hj, rfl⟩ he
    exact h.getElem_inj_iff.mp he

private def guard (x : Source) :=
  (if decide (x.2.length < x.1) then false else true) &&
    x.2.all fun l => decide (l.length = 3) && distinct l && l.all fun v => decide (v < 3 * x.1)

private theorem guard_iff (x : Source) : guard x = true ↔
    x.1 ≤ x.2.length ∧ ExactCoverBy3Sets.WellFormed x := by
  simp [guard, ExactCoverBy3Sets.WellFormed, distinct_iff, and_assoc]

private theorem raw_distinct : PolyRaw distinct := by
  unfold distinct
  apply PolyRaw.all_comp (α := List ℕ) (δ := ℕ × ℕ)
    (p := fun l x => l.zipIdx.all fun y =>
      if decide (x.1 = y.1) then decide (x.2 = y.2) else true) PolyRaw.zipIdx
  apply PolyRaw.all_comp (α := List ℕ × ℕ × ℕ) (δ := ℕ × ℕ)
    (p := fun p y => if decide (p.2.1 = y.1) then decide (p.2.2 = y.2) else true)
    (PolyRaw.fst.comp PolyRaw.zipIdx)
  exact PolyRaw.ite (((PolyRaw.fst.comp PolyRaw.snd_fst).pair PolyRaw.snd_fst).comp PolyRaw.natEq)
    (((PolyRaw.fst.comp PolyRaw.snd_snd).pair PolyRaw.snd_snd).comp PolyRaw.natEq) (PolyRaw.const _)

private theorem raw_guard : PolyRaw guard := by
  unfold guard
  apply PolyRaw.boolOp Bool.and
  · exact PolyRaw.ite ((((PolyRaw.snd.comp PolyRaw.length).pair PolyRaw.fst)).comp PolyRaw.natLt)
      (PolyRaw.const _) (PolyRaw.const _)
  apply PolyRaw.all_comp (p := fun x l => decide (l.length = 3) && distinct l &&
    l.all fun v => decide (v < 3 * x.1)) PolyRaw.snd
  apply PolyRaw.boolOp Bool.and
  · exact PolyRaw.boolOp Bool.and
      (((PolyRaw.snd.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq)
      (PolyRaw.snd.comp raw_distinct)
  apply PolyRaw.all_comp (α := Source × List ℕ) (δ := ℕ)
    (p := fun p v => decide (v < 3 * p.1.1)) PolyRaw.snd
  exact (PolyRaw.snd.pair ((PolyRaw.const 3).natMul
    (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)))).comp PolyRaw.natLt

private def limit (x : Source) := 3 * x.2.length
private def count (x : Source) := 3 * min x.2.length x.1
private def amount (x : Source) (v : ℕ) := base (radix x.2.length) (min (limit x) v)
private def unaryData (x : Source) : List Bits × List Bits :=
  let indices := List.range (count x)
  let copies := x.2.flatten.map fun v => units (amount x v)
  let reals := indices.map fun v => units (1 + amount x v)
  let fillers := (List.range (x.2.length - x.1)).map fun _ => units 3
  let costs := x.2.map fun l => units (3 + (l.map (amount x)).sum)
  (copies ++ reals ++ fillers, costs ++ indices.map fun v => units (amount x v))

set_option maxHeartbeats 800000 in
-- Checking the nested unary arithmetic in the four list maps exceeds the default budget.
private theorem raw_unaryData : PolyRaw unaryData := by
  have hm : Small (fun x : Source => x.2.length) := repeats PolyRaw.snd false
  have hc : Small count := (Small.const 3).mul (hm.min PolyRaw.fst)
  have ha : Small (fun p : Source × ℕ => amount p.1 p.2) :=
    (hm.radixRaw.pre PolyRaw.fst).baseRaw
      ((((Small.const 3).mul hm).pre PolyRaw.fst).min PolyRaw.snd)
  have hl : Small (fun p : (Source × List ℕ) × ℕ => amount p.1.1 p.2) :=
    ha.pre ((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd)
  have ht : Small (fun p : Source × List ℕ => 3 + (p.2.map (amount p.1)).sum) :=
    (Small.const 3).add (Small.sum (α := Source × List ℕ) (β := ℕ)
      (s := fun p => amount p.1) PolyRaw.snd hl)
  have hcopy : PolyRaw (fun x : Source => x.2.flatten.map fun v => units (amount x v)) :=
    PolyRaw.listMap (f := fun x v => units (amount x v)) (PolyRaw.snd.comp PolyRaw.flatten) ha
  have hreal : PolyRaw (fun x => (List.range (count x)).map fun v => units (1 + amount x v)) :=
    PolyRaw.listMap (f := fun x v => units (1 + amount x v)) hc.range ((Small.const 1).add ha)
  have hfill : PolyRaw (fun x : Source => (List.range (x.2.length - x.1)).map fun _ => units 3) :=
    PolyRaw.listMap (f := fun _ _ => units 3) (hm.sub PolyRaw.fst).range (PolyRaw.const (units 3))
  have hcost : PolyRaw (fun x : Source => x.2.map fun l => units (3 + (l.map (amount x)).sum)) :=
    PolyRaw.listMap (f := fun x (l : List ℕ) => units (3 + (l.map (amount x)).sum)) PolyRaw.snd ht
  exact ((hcopy.append hreal).append hfill).pair (hcost.append
    (PolyRaw.listMap (f := fun x v => units (amount x v)) hc.range ha))

private theorem unaryData_eq {x : Source} (hq : x.1 ≤ x.2.length)
    (hw : ExactCoverBy3Sets.WellFormed x) :
    unaryData x = (((stock x.1 x.2).map (weight (radix x.2.length))).map units,
      (capacities x.1 x.2).map units) := by
  have hc : count x = 3 * x.1 := by simp only [count, min_eq_right hq]
  have ha (v) (h : v < 3 * x.1) : amount x v = base (radix x.2.length) v := by
    unfold amount limit
    rw [min_eq_right (by omega : v ≤ 3 * x.2.length)]
  simp only [unaryData, hc, stock, capacities, List.map_append, List.map_map, Function.comp_def,
    List.map_replicate, List.map_const', List.length_range, weight, Prod.mk.injEq]
  constructor
  · congr 1
    congr 1
    · apply List.map_congr_left
      intro v hv
      obtain ⟨s, hs, hv⟩ := List.mem_flatten.mp hv
      rw [ha v ((hw s hs).2.2 v hv)]
    · exact List.map_congr_left fun i hi => by rw [ha i (List.mem_range.mp hi)]
  · congr 1
    · refine List.map_congr_left fun s hs => ?_
      have he : s.map (amount x) = s.map (base (radix x.2.length)) :=
        List.map_congr_left fun v hv => ha v ((hw s hs).2.2 v hv)
      rw [he]; rfl
    · exact List.map_congr_left fun i hi => by rw [ha i (List.mem_range.mp hi)]

private def mask (ls : List Bits) := ls.flatMap fun l => l ++ [true]
private def marks (s : Bits) (d : ℕ) := (s.zipIdx d).flatMap fun p => if p.1 then [p.2] else []

private theorem mask_eq (cs : List ℕ) (d : ℕ) :
    (mask (cs.map units)).length = height cs ∧ marks (mask (cs.map units)) d = pins d cs := by
  have hu (c d : ℕ) : marks (units c) d = [] := by
    induction c generalizing d with
    | zero => rfl
    | succ c ih =>
      unfold marks units at *
      rw [List.replicate_succ, List.zipIdx_cons, List.flatMap_cons]
      exact ih (d + 1)
  induction cs generalizing d with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    have h : mask ((c :: cs).map units) = units c ++ true :: mask (cs.map units) := by
      simp only [mask, List.map_cons, List.flatMap_cons, List.append_assoc, List.singleton_append]
    rw [h, List.length_append, List.length_cons, (ih d).1]
    constructor
    · simp [units, height]; omega
    · have := (ih (d + c + 1)).2
      unfold marks at *
      rw [List.zipIdx_append, List.flatMap_append, hu c d, List.zipIdx_cons, List.flatMap_cons,
        show (units c).length = c by simp [units], this]
      rfl

private abbrev Layout := List Bits × List Bits
private def outputGrid (a : Layout) :=
  grid (mask a.2).length (a.1.map List.length) (marks (mask a.2) 0)

private theorem outputGrid_eq {x : Source} (hq : x.1 ≤ x.2.length)
    (hw : ExactCoverBy3Sets.WellFormed x) : outputGrid (unaryData x) = buildGrid x.1 x.2 := by
  rw [unaryData_eq hq hw]
  simp only [outputGrid, buildGrid, (mask_eq _ 0).1, (mask_eq _ 0).2, List.map_map,
    Function.comp_def]
  simp [units]

private theorem pointRaw {α : Type} [BitstringEncoding α] {x y : α → ℕ}
    (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw (fun a => point (x a) (y a)) :=
  (hx.pair (PolyRaw.const 0)).pair (hy.pair (PolyRaw.const 0))

private theorem eventRaw {α : Type} [BitstringEncoding α] {x y : α → ℕ}
    (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw (fun a => event (x a) (y a)) :=
  hy.natMul (((PolyRaw.const 2).natMul hx).natAdd (PolyRaw.const 4))

private theorem raw_outputGrid : PolyRaw outputGrid := by
  let n (a : Layout) := (mask a.2).length
  let m (a : Layout) := a.1.length
  have hm : Small m := repeats PolyRaw.fst false
  have hmask : PolyRaw (fun a : Layout => mask a.2) :=
    PolyRaw.listFlatMap (f := fun _ l => l ++ [true]) PolyRaw.snd
      (PolyRaw.snd.append (PolyRaw.const _))
  have hn : Small n := repeats hmask false
  have hc : Small (fun a => center (n a) (m a)) :=
    (hm.add (Small.const 1)).mul (((Small.const 2).mul hn).add (Small.const 4))
  have hp : PolyRaw (fun a : Layout => marks (mask a.2) 0) :=
    PolyRaw.listFlatMapIdx (α := Layout) (δ := Bool) (β := ℕ)
      (f := fun _ p => if p.1 then [p.2] else []) hmask
      (PolyRaw.ite PolyRaw.snd_fst PolyRaw.snd_snd.singleton PolyRaw.nil)
  have hw : PolyRaw (fun a : Layout => a.1.zipIdx.flatMap fun p =>
      (List.range p.1.length).map fun t => ends (n a) (m a) (.item p.2 t)) := by
    apply PolyRaw.listFlatMapIdx (f := fun a p => (List.range p.1.length).map fun t =>
      ends (n a) (m a) (.item p.2 t)) PolyRaw.fst
    apply PolyRaw.listMap (f := fun a t => ends (n a.1) (m a.1) (.item a.2.2 t))
      (PolyRaw.snd_fst.comp PolyRaw.rangeLength)
    have ha : PolyRaw (fun a : (Layout × Bits × ℕ) × ℕ => a.1.1) := PolyRaw.fst.comp PolyRaw.fst
    have hi : PolyRaw (fun a : (Layout × Bits × ℕ) × ℕ => a.1.2.2) :=
      PolyRaw.fst.comp PolyRaw.snd_snd
    have ny := ha.comp hn.raw
    have yy := (ny.natAdd (PolyRaw.snd (β := ℕ))).natAdd (PolyRaw.const 2)
    exact (pointRaw (eventRaw ny (hi.natAdd (PolyRaw.const 1))) yy).pair
      (pointRaw (eventRaw ny (((ha.comp hm.raw).natAdd hi).natAdd (PolyRaw.const 2))) yy)
  have hs : PolyRaw (fun a : Layout => (marks (mask a.2) 0).map fun j =>
      ends (n a) (m a) (.pin j)) := by
    apply PolyRaw.listMap (f := fun a j => ends (n a) (m a) (.pin j)) hp
    exact (pointRaw (PolyRaw.const 0) (PolyRaw.snd.natAdd (PolyRaw.const 2))).pair
      (pointRaw (PolyRaw.fst.comp hc.raw) (PolyRaw.snd.natAdd (PolyRaw.const 2)))
  have hr : PolyRaw (fun a : Layout => (List.range (center (n a) (m a) + 1)).map fun x =>
      ends (n a) (m a) (.floor x)) := by
    apply PolyRaw.listMap (f := fun a x => ends (n a) (m a) (.floor x))
      (hc.add (Small.const 1)).range
    exact (pointRaw PolyRaw.snd (PolyRaw.const 0)).pair (pointRaw PolyRaw.snd (PolyRaw.const 1))
  have ht : PolyRaw (fun a : Layout => (List.range (center (n a) (m a) + 1)).map fun x =>
      ends (n a) (m a) (.roof x)) := by
    apply PolyRaw.listMap (f := fun a x => ends (n a) (m a) (.roof x))
      (hc.add (Small.const 1)).range
    have ny : PolyRaw (fun a : Layout × ℕ => n a.1) := PolyRaw.fst.comp hn.raw
    have h2 := (PolyRaw.const 2).natMul ny
    have hy : PolyRaw (fun a : Layout × ℕ => ceiling (n a.1) (m a.1) a.2) := by
      apply (PolyRaw.ite ((PolyRaw.snd.pair (PolyRaw.fst.comp hc.raw)).comp PolyRaw.natEq)
        (ny.natAdd (PolyRaw.const 2)) (h2.natAdd (PolyRaw.const 2))).congr
      intro a
      simp [ceiling]
    exact (pointRaw PolyRaw.snd hy).pair (pointRaw PolyRaw.snd (h2.natAdd (PolyRaw.const 3)))
  apply (hw.append (hs.append (hr.append ht))).congr
  intro a
  simp only [outputGrid, grid, demands, List.length_map, List.zipIdx_map, List.flatMap_map,
    List.map_append, List.map_flatMap, List.map_map, Function.comp_def, Prod.map, id_eq, n, m]

private def bad : PlanarInterconnectionGridInstance := [(point 0 0, point 0 0)]

private def convertInstance (x : Source) := if guard x then outputGrid (unaryData x) else bad

private def convertBits (x : Bits) :=
  bitEncode ((bitDecode (α := Source) x).elim bad convertInstance)

private theorem poly_convertBits : IsPolyTime convertBits := by
  have hr : PolyRaw convertInstance :=
    PolyRaw.ite raw_guard (raw_unaryData.comp raw_outputGrid) (PolyRaw.const bad)
  have h := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    hr bad
  exact IsPolyTime.comp h MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem correct (x : Bits) : exactCoverBy3SetsDec x =
    monotonePlanarInterconnectionGridDec (convertBits x) := by
  classical
  have hbad : ¬Valid bad := fun h => by simpa [WellFormed, bad] using h.1
  rw [Bool.eq_iff_iff]
  simp only [exactCoverBy3SetsDec, monotonePlanarInterconnectionGridDec, convertBits,
    bitDecode_bitEncode, decide_eq_true_eq]
  cases bitDecode (α := Source) x with
  | none => exact iff_of_false (by decide) hbad
  | some a =>
    change (decide (ExactCoverBy3Sets.WellFormed a ∧ ExactCoverBy3SetsFeasible a) = true) ↔
      Valid (convertInstance a)
    rw [decide_eq_true_eq, convertInstance]
    split
    · rename_i h
      obtain ⟨hq, hw⟩ := (guard_iff a).mp h
      rw [outputGrid_eq hq hw, buildGrid_iff hq hw]
      exact and_iff_right hw
    · rename_i h
      apply iff_of_false _ hbad
      rintro ⟨hw, hf⟩
      obtain ⟨sub, hs, hl, _⟩ := clean_cover hw hf
      exact h ((guard_iff a).mpr ⟨hl ▸ hs.length_le, hw⟩)

/-- **SAT reduces to PLANAR INTERCONNECTION ON A GRID with horizontally monotone paths.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson, NP-completeness column (tenth edition, 1984),
update to PLANAR INTERCONNECTION ON A GRID, crediting Karplus (1982). -/
public theorem satDec_polyManyOneRed_monotonePlanarInterconnectionGrid :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec monotonePlanarInterconnectionGridDec :=
  ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans
    ⟨convertBits, poly_convertBits, correct⟩

end MetaMathlibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGrid
