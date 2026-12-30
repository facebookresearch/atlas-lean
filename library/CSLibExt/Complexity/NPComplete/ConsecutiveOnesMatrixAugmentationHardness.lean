/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Range
import Mathlib.Order.Interval.Finset.Fin

/-!
# SAT reduces to CONSECUTIVE ONES MATRIX AUGMENTATION

We derive the reduction here. Encode 3-coloring by triples of columns that must each meet
both sides of a cut. A row marking a pair of columns costs exactly the number of positions
strictly between them. To reward rather than charge this gap, include all ordered pairs *except*
the given pair: the sum for all pairs is independent of their order.

Reward the three gaps around each triple. A cut splitting all triples lets us put the two sides
at opposite ends of a long line, making every reward nearly twice the line length. Conversely,
a triple lying entirely in one half loses more than the total allowed slack.

The source credits for the underlying hardness result are those of the original statement,
not sources for this proof:

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), [SR16], p. 229 (not read; unverified). The original
  credit notes the transformation from OPTIMAL LINEAR ARRANGEMENT there and the references to
  Booth (1975) and Papadimitriou (1976a) (not read; unverified).
* K. S. Booth, *PQ-Tree Algorithms*, Ph.D. thesis, University of California, Berkeley (1975)
  (not read; unverified).
* W. Lipski, Jr., *Generalizations of the consecutive ones property and related NP-complete
  problems*, Coordinated Science Laboratory Report T-67, University of Illinois at
  Urbana-Champaign (1978), hdl:2142/74046, Problem 3 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation

private abbrev Pair := ℕ × ℕ
private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Word := List Bool

/-! ### Cost of rows marking pairs -/

private def row (n : ℕ) (p : Pair) : Word :=
  (List.range n).map fun j => decide (j = p.1 ∨ j = p.2)

private abbrev matrix (n : ℕ) (ps : List Pair) (k : ℕ) :
    ConsecutiveOnesMatrixAugmentationInstance := (n, ps.map (row n), k)

private def gap (x y : ℕ) := (x - y - 1) + (y - x - 1)

variable {n : ℕ}

-- `π` maps columns to positions, the inverse of the permutation in `HasConsecutiveOnes`.
private def pos (π : Equiv.Perm (Fin n)) (u : ℕ) : ℕ :=
  if h : u < n then (π ⟨u, h⟩).val else u

private def cost (π : Equiv.Perm (Fin n)) (ps : List Pair) :=
  (ps.map fun p => gap (pos π p.1) (pos π p.2)).sum

private theorem cost_append (π : Equiv.Perm (Fin n)) (ps qs : List Pair) :
    cost π (ps ++ qs) = cost π ps + cost π qs := by simp [cost]

private abbrev holes (π : Equiv.Perm (Fin n)) (p : Pair) (c : Fin n) : Prop :=
  min (pos π p.1) (pos π p.2) < (π c).val ∧ (π c).val < max (pos π p.1) (pos π p.2)

private theorem holes_count (π : Equiv.Perm (Fin n)) (p : Pair) (hp : p.1 < n ∧ p.2 < n) :
    (Finset.univ.filter (holes π p)).card = gap (pos π p.1) (pos π p.2) := by
  let a := π ⟨p.1, hp.1⟩
  let b := π ⟨p.2, hp.2⟩
  have h (c : Fin n) : holes π p c ↔ π c ∈ Finset.Ioo (min a b) (max a b) := by
    simp only [holes, pos, hp.1, hp.2, ↓reduceDIte, a, b, Finset.mem_Ioo, Fin.lt_def,
      Fin.val_min, Fin.val_max]
  rw [show (Finset.univ.filter (holes π p)).card = (Finset.Ioo (min a b) (max a b)).card from
    Finset.card_bij (fun c _ => π c) (by simp [← h]) (fun _ _ _ _ he => π.injective he)
      (fun j hj => ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (h _).mpr (by rwa [π.apply_symm_apply])⟩, π.apply_symm_apply j⟩), Fin.card_Ioo]
  simp only [gap, pos, dite_eq_left hp.1, dite_eq_left hp.2, a, b, Fin.val_max, Fin.val_min]
  omega

private theorem cost_eq (π : Equiv.Perm (Fin n)) (ps : List Pair) (k : ℕ)
    (hb : ∀ p ∈ ps, p.1 < n ∧ p.2 < n) :
    cost π ps = (Finset.univ.filter fun q : Fin (matrix n ps k).2.1.length × Fin n =>
      holes π (ps.getD q.1.val (0, 0)) q.2).card := by
  rw [show (matrix n ps k).2.1.length = ps.length from List.length_map (row n),
    Finset.card_filter, Fintype.sum_prod_type]
  have h (i : Fin ps.length) : ps.getD i.val (0, 0) = ps[i.val] := by
    simp [List.getD_eq_getElem?_getD, i.isLt]
  simp_rw [← Finset.card_filter, h, fun i : Fin ps.length =>
    holes_count π _ (hb _ (List.getElem_mem i.isLt))]
  rw [← Fin.sum_ofFn]
  unfold cost
  have he := List.map_ofFn (f := ps.get) (g := fun p => gap (pos π p.1) (pos π p.2))
  rw [List.ofFn_get] at he
  exact congrArg List.sum he

private theorem matrix_iff (ps : List Pair) (k : ℕ) (hb : ∀ p ∈ ps, p.1 < n ∧ p.2 < n) :
    ConsecutiveOnesMatrixAugmentationFeasible (matrix n ps k) ↔
      ∃ π : Equiv.Perm (Fin n), cost π ps ≤ k := by
  let R := Fin (matrix n ps k).2.1.length
  let p (r : R) := ps.getD r.val (0, 0)
  have spec (r : R) : (p r).1 < n ∧ (p r).2 < n ∧
      ∀ c : Fin n, entry (matrix n ps k) r c = true ↔ c.val = (p r).1 ∨ c.val = (p r).2 := by
    have hr : r.val < ps.length := by simpa [matrix] using r.isLt
    have he : p r = ps[r.val] := by simp [p, List.getD_eq_getElem?_getD, hr]
    obtain ⟨h₁, h₂⟩ := hb _ (List.getElem_mem hr)
    rw [he]
    refine ⟨h₁, h₂, fun c => ?_⟩
    simp [entry, matrix, List.get_eq_getElem, row, List.getD_eq_getElem?_getD, c.isLt]
  have ends (π : Equiv.Perm (Fin n)) (r : R) (j : Fin n) :
      entry (matrix n ps k) r (π.symm j) = true ↔
        j.val = pos π (p r).1 ∨ j.val = pos π (p r).2 := by
    obtain ⟨ha, hb', he⟩ := spec r
    rw [he, pos, pos, dite_eq_left ha, dite_eq_left hb']
    simp only [← Fin.ext_iff, ← Equiv.symm_apply_eq]
    simp only [Fin.ext_iff]
  constructor
  · rintro ⟨B, keep, bound, σ, hσ⟩
    refine ⟨σ.symm, ?_⟩
    rw [cost_eq _ ps k hb]
    refine le_trans (Finset.card_le_card ?_) bound
    rintro ⟨r, c⟩ hm
    have h := (Finset.mem_filter.mp hm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨ha, hb', -⟩ := spec r
    let a := σ.symm ⟨(p r).1, ha⟩
    let b := σ.symm ⟨(p r).2, hb'⟩
    have he (j : Fin n) : entry (matrix n ps k) r (σ j) = true ↔ j.val = a.val ∨ j.val = b.val := by
      simpa only [Equiv.symm_symm, pos, dite_eq_left ha, dite_eq_left hb', a, b] using
        ends σ.symm r j
    change holes σ.symm (p r) c at h
    simp only [holes, pos, dite_eq_left ha, dite_eq_left hb'] at h
    change min a.val b.val < _ ∧ _ < max a.val b.val at h
    change entry (matrix n ps k) r c = false ∧ B r c = true
    rw [← σ.apply_symm_apply c, Bool.eq_false_iff, ne_eq, he]
    have ha' := keep r _ ((he a).mpr (.inl rfl))
    have hb'' := keep r _ ((he b).mpr (.inr rfl))
    refine ⟨by omega, ?_⟩
    rcases le_total a b with hab | hab
    · exact hσ r a _ b (by omega) (by omega) ha' hb''
    · exact hσ r b _ a (by omega) (by omega) hb'' ha'
  · rintro ⟨π, bound⟩
    let B (r : R) (c : Fin n) := decide (min (pos π (p r).1) (pos π (p r).2) ≤ (π c).val ∧
      (π c).val ≤ max (pos π (p r).1) (pos π (p r).2))
    have he (r : R) (c : Fin n) : entry (matrix n ps k) r c = true ↔
        (π c).val = pos π (p r).1 ∨ (π c).val = pos π (p r).2 := by
      simpa only [Equiv.symm_apply_apply] using ends π r (π c)
    refine ⟨B, ?_, ?_, π.symm, ?_⟩
    · intro r c hc
      simp only [B, decide_eq_true_eq]
      have := (he r c).mp hc
      omega
    · rw [cost_eq _ ps k hb] at bound
      refine le_trans (Finset.card_le_card ?_) bound
      rintro ⟨r, c⟩ hm
      have h := (Finset.mem_filter.mp hm).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change entry (matrix n ps k) r c = false ∧ B r c = true at h
      rw [Bool.eq_false_iff, ne_eq, he] at h
      simp only [B, decide_eq_true_eq] at h
      change holes π (p r) c
      unfold holes
      omega
    · intro r i j l hij hjl
      simp only [B, Equiv.apply_symm_apply, decide_eq_true_eq]
      omega

/-! ### A constant total, with three rewards subtracted -/

private def square (n : ℕ) : List Pair := List.range n ×ˢ List.range n

private def total (n : ℕ) := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, gap i j

private def except (n : ℕ) (x y : ℕ) := (square n).erase (x, y)

private theorem sum_pos (π : Equiv.Perm (Fin n)) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range n, f (pos π i) = ∑ i ∈ Finset.range n, f i := by
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simpa [pos] using Equiv.sum_comp π (fun i => f i.val)

private theorem cost_except (π : Equiv.Perm (Fin n)) {x y : ℕ} (hx : x < n) (hy : y < n) :
    gap (pos π x) (pos π y) + cost π (except n x y) = total n := by
  have he : (x, y) ∈ square n := by simp [square, hx, hy]
  have hd : (square n).Nodup := List.nodup_range.product List.nodup_range
  have h : (square n).toFinset = Finset.range n ×ˢ Finset.range n := by
    ext ⟨u, v⟩; simp [square]
  refine (List.sum_map_erase (fun p : Pair => gap (pos π p.1) (pos π p.2)) he).trans ?_
  rw [← List.sum_toFinset _ hd, h, Finset.sum_product]
  simp only [sum_pos π (gap _)]
  exact sum_pos π fun i => ∑ j ∈ Finset.range n, gap i j

private def block (n : ℕ) (t : Triple) :=
  except n t.1 t.2.1 ++ except n t.2.1 t.2.2 ++ except n t.2.2 t.1

private def Valid (r : ℕ) (t : Triple) := t.1 < r ∧ t.2.1 < r ∧ t.2.2 < r

private def Split (s : ℕ → Bool) (t : Triple) :=
  ¬ (s t.1 = s t.2.1 ∧ s t.2.1 = s t.2.2)

private def reward (x y z : ℕ) := gap x y + gap y z + gap z x

private theorem block_eq (π : Equiv.Perm (Fin n)) {t : Triple} (h : Valid n t) :
    cost π (block n t) + reward (pos π t.1) (pos π t.2.1) (pos π t.2.2) = 3 * total n := by
  rw [block, cost_append, cost_append, reward]
  have := cost_except π h.1 h.2.1
  have := cost_except π h.2.1 h.2.2
  have := cost_except π h.2.2 h.1
  omega

private def baseCost (n : ℕ) := 3 * total n - 2 * n
private def slack (r : ℕ) := 4 * r + 3

-- The three *distances* sum to twice the span; gaps differ from distances by at most one.
private theorem reward_bounds (x y z : ℕ) :
    let span := max x (max y z) - min x (min y z)
    reward x y z ≤ 2 * span ∧ 2 * span ≤ reward x y z + 3 := by
  unfold reward gap
  omega

private theorem half_cut (π : Equiv.Perm (Fin n)) (hn : 6 ≤ n) {t : Triple} (h : Valid n t) :
    baseCost n ≤ cost π (block n t) ∧ (cost π (block n t) < baseCost n + n →
      Split (fun v => decide (pos π v < n / 2)) t) := by
  have htotal : 2 * n ≤ 3 * total n := by
    have hc := cost_except (Equiv.refl (Fin n)) (x := 0) (y := n - 1) (by omega) (by omega)
    simp only [pos, Equiv.refl_apply, gap] at hc
    split_ifs at hc <;> omega
  have hp (i : ℕ) (hi : i < n) : pos π i < n := by simp [pos, hi]
  have := hp _ h.1
  have := hp _ h.2.1
  have := hp _ h.2.2
  have := block_eq π h
  have := (reward_bounds (pos π t.1) (pos π t.2.1) (pos π t.2.2)).1
  simp only [baseCost, Split, decide_eq_decide]
  omega

-- Swap the selected columns with matching dummy columns at the far end.
private theorem place {r : ℕ} (hr : 2 * r ≤ n) (s : ℕ → Bool) :
    ∃ π : Equiv.Perm (Fin n), ∀ i < r, pos π i = if s i then n - r + i else i := by
  let f (i : Fin n) : Fin n :=
    if h : i.val < r ∧ s i.val = true then ⟨n - r + i.val, by omega⟩
    else if n - r ≤ i.val ∧ s (i.val - (n - r)) = true then ⟨i.val - (n - r), by omega⟩
    else i
  have hf : Function.Involutive f := by
    intro i
    apply Fin.ext
    unfold f
    split_ifs <;> simp only at * <;> first | omega | grind
  refine ⟨hf.toPerm _, fun i hi => ?_⟩
  rw [pos, dite_eq_left (show i < n by omega)]
  change (f _).val = _
  by_cases hs : s i = true <;> simp [f, hi, hs, show ¬n ≤ i + r by omega]

private theorem near_ends {r : ℕ} {s : ℕ → Bool} (π : Equiv.Perm (Fin n)) (hr : r ≤ n)
    (hp : ∀ i < r, pos π i = if s i then n - r + i else i)
    {t : Triple} (h : Valid r t) (hs : Split s t) :
    cost π (block n t) ≤ baseCost n + slack r := by
  have hc := block_eq π (t := t) ⟨h.1.trans_le hr, h.2.1.trans_le hr, h.2.2.trans_le hr⟩
  have hb := (reward_bounds (pos π t.1) (pos π t.2.1) (pos π t.2.2)).2
  have hl : n ≤ max (pos π t.1) (max (pos π t.2.1) (pos π t.2.2)) + r ∧
      min (pos π t.1) (min (pos π t.2.1) (pos π t.2.2)) ≤ r := by
    rw [hp _ h.1, hp _ h.2.1, hp _ h.2.2]
    unfold Valid at h
    unfold Split at hs
    split_ifs <;> first | omega | grind
  unfold baseCost slack
  omega

/-! ### Splitting a family of triples -/

-- Each of the `m` blocks can lose `slack r` from its ideal reward. The extra unit makes the
-- budget positive for the empty family. The width exceeds this entire allowance, and leaves
-- room for disjoint copies of the `r` real columns at the two ends.
private def width (r m : ℕ) := m * slack r + 2 * r + 6

private def budget (r m : ℕ) := m * (baseCost (width r m) + slack r) + 1

private def instanceOf (r : ℕ) (ts : List Triple) :=
  let n := width r ts.length
  matrix n (ts.flatMap (block n)) (budget r ts.length)

private theorem instance_wf (r : ℕ) (ts : List Triple) : WellFormed (instanceOf r ts) := by
  refine ⟨fun w hw => ?_, Nat.succ_pos _⟩
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hw
  simp [row, instanceOf]

private theorem blocks_lower (π : Equiv.Perm (Fin n)) (hn : 6 ≤ n) (ts : List Triple)
    (h : ∀ t ∈ ts, Valid n t) :
    ts.length * baseCost n ≤ cost π (ts.flatMap (block n)) ∧
      (cost π (ts.flatMap (block n)) < ts.length * baseCost n + n →
        ∀ t ∈ ts, Split (fun v => decide (pos π v < n / 2)) t) := by
  induction ts with
  | nil => simp [cost]
  | cons t ts ih =>
    rw [List.forall_mem_cons] at h
    have ht := half_cut π hn h.1
    obtain ⟨hl, he⟩ := ih h.2
    rw [List.flatMap_cons, cost_append, List.length_cons, Nat.succ_mul]
    refine ⟨by omega, fun hc => List.forall_mem_cons.mpr ⟨ht.2 (by omega), he (by omega)⟩⟩

private theorem instance_iff {r : ℕ} {ts : List Triple} (h : ∀ t ∈ ts, Valid r t) :
    ConsecutiveOnesMatrixAugmentationFeasible (instanceOf r ts) ↔
      ∃ s, ∀ t ∈ ts, Split s t := by
  let n := width r ts.length
  have hn : 6 ≤ n ∧ 2 * r ≤ n ∧ ts.length * slack r + 1 < n := by unfold n width; omega
  have hb : ∀ p ∈ ts.flatMap (block n), p.1 < n ∧ p.2 < n := by
    have he (x y : ℕ) : ∀ p ∈ except n x y, p.1 < n ∧ p.2 < n := by
      rintro ⟨u, v⟩ hp
      simpa [square] using (List.mem_of_mem_erase hp : (u, v) ∈ square n)
    intro p hp
    obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hp
    simp only [block, List.mem_append] at ht
    rcases ht with (ht | ht) | ht <;> exact he _ _ _ ht
  rw [instanceOf, matrix_iff _ _ hb]
  constructor
  · rintro ⟨π, hc⟩
    have hv : ∀ t ∈ ts, Valid n t := by
      intro t ht
      have := h t ht
      unfold Valid at *
      omega
    refine ⟨_, (blocks_lower π hn.1 ts hv).2 ?_⟩
    change cost π (ts.flatMap (block n)) ≤ ts.length * (baseCost n + slack r) + 1 at hc
    rw [Nat.mul_add] at hc
    omega
  · rintro ⟨s, hs⟩
    obtain ⟨π, hp⟩ := place hn.2.1 s
    refine ⟨π, le_trans ?_ (Nat.le_succ (ts.length * (baseCost n + slack r)))⟩
    have hu (us : List Triple) (hv : ∀ t ∈ us, Valid r t) (hc : ∀ t ∈ us, Split s t) :
        cost π (us.flatMap (block n)) ≤ us.length * (baseCost n + slack r) := by
      induction us with
      | nil => simp [cost]
      | cons t us ih =>
        rw [List.forall_mem_cons] at hv hc
        rw [List.flatMap_cons, cost_append, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _)]
        exact Nat.add_le_add (near_ends π (by omega) hp hv.1 hc.1) (ih hv.2 hc.2)
    exact hu ts h hs

/-! ### From 3-coloring to triples -/

open Cslib.Complexity.Karp BitstringEncoding

-- Color `j` is available at `i` if `3*i+j` is on the side of the reference column `3*n`.
-- A split vertex triple always offers a color. Splitting each edge triple rules out a color
-- available at both endpoints. In the other direction, offer just the assigned color.
private def vertex (i : ℕ) : Triple := (3 * i, 3 * i + 1, 3 * i + 2)

private def edge (n : ℕ) (e : Pair) (j : ℕ) : Triple := (3 * e.1 + j, 3 * e.2 + j, 3 * n)

private def triples (n : ℕ) (es : List Pair) : List Triple :=
  (List.range n).map vertex ++ es.flatMap fun e => (List.range 3).map (edge n e)

private theorem mem_triples {es : List Pair} {t : Triple} : t ∈ triples n es ↔
    (∃ i < n, vertex i = t) ∨ ∃ e ∈ es, ∃ j < 3, edge n e j = t := by
  simp only [triples, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]

private theorem triples_iff {es : List Pair} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ s, ∀ t ∈ triples n es, Split s t) ↔ ∃ f, ColProper f es := by
  constructor
  · rintro ⟨s, hs⟩
    have hav (i : ℕ) : ∃ j : Fin 3, i < n → s (3 * i + j.val) = s (3 * n) := by
      by_cases hi : i < n
      · have ht := hs _ (mem_triples.mpr (.inl ⟨i, hi, rfl⟩))
        simp only [Split, vertex] at ht
        by_cases h₀ : s (3 * i) = s (3 * n)
        · exact ⟨0, fun _ => h₀⟩
        by_cases h₁ : s (3 * i + 1) = s (3 * n)
        · exact ⟨1, fun _ => h₁⟩
        refine ⟨2, fun _ => ?_⟩
        change s (3 * i + 2) = s (3 * n)
        cases hz : s (3 * n) <;> simp only [hz, Bool.not_eq_false, Bool.not_eq_true] at h₀ h₁ <;>
          simpa [h₀, h₁] using ht
      · exact ⟨0, fun hi' => (hi hi').elim⟩
    choose f hf using hav
    refine ⟨f, fun e he hsame => ?_⟩
    have hu := hf _ (h e he).1
    rw [hsame] at hu
    have hv := hf _ (h e he).2
    exact hs _ (mem_triples.mpr (.inr ⟨e, he, _, (f e.2).isLt, rfl⟩)) ⟨hu.trans hv.symm, hv⟩
  · rintro ⟨f, hf⟩
    let s (v : ℕ) := decide (v = 3 * n ∨ v % 3 = (f (v / 3)).val)
    have hs (i j : ℕ) (hi : i < n) (hj : j < 3) :
        s (3 * i + j) = true ↔ j = (f i).val := by
      simp [s, show 3 * i + j ≠ 3 * n by omega, show (3 * i + j) % 3 = j by omega,
        show (3 * i + j) / 3 = i by omega]
    refine ⟨s, fun t ht => ?_⟩
    rcases mem_triples.mp ht with ⟨i, hi, rfl⟩ | ⟨e, he, j, hj, rfl⟩
    · have h₀ := hs i 0 hi (by decide)
      have h₁ := hs i 1 hi (by decide)
      have h₂ := hs i 2 hi (by decide)
      rintro ⟨h₀₁, h₁₂⟩
      change s (3 * i) = s (3 * i + 1) at h₀₁
      change s (3 * i + 1) = s (3 * i + 2) at h₁₂
      rw [Nat.add_zero, h₀₁, h₁₂] at h₀
      rw [h₁₂] at h₁
      cases hc : s (3 * i + 2) <;> simp [hc] at h₀ h₁ h₂ <;> omega
    · rintro ⟨hu, hv⟩
      have hz : s (3 * n) = true := by simp [s]
      have a := (hs e.1 j (h e he).1 hj).mp (hu.trans (hv.trans hz))
      have b := (hs e.2 j (h e he).2 hj).mp (hv.trans hz)
      exact hf e he (Fin.ext (a.symm.trans b))

private def target (n : ℕ) (es : List Pair) := instanceOf (3 * n + 1) (triples n es)

private theorem target_correct {es : List Pair} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = consecutiveOnesMatrixAugmentationDec (bitEncode (target n es)) := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(h e he).1, (h e he).2.1⟩
  have hv : ∀ t ∈ triples n es, Valid (3 * n + 1) t := by
    intro t ht
    rcases mem_triples.mp ht with ⟨i, hi, rfl⟩ | ⟨e, he, j, hj, rfl⟩
    · simp only [Valid, vertex]; omega
    · have := hb e he
      simp only [Valid, edge]; omega
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hb,
    colorable_iff_exists_colProper h]
  simp only [consecutiveOnesMatrixAugmentationDec, bitDecode_bitEncode, decide_eq_true_eq,
    target, instance_wf, true_and, instance_iff hv, triples_iff hb]

/-! ### Polynomial-time construction: numerical bounds

All loop bounds and even the final budget can be produced in unary. Use word lengths for
these counters, so the sum of a family is the length of a concatenation. The output instance
uses the usual binary encodings of the width and the budget.
-/

open ComplexityTheory Computability Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polySize)

private def Tally (a : Word → ℕ) : Prop :=
  ∃ w : Word → Word, IsPolyTime w ∧ ∀ x, (w x).length = a x

variable {a b : Word → ℕ}

private theorem tally_length {w : Word → Word} (h : IsPolyTime w) : Tally (fun x => (w x).length) :=
  ⟨w, h, fun _ => rfl⟩

private theorem tally_const (k : ℕ) : Tally (fun _ => k) :=
  ⟨_, polyConst (List.replicate k false), fun _ => List.length_replicate⟩

private theorem Tally.rest (ha : Tally a) : Tally fun x => a (afterFrame x) := by
  obtain ⟨w, hw, he⟩ := ha
  exact ⟨_, polyAfterFrame.comp hw, fun x => he _⟩

private theorem Tally.zeros (ha : Tally a) : IsPolyTime (fun x => List.replicate (a x) false) := by
  obtain ⟨w, hw, he⟩ := ha
  simpa only [Function.comp_def, Polynomial.eval_X, he] using hw.comp (polySize Polynomial.X)

private theorem Tally.code (ha : Tally a) : IsPolyTime (fun x => encodeNat (a x)) := by
  obtain ⟨w, hw, he⟩ := ha
  have h (p : Word) : firstFrame (delimit p) = p := by simpa using firstFrame_delimit p []
  simpa only [Function.comp_def, h, he] using
    (hw.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame

private theorem Tally.eq (ha : Tally a) (hb : Tally b) :
    IsPolyTime (fun x => decide (a x = b x)) := by
  simpa only [decode_encodeNat] using polyNatEq ha.code hb.code

private theorem Tally.add (ha : Tally a) (hb : Tally b) : Tally fun x => a x + b x := by
  obtain ⟨u, hu, h₁⟩ := ha
  obtain ⟨v, hv, h₂⟩ := hb
  exact ⟨_, polyAppend hu hv, fun x => by simp only [List.length_append, h₁, h₂]⟩

private theorem Tally.sum (ha : Tally a) {f : Word → ℕ → ℕ}
    (hf : Tally fun s => f (afterFrame s) (firstFrame s).length) :
    Tally fun x => ∑ i ∈ Finset.range (a x), f x i := by
  refine ⟨_, polyFlatMapRange ha.zeros (f := fun x i => List.replicate (f x i) false) hf.zeros,
    fun x => ?_⟩
  simp only [List.length_flatMap, List.length_replicate, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]

private theorem Tally.mul (ha : Tally a) (hb : Tally b) : Tally fun x => a x * b x := by
  simpa using ha.sum (f := fun x _ => b x) hb.rest

private theorem Tally.sub (ha : Tally a) (hb : Tally b) : Tally fun x => a x - b x := by
  have h (i j : ℕ) : (∑ k ∈ Finset.range i, if k < j then 0 else 1) = i - j := by
    induction i with
    | zero => simp
    | succ i ih => rw [Finset.sum_range_succ, ih]; split <;> omega
  simp_rw [← h]
  apply ha.sum
  have ht := polyNatLt (tally_length polyFirstFrame).code hb.rest.code
  simp only [decode_encodeNat] at ht
  refine ⟨_, polyIte ht (polyConst []) (polyConst [false]), fun x => ?_⟩
  simp only [decide_eq_true_eq]
  split <;> rfl

private theorem tally_total (ha : Tally a) : Tally fun s => total (a s) := by
  apply ha.sum
  apply ha.rest.sum
  have hi := (tally_length polyFirstFrame).rest
  have hj := tally_length polyFirstFrame
  exact (((hi.sub hj).sub (tally_const 1)).add ((hj.sub hi).sub (tally_const 1)))

private theorem tally_width (ha : Tally a) (hb : Tally b) : Tally fun s => width (a s) (b s) :=
  ((hb.mul (((tally_const 4).mul ha).add (tally_const 3))).add ((tally_const 2).mul ha)).add
    (tally_const 6)

private theorem tally_budget (ha : Tally a) (hb : Tally b) : Tally fun s => budget (a s) (b s) := by
  have hw := tally_width ha hb
  have hc := ((tally_const 3).mul (tally_total hw)).sub ((tally_const 2).mul hw)
  exact (hb.mul (hc.add (((tally_const 4).mul ha).add (tally_const 3)))).add (tally_const 1)

/-! ### Tabulating the rows -/

private def emit (n : ℕ) (p : Pair) := delimit (bitEncode (row n p))

private theorem poly_emit {u v : Word → ℕ} (ha : Tally a) (hu : Tally u) (hv : Tally v) :
    IsPolyTime (fun x => emit (a x) (u x, v x)) := by
  have hr : IsPolyTime (fun x => bitEncode (row (a x) (u x, v x))) := by
    simp only [row, bitEncode_eq_flatMap, List.flatMap_map, Bool.decide_or]
    apply polyFlatMapRange ha.zeros
    have hj := tally_length polyFirstFrame
    exact ((IsPolyTime.combine Bool.or (hj.eq hu.rest) (hj.eq hv.rest)).comp polyEncode).comp
      polyDelimit
  exact hr.comp polyDelimit

private theorem emit_except (n u v : ℕ) :
    (except n u v).flatMap (emit n) = (List.range n).flatMap fun i => (List.range n).flatMap
      fun j => if i = u ∧ j = v then [] else emit n (i, j) := by
  have he (ps : List Pair) : (ps.filter fun p => p != (u, v)).flatMap (emit n) =
      ps.flatMap fun p => if p = (u, v) then [] else emit n p := by
    induction ps with
    | nil => rfl
    | cons p ps ih => by_cases h : p = (u, v) <;> simp [h, ih]
  have hd : (square n).Nodup := List.nodup_range.product List.nodup_range
  rw [except, hd.erase_eq_filter, he]
  unfold square
  change List.flatMap _ (List.product _ _) = _
  simp only [List.product, List.flatMap_assoc, List.flatMap_map, Prod.mk.injEq]

private theorem poly_except {u v : Word → ℕ} (ha : Tally a) (hu : Tally u) (hv : Tally v) :
    IsPolyTime (fun x => (except (a x) (u x) (v x)).flatMap (emit (a x))) := by
  simp only [emit_except]
  apply polyFlatMapRange ha.zeros
  apply polyFlatMapRange ha.rest.zeros
  have hi := (tally_length polyFirstFrame).rest
  have hj := tally_length polyFirstFrame
  have ht := IsPolyTime.combine Bool.and (hi.eq hu.rest.rest) (hj.eq hv.rest.rest)
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using
    polyIte ht (polyConst []) (poly_emit ha.rest.rest hi hj)

private def emitBlock (n : ℕ) (t : Triple) := (block n t).flatMap (emit n)

private theorem poly_block {u v w : Word → ℕ} (ha : Tally a) (hu : Tally u) (hv : Tally v)
    (hw : Tally w) : IsPolyTime (fun x => emitBlock (a x) (u x, v x, w x)) := by
  simp only [emitBlock, block, List.flatMap_append]
  exact polyAppend (polyAppend (poly_except ha hu hv) (poly_except ha hv hw)) (poly_except ha hw hu)

-- Use the same bounds for the two outer loops and the budget computation.
private theorem triples_length (n : ℕ) (es : List Pair) :
    (triples n es).length = n + es.length * 3 := by
  simp [triples, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem poly_triples {u v : Word → ℕ → ℕ} {m : Word → ℕ} (ha : Tally a) (hb : Tally b)
    (hm : Tally m) (hu : Tally fun s => u (afterFrame s) (firstFrame s).length)
    (hv : Tally fun s => v (afterFrame s) (firstFrame s).length) :
    IsPolyTime (fun x => (triples (b x) ((List.range (m x)).map fun i => (u x i, v x i))).flatMap
      (emitBlock (a x))) := by
  simp only [triples, List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
  apply polyAppend
  · apply polyFlatMapRange hb.zeros
    have hi := (tally_const 3).mul (tally_length polyFirstFrame)
    exact poly_block ha.rest hi (hi.add (tally_const 1)) (hi.add (tally_const 2))
  · apply polyFlatMapRange hm.zeros
    apply polyFlatMapRange (tally_const 3).zeros
    have hj := tally_length polyFirstFrame
    exact poly_block ha.rest.rest (((tally_const 3).mul hu.rest).add hj)
      (((tally_const 3).mul hv.rest).add hj) ((tally_const 3).mul hb.rest.rest)

private theorem poly_target {u v : Word → ℕ → ℕ} {m : Word → ℕ} (hb : Tally b)
    (hm : Tally m) (hu : Tally fun s => u (afterFrame s) (firstFrame s).length)
    (hv : Tally fun s => v (afterFrame s) (firstFrame s).length) :
    IsPolyTime (fun x =>
      bitEncode (target (b x) ((List.range (m x)).map fun i => (u x i, v x i)))) := by
  let ts (x : Word) := triples (b x) ((List.range (m x)).map fun i => (u x i, v x i))
  have ht : Tally fun x => (ts x).length := by
    simp only [ts, triples_length, List.length_map, List.length_range]
    exact hb.add (hm.mul (tally_const 3))
  have hr := ((tally_const 3).mul hb).add (tally_const 1)
  have hw := tally_width hr ht
  have rows := poly_triples (u := u) (v := v) hw hb hm hu hv
  have he (n : ℕ) (us : List Triple) : bitEncode ((us.flatMap (block n)).map (row n)) =
      us.flatMap (emitBlock n) := by
    rw [bitEncode_eq_flatMap, List.flatMap_map, List.flatMap_assoc]; rfl
  simp_rw [← he] at rows
  exact polyPack hw.code (polyPack rows (tally_budget hr ht).code)

/-! ### Reading the unary graph on the range of `reduceCol` -/

open FrameMap

-- Select alternate unary fields, turning each retained field into a frame of zeros. Starting
-- with `false` retains the first endpoints; `true` retains the header and second endpoints.
private def fields (q : Bool) : Word → Word :=
  scan (fun keep b => if b then (keep, if keep then [true, false] else [])
    else (!keep, if keep then [false] else [])) (fun _ => []) q

private theorem fields_one (q : Bool) (k : ℕ) (x : Word) :
    fields q (List.replicate k true ++ false :: x) =
      (if q then delimit (List.replicate k false) else []) ++ fields (!q) x := by
  induction k with
  | zero => cases q <;> rfl
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ]
    cases q
    · exact ih
    · exact congrArg (fun w => true :: false :: w) ih

private def frames (ns : List ℕ) := ((ns.map fun k => List.replicate k false).map delimit).flatten

private theorem fields_edges (q : Bool) (es : List Pair) :
    fields q (edgeBits es) = frames (es.map fun p => if q then p.1 else p.2) := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    have h : edgeBits (p :: ps) = List.replicate p.1 true ++ false ::
        (List.replicate p.2 true ++ false :: edgeBits ps) := by simp [edgeBits]
    rw [h, fields_one, fields_one, Bool.not_not, ih]
    cases q <;> simp [frames]

private def atIndex (x : Word) (j : ℕ) := (frameAt (encodeNat j) x).length

private def graphMap (x : Word) :=
  let n := (firstFrame (fields true x)).length
  let u := fields false x
  let v := afterFrame (fields true x)
  bitEncode (target n ((List.range (frameMarks u).length).map fun i => (atIndex u i, atIndex v i)))

private theorem graphMap_poly : IsPolyTime graphMap := by
  have hf (q : Bool) : IsPolyTime (fields q) := polyScan _ _ _
  have hi {w : Word → Word} (hw : IsPolyTime w) :
      Tally fun s => atIndex (w (afterFrame s)) (firstFrame s).length :=
    tally_length (polyFrameAt (tally_length polyFirstFrame).code (polyAfterFrame.comp hw))
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  exact poly_target (u := fun x => atIndex (fields false x))
    (v := fun x => atIndex (afterFrame (fields true x)))
    (tally_length ((hf true).comp polyFirstFrame)) (tally_length ((hf false).comp hm))
    (hi (hf false)) (hi ((hf true).comp polyAfterFrame))

private theorem graphMap_encode (n : ℕ) (es : List Pair) :
    graphMap (encodeE n es) = bitEncode (target n es) := by
  have h (f : Pair → ℕ) (i : ℕ) (hi : i < es.length) :
      atIndex (frames (es.map f)) i = f es[i] := by
    rw [atIndex, frameAt, frames, undelimitBlocks_flatten_delimit]
    simp [decode_encodeNat, List.getD_eq_getElem?_getD, hi]
  have hu : fields false (encodeE n es) = frames (es.map Prod.fst) := by
    rw [encodeE_eq, fields_one, fields_edges]; rfl
  have hv : fields true (encodeE n es) = delimit (List.replicate n false) ++
      frames (es.map Prod.snd) := by rw [encodeE_eq, fields_one, fields_edges]; rfl
  have hm : (frameMarks (frames (es.map Prod.fst))).length = es.length := by
    rw [frames, frameMarks_frames]; simp
  simp only [graphMap, hu, hv, hm, firstFrame_delimit, afterFrame_delimit, List.length_replicate]
  congr 2
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [h _ _ hi]

/-- **SAT reduces to CONSECUTIVE ONES MATRIX AUGMENTATION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR16]; Booth (1975). -/
public theorem satDec_polyManyOneRed_consecutiveOnesMatrixAugmentation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consecutiveOnesMatrixAugmentationDec := by
  refine ⟨graphMap ∘ reduceCol, isPolyTime_reduceCol.comp graphMap_poly, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, graphMap_encode]
  exact target_correct hb

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation
