/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumLinearArrangementDefs
public import CSLibExt.Complexity.NPComplete.RootedTreeArrangementDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumLinearArrangement
import CSLibExt.Complexity.NPComplete.RootedTreeArrangement.Membership
import CSLibExt.Complexity.NPComplete.RootedTreeArrangement.PrefixLayout
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MINIMUM LINEAR ARRANGEMENT reduces to ROOTED TREE ARRANGEMENT

`minimumLinearArrangementDec_polyManyOneRed_rootedTreeArrangement` states the reduction, and
`ofLinearArrangement` is the map on bitstrings. A well-formed instance `(n, E, K)` of MINIMUM
LINEAR ARRANGEMENT goes to the instance of ROOTED TREE ARRANGEMENT with

* a clique on the vertices `0, …, m - 1`, where `m = 2 * |E| + 4`;
* for the `k`-th edge of `E`, a vertex `m + k` joined to the two vertices of the clique that stand
  for the ends of the edge, where an endpoint `v` is represented by the number of endpoints smaller
  than `v`, counted with repetitions;
* the bound `c + 2 * |E| + K`, where `c` is the sum of the distances between all pairs of vertices
  of a path on `m` vertices.

The size of this instance does not depend on `n`, which is given in binary. Undecodable and
malformed inputs go to a malformed instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Finset
open MinimumLinearArrangement (MinimumLinearArrangementInstance MinimumLinearArrangementFeasible
  minimumLinearArrangementDec sum_idxOf)

private abbrev Bits := List Bool

/-! ### Positions on a line -/

-- Lining up the numbers below `n` by an injective labeling of some of them, the others last,
-- does not increase the distance between any two labeled numbers.
private theorem exists_ordering {n : ℕ} {S : Set ℕ} (hS : ∀ v ∈ S, v < n) {p : ℕ → ℕ}
    (hp : Set.InjOn p S) : ∃ l : List ℕ, l.Perm (List.range n) ∧ ∀ u ∈ S, ∀ v ∈ S,
      Nat.dist (l.idxOf u) (l.idxOf v) ≤ Nat.dist (p u) (p v) := by
  classical
  let M := ∑ v ∈ range n, p v
  have hM {v : ℕ} (hv : v ∈ S) : p v ≤ M :=
    single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_range.mpr (hS v hv))
  let q (v : ℕ) := if v ∈ S then p v else M + v + 1
  have hq : Function.Injective q := by
    intro u v h
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [q, hu, hv, ite_true, ite_false] at h
    · exact hp hu hv h
    · have := hM hu
      omega
    · have := hM hv
      omega
    · omega
  let l := (List.range n).mergeSort fun a b => q a ≤ q b
  have hl : l.Perm (List.range n) := List.mergeSort_perm _ _
  have hsorted : l.Pairwise fun a b => q a < q b :=
    ((List.pairwise_mergeSort' (r := fun a b => q a ≤ q b) _).and
      (hl.nodup_iff.mpr List.nodup_range)).imp fun h => h.1.lt_of_ne fun he => h.2 (hq he)
  have step (i d : ℕ) (hd : i + d < l.length) : q (l[i]'(by omega)) + d ≤ q l[i + d] := by
    induction d with
    | zero => simp
    | succ d ih =>
      have := List.pairwise_iff_getElem.mp hsorted (i + d) (i + (d + 1)) (by omega) hd (by omega)
      have := ih (by omega)
      omega
  refine ⟨l, hl, fun u hu v hv => ?_⟩
  have hu' : l.idxOf u < l.length :=
    List.idxOf_lt_length_iff.mpr (hl.mem_iff.mpr (List.mem_range.mpr (hS u hu)))
  have hv' : l.idxOf v < l.length :=
    List.idxOf_lt_length_iff.mpr (hl.mem_iff.mpr (List.mem_range.mpr (hS v hv)))
  have hqu : q l[l.idxOf u] = p u := by rw [List.getElem_idxOf]; exact ite_eq_left hu
  have hqv : q l[l.idxOf v] = p v := by rw [List.getElem_idxOf]; exact ite_eq_left hv
  unfold Nat.dist
  rcases le_total (l.idxOf u) (l.idxOf v) with h | h
  · have := step (l.idxOf u) (l.idxOf v - l.idxOf u) (by omega)
    simp only [Nat.add_sub_cancel' h, hqu, hqv] at this
    omega
  · have := step (l.idxOf v) (l.idxOf u - l.idxOf v) (by omega)
    simp only [Nat.add_sub_cancel' h, hqu, hqv] at this
    omega

-- A linear arrangement amounts to distinct positions for the endpoints of edges.
private theorem linear_feasible_iff {n K : ℕ} {E : List (ℕ × ℕ)}
    (hw : MinimumLinearArrangement.WellFormed (n, E, K)) :
    MinimumLinearArrangementFeasible (n, E, K) ↔
      ∃ p : ℕ → ℕ, Set.InjOn p {v | v ∈ endpoints E} ∧
        (E.map fun e => Nat.dist (p e.1) (p e.2)).sum ≤ K := by
  have hb : ∀ v ∈ endpoints E, v < n := fun v hv =>
    endpoints_lt (fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩) hv
  constructor
  · rintro ⟨l, hl, hc⟩
    exact ⟨l.idxOf, fun u hu v _ h =>
      (List.idxOf_inj (hl.mem_iff.mpr (List.mem_range.mpr (hb u hu)))).mp h, hc⟩
  · rintro ⟨p, hp, hc⟩
    obtain ⟨l, hl, hd⟩ := exists_ordering hb hp
    exact ⟨l, hl, (List.sum_le_sum fun e he =>
      hd _ (mem_endpoints he).1 _ (mem_endpoints he).2).trans hc⟩

/-! ### Distances between all pairs of vertices -/

-- The sum of the distances between all pairs of vertices of a path on `m` vertices.
private def pathCost (m : ℕ) : ℕ := ∑ i ∈ range m, ∑ j ∈ range i, (j + 1)

-- Twice the sum over unordered pairs is the sum over ordered pairs.
private theorem two_mul_pairs (p : ℕ → ℕ) (m : ℕ) :
    2 * ∑ i ∈ range m, ∑ j ∈ range i, Nat.dist (p j) (p i) =
      ∑ i ∈ range m, ∑ j ∈ range m, Nat.dist (p i) (p j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sum_range_succ, sum_add_distrib, Nat.dist_self, mul_add, ih]
    rw [sum_congr rfl fun j _ => Nat.dist_comm (p m) (p j)]
    ring

private theorem pairs_idxOf {m : ℕ} {l : List ℕ} (hl : l.Perm (List.range m)) :
    ∑ i ∈ range m, ∑ j ∈ range i, Nat.dist (l.idxOf j) (l.idxOf i) = pathCost m := by
  have hid : pathCost m = ∑ i ∈ range m, ∑ j ∈ range i, Nat.dist (id j) (id i) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    unfold Nat.dist
    dsimp only [id_eq]
    omega
  have h : ∑ i ∈ range m, ∑ j ∈ range m, Nat.dist (l.idxOf i) (l.idxOf j) =
      ∑ i ∈ range m, ∑ j ∈ range m, Nat.dist (id i) (id j) := by
    rw [← sum_idxOf hl fun i => ∑ j ∈ range m, Nat.dist (id i) (id j)]
    exact sum_congr rfl fun i _ => sum_idxOf hl fun j => Nat.dist (l.idxOf i) j
  rw [← two_mul_pairs, ← two_mul_pairs] at h
  omega

-- Vertices at distinct positions are in total at least as far apart as those of a path.
private theorem pathCost_le {m : ℕ} {p : ℕ → ℕ} (hp : Set.InjOn p {i | i < m}) :
    pathCost m ≤ ∑ i ∈ range m, ∑ j ∈ range i, Nat.dist (p j) (p i) := by
  obtain ⟨l, hl, hd⟩ := exists_ordering (fun _ hv => hv) hp
  rw [← pairs_idxOf hl]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have hi := mem_range.mp hi
  exact hd j ((mem_range.mp hj).trans hi) i hi

-- If `q` takes the values `0` and `c` and there are at least four vertices, then the values of `q`
-- at all pairs of vertices differ by at least `2 * c` in total.
private theorem two_mul_le_pairs {m c : ℕ} (hm : 4 ≤ m) {q : ℕ → ℕ} {i j : ℕ} (hi : i < m)
    (hj : j < m) (h₀ : q i = 0) (hc : q j = c) :
    2 * c ≤ ∑ i ∈ range m, ∑ j ∈ range i, Nat.dist (q j) (q i) := by
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · simp
  have hne : i ≠ j := by
    rintro rfl
    omega
  have h₁ : ∑ x ∈ {i, j}, ∑ y ∈ range m, Nat.dist (q x) (q y) ≤
      ∑ x ∈ range m, ∑ y ∈ range m, Nat.dist (q x) (q y) :=
    sum_le_sum_of_subset (insert_subset (mem_range.mpr hi)
      (singleton_subset_iff.mpr (mem_range.mpr hj)))
  have h₂ : ∑ y ∈ range m, c ≤ ∑ y ∈ range m, (Nat.dist (q i) (q y) + Nat.dist (q j) (q y)) := by
    refine sum_le_sum fun y _ => ?_
    rw [h₀, hc]
    unfold Nat.dist
    omega
  rw [sum_pair hne, ← sum_add_distrib, ← two_mul_pairs] at h₁
  rw [sum_const, card_range, smul_eq_mul] at h₂
  have := Nat.mul_le_mul_right c hm
  omega

-- Let `D` be injective on the numbers below `m`, and let it skip the levels in `L`, each of which
-- lies between two of its values. Leaving the levels in `L` out of `D` gives an injective `p` that
-- does not increase distances. The distances of `D` exceed those of a path by at least `2 * #L`.
private theorem exists_compressed {m : ℕ} (hm : 4 ≤ m) {D : ℕ → ℕ} (hD : Set.InjOn D {i | i < m})
    {L : Finset ℕ} (hL : ∀ t ∈ L, (∀ i < m, D i ≠ t) ∧ (∃ i < m, D i < t) ∧ ∃ i < m, t < D i) :
    ∃ p : ℕ → ℕ, Set.InjOn p {i | i < m} ∧
      (∀ i < m, ∀ j < m, Nat.dist (p i) (p j) ≤ Nat.dist (D i) (D j)) ∧
        pathCost m + 2 * #L ≤ ∑ i ∈ range m, ∑ j ∈ range i, Nat.dist (D j) (D i) := by
  let Q (t : ℕ) := #{s ∈ L | s < t}
  let p (i : ℕ) := D i - Q (D i)
  have hpQ (i : ℕ) : p i + Q (D i) = D i := Nat.sub_add_cancel
    ((card_le_card fun s hs => mem_range.mpr (mem_filter.mp hs).2).trans (card_range _).le)
  have hlt {i j : ℕ} (hi : i < m) (hij : D i < D j) : Q (D i) ≤ Q (D j) ∧ p i < p j := by
    refine ⟨card_le_card fun s hs => ?_, ?_⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.trans hij⟩
    · have hsub : {s ∈ L | s < D j} ⊆ {s ∈ L | s < D i} ∪ Ioo (D i) (D j) := fun s hs => by
        obtain ⟨h₁, h₂⟩ := mem_filter.mp hs
        rcases lt_or_gt_of_ne ((hL s h₁).1 i hi) with h | h
        · exact mem_union_right _ (mem_Ioo.mpr ⟨h, h₂⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨h₁, h⟩)
      have h : Q (D j) ≤ Q (D i) + (D j - D i - 1) :=
        (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [Nat.card_Ioo]))
      have hi' := hpQ i
      have hj' := hpQ j
      omega
  have hdist {i j : ℕ} (hi : i < m) (hj : j < m) :
      Nat.dist (D i) (D j) = Nat.dist (p i) (p j) + Nat.dist (Q (D i)) (Q (D j)) := by
    have hi' := hpQ i
    have hj' := hpQ j
    unfold Nat.dist
    rcases lt_trichotomy (D i) (D j) with hij | hij | hij
    · have := hlt hi hij
      omega
    · rw [hij] at hi' ⊢
      omega
    · have := hlt hj hij
      omega
  have hp : Set.InjOn p {i | i < m} := fun i hi j hj h => hD hi hj <| by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hij | hij
    · exact (hlt hi hij).2.ne h
    · exact (hlt hj hij).2.ne' h
  refine ⟨p, hp, fun i hi j hj => (Nat.le_add_right _ _).trans (hdist hi hj).ge, ?_⟩
  have hsum : ∑ i ∈ range m, ∑ j ∈ range i, Nat.dist (D j) (D i) =
      ∑ i ∈ range m, ∑ j ∈ range i, Nat.dist (p j) (p i) +
        ∑ i ∈ range m, ∑ j ∈ range i, Nat.dist (Q (D j)) (Q (D i)) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have hi := mem_range.mp hi
    exact hdist ((mem_range.mp hj).trans hi) hi
  rw [hsum]
  refine Nat.add_le_add (pathCost_le hp) ?_
  -- No level of `L` lies below the least value of `D`, and all of them lie below the greatest.
  have hne : (range m).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image (range m) D hne
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range m) D hne
  refine two_mul_le_pairs hm (q := fun v => Q (D v)) (mem_range.mp hi) (mem_range.mp hj) ?_ ?_
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun s hs => ?_)
    obtain ⟨v, hv, hlt⟩ := (hL s hs).2.1
    exact ((hmin v (mem_range.mpr hv)).trans hlt.le).not_gt
  · refine congrArg card (filter_eq_self.mpr fun s hs => ?_)
    obtain ⟨v, hv, hlt⟩ := (hL s hs).2.2
    exact hlt.trans_le (hmax v (mem_range.mpr hv))

/-! ### The target instance -/

private def cliqueEdges (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => (List.range i).map fun j => (j, i)

-- The vertex `m + k` is joined to the vertices `a k` and `b k` of the clique.
private def linkEdges (m e : ℕ) (a b : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range e).flatMap fun k => [(a k, m + k), (b k, m + k)]

-- The instance for the edges `{a k, b k}`, `k < e`, on the vertices below `m`.
private def target (m e : ℕ) (a b : ℕ → ℕ) (K : ℕ) : RootedTreeArrangementInstance :=
  (m + e, cliqueEdges m ++ linkEdges m e a b, pathCost m + 2 * e + K)

private theorem mem_cliqueEdges {m : ℕ} {d : ℕ × ℕ} :
    d ∈ cliqueEdges m ↔ d.1 < d.2 ∧ d.2 < m := by
  simp only [cliqueEdges, List.mem_flatMap, List.mem_map, List.mem_range, Prod.ext_iff]
  constructor
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩
    exact ⟨hj, hi⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨d.2, h₂, d.1, h₁, rfl, rfl⟩

private theorem mem_linkEdges {m e : ℕ} {a b : ℕ → ℕ} {d : ℕ × ℕ} :
    d ∈ linkEdges m e a b ↔ ∃ k < e, d = (a k, m + k) ∨ d = (b k, m + k) := by
  simp [linkEdges]

private theorem target_wellFormed {m e : ℕ} {a b : ℕ → ℕ} (K : ℕ) (hm : 4 ≤ m)
    (h : ∀ k < e, a k < m ∧ b k < m ∧ a k ≠ b k) : WellFormed (target m e a b K) := by
  have hlt (d : ℕ × ℕ) (hd : d ∈ cliqueEdges m ++ linkEdges m e a b) :
      d.1 < d.2 ∧ d.2 < m + e := by
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨h₁, h₂⟩ := mem_cliqueEdges.mp hd
      omega
    · obtain ⟨k, hk, rfl | rfl⟩ := mem_linkEdges.mp hd <;> have := h k hk <;> dsimp only <;> omega
  have hnd : (cliqueEdges m ++ linkEdges m e a b).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩,
      List.nodup_flatMap.mpr ⟨fun k hk => ?_, ?_⟩, fun d hd d' hd' he => ?_⟩
    · exact List.nodup_range.map fun _ _ h => congrArg Prod.fst h
    · refine List.nodup_range.imp fun hne d hd hd' => hne ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
      obtain ⟨_, _, he⟩ := List.mem_map.mp hd'
      exact (congrArg Prod.snd he).symm
    · simpa using (h k (List.mem_range.mp hk)).2.2
    · refine List.nodup_range.imp fun {k k'} hne d hd hd' => hne ?_
      have h₁ : d.2 = m + k := by rcases List.mem_pair.mp hd with rfl | rfl <;> rfl
      have h₂ : d.2 = m + k' := by rcases List.mem_pair.mp hd' with rfl | rfl <;> rfl
      omega
    · subst he
      have := (mem_cliqueEdges.mp hd).2
      obtain ⟨k, -, rfl | rfl⟩ := mem_linkEdges.mp hd' <;> dsimp only at this <;> omega
  refine ⟨⟨hnd, fun d hd => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hlt d hd
    exact ⟨h₁.trans h₂, h₂, h₁.ne, fun hr => (hlt _ hr).1.not_gt h₁⟩
  · have : 1 ≤ pathCost m :=
      single_le_sum (f := fun i => ∑ j ∈ range i, (j + 1)) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega : 1 < m))
    change 0 < pathCost m + 2 * e + K
    omega

private theorem sum_flatMap_range (n : ℕ) (g : ℕ → List (ℕ × ℕ)) (F : ℕ × ℕ → ℕ) :
    (((List.range n).flatMap g).map F).sum = ∑ i ∈ range n, ((g i).map F).sum := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

private theorem target_sum (m e : ℕ) (a b : ℕ → ℕ) (F : ℕ × ℕ → ℕ) :
    ((cliqueEdges m ++ linkEdges m e a b).map F).sum =
      (∑ i ∈ range m, ∑ j ∈ range i, F (j, i)) +
        ∑ k ∈ range e, (F (a k, m + k) + F (b k, m + k)) := by
  rw [List.map_append, List.sum_append, cliqueEdges, linkEdges, sum_flatMap_range,
    sum_flatMap_range]
  exact congrArg₂ _ (sum_congr rfl fun i _ => by rw [List.map_map]; rfl)
    (sum_congr rfl fun k _ => by simp)

private theorem sum_two_add (e : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ range e, (2 + f k) = 2 * e + ∑ k ∈ range e, f k := by
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_comm]

private theorem replicate_prefix {i j : ℕ} (h : i ≤ j) :
    List.replicate i 0 <+: List.replicate j 0 :=
  ⟨List.replicate (j - i) 0, by rw [← List.replicate_add, Nat.add_sub_cancel' h]⟩

-- Positions for the ends of the edges give an arrangement of the target.
private theorem target_feasible {m e K : ℕ} {a b : ℕ → ℕ} (hm : 4 ≤ m)
    (h : ∀ k < e, a k < m ∧ b k < m ∧ a k ≠ b k) {p : ℕ → ℕ}
    (hp : Set.InjOn p {v | ∃ k < e, v = a k ∨ v = b k})
    (hc : ∑ k ∈ range e, Nat.dist (p (a k)) (p (b k)) ≤ K) :
    RootedTreeArrangementFeasible (target m e a b K) := by
  obtain ⟨l, hl, hd⟩ := exists_ordering (n := m) (S := {v | ∃ k < e, v = a k ∨ v = b k}) (by
    rintro v ⟨k, hk, rfl | rfl⟩
    exacts [(h k hk).1, (h k hk).2.1]) hp
  -- The clique is a path from the root, and `m + k` is a leaf at the lower of `a k` and `b k`.
  let W (v : ℕ) : List ℕ := if v < m then List.replicate (l.idxOf v) 0 else
    List.replicate (max (l.idxOf (a (v - m))) (l.idxOf (b (v - m)))) 0 ++ [v - m + 1]
  have hW₁ {v : ℕ} (hv : v < m) : W v = List.replicate (l.idxOf v) 0 := ite_eq_left hv
  have hW₂ {v : ℕ} (hv : ¬v < m) : W v =
      List.replicate (max (l.idxOf (a (v - m))) (l.idxOf (b (v - m)))) 0 ++ [v - m + 1] :=
    ite_eq_right hv
  have hW₃ (k : ℕ) : W (m + k) =
      List.replicate (max (l.idxOf (a k)) (l.idxOf (b k))) 0 ++ [k + 1] := by
    rw [hW₂ (by omega), Nat.add_sub_cancel_left]
  refine feasible_of_prefixLayout (W := W) (target_wellFormed K hm h) (by omega) ⟨?_, ?_, ?_⟩
  · intro u _ v _ huv
    by_cases hu : u < m <;> by_cases hv : v < m
    · rw [hW₁ hu, hW₁ hv] at huv
      have hi := congrArg List.length huv
      rw [List.length_replicate, List.length_replicate] at hi
      exact (List.idxOf_inj (hl.mem_iff.mpr (List.mem_range.mpr hu))).mp hi
    · rw [hW₁ hu, hW₂ hv] at huv
      have hv' : v - m + 1 ∈ List.replicate (l.idxOf u) 0 := huv ▸ by simp
      exact absurd (List.eq_of_mem_replicate hv') (Nat.succ_ne_zero _)
    · rw [hW₂ hu, hW₁ hv] at huv
      have hu' : u - m + 1 ∈ List.replicate (l.idxOf v) 0 := huv ▸ by simp
      exact absurd (List.eq_of_mem_replicate hu') (Nat.succ_ne_zero _)
    · rw [hW₂ hu, hW₂ hv] at huv
      have := (List.cons.inj (List.append_inj' huv rfl).2).1
      omega
  · intro d hd'
    rcases List.mem_append.mp hd' with hd' | hd'
    · obtain ⟨h₁, h₂⟩ := mem_cliqueEdges.mp hd'
      rw [hW₁ (h₁.trans h₂), hW₁ h₂]
      exact (le_total _ _).imp replicate_prefix replicate_prefix
    · obtain ⟨k, hk, rfl | rfl⟩ := mem_linkEdges.mp hd' <;> dsimp only
      · rw [hW₁ (h k hk).1, hW₃]
        exact Or.inl ((replicate_prefix (le_max_left _ _)).trans (List.prefix_append _ _))
      · rw [hW₁ (h k hk).2.1, hW₃]
        exact Or.inl ((replicate_prefix (le_max_right _ _)).trans (List.prefix_append _ _))
  · have h₁ : ∑ i ∈ range m, ∑ j ∈ range i, Nat.dist (W j).length (W i).length = pathCost m := by
      rw [← pairs_idxOf hl]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      have hi := mem_range.mp hi
      rw [hW₁ hi, hW₁ ((mem_range.mp hj).trans hi), List.length_replicate, List.length_replicate]
    have h₂ : ∑ k ∈ range e, (Nat.dist (W (a k)).length (W (m + k)).length +
        Nat.dist (W (b k)).length (W (m + k)).length) ≤
          ∑ k ∈ range e, (2 + Nat.dist (p (a k)) (p (b k))) := by
      refine sum_le_sum fun k hk => ?_
      have hk := mem_range.mp hk
      have := hd _ ⟨k, hk, Or.inl rfl⟩ _ ⟨k, hk, Or.inr rfl⟩
      rw [hW₁ (h k hk).1, hW₁ (h k hk).2.1, hW₃, List.length_append, List.length_replicate,
        List.length_replicate, List.length_replicate, List.length_singleton]
      unfold Nat.dist at *
      omega
    rw [sum_two_add] at h₂
    refine (target_sum m e a b fun d => Nat.dist (W d.1).length (W d.2).length).le.trans ?_
    dsimp only
    omega

-- An arrangement of the target gives positions for the ends of the edges.
private theorem exists_positions {m e K : ℕ} {a b : ℕ → ℕ} (hm : 4 ≤ m)
    (h : ∀ k < e, a k < m ∧ b k < m ∧ a k ≠ b k)
    (hf : RootedTreeArrangementFeasible (target m e a b K)) :
    ∃ p : ℕ → ℕ, Set.InjOn p {i | i < m} ∧
      ∑ k ∈ range e, Nat.dist (p (a k)) (p (b k)) ≤ K := by
  obtain ⟨-, W, ⟨hinj, hcomp, hcost⟩, -⟩ := exists_prefixLayout (target_wellFormed K hm h) hf
  let D (v : ℕ) := (W v).length
  have hclique {i j : ℕ} (hij : i < j) (hj : j < m) :
      (i, j) ∈ cliqueEdges m ++ linkEdges m e a b :=
    List.mem_append_left _ (mem_cliqueEdges.mpr ⟨hij, hj⟩)
  have hlink {k : ℕ} (hk : k < e) : (a k, m + k) ∈ cliqueEdges m ++ linkEdges m e a b ∧
      (b k, m + k) ∈ cliqueEdges m ++ linkEdges m e a b :=
    ⟨List.mem_append_right _ (mem_linkEdges.mpr ⟨k, hk, Or.inl rfl⟩),
      List.mem_append_right _ (mem_linkEdges.mpr ⟨k, hk, Or.inr rfl⟩)⟩
  have hend {i : ℕ} (hi : i < m) : i ∈ endpoints (cliqueEdges m ++ linkEdges m e a b) := by
    rcases Nat.eq_zero_or_pos i with rfl | h₀
    · exact (mem_endpoints (hclique one_pos (by omega))).1
    · exact (mem_endpoints (hclique h₀ hi)).2
  -- The words of the clique form a chain, so prefixes of them of the same length are equal.
  have hchain {u v : List ℕ} (hu : ∃ i < m, u <+: W i) (hv : ∃ i < m, v <+: W i)
      (huv : u.length = v.length) : u = v := by
    obtain ⟨i, hi, hu⟩ := hu
    obtain ⟨j, hj, hv⟩ := hv
    have hij : W i <+: W j ∨ W j <+: W i := by
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact hcomp _ (hclique hij hj)
      · exact Or.inl List.prefix_rfl
      · exact (hcomp _ (hclique hij hi)).symm
    have : u <+: v ∨ v <+: u := by
      rcases hij with hij | hij
      · exact List.prefix_or_prefix_of_prefix (hu.trans hij) hv
      · exact List.prefix_or_prefix_of_prefix hu (hv.trans hij)
    exact this.elim (·.eq_of_length huv) fun h => (h.eq_of_length huv.symm).symm
  have hD : Set.InjOn D {i | i < m} := fun i hi j hj hij => hinj (hend hi) (hend hj)
    (hchain ⟨i, hi, List.prefix_rfl⟩ ⟨j, hj, List.prefix_rfl⟩ hij)
  have hne {i k : ℕ} (hi : i < m) (he : (i, m + k) ∈ cliqueEdges m ++ linkEdges m e a b) :
      D i ≠ D (m + k) := fun hd => by
    have := hinj (mem_endpoints he).1 (mem_endpoints he).2 ((hcomp _ he).elim
      (·.eq_of_length hd) fun h => (h.eq_of_length hd.symm).symm)
    dsimp only at this
    omega
  -- The edges whose vertex `m + k` lies between the ends `a k` and `b k` on the path of the clique.
  let Z := {k ∈ range e | min (D (a k)) (D (b k)) < D (m + k) ∧
    D (m + k) < max (D (a k)) (D (b k))}
  have hZ {k : ℕ} (hk : k ∈ Z) : m + k ∈ endpoints (cliqueEdges m ++ linkEdges m e a b) ∧
      ∃ i < m, W (m + k) <+: W i := by
    obtain ⟨hk, -, hlt⟩ := mem_filter.mp hk
    have hk := mem_range.mp hk
    refine ⟨(mem_endpoints (hlink hk).1).2, ?_⟩
    rcases lt_max_iff.mp hlt with hlt | hlt
    · exact ⟨a k, (h k hk).1, (hcomp _ (hlink hk).1).resolve_left fun h => hlt.not_ge h.length_le⟩
    · exact ⟨b k, (h k hk).2.1, (hcomp _ (hlink hk).2).resolve_left fun h => hlt.not_ge h.length_le⟩
  have hcard : #(Z.image fun k => D (m + k)) = #Z :=
    card_image_of_injOn fun k hk k' hk' hd => by
      have := hinj (hZ hk).1 (hZ hk').1 (hchain (hZ hk).2 (hZ hk').2 hd)
      omega
  obtain ⟨p, hp, hpD, hpath⟩ := exists_compressed hm hD (L := Z.image fun k => D (m + k)) (by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
    obtain ⟨hk', hlt₁, hlt₂⟩ := mem_filter.mp hk
    obtain ⟨ha, hb, -⟩ := h k (mem_range.mp hk')
    refine ⟨fun i hi hd => ?_, ?_, ?_⟩
    · have := hinj (hend hi) (hZ hk).1 (hchain ⟨i, hi, List.prefix_rfl⟩ (hZ hk).2 hd)
      omega
    · exact (min_lt_iff.mp hlt₁).elim (⟨_, ha, ·⟩) (⟨_, hb, ·⟩)
    · exact (lt_max_iff.mp hlt₂).elim (⟨_, ha, ·⟩) (⟨_, hb, ·⟩))
  refine ⟨p, hp, ?_⟩
  have hlinks : ∑ k ∈ range e, (2 + Nat.dist (p (a k)) (p (b k))) ≤
      ∑ k ∈ range e, ((Nat.dist (D (a k)) (D (m + k)) + Nat.dist (D (b k)) (D (m + k))) +
        if k ∈ Z then 2 else 0) := by
    refine sum_le_sum fun k hk => ?_
    obtain ⟨ha, hb, -⟩ := h k (mem_range.mp hk)
    have h₁ := hpD _ ha _ hb
    have h₂ := hne ha (hlink (mem_range.mp hk)).1
    have h₃ := hne hb (hlink (mem_range.mp hk)).2
    have h₄ : k ∈ Z ↔ min (D (a k)) (D (b k)) < D (m + k) ∧ D (m + k) < max (D (a k)) (D (b k)) :=
      mem_filter.trans (and_iff_right hk)
    simp only [h₄]
    unfold Nat.dist at *
    split <;> omega
  have hsum : ∑ k ∈ range e, (if k ∈ Z then 2 else 0) = 2 * #Z := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _), sum_const,
      smul_eq_mul, mul_comm]
  have htotal :=
    (target_sum m e a b fun d => Nat.dist (W d.1).length (W d.2).length).ge.trans hcost
  rw [sum_two_add, sum_add_distrib, hsum] at hlinks
  rw [hcard] at hpath
  dsimp only [D] at hpath hlinks htotal
  omega

/-! ### Relabeling the endpoints -/

-- For the edges `P 0, …, P (e - 1)`, the number of endpoints smaller than `v`, with repetitions.
private def label (e : ℕ) (P : ℕ → ℕ × ℕ) (v : ℕ) : ℕ :=
  ∑ k ∈ range e, ((if (P k).1 < v then 1 else 0) + if (P k).2 < v then 1 else 0)

-- The target instance for these edges, with every endpoint `v` replaced by `label e P v`.
private def relabeled (e : ℕ) (P : ℕ → ℕ × ℕ) (K : ℕ) : RootedTreeArrangementInstance :=
  target (2 * e + 4) e (fun k => label e P (P k).1) (fun k => label e P (P k).2) K

private theorem label_le (e : ℕ) (P : ℕ → ℕ × ℕ) (v : ℕ) : label e P v ≤ 2 * e := by
  refine (sum_le_card_nsmul _ _ 2 fun k _ => ?_).trans (by simp [mul_comm])
  split <;> split <;> omega

private theorem label_lt {e : ℕ} {P : ℕ → ℕ × ℕ} {u v : ℕ}
    (hu : ∃ k < e, u = (P k).1 ∨ u = (P k).2) (huv : u < v) : label e P u < label e P v := by
  refine sum_lt_sum (fun k _ => ?_) ?_
  · split <;> split <;> split <;> split <;> omega
  · obtain ⟨k, hk, h⟩ := hu
    refine ⟨k, mem_range.mpr hk, ?_⟩
    split <;> split <;> split <;> split <;> omega

private theorem relabeled_correct {n K : ℕ} {E : List (ℕ × ℕ)}
    (hw : MinimumLinearArrangement.WellFormed (n, E, K)) :
    WellFormed (relabeled E.length (E.getD · (0, 0)) K) ∧
      (RootedTreeArrangementFeasible (relabeled E.length (E.getD · (0, 0)) K) ↔
        MinimumLinearArrangementFeasible (n, E, K)) := by
  have hm : 4 ≤ 2 * E.length + 4 := by omega
  have hmem {k : ℕ} (hk : k < E.length) : E.getD k (0, 0) ∈ E := by
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  have hsum (F : ℕ × ℕ → ℕ) : ∑ k ∈ range E.length, F (E.getD k (0, 0)) = (E.map F).sum := by
    change ((List.range E.length).map _).sum = _
    refine congrArg List.sum (List.ext_getElem (by simp) fun k h₁ h₂ => ?_)
    have : k < E.length := by simpa using h₂
    simp [this]
  have hidx {v : ℕ} (hv : v ∈ endpoints E) :
      ∃ k < E.length, v = (E.getD k (0, 0)).1 ∨ v = (E.getD k (0, 0)).2 := by
    obtain ⟨e, he, h⟩ := exists_mem_of_mem_endpoints hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨k, hk, by rwa [List.getD_eq_getElem _ _ hk]⟩
  let g := label E.length (E.getD · (0, 0))
  have hg : Set.InjOn g {v | v ∈ endpoints E} := fun u hu v hv huv => by
    rcases lt_trichotomy u v with h | h | h
    · exact absurd huv (label_lt (hidx hu) h).ne
    · exact h
    · exact absurd huv (label_lt (hidx hv) h).ne'
  have hlt (v : ℕ) : g v < 2 * E.length + 4 := (label_le _ _ v).trans_lt (by omega)
  have h : ∀ k < E.length, g (E.getD k (0, 0)).1 < 2 * E.length + 4 ∧
      g (E.getD k (0, 0)).2 < 2 * E.length + 4 ∧
        g (E.getD k (0, 0)).1 ≠ g (E.getD k (0, 0)).2 := fun k hk =>
    ⟨hlt _, hlt _, fun h => (hw.2 _ (hmem hk)).2.2.1
      (hg (mem_endpoints (hmem hk)).1 (mem_endpoints (hmem hk)).2 h)⟩
  refine ⟨target_wellFormed K hm h, fun hf => ?_, fun hf => ?_⟩
  · obtain ⟨p, hp, hc⟩ := exists_positions hm h hf
    refine (linear_feasible_iff hw).mpr ⟨fun v => p (g v), fun u hu v hv huv =>
      hg hu hv (hp (hlt u) (hlt v) huv), ?_⟩
    rwa [← hsum fun e => Nat.dist (p (g e.1)) (p (g e.2))]
  · obtain ⟨p, hp, hc⟩ := (linear_feasible_iff hw).mp hf
    let q (i : ℕ) := p (Function.invFunOn g {v | v ∈ endpoints E} i)
    have hq {v : ℕ} (hv : v ∈ endpoints E) : q (g v) = p v :=
      congrArg p (hg.leftInvOn_invFunOn hv)
    refine target_feasible (p := q) hm h ?_ ?_
    · have hpre {i : ℕ} (hi : ∃ k < E.length, i = g (E.getD k (0, 0)).1 ∨
          i = g (E.getD k (0, 0)).2) : ∃ v ∈ endpoints E, i = g v := by
        obtain ⟨k, hk, hi | hi⟩ := hi
        · exact ⟨_, (mem_endpoints (hmem hk)).1, hi⟩
        · exact ⟨_, (mem_endpoints (hmem hk)).2, hi⟩
      intro i hi j hj hij
      obtain ⟨u, hu, rfl⟩ := hpre hi
      obtain ⟨v, hv, rfl⟩ := hpre hj
      rw [hq hu, hq hv] at hij
      rw [hp hu hv hij]
    · rw [hsum fun e => Nat.dist (q (g e.1)) (q (g e.2))]
      refine le_of_eq_of_le (congrArg List.sum (List.map_congr_left fun e he => ?_)) hc
      rw [hq (mem_endpoints he).1, hq (mem_endpoints he).2]

/-! ### Polynomial-time emission -/

-- The encoded edge list, the number of edges, and the `k`-th edge, encoded and decoded, of the
-- instance that `x` encodes.
private def rawEdges (x : Bits) : Bits := firstFrame (afterFrame x)

private def edgeCount (x : Bits) : ℕ := (StreamScan.marks [false] (rawEdges x)).length

private def rawPair (x : Bits) (k : ℕ) : Bits := frameAt (bitEncode k) (rawEdges x)

private def edge (x : Bits) (k : ℕ) : ℕ × ℕ :=
  (decodeNat (firstFrame (rawPair x k)), decodeNat (afterFrame (rawPair x k)))

private theorem read_edges {x : Bits} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) :
    edgeCount x = E.length ∧ edge x = (E.getD · (0, 0)) ∧
      decodeNat (afterFrame (afterFrame x)) = K := by
  obtain ⟨-, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have he' : (undelimitBlocks (rawEdges x)).bind (List.mapM bitDecode) = some E := he
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp he'
  have hl : E.length = bs.length := length_eq_of_mapM_eq_some _ hm
  refine ⟨?_, funext fun k => ?_, Option.some.inj hk⟩
  · rw [edgeCount, blocks_decode_sound hb, StreamScan.marks_frames, hl]
    simp
  · have hd : decodeNat (bitEncode k) = k := by
      rw [BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
    by_cases hk : k < E.length
    · have h := frameAt_decode he (j := bitEncode k) (by rwa [hd])
      obtain ⟨h₁, h₂⟩ := decode_pair_fields h
      rw [List.getD_eq_getElem _ _ hk]
      simp only [hd] at h₁ h₂
      exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)
    · have h : rawPair x k = [] := by
        rw [rawPair, frameAt, hb]
        dsimp only
        rw [hd, List.getD_eq_default _ _ (by omega)]
      rw [edge, h, List.getD_eq_default _ _ (by omega)]
      rfl

-- The image of a well-formed instance.
private def emit (x : Bits) : Bits :=
  bitEncode (relabeled (edgeCount x) (edge x) (decodeNat (afterFrame (afterFrame x))))

private theorem polySum {n : Bits → ℕ} {f : Bits → ℕ → ℕ} (hn : PolyCount n)
    (hf : PolyCount fun s => f (afterFrame s) (firstFrame s).length) :
    PolyCount fun x => ∑ i ∈ range (n x), f x i := by
  have h := polyFlatMapRange (f := fun x i => List.replicate (f x i) false) hn hf
  unfold PolyCount
  convert h using 2 with x
  dsimp only
  induction n x with
  | zero => rfl
  | succ i ih => simp [sum_range_succ, List.replicate_add, ih, List.range_succ]

private theorem polyTest {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    PolyCount fun s => if decodeNat (a s) < decodeNat (b s) then 1 else 0 := by
  have h := polyIte (polyNatLt ha hb) (polyConst [false]) (polyConst [])
  unfold PolyCount
  convert h using 2 with s
  split <;> simp_all

private theorem polyEdgeCount {X : Bits → Bits} (hX : IsPolyTime X) :
    PolyCount fun s => edgeCount (X s) :=
  PolyCount.length ((hX.comp (polyAfterFrame.comp polyFirstFrame)).comp
    (StreamScan.polyBlocks _ _ _))

private theorem polyRawPair {X : Bits → Bits} {k : Bits → ℕ} (hX : IsPolyTime X)
    (hk : PolyCount k) : IsPolyTime fun s => rawPair (X s) (k s) :=
  polyFrameAt hk.binary (hX.comp (polyAfterFrame.comp polyFirstFrame))

private theorem polyLabel {X V : Bits → Bits} (hX : IsPolyTime X) (hV : IsPolyTime V) :
    PolyCount fun s => label (edgeCount (X s)) (edge (X s)) (decodeNat (V s)) := by
  have hp := polyRawPair (polyAfterFrame.comp hX) (PolyCount.length polyFirstFrame)
  exact polySum (f := fun s k => (if (edge (X s) k).1 < decodeNat (V s) then 1 else 0) +
      if (edge (X s) k).2 < decodeNat (V s) then 1 else 0) (polyEdgeCount hX)
    ((polyTest (hp.comp polyFirstFrame) (polyAfterFrame.comp hV)).add
      (polyTest (hp.comp polyAfterFrame) (polyAfterFrame.comp hV)))

private theorem encode_flatMap (n : ℕ) (g : ℕ → List (ℕ × ℕ)) :
    bitEncode ((List.range n).flatMap g) = (List.range n).flatMap fun i => bitEncode (g i) := by
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_assoc]

private theorem polyPairFrame {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime fun s => bitEncode [(a s, b s)] := by
  have h := (polyPack ha.binary hb.binary).comp StreamScan.polyDelimit
  convert h using 2 with s
  exact List.append_nil _

private theorem polyCliqueEdges {m : Bits → ℕ} (hm : PolyCount m) :
    IsPolyTime fun x => bitEncode (cliqueEdges (m x)) := by
  have hf := polyFirstFrame
  have h := polyFlatMapRange (f := fun _ i => (List.range i).flatMap fun j => bitEncode [(j, i)]) hm
    (polyFlatMapRange (n := fun s => (firstFrame s).length)
      (f := fun s j => bitEncode [(j, (firstFrame s).length)]) (PolyCount.length hf)
      (polyPairFrame (PolyCount.length hf) (PolyCount.length (polyAfterFrame.comp hf))))
  convert h using 2 with x
  rw [cliqueEdges, encode_flatMap]
  exact List.flatMap_congr fun i _ => by rw [List.map_eq_flatMap, encode_flatMap]

private theorem polyPathCost {m : Bits → ℕ} (hm : PolyCount m) :
    PolyCount fun x => pathCost (m x) :=
  polySum (f := fun _ i => ∑ j ∈ range i, (j + 1)) hm
    (polySum (n := fun s => (firstFrame s).length) (f := fun _ j => j + 1)
      (PolyCount.length polyFirstFrame) ((PolyCount.length polyFirstFrame).add (PolyCount.const 1)))

private theorem polyEmit : IsPolyTime emit := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hc : PolyCount edgeCount := polyEdgeCount ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hm : PolyCount fun x => 2 * edgeCount x + 4 :=
    ((PolyCount.const 2).mul hc).add (PolyCount.const 4)
  have hk := PolyCount.length hf
  have hmk : PolyCount fun s => 2 * edgeCount (afterFrame s) + 4 + (firstFrame s).length :=
    PolyCount.add (ha.comp hm) hk
  have hp := polyRawPair ha hk
  have hg := polyFlatMapRange (f := fun x k =>
      bitEncode [(label (edgeCount x) (edge x) (edge x k).1, 2 * edgeCount x + 4 + k)] ++
        bitEncode [(label (edgeCount x) (edge x) (edge x k).2, 2 * edgeCount x + 4 + k)]) hc
    (StreamScan.polyAppend (polyPairFrame (polyLabel ha (hp.comp hf)) hmk)
      (polyPairFrame (polyLabel ha (hp.comp ha)) hmk))
  have hK := polyEncodeAdd ((polyPathCost hm).add ((PolyCount.const 2).mul hc)).binary
    (ha.comp ha)
  have h := polyPack (hm.add hc).binary
    (polyPack (StreamScan.polyAppend (polyCliqueEdges hm) hg) hK)
  convert h using 2 with x
  simp only [← ComplexityTheory.PolyTime.bitEncode_append, List.cons_append, List.nil_append,
    ← encode_flatMap, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
  rfl

-- An instance with bound zero is malformed.
private def noInstance : RootedTreeArrangementInstance := (0, [], 0)

-- The map of the reduction, on bitstrings.
public def ofLinearArrangement (x : List Bool) : List Bool :=
  if (bitDecode (α := MinimumLinearArrangementInstance) x).isSome &&
      edgesOk (firstFrame x) (rawEdges x) then emit x
  else bitEncode noInstance

private theorem polyOfLinearArrangement : IsPolyTime ofLinearArrangement := by
  have hi : PolyDecodable MinimumLinearArrangementInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  exact polyIte (ComplexityTheory.IsPolyTime.combine Bool.and
    (hi _ ⟨Turing.idComputableInPolyTime bitEncode⟩)
    (polyEdgesOk polyFirstFrame (polyAfterFrame.comp polyFirstFrame))) polyEmit (polyConst _)

public theorem dec_ofLinearArrangement (x : List Bool) :
    rootedTreeArrangementDec (ofLinearArrangement x) = minimumLinearArrangementDec x := by
  have hdec (i : RootedTreeArrangementInstance) : rootedTreeArrangementDec (bitEncode i) = true ↔
      WellFormed i ∧ RootedTreeArrangementFeasible i := by
    simp [rootedTreeArrangementDec, bitDecode_bitEncode]
  have hno : rootedTreeArrangementDec (bitEncode noInstance) = false := by
    rw [Bool.eq_false_iff, ne_eq, hdec]
    exact fun h => absurd h.1.2 (lt_irrefl 0)
  cases hx : bitDecode (α := MinimumLinearArrangementInstance) x with
  | none => simp [minimumLinearArrangementDec, ofLinearArrangement, hx, hno]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    obtain ⟨hn, hr⟩ := decode_pair_fields hx
    have hok : edgesOk (firstFrame x) (rawEdges x) = true ↔
        MinimumLinearArrangement.WellFormed (n, E, K) := by
      rw [rawEdges, edgesOk_iff (decode_pair_fields hr).1, Option.some.inj hn]
      rfl
    by_cases hw : MinimumLinearArrangement.WellFormed (n, E, K)
    · obtain ⟨h₁, h₂, h₃⟩ := read_edges hx
      have hred : ofLinearArrangement x = bitEncode (relabeled E.length (E.getD · (0, 0)) K) := by
        simp only [ofLinearArrangement, hx, Option.isSome_some, hok.mpr hw, Bool.and_self,
          ite_true, emit, h₁, h₂, h₃]
      obtain ⟨hwf, hf⟩ := relabeled_correct hw
      rw [hred, Bool.eq_iff_iff, hdec, and_iff_right hwf, hf]
      simp [minimumLinearArrangementDec, hx, hw]
    · have hred : ofLinearArrangement x = bitEncode noInstance := by
        simp [ofLinearArrangement, hx, mt hok.mp hw]
      rw [hred, hno]
      simp [minimumLinearArrangementDec, hx, hw]

/-- **MINIMUM LINEAR ARRANGEMENT reduces to ROOTED TREE ARRANGEMENT.** The reduction is
polynomial-time and preserves the decision on every bit string.

The reduction is derived here. For the underlying NP-hardness result: Garey and Johnson (1979),
[GT45] (not read; unverified); Gavril (1977) (not read; unverified). -/
public theorem minimumLinearArrangementDec_polyManyOneRed_rootedTreeArrangement :
    Cslib.Complexity.PolyManyOneRed minimumLinearArrangementDec rootedTreeArrangementDec :=
  ⟨ofLinearArrangement, polyOfLinearArrangement, fun x => (dec_ofLinearArrangement x).symm⟩

end MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement
