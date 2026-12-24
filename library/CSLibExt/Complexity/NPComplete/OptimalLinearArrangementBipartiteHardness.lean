/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.OptimalLinearArrangementBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumLinearArrangement
import CSLibExt.Complexity.NPComplete.MinimumLinearArrangementMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Optimal linear arrangement on bipartite graphs

`optimalLinearArrangementBipartite_npComplete` combines the arrangement and two-coloring
verifiers for membership. For hardness, subdivide each edge once and attach a star with `2r`
leaves to each nonisolated vertex. An isolated star costs at least `r(r+1)`. With `m` edges,
spacing the centers by `2r+1+m` leaves room for the subdivision vertices between the stars.

A bound `K ≥ 2m²` is automatic by ordering the endpoints first. Otherwise, the cost bound
forces all but at most `t` vertices of each star to lie within `r+t` of its center. Two such
intervals must accommodate disjoint sets of vertices, so the
centers are at least `2r+1-4t` apart. The choice of `r` and `t` makes the loss from replacing
the first spacing by the second smaller than one unit of the original objective.

Only endpoints in the edge list need stars. The binary vertex count need not be small.
The extension of the order to isolated vertices follows `extendTable` in
`MinimumLinearArrangementMemNP`. The separate certificate length checks follow
`bounded_verifier` in `MinimumCycleBasisSpanningTreeMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OptimalLinearArrangementBipartite

open Finset MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open MinimumLinearArrangement (MinimumLinearArrangementInstance MinimumLinearArrangementFeasible
  minimumLinearArrangementDec)

private abbrev Edge := ℕ × ℕ
private abbrev Inst := MinimumLinearArrangementInstance
private abbrev Bits := List Bool

/-! ### Ordering separated positions -/

private theorem spacing {k s : ℕ} (f : Fin k → ℕ)
    (h : ∀ i j, i < j → f i + s ≤ f j) (i j : Fin k) :
    s * Nat.dist i.val j.val ≤ Nat.dist (f i) (f j) := by
  have aux (a b : Fin k) (hab : a ≤ b) : f a + s * (b.val - a.val) ≤ f b := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a.val ≤ b.val from hab)
    clear hab
    induction d generalizing b with
    | zero =>
      have : b = a := Fin.ext hd
      simp [this]
    | succ d ih =>
      let c : Fin k := ⟨a.val + d, by omega⟩
      have hp := h c b (by change a.val + d < b.val; omega)
      have hi := ih c rfl
      rw [hd, Nat.add_sub_cancel_left, Nat.mul_succ]
      rw [show c.val = a.val + d from rfl, Nat.add_sub_cancel_left] at hi
      omega
  rcases le_total i j with hij | hji
  · have := aux i j hij
    unfold Nat.dist
    rw [Nat.sub_eq_zero_of_le (show i.val ≤ j.val from hij), zero_add]
    omega
  · have := aux j i hji
    unfold Nat.dist
    rw [Nat.sub_eq_zero_of_le (show j.val ≤ i.val from hji), add_zero]
    omega

private theorem compress {n s : ℕ} (T : Finset ℕ) (ht : ∀ v ∈ T, v < n)
    (p : ℕ → ℕ) (hs : 0 < s)
    (hp : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → s ≤ Nat.dist (p u) (p v)) :
    ∃ l : List ℕ, l.Perm (List.range n) ∧ ∀ u ∈ T, l.idxOf u < T.card ∧
      ∀ v ∈ T, s * Nat.dist (l.idxOf u) (l.idxOf v) ≤ Nat.dist (p u) (p v) := by
  have hi : Set.InjOn p T := by
    intro u hu v hv he
    by_contra hn
    have := hp u hu v hv hn
    simp [he] at this
    omega
  let S := T.image p
  have hc : S.card = T.card := card_image_of_injOn hi
  let e := S.orderIsoOfFin hc
  let r (v : T) := e.symm ⟨p v, mem_image_of_mem _ v.property⟩
  let f (i : Fin T.card) := (e i).val
  have hf (v : T) : f (r v) = p v := congrArg Subtype.val (e.apply_symm_apply _)
  have hsep (i j : Fin T.card) (hij : i < j) : f i + s ≤ f j := by
    have hlt : f i < f j := e.strictMono hij
    obtain ⟨u, hu, he⟩ := mem_image.mp (e i).property
    obtain ⟨v, hv, he'⟩ := mem_image.mp (e j).property
    change p u = f i at he
    change p v = f j at he'
    have hd := hp u hu v hv (by intro h; rw [h, he'] at he; omega)
    rw [he, he', Nat.dist_eq_sub_of_le hlt.le] at hd
    omega
  have hcard : T.card ≤ n := by
    simpa using card_le_card (show T ⊆ range n from fun v hv => mem_range.mpr (ht v hv))
  let pos (v : T) : Fin n := (r v).castLE hcard
  let name (v : T) : Fin n := ⟨v, ht v v.property⟩
  have ip : Function.Injective pos := by
    intro u v huv
    have he : r u = r v := Fin.ext (congrArg (@Fin.val n) huv)
    exact Subtype.ext (hi u.property v.property (by rw [← hf, ← hf v, he]))
  have inn : Function.Injective name := fun _ _ h => Subtype.ext (congrArg Fin.val h)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair pos name ip inn
  let l := List.ofFn fun i => (σ i).val
  have hd : l.Nodup := List.nodup_ofFn_ofInjective (Fin.val_injective.comp σ.injective)
  have hl : l ⊆ List.range n := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact List.mem_range.mpr (σ i).isLt
  have hr (v : T) : l.idxOf v.val = (r v).val := by
    have hb : (pos v).val < l.length := by simp [l]
    have he : l.get ⟨(pos v).val, hb⟩ = v.val := by
      rw [List.get_eq_getElem, List.getElem_ofFn]
      exact congrArg Fin.val (hσ v)
    exact he ▸ List.get_idxOf hd ⟨(pos v).val, hb⟩
  refine ⟨l, (hd.subperm hl).perm_of_length_le (by simp [l]), fun u hu => ?_⟩
  rw [hr ⟨u, hu⟩]
  refine ⟨(r ⟨u, hu⟩).isLt, fun v hv => ?_⟩
  rw [hr ⟨v, hv⟩]
  simpa only [hf] using spacing f hsep (r ⟨u, hu⟩) (r ⟨v, hv⟩)

/-! ### The cost of a star -/

private def size (r : ℕ) := 2 * r + 1
private def base (r : ℕ) := r * (r + 1)

private theorem sum_down (r : ℕ) : (∑ i ∈ range r, (r - i)) * 2 = base r := by
  have he : (∑ i ∈ range r, (r - i)) = ∑ i ∈ range (r + 1), i := by
    rw [← sum_range_reflect (fun i => i) (r + 1), sum_range_succ]
    simp
  rw [he, sum_range_id_mul_two]
  simp [base, mul_comm]

private theorem centered (r : ℕ) : (∑ i ∈ range (size r), Nat.dist r i) = base r := by
  rw [show size r = r + (r + 1) by unfold size; omega, sum_range_add]
  have h : (∑ i ∈ range r, Nat.dist r i) = ∑ i ∈ range r, (r - i) := by
    exact sum_congr rfl fun i hi => Nat.dist_eq_sub_of_le_right (mem_range.mp hi).le
  rw [h]
  simp only [Nat.dist_eq_sub_of_le (Nat.le_add_right r _), Nat.add_sub_cancel_left]
  have h₁ := sum_down r
  have h₂ := sum_range_id_mul_two (r + 1)
  rw [Nat.add_sub_cancel, mul_comm (r + 1) r] at h₂
  unfold base at *
  omega

private def near (S : Finset ℕ) (c d : ℕ) := S.filter fun x => Nat.dist c x ≤ d

private theorem interval_bound {S T : Finset ℕ} {a b : ℕ} (d : ℕ) (hab : a ≤ b) :
    (near S a d ∪ near T b d).card ≤ b - a + 2 * d + 1 := by
  have h : near S a d ∪ near T b d ⊆ Icc (a - d) (b + d) := by
    intro x hx
    rw [mem_Icc]
    rcases mem_union.mp hx with h | h <;> have hh := (mem_filter.mp h).2 <;>
      unfold Nat.dist at hh <;> omega
  have := card_le_card h
  rw [Nat.card_Icc] at this
  omega

-- At distance greater than d there are at least 2(r-d) vertices, for each d < r.
-- A vertex beyond r + t contributes at least t more than these first r layers charge.
private theorem star_lower (S : Finset ℕ) (c r t : ℕ) (hs : S.card = size r) :
    base r + t * (S.card - (near S c (r + t)).card) ≤ ∑ x ∈ S, Nat.dist c x := by
  let far (d : ℕ) := S.filter fun x => ¬ Nat.dist c x ≤ d
  have hc (d : ℕ) : (near S c d).card + (far d).card = S.card :=
    card_filter_add_card_filter_not _
  have hmin : base r ≤ ∑ d ∈ range r, (far d).card := by
    rw [← sum_down, sum_mul]
    apply sum_le_sum
    intro d hd
    have h := interval_bound (S := S) (T := S) d (le_refl c)
    rw [union_idempotent] at h
    have := hc d
    unfold size at hs
    omega
  have he : S.card - (near S c (r + t)).card = (far (r + t)).card := by
    have := hc (r + t)
    omega
  rw [he]
  refine (Nat.add_le_add_right hmin _).trans ?_
  have ha (d : ℕ) : (far d).card = ∑ x ∈ S, if d < Nat.dist c x then 1 else 0 := by
    simp [far]
  simp_rw [ha]
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h : (∑ d ∈ range r, if d < Nat.dist c x then 1 else 0) ≤ min r (Nat.dist c x) := by
    rw [sum_boole, Nat.cast_id]
    refine le_min (by simpa using card_filter_le (range r) (fun d => d < Nat.dist c x)) ?_
    simpa using card_le_card (show (range r).filter (fun d => d < Nat.dist c x) ⊆
      range (Nat.dist c x) from fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
  split <;> simp only [mul_one, mul_zero] <;> omega

private theorem apart {S T : Finset ℕ} {a b r t : ℕ} (h : Disjoint S T)
    (ha : size r ≤ (near S a (r + t)).card + t)
    (hb : size r ≤ (near T b (r + t)).card + t) :
    size r - 4 * t ≤ Nat.dist a b := by
  have hd : Disjoint (near S a (r + t)) (near T b (r + t)) :=
    h.mono (filter_subset _ _) (filter_subset _ _)
  unfold Nat.dist size at *
  rcases le_total a b with hab | hba
  · have := interval_bound (S := S) (T := T) (r + t) hab
    rw [card_union_of_disjoint hd] at this
    omega
  · have := interval_bound (S := T) (T := S) (r + t) hba
    rw [card_union_of_disjoint hd.symm] at this
    omega

/-! ### The subdivision and its private leaves -/

private def first (l : List ℕ) (p : ℕ × ℕ) :=
  l.zipIdx.all fun q => !(decide (p.1 = q.1) && decide (q.2 < p.2))

private def endpoints (E : List Edge) := E.map Prod.fst ++ E.map Prod.snd
private def vertices (E : List Edge) :=
  let l := endpoints E
  (l.zipIdx.filter (first l)).map Prod.fst

private theorem first_iff {l : List ℕ} {p : ℕ × ℕ} :
    first l p = true ↔ ∀ q ∈ l.zipIdx, p.1 = q.1 → p.2 ≤ q.2 := by
  simp [first, imp_iff_not_or]

private theorem vertices_nodup (E : List Edge) : (vertices E).Nodup := by
  let l := endpoints E
  have h := (List.nodup_zipIdx_map_snd l).of_map Prod.snd
  refine (h.filter (first l)).map_on fun p hp q hq he => ?_
  obtain ⟨hp, hp'⟩ := List.mem_filter.mp hp
  obtain ⟨hq, hq'⟩ := List.mem_filter.mp hq
  exact Prod.ext he (le_antisymm (first_iff.mp hp' q hq he) (first_iff.mp hq' p hp he.symm))

private theorem mem_vertices {E : List Edge} {v : ℕ} : v ∈ vertices E ↔ v ∈ endpoints E := by
  let l := endpoints E
  have hm : v ∈ l ↔ ∃ p ∈ l.zipIdx, p.1 = v := by
    rw [← List.mem_map (f := Prod.fst), List.zipIdx_map_fst]
  rw [show endpoints E = l from rfl, hm]
  constructor
  · intro hv
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hv
    exact ⟨p, (List.mem_filter.mp hp).1, he⟩
  · rintro ⟨p, hp, he⟩
    let S := l.zipIdx.toFinset.filter fun q => q.1 = v
    have hs : p ∈ S := mem_filter.mpr ⟨List.mem_toFinset.mpr hp, he⟩
    obtain ⟨q, hq, hmin⟩ := S.exists_min_image Prod.snd ⟨p, hs⟩
    obtain ⟨hq, hq'⟩ := mem_filter.mp hq
    refine List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_toFinset.mp hq, ?_⟩, hq'⟩
    exact first_iff.mpr fun a ha h => hmin a (mem_filter.mpr
      ⟨List.mem_toFinset.mpr ha, h.symm.trans hq'⟩)

private def active (E : List Edge) := (vertices E).toFinset

private theorem active_size (E : List Edge) : (active E).card ≤ 2 * E.length := by
  rw [active, List.toFinset_card_of_nodup (vertices_nodup E)]
  unfold vertices
  rw [List.length_map]
  refine List.length_filter_le _ _ |>.trans ?_
  simp [endpoints, two_mul]

private theorem ends {E : List Edge} {e : Edge} (he : e ∈ E) :
    e.1 ∈ active E ∧ e.2 ∈ active E := by
  simp only [active, List.mem_toFinset, mem_vertices, endpoints, List.mem_append]
  exact ⟨Or.inl (List.mem_map_of_mem he), Or.inr (List.mem_map_of_mem he)⟩

private theorem below {n K : ℕ} {E : List Edge} (hw : MinimumLinearArrangement.WellFormed (n, E, K))
    (v : ℕ) (hv : v ∈ active E) : v < n := by
  rw [active, List.mem_toFinset, mem_vertices, endpoints, List.mem_append] at hv
  rcases hv with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  · exact (hw.2 e he).1
  · exact (hw.2 e he).2.1

private def block (r v j : ℕ) := size r * v + j
private def center (r v : ℕ) := block r v r
private def mid (n r i : ℕ) := size r * n + i

private def star (r v : ℕ) : List Edge :=
  ((List.range (size r)).filter fun j => decide (j ≠ r)).map fun j =>
    (center r v, block r v j)

private def path (n r : ℕ) (p : Edge × ℕ) : List Edge :=
  [(center r p.1.1, mid n r p.2), (center r p.1.2, mid n r p.2)]

private def edges (n r : ℕ) (E : List Edge) :=
  (vertices E).flatMap (star r) ++ E.zipIdx.flatMap (path n r)

private theorem radius_lt (r : ℕ) : r < size r := by unfold size; omega

private theorem block_lt {r v j n : ℕ} (hv : v < n) (hj : j < size r) :
    block r v j < size r * n := by
  have h := Nat.mul_le_mul_left (size r) hv
  rw [Nat.mul_succ] at h
  unfold block
  omega

private theorem block_eq {r v j w k : ℕ} (hj : j < size r) (hk : k < size r)
    (he : block r v j = block r w k) : v = w ∧ j = k := by
  have h : v = w := by
    rcases lt_trichotomy v w with h | h | h
    · have := block_lt h hj
      unfold block at *
      omega
    · exact h
    · have := block_lt h hk
      unfold block at *
      omega
  subst w
  exact ⟨rfl, Nat.add_left_cancel he⟩

private theorem center_inj (r : ℕ) : Function.Injective (center r) := fun _ _ h =>
  (block_eq (radius_lt r) (radius_lt r) h).1

private theorem indexed {α : Type} {l : List α} {p : α × ℕ} (hp : p ∈ l.zipIdx) :
    p.1 ∈ l ∧ p.2 < l.length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [List.getElem_zipIdx]
  exact ⟨List.getElem_mem _, by simpa using hi⟩

private theorem star_mem {e : Edge} {v r : ℕ} (h : e ∈ star r v) :
    ∃ j < size r, j ≠ r ∧ e = (center r v, block r v j) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  obtain ⟨hm, hn⟩ := List.mem_filter.mp hj
  exact ⟨j, List.mem_range.mp hm, of_decide_eq_true hn, rfl⟩

private theorem path_snd {e : Edge} {n r : ℕ} {p : Edge × ℕ} (h : e ∈ path n r p) :
    e.2 = mid n r p.2 := by
  simp only [path, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> rfl

private theorem edges_nodup {n K : ℕ} {E : List Edge}
    (hw : MinimumLinearArrangement.WellFormed (n, E, K)) (r : ℕ) : (edges n r E).Nodup := by
  have hd := List.nodup_zipIdx_map_snd E
  refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩,
    List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
  · intro v _
    exact (List.nodup_range.filter _).map fun _ _ h => Nat.add_left_cancel (congrArg Prod.snd h)
  · refine (vertices_nodup E).pairwise_of_forall_ne fun v _ w _ h e he he' => ?_
    obtain ⟨j, _, _, rfl⟩ := star_mem he
    obtain ⟨k, _, _, heq⟩ := star_mem he'
    exact h (center_inj r (congrArg Prod.fst heq))
  · intro p hp
    have h := (hw.2 p.1 (indexed hp).1).2.2.1
    simp [path, (center_inj r).eq_iff, h]
  · refine (hd.of_map _).pairwise_of_forall_ne fun p hp q hq h e he he' => ?_
    have heq := (path_snd he).symm.trans (path_snd he')
    exact h (List.inj_on_of_nodup_map hd hp hq (Nat.add_left_cancel heq))
  · intro e he f hf hef
    subst f
    obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
    obtain ⟨p, _, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨j, hj, _, rfl⟩ := star_mem he
    have h := block_lt (below hw v (List.mem_toFinset.mpr hv)) hj
    exact (Nat.not_le.mpr h) ((Nat.le_add_right _ p.2).trans_eq (path_snd hf).symm)

private theorem good {n K : ℕ} {E : List Edge} (hw : MinimumLinearArrangement.WellFormed (n, E, K))
    (r B : ℕ) (hb : 0 < B) : WellFormed (size r * n + E.length, edges n r E, B) := by
  classical
  let C (x : ℕ) := ∃ v < n, x = center r v
  let N := size r * n + E.length
  have hc (v : ℕ) (hv : v < n) : center r v < N :=
    (block_lt hv (radius_lt r)).trans_le (Nat.le_add_right _ _)
  have hh (e : Edge) (he : e ∈ edges n r E) : e.1 < N ∧ e.2 < N ∧ C e.1 ∧ ¬C e.2 := by
    rcases List.mem_append.mp he with h | h
    · obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp h
      obtain ⟨j, hj, hn, rfl⟩ := star_mem he
      have hv' := below hw v (List.mem_toFinset.mpr hv)
      refine ⟨hc v hv', (block_lt hv' hj).trans_le (Nat.le_add_right _ _), ⟨v, hv', rfl⟩, ?_⟩
      rintro ⟨w, _, hw'⟩
      exact hn (block_eq hj (radius_lt r) hw').2
    · obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp h
      obtain ⟨hep, hi⟩ := indexed hp
      have hmid : ¬ C (mid n r p.2) := by
        rintro ⟨v, hv, heq⟩
        have hh : center r v < size r * n := block_lt hv (radius_lt r)
        rw [← heq, mid] at hh
        omega
      have aux (v : ℕ) (hv : v < n) : center r v < N ∧ mid n r p.2 < N ∧
          C (center r v) ∧ ¬ C (mid n r p.2) :=
        ⟨hc v hv, Nat.add_lt_add_left hi _, ⟨v, hv, rfl⟩, hmid⟩
      simp only [path, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact aux _ (hw.2 _ hep).1
      · exact aux _ (hw.2 _ hep).2.1
  refine ⟨⟨edges_nodup hw r, fun e he => ?_⟩, ?_, hb⟩
  · obtain ⟨h₁, h₂, ha, hb'⟩ := hh e he
    exact ⟨h₁, h₂, fun h => hb' (h ▸ ha), fun h => hb' (hh _ h).2.2.1⟩
  · let c (v : Fin N) : Fin 2 := if C v then 0 else 1
    have hne (u v : Fin N) (he : (u.val, v.val) ∈ edges n r E) : c u ≠ c v := by
      obtain ⟨_, _, hu, hv⟩ := hh _ he
      simp [c, show C u from hu, show ¬ C v from hv]
    refine ⟨SimpleGraph.Coloring.mk c fun {u v} h => ?_⟩
    rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, h | h⟩
    · exact hne u v h
    · exact (hne v u h).symm

/-! ### Accounting for the edges -/

private def cost (p : ℕ → ℕ) (E : List Edge) :=
  (E.map fun e => Nat.dist (p e.1) (p e.2)).sum

private theorem cost_le {p q : ℕ → ℕ} {E : List Edge} {s : ℕ}
    (h : ∀ e ∈ E, s * Nat.dist (p e.1) (p e.2) ≤ Nat.dist (q e.1) (q e.2)) :
    s * cost p E ≤ cost q E := by
  induction E with
  | nil => simp [cost]
  | cons e E ih =>
    simp only [cost, List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h e (.head _)) (ih fun a ha => h a (.tail _ ha))

private theorem cost_flat {α : Type} (p : ℕ → ℕ) (l : List α) (f : α → List Edge) :
    cost p (l.flatMap f) = (l.map fun v => cost p (f v)).sum := by
  induction l <;> simp_all [cost]

private theorem cost_edges (p : ℕ → ℕ) (n r : ℕ) (E : List Edge) :
    cost p (edges n r E) = (∑ v ∈ active E, cost p (star r v)) +
      cost p (E.zipIdx.flatMap (path n r)) := by
  rw [edges, show ∀ a b, cost p (a ++ b) = cost p a + cost p b by simp [cost], cost_flat,
    active, List.sum_toFinset _ (vertices_nodup E)]

private theorem cost_star (p : ℕ → ℕ) (r v : ℕ) : cost p (star r v) =
    ∑ j ∈ range (size r), Nat.dist (p (center r v)) (p (block r v j)) := by
  simp only [cost, star, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = r <;> simp [h, center]

private theorem cost_paths {p q : ℕ → ℕ} {E : List Edge} {n r s : ℕ}
    (h : ∀ a ∈ E.zipIdx, cost p (path n r a) =
      s * Nat.dist (q a.1.1) (q a.1.2)) :
    cost p (E.zipIdx.flatMap (path n r)) = s * cost q E := by
  rw [cost_flat, cost, ← List.sum_map_mul_left]
  conv_rhs => rw [← List.zipIdx_map_fst 0 E, List.map_map]
  exact congrArg List.sum (List.map_congr_left h)

private theorem paths_lower (p : ℕ → ℕ) (n r : ℕ) (E : List Edge) :
    cost (p ∘ center r) E ≤ cost p (E.zipIdx.flatMap (path n r)) := by
  rw [cost_flat, cost, ← List.sum_toFinset _ ((List.nodup_zipIdx_map_snd E).of_map _)]
  conv_lhs => rw [← List.zipIdx_map_fst 0 E, List.map_map,
    ← List.sum_toFinset _ ((List.nodup_zipIdx_map_snd E).of_map _)]
  refine sum_le_sum fun a _ => ?_
  simp only [cost, path, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Function.comp_apply]
  unfold Nat.dist
  omega

private theorem idx_inj {l : List ℕ} {n : ℕ} (hl : l.Perm (List.range n)) :
    Set.InjOn l.idxOf (range n) := by
  intro u hu v _ he
  exact (List.idxOf_inj (hl.mem_iff.mpr (List.mem_range.mpr (mem_range.mp hu)))).mp he

private theorem small {n K : ℕ} {E : List Edge} (hw : MinimumLinearArrangement.WellFormed (n, E, K))
    (hk : 2 * E.length * E.length ≤ K) : MinimumLinearArrangementFeasible (n, E, K) := by
  obtain ⟨l, hl, hc⟩ := compress (active E) (below hw) id (Nat.zero_lt_one) (by
    intro u _ v _ h
    simp only [id_eq, Nat.dist]
    omega)
  refine ⟨l, hl, le_trans ?_ hk⟩
  rw [← List.sum_toFinset _ hw.1]
  calc
    _ ≤ ∑ _e ∈ E.toFinset, 2 * E.length := by
      apply sum_le_sum
      intro e he
      obtain ⟨hu, hv⟩ := ends (List.mem_toFinset.mp he)
      have ha := (hc _ hu).1.trans_le (active_size E)
      have hb := (hc _ hv).1.trans_le (active_size E)
      unfold Nat.dist
      omega
    _ = _ := by simp [List.toFinset_card_of_nodup hw.1, mul_comm]

/-! ### Placing a star at each position of a given arrangement -/

private def width (r m : ℕ) := size r + m

-- Reserve m positions after each star. The ith subdivision vertex uses slot i after
-- the earlier of its two ends. The compression lemma removes the unused positions.
private def layout (n r : ℕ) (E : List Edge) (p : ℕ → ℕ) (x : ℕ) : ℕ :=
  let w := width r E.length
  if x < size r * n then w * p (x / size r) + x % size r
  else
    let i := x - size r * n
    let e := E[i]?.getD (0, 0)
    w * min (p e.1) (p e.2) + (size r + i)

private theorem layout_block {n r v j : ℕ} (E : List Edge) (p : ℕ → ℕ) (hv : v < n)
    (hj : j < size r) :
    layout n r E p (block r v j) = width r E.length * p v + j := by
  have hs : 0 < size r := by omega
  simp only [layout, ite_eq_left (block_lt hv hj)]
  simp only [block, Nat.mul_add_div hs, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, add_zero]

private theorem layout_mid {n r : ℕ} {E : List Edge} (p : ℕ → ℕ) {a : Edge × ℕ}
    (ha : a ∈ E.zipIdx) : layout n r E p (mid n r a.2) =
      width r E.length * min (p a.1.1) (p a.1.2) + (size r + a.2) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have h : i < E.length := by simpa using hi
  rw [List.getElem_zipIdx]
  simp [layout, mid, List.getElem?_eq_getElem h]

private theorem layout_inj {n r : ℕ} {E : List Edge} {p : ℕ → ℕ}
    (hp : Set.InjOn p (range n)) :
    Set.InjOn (layout n r E p) (range (size r * n + E.length)) := by
  let w := width r E.length
  let rem (x : ℕ) := if x < size r * n then x % size r else size r + (x - size r * n)
  have hs : 0 < size r := by unfold size; omega
  have hm (x : ℕ) (hx : x < size r * n + E.length) : layout n r E p x % w = rem x := by
    have h := Nat.mod_lt x hs
    unfold layout rem
    dsimp only
    split <;> rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by unfold width; omega)]
  intro x hx y hy he
  replace hx := mem_range.mp hx
  replace hy := mem_range.mp hy
  have hh := (hm x hx).symm.trans ((congrArg (· % w) he).trans (hm y hy))
  have h₁ := Nat.mod_lt x hs
  have h₂ := Nat.mod_lt y hs
  unfold rem at hh
  split at hh <;> split at hh <;> try omega
  rename_i h₃ h₄
  simp only [layout, ite_eq_left h₃, ite_eq_left h₄] at he
  have hw : 0 < width r E.length := by unfold width; omega
  have hd : p (x / size r) = p (y / size r) := by
    rw [hh] at he
    exact Nat.eq_of_mul_eq_mul_left hw (Nat.add_right_cancel he)
  have hb (a : ℕ) (ha : a < size r * n) : a / size r ∈ range n := by
    rw [mem_range, Nat.div_lt_iff_lt_mul hs, mul_comm]
    exact ha
  have hd' := hp (hb x h₃) (hb y h₄) hd
  rw [← Nat.div_add_mod x (size r), ← Nat.div_add_mod y (size r), hh, hd']

private theorem between {r m a b i : ℕ} (hab : a ≠ b) (hi : i < m) :
    let w := width r m
    let x := w * min a b + (size r + i)
    Nat.dist (w * a + r) x + Nat.dist (w * b + r) x = w * Nat.dist a b := by
  dsimp only
  rw [← Nat.dist_mul_left, ← Nat.dist_add_add_left r, add_comm r, add_comm r]
  have hr := radius_lt r
  have step (u v : ℕ) (huv : u < v) : width r m * u + (size r + i) ≤ width r m * v := by
    have h := Nat.mul_le_mul_left (width r m) huv
    rw [Nat.mul_succ] at h
    have hi' : size r + i ≤ width r m := Nat.add_le_add_left hi.le _
    exact (Nat.add_le_add_left hi' _).trans h
  unfold Nat.dist
  rcases lt_or_gt_of_ne hab with h | h
  · rw [min_eq_left h.le]
    have := step a b h
    omega
  · rw [min_eq_right h.le]
    have := step b a h
    omega

private def target (n r : ℕ) (E : List Edge) (K : ℕ) : Inst :=
  (size r * n + E.length, edges n r E, (vertices E).length * base r + width r E.length * K + 1)

private theorem forward {n K : ℕ} {E : List Edge}
    (hw : MinimumLinearArrangement.WellFormed (n, E, K))
    (r : ℕ) (h : MinimumLinearArrangementFeasible (n, E, K)) :
    MinimumLinearArrangementFeasible (target n r E K) := by
  obtain ⟨l, hl, hcost⟩ := h
  change cost l.idxOf E ≤ K at hcost
  let N := size r * n + E.length
  let p := layout n r E l.idxOf
  have hi : Set.InjOn p (range N) := layout_inj (idx_inj hl)
  obtain ⟨L, hL, hcomp⟩ := compress (range N) (fun _ h => mem_range.mp h) p Nat.zero_lt_one
    (by
      intro x hx y hy hne
      have : p x ≠ p y := fun e => hne (hi hx hy e)
      unfold Nat.dist
      omega)
  have ht : cost L.idxOf (edges n r E) ≤ cost p (edges n r E) := by
    rw [← one_mul (cost L.idxOf _)]
    apply cost_le
    intro e he
    have hb := (good hw r 1 Nat.zero_lt_one).1.2 e he
    exact (hcomp _ (mem_range.mpr hb.1)).2 _ (mem_range.mpr hb.2.1)
  have hstars : (∑ v ∈ active E, cost p (star r v)) = (vertices E).length * base r := by
    calc
      _ = ∑ _v ∈ active E, base r := by
        refine sum_congr rfl fun v hv => ?_
        rw [cost_star, ← centered]
        refine sum_congr rfl fun j hj => ?_
        have hv' := below hw v hv
        unfold p
        rw [center, layout_block E _ hv' (radius_lt r), layout_block E _ hv' (mem_range.mp hj),
          Nat.dist_add_add_left]
      _ = _ := by simp [active, List.toFinset_card_of_nodup (vertices_nodup E)]
  have hpaths : cost p (E.zipIdx.flatMap (path n r)) = width r E.length * cost l.idxOf E := by
    apply cost_paths
    intro a ha
    obtain ⟨he, hi⟩ := indexed ha
    obtain ⟨hu, hv, hn, _⟩ := hw.2 a.1 he
    have hne : l.idxOf a.1.1 ≠ l.idxOf a.1.2 := fun eq => hn (idx_inj hl (mem_range.mpr hu)
      (mem_range.mpr hv) eq)
    simp only [cost, path, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      p, center, layout_block E _ hu (radius_lt r), layout_block E _ hv (radius_lt r),
      layout_mid _ ha]
    exact between hne hi
  rw [cost_edges p, hstars, hpaths] at ht
  exact ⟨L, hL, ht.trans (Nat.le_succ_of_le (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ hcost) _))⟩

/-! ### Recovering the order of the centers -/

private def tolerance (m : ℕ) := 64 * (m + 1) ^ 4
private def radius (m : ℕ) := 512 * (1 + m) ^ 6

-- The first inequality forces the stars to be nearly disjoint. The second makes
-- the remaining error smaller than the cost of one unit of the original objective.
private theorem margins {m K : ℕ} (h : K ≤ 2 * m * m) :
    width (radius m) m * K + 1 < tolerance m * tolerance m ∧
    width (radius m) m * K + 1 < (size (radius m) - 4 * tolerance m) * (K + 1) := by
  have h₁ : width (radius m) m * (2 * m * m) + 1 < tolerance m * tolerance m := by
    unfold width size radius tolerance
    ring_nf
    omega
  have h₂ : (m + 4 * tolerance m) * (2 * m * m) + 1 + 4 * tolerance m < size (radius m) := by
    unfold size radius tolerance
    ring_nf
    omega
  refine ⟨lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) h₁, ?_⟩
  have h₃ := Nat.mul_le_mul_left (m + 4 * tolerance m) h
  rw [Nat.mul_succ, Nat.sub_mul, width, Nat.add_mul]
  rw [Nat.add_mul] at h₃
  omega

private theorem backward {n K : ℕ} {E : List Edge}
    (hw : MinimumLinearArrangement.WellFormed (n, E, K))
    (h : MinimumLinearArrangementFeasible (target n (radius E.length) E K)) :
    MinimumLinearArrangementFeasible (n, E, K) := by
  by_cases hk : 2 * E.length * E.length ≤ K
  · exact small hw hk
  let r := radius E.length
  let t := tolerance E.length
  let s := size r - 4 * t
  let B := width r E.length * K + 1
  have hm : B < t * t ∧ B < s * (K + 1) := margins (le_of_not_ge hk)
  have hs : 0 < s := Nat.pos_of_ne_zero fun e => by simpa [e] using hm.2
  obtain ⟨l, hl, hcost⟩ := h
  change l.Perm (List.range (size r * n + E.length)) at hl
  change cost l.idxOf (edges n r E) ≤ (vertices E).length * base r + width r E.length * K + 1
    at hcost
  rw [cost_edges, add_assoc (_ * base r)] at hcost
  let S (v : ℕ) := (range (size r)).image (l.idxOf ∘ block r v)
  let c := l.idxOf ∘ center r
  let lost (v : ℕ) := (S v).card - (near (S v) (c v) (r + t)).card
  have hmem (v : ℕ) (hv : v ∈ active E) (j : ℕ) (hj : j ∈ range (size r)) :
      block r v j ∈ range (size r * n + E.length) :=
    mem_range.mpr ((block_lt (below hw v hv) (mem_range.mp hj)).trans_le (Nat.le_add_right _ _))
  have hinj (v : ℕ) (hv : v ∈ active E) : Set.InjOn (l.idxOf ∘ block r v) (range (size r)) := by
    intro i hi j hj he
    exact Nat.add_left_cancel (idx_inj hl (hmem v hv i hi) (hmem v hv j hj) he)
  have hcard (v : ℕ) (hv : v ∈ active E) : (S v).card = size r :=
    (card_image_of_injOn (hinj v hv)).trans (card_range _)
  have hsum : (vertices E).length * base r + (∑ v ∈ active E, t * lost v) ≤
      ∑ v ∈ active E, cost l.idxOf (star r v) := by
    rw [show (vertices E).length * base r = ∑ _ ∈ active E, base r by
      simp [active, List.toFinset_card_of_nodup (vertices_nodup E)], ← sum_add_distrib]
    apply sum_le_sum
    intro v hv
    have hb := star_lower (S v) (c v) r t (hcard v hv)
    rw [cost_star]
    unfold S at hb
    rw [sum_image (hinj v hv)] at hb
    exact hb
  have hbudget : (∑ v ∈ active E, t * lost v) + cost c E ≤ B := by
    have hp : cost c E ≤ cost l.idxOf (E.zipIdx.flatMap (path n r)) := paths_lower _ _ _ _
    unfold B
    omega
  have hn (v : ℕ) (hv : v ∈ active E) : size r ≤ (near (S v) (c v) (r + t)).card + t := by
    have h₁ := single_le_sum (f := fun w => t * lost w) (fun _ _ => Nat.zero_le _) hv
    have h₂ : lost v < t := by
      by_contra! he
      have := Nat.mul_le_mul_left t he
      omega
    unfold lost at h₂
    rw [hcard v hv] at h₂
    omega
  have hsep (u : ℕ) (hu : u ∈ active E) (v : ℕ) (hv : v ∈ active E) (hne : u ≠ v) :
      s ≤ Nat.dist (c u) (c v) := by
    refine apart ?_ (hn _ hu) (hn _ hv)
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, he⟩ := mem_image.mp hy
    have e := idx_inj hl (hmem _ hv _ hj) (hmem _ hu _ hi) he
    exact hne (block_eq (mem_range.mp hi) (mem_range.mp hj) e.symm).1
  obtain ⟨L, hL, hcomp⟩ := compress (active E) (below hw) c hs hsep
  have ht : s * cost L.idxOf E ≤ cost c E := cost_le fun e he =>
    (hcomp _ (ends he).1).2 _ (ends he).2
  refine ⟨L, hL, show cost L.idxOf E ≤ K from ?_⟩
  by_contra! he
  have hu : s * (K + 1) ≤ s * cost L.idxOf E := Nat.mul_le_mul_left s he
  exact (Nat.not_le.mpr hm.2) ((hu.trans ht).trans ((Nat.le_add_left _ _).trans hbudget))

/-! ### Rejecting malformed instances -/

private def compatible (p q : Edge × ℕ) : Bool :=
  (!(decide (p.1.1 = q.1.1) && decide (p.1.2 = q.1.2)) || decide (p.2 = q.2)) &&
    !(decide (p.1.2 = q.1.1) && decide (p.1.1 = q.1.2))

private def valid (i : Inst) : Bool := i.2.1.zipIdx.all fun p =>
  decide (p.1.1 < i.1) && decide (p.1.2 < i.1) && i.2.1.zipIdx.all (compatible p)

private theorem compatible_iff (p q : Edge × ℕ) : compatible p q = true ↔
    (p.1 = q.1 → p.2 = q.2) ∧ q.1 ≠ (p.1.2, p.1.1) := by
  simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq, ne_eq, Prod.ext_iff]
  grind

private theorem valid_iff (i : Inst) : valid i = true ↔ MinimumLinearArrangement.WellFormed i := by
  let E := i.2.1
  have hmap : E.zipIdx.map Prod.fst = E := List.zipIdx_map_fst _ _
  have he (e : Edge) (he : e ∈ E) : ∃ p ∈ E.zipIdx, p.1 = e :=
    List.mem_map.mp (hmap.symm ▸ he : e ∈ E.zipIdx.map Prod.fst)
  simp only [valid, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, compatible_iff]
  constructor
  · intro h
    refine ⟨?_, fun e hm => ?_⟩
    · have hd := (List.nodup_zipIdx_map_snd E).of_map Prod.snd
      rw [show i.2.1 = E from rfl, ← hmap]
      exact hd.map_on fun p hp q hq eq => Prod.ext eq (((h p hp).2 q hq).1 eq)
    · obtain ⟨p, hp, rfl⟩ := he e hm
      have hp' := h p hp
      refine ⟨hp'.1.1, hp'.1.2, fun eq => (hp'.2 p hp).2 (Prod.ext eq eq.symm), ?_⟩
      intro hr
      obtain ⟨q, hq, eq⟩ := he _ hr
      exact (hp'.2 q hq).2 eq
  · intro h p hp
    obtain ⟨ha, hb, _, hr⟩ := h.2 p.1 (indexed hp).1
    have hd : (E.zipIdx.map Prod.fst).Nodup := hmap.symm ▸ h.1
    refine ⟨⟨ha, hb⟩, fun q hq => ⟨?_, ?_⟩⟩
    · intro eq
      exact congrArg Prod.snd (List.inj_on_of_nodup_map hd hp hq eq)
    · intro eq
      exact hr (eq ▸ (indexed hq).1)

private def reject : Inst := (0, [], 0)

private def transform (i : Inst) : Inst :=
  if valid i then target i.1 (radius i.2.1.length) i.2.1 i.2.2 else reject

private theorem correct (x : Bits) : minimumLinearArrangementDec x =
    optimalLinearArrangementBipartiteDec (bitEncode ((bitDecode x).elim reject transform)) := by
  apply Bool.eq_iff_iff.mpr
  have encoded (i : Inst) : optimalLinearArrangementBipartiteDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumLinearArrangementFeasible i := by
    simp [optimalLinearArrangementBipartiteDec]
  rw [encoded]
  unfold minimumLinearArrangementDec
  cases h : bitDecode (α := Inst) x with
  | none => simp [reject, WellFormed]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    by_cases hw : MinimumLinearArrangement.WellFormed (n, E, K)
    · have hg : WellFormed (target n (radius E.length) E K) := good hw _ _ (Nat.succ_pos _)
      have ht : transform (n, E, K) = target n (radius E.length) E K := by
        simp [transform, valid_iff, hw]
      simp only [Option.elim_some, decide_eq_true_eq]
      rw [ht, and_iff_right hw, and_iff_right hg]
      exact ⟨forward hw _, backward hw⟩
    · simp [transform, valid_iff, hw, reject, WellFormed]

/-! ### Polynomial time on the actual encoding -/

open FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polySize polyLengthLe)

section
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawFilter {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun p : α × β => f p.1 p.2) : PolyRaw fun x => (l x).filter (f x) := by
  refine (hl.listFlatMap (f := fun x a => if f x a then [a] else [])
    (hf.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons a l ih => cases h : f x a <;> simp [h, ih]

private theorem rawAll {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun p : α × β => f p.1 p.2) : PolyRaw fun x => (l x).all (f x) := by
  have h := rawFilter (f := fun x a => !f x a) hl (PolyRaw.boolOp (fun a _ => !a) hf hf)
  refine (((h.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr fun x => ?_
  rw [Bool.eq_iff_iff]
  simp [List.filter_eq_nil_iff]

private theorem rawEq {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun x => decide (a x = b x) := (ha.pair hb).comp PolyRaw.natEq

private theorem rawLt {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun x => decide (a x < b x) := (ha.pair hb).comp PolyRaw.natLt

private theorem rawNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun x => !(p x) :=
  PolyRaw.boolOp (fun a _ => !a) hp hp

end

private theorem rawValid : PolyRaw valid := by
  have h : PolyRaw fun z : (Edge × ℕ) × (Edge × ℕ) => compatible z.1 z.2 := by
    have a : PolyRaw fun z : (Edge × ℕ) × (Edge × ℕ) => z.1 := PolyRaw.fst
    have b : PolyRaw fun z : (Edge × ℕ) × (Edge × ℕ) => z.2 := PolyRaw.snd
    have u := (a.comp PolyRaw.fst).comp PolyRaw.fst
    have v := (a.comp PolyRaw.fst).comp PolyRaw.snd
    have x := (b.comp PolyRaw.fst).comp PolyRaw.fst
    have y := (b.comp PolyRaw.fst).comp PolyRaw.snd
    exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.or
      (rawNot (PolyRaw.boolOp Bool.and (rawEq u x) (rawEq v y)))
      (rawEq (a.comp PolyRaw.snd) (b.comp PolyRaw.snd)))
      (rawNot (PolyRaw.boolOp Bool.and (rawEq v x) (rawEq u y)))
  have he : PolyRaw fun i : Inst => i.2.1.zipIdx :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.zipIdx
  have hp : PolyRaw fun z : Inst × (Edge × ℕ) => z.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have hn : PolyRaw fun z : Inst × (Edge × ℕ) => z.1.1 := PolyRaw.fst.comp PolyRaw.fst
  unfold valid
  refine rawAll he (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (rawLt (hp.comp PolyRaw.fst) hn) (rawLt (hp.comp PolyRaw.snd) hn)) ?_)
  exact rawAll (f := fun z q => compatible z.2 q) (PolyRaw.fst.comp he)
    (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp h)

private theorem rawVertices : PolyRaw vertices := by
  have he : PolyRaw endpoints :=
    (PolyRaw.id.listMap (f := fun _ (e : Edge) => e.1) (PolyRaw.snd.comp PolyRaw.fst)).append
      (PolyRaw.id.listMap (f := fun _ (e : Edge) => e.2) (PolyRaw.snd.comp PolyRaw.snd))
  have hz := he.comp PolyRaw.zipIdx
  have hf : PolyRaw fun z : List Edge × (ℕ × ℕ) => first (endpoints z.1) z.2 := by
    have p : PolyRaw fun z : (List Edge × Edge) × Edge => z.1.2 := PolyRaw.fst.comp PolyRaw.snd
    unfold first
    exact rawAll (f := fun (z : List Edge × Edge) (q : Edge) =>
      !(decide (z.2.1 = q.1) && decide (q.2 < z.2.2)))
      (PolyRaw.fst.comp hz) (rawNot (PolyRaw.boolOp Bool.and
        (rawEq (p.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.fst))
        (rawLt (PolyRaw.snd.comp PolyRaw.snd) (p.comp PolyRaw.snd))))
  exact (rawFilter (f := fun E => first (endpoints E)) hz hf).listMap (f := fun _ p => p.1)
    (PolyRaw.snd.comp PolyRaw.fst)

private theorem rawRadius : PolyRaw fun E : List Edge => radius E.length := by
  have a : PolyRaw fun E : List Edge => E.length + 1 := PolyRaw.length.comp PolyRaw.succ
  have b := a.natMul a
  exact ((PolyRaw.const 512).natMul ((b.natMul b).natMul b)).congr fun E => by
    dsimp [radius]
    ring

private theorem rawSize : PolyRaw fun E : List Edge => size (radius E.length) :=
  ((PolyRaw.const 2).natMul rawRadius).comp PolyRaw.succ

private theorem rawSlots : PolyRaw fun E : List Edge => List.range (size (radius E.length)) := by
  refine rawSize.range (Polynomial.C 2 * (Polynomial.C 512 * (1 + Polynomial.X) ^ 6) + 1) ?_
  intro E
  simp only [size, radius, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow]
  have := PolyRaw.length_le_encode_list E
  gcongr

private theorem rawStars {r : List Edge → ℕ} (h : PolyRaw r)
    (hs : PolyRaw fun E => size (r E)) (hl : PolyRaw fun E => List.range (size (r E))) :
    PolyRaw fun E => (vertices E).flatMap (star (r E)) := by
  have hr : PolyRaw fun z : List Edge × ℕ => r z.1 := PolyRaw.fst.comp h
  have hb := (PolyRaw.fst.comp hs).natMul (PolyRaw.snd (α := List Edge) (β := ℕ))
  have hc := hb.natAdd hr
  have hf := rawFilter (l := fun z : List Edge × ℕ => List.range (size (r z.1)))
    (f := fun z j => decide (j ≠ r z.1)) (PolyRaw.fst.comp hl)
    ((rawNot (rawEq PolyRaw.snd (PolyRaw.fst.comp hr))).congr fun _ => by simp)
  refine rawVertices.listFlatMap (f := fun (E : List Edge) v => star (r E) v) ?_
  unfold star center block
  exact hf.listMap (f := fun (z : List Edge × ℕ) (j : ℕ) =>
    (size (r z.1) * z.2 + r z.1, size (r z.1) * z.2 + j))
      ((PolyRaw.fst.comp hc).pair ((PolyRaw.fst.comp hb).natAdd PolyRaw.snd))

private theorem rawTarget {r : List Edge → ℕ} (h : PolyRaw r)
    (hsize : PolyRaw fun E => size (r E)) (hl : PolyRaw fun E => List.range (size (r E))) :
    PolyRaw fun i : Inst => target i.1 (r i.2.1) i.2.1 i.2.2 := by
  have hn : PolyRaw fun i : Inst => i.1 := PolyRaw.fst
  have he : PolyRaw fun i : Inst => i.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have hk : PolyRaw fun i : Inst => i.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have hs := he.comp hsize
  have hr := he.comp h
  have hm := he.comp PolyRaw.length
  have hd := hs.natMul hn
  have hp : PolyRaw fun i : Inst => i.2.1.zipIdx.flatMap (path i.1 (r i.2.1)) := by
    have a : PolyRaw fun z : Inst × (Edge × ℕ) => z.2.1 := PolyRaw.snd.comp PolyRaw.fst
    have b : PolyRaw fun z : Inst × (Edge × ℕ) => z.2.2 := PolyRaw.snd.comp PolyRaw.snd
    have d := (PolyRaw.fst.comp hd).natAdd b
    have s : PolyRaw fun z : Inst × (Edge × ℕ) => size (r z.1.2.1) := PolyRaw.fst.comp hs
    have t : PolyRaw fun z : Inst × (Edge × ℕ) => r z.1.2.1 := PolyRaw.fst.comp hr
    have u := (s.natMul (a.comp PolyRaw.fst)).natAdd t
    have v := (s.natMul (a.comp PolyRaw.snd)).natAdd t
    refine he.listFlatMapIdx (f := fun (i : Inst) => path i.1 (r i.2.1)) ?_
    unfold path center mid block
    exact (u.pair d).cons (v.pair d).singleton
  have hb := ((he.comp rawVertices).comp PolyRaw.length).natMul (hr.natMul (hr.comp PolyRaw.succ))
  have hcost := (hb.natAdd ((hs.natAdd hm).natMul hk)).comp PolyRaw.succ
  have hstars := he.comp (rawStars h hsize hl)
  unfold target edges base width
  exact (hd.natAdd hm).pair ((hstars.append hp).pair hcost)

private theorem rawTransform : PolyRaw transform := by
  have ht : PolyRaw fun i : Inst => target i.1 (radius i.2.1.length) i.2.1 i.2.2 :=
    rawTarget (r := fun E => radius E.length) rawRadius rawSize rawSlots
  exact rawValid.ite ht (PolyRaw.const reject)

private theorem onInput {g : Inst → Inst} (hg : PolyRaw g) (d : Inst) :
    IsPolyTime fun x : Bits => bitEncode ((bitDecode x).elim d g) := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  exact (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod hc polyCanonical_nat)) (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod hd polyDecodable_nat)) hg d).comp polyEncode

private theorem reduction : Cslib.Complexity.PolyManyOneRed minimumLinearArrangementDec
    optimalLinearArrangementBipartiteDec := ⟨_, onInput rawTransform reject, correct⟩

/-! ### Membership: an arrangement and a two-coloring -/

private abbrev Verifier := Bits × Bits → Bool

-- Each verifier needs its own length check, even when the pair of certificates fits.
private def checkPart (p : Polynomial ℕ) (V : Verifier) (f : Bits → Bits) (q : Bits × Bits) :=
  decide ((f q.2).length ≤ (List.replicate (p.eval q.1.length) false).length) && V (q.1, f q.2)

private theorem polyPart (p : Polynomial ℕ) {V : Verifier} (hv : IsPolyTime V)
    {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (checkPart p V f) := by
  have h : PolyRaw fun q : Bits × Bits => (q.1, f q.2) :=
    PolyRaw.fst.pair (PolyRaw.snd.comp (PolyRaw.of_bits hf))
  exact h.isPolyTime.comp (StreamScan.polyCombinePair ((polySize p).map_fst.comp polyLengthLe) hv)

private theorem conjunction {L M : DecisionProblem} (hl : L ∈ NP) (hm : M ∈ NP) :
    (fun x => L x && M x) ∈ NP := by
  obtain ⟨p, U, hu, hu'⟩ := hl
  obtain ⟨q, V, hv, hv'⟩ := hm
  refine ⟨p + p + 1 + q, _, StreamScan.polyCombinePair (polyPart p hu polyFirstFrame)
    (polyPart q hv polyAfterFrame), fun x => ?_⟩
  simp only [Bool.and_eq_true, hu', hv', checkPart, decide_eq_true_eq, List.length_replicate]
  constructor
  · rintro ⟨⟨a, ha, hu⟩, ⟨b, hb, hv⟩⟩
    refine ⟨delimit a ++ b, ?_, ?_⟩
    · simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_one]
      omega
    · rw [firstFrame_delimit, afterFrame_delimit]
      exact ⟨⟨ha, hu⟩, hb, hv⟩
  · rintro ⟨w, _, h₁, h₂⟩
    exact ⟨⟨firstFrame w, h₁⟩, ⟨afterFrame w, h₂⟩⟩

private def badColor : Inst := (0, [(0, 0)], 2)
private def colorQuery (i : Inst) : Inst :=
  if decide (0 < i.2.2) then (i.1, i.2.1, 2) else badColor

private theorem membership : optimalLinearArrangementBipartiteDec ∈ NP := by
  have hp : PolyRaw colorQuery :=
    (rawLt (PolyRaw.const 0) (PolyRaw.snd.comp PolyRaw.snd)).ite
      (PolyRaw.fst.pair ((PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.const 2)))
      (PolyRaw.const badColor)
  have hc := comp_mem_NP GraphColoring.Verification.graphColoringDec_mem_NP (onInput hp badColor)
  have he : optimalLinearArrangementBipartiteDec = fun x => minimumLinearArrangementDec x &&
      GraphColoring.graphColoringDec (bitEncode ((bitDecode x).elim badColor colorQuery)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    have enc (i : Inst) : GraphColoring.graphColoringDec (bitEncode i) = true ↔
        GraphColoring.WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
      simp [GraphColoring.graphColoringDec]
    rw [Bool.and_eq_true, enc]
    unfold optimalLinearArrangementBipartiteDec minimumLinearArrangementDec
    cases h : bitDecode (α := Inst) x with
    | none => simp
    | some i =>
      obtain ⟨n, E, K⟩ := i
      by_cases hk : 0 < K
      · have hq : colorQuery (n, E, K) = (n, E, 2) := by simp [colorQuery, hk]
        simp only [decide_eq_true_eq, Option.elim_some, hq]
        constructor
        · rintro ⟨⟨hw, hb, _⟩, hf⟩
          exact ⟨⟨hw, hf⟩, hw, hb⟩
        · rintro ⟨⟨hw, hf⟩, _, hb⟩
          exact ⟨⟨hw, hb, hk⟩, hf⟩
      · have hq : colorQuery (n, E, K) = badColor := by simp [colorQuery, hk]
        simp [hq, WellFormed, hk, badColor, GraphColoring.WellFormed]
  rw [he]
  exact conjunction MinimumLinearArrangement.minimumLinearArrangement_mem_NP hc

/-- **OPTIMAL LINEAR ARRANGEMENT for bipartite graphs is NP-complete.** Source: Garey and Johnson
(1979), [GT42]; Even and Shiloach (1975). -/
public theorem optimalLinearArrangementBipartite_npComplete :
    optimalLinearArrangementBipartiteDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L optimalLinearArrangementBipartiteDec := by
  refine ⟨membership, fun L hL => ?_⟩
  apply Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL)
  exact Cslib.Complexity.PolyManyOneRed.trans
    MinimumLinearArrangement.satDec_polyManyOneRed_minimumLinearArrangement reduction

end MetaMathlibExt.Complexity.NPComplete.OptimalLinearArrangementBipartite
