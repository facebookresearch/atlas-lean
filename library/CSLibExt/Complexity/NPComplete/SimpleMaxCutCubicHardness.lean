/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCubicDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to SIMPLE MAX CUT on cubic graphs

This module proves `satDec_polyManyOneRed_simpleMaxCutCubic`. The reduction composes the one from
SAT to SIMPLE MAX CUT on graphs of maximum degree 3
(`CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeHardness`) with a map that turns such a
graph into a cubic one. Let the graph have `m` edges, and let `K` be the threshold.

* **Numbering.** The input writes its number of vertices in binary, so it may have exponentially
  many isolated vertices. A vertex that lies on an edge gets as its number the number of edge
  endpoints below it, counted with multiplicity. Distinct vertices get distinct numbers below
  `2 m`, and the numbers below `2 m` that no vertex gets become isolated vertices.
* **Six copies.** Take six copies of the graph on these `2 m` vertices. Between the copies
  `0, 1, 2` and the copies `3, 4, 5` of a vertex of degree `d`, add `3 - d` disjoint perfect
  matchings. Every degree becomes 3.
* **Cuts.** Let `F` be the number of added edges, and let the new threshold be `6 K + F`. A cut of
  the graph, used in the copies `0, 1, 2` and with its sides exchanged in the copies `3, 4, 5`,
  crosses every added edge. Conversely, a cut that meets the new threshold crosses at least `6 K`
  edges inside the six copies, hence at least `K` edges in one of them.

Malformed inputs stay malformed: a loop, a repeated edge, an edge listed in both directions or a
vertex of degree above 3 is still there in each copy. The map tests directly that `0 < K` and that
no endpoint is out of range.

The construction is derived here. `CSLibExt.Complexity.NPComplete.SimpleMaxCutCubicDefs` lists the
sources of the NP-hardness result.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCubic

open BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open MaxCut (MaxCutInstance MaxCutFeasible)

/-! ### Edge lists -/

private abbrev Edges := List (ℕ × ℕ)

/-- Both orientations of every listed edge. -/
private def arcs (E : Edges) : Edges := E.flatMap fun e => [e, e.swap]

/-- The endpoints of the listed edges; every edge contributes both of its endpoints. -/
private def ends (E : Edges) : List ℕ := (arcs E).map Prod.fst

/-- The number of listed edges whose endpoints get different values. -/
private def cut (a : ℕ → Bool) (E : Edges) : ℕ := E.countP fun e => a e.1 != a e.2

/-- Rename the vertices of an edge list. -/
private def relabel (f : ℕ → ℕ) (E : Edges) : Edges := E.map (Prod.map f f)

private theorem mem_arcs {E : Edges} {e : ℕ × ℕ} : e ∈ arcs E ↔ e ∈ E ∨ e.swap ∈ E := by
  simp only [arcs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨f, hf, rfl | rfl⟩
    exacts [Or.inl hf, Or.inr hf]
  · rintro (h | h)
    exacts [⟨e, h, Or.inl rfl⟩, ⟨e.swap, h, Or.inr rfl⟩]

private theorem mem_ends {E : Edges} {e : ℕ × ℕ} (he : e ∈ arcs E) : e.1 ∈ ends E ∧ e.2 ∈ ends E :=
  ⟨List.mem_map_of_mem he, List.mem_map.mpr ⟨e.swap, mem_arcs.mpr (mem_arcs.mp he).symm, rfl⟩⟩

private theorem arcs_relabel (f : ℕ → ℕ) (E : Edges) :
    arcs (relabel f E) = relabel f (arcs E) := by
  simp only [arcs, relabel, List.flatMap_map, List.map_flatMap]
  rfl

private theorem ends_relabel (f : ℕ → ℕ) (E : Edges) :
    ends (relabel f E) = (ends E).map f := by
  rw [ends, arcs_relabel, relabel, ends, List.map_map, List.map_map]
  rfl

/-- An edge list is simple, with its vertices below `n`, exactly when no arc is repeated and every
endpoint is below `n`. -/
private theorem wellFormed_iff {n K : ℕ} {E : Edges} :
    MaxCut.WellFormed (n, E, K) ↔ (arcs E).Nodup ∧ ∀ v ∈ ends E, v < n := by
  have hp : (arcs E).Perm (E ++ E.map Prod.swap) := by
    simpa [arcs, List.map_eq_flatMap] using
      (List.flatMap_append_perm E (fun e => [e]) fun e => [e.swap]).symm
  rw [hp.nodup_iff, List.nodup_append]
  constructor
  · rintro ⟨hE, h⟩
    refine ⟨⟨hE, hE.map Prod.swap_injective, ?_⟩, fun v hv => ?_⟩
    · rintro _ ha _ hb rfl
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact (h e he).2.2.2 ha
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      exact (mem_arcs.mp he).elim (fun he => (h _ he).1) fun he => (h _ he).2.1
  · rintro ⟨⟨hE, -, hd⟩, hv⟩
    refine ⟨hE, fun e he => ?_⟩
    have hm := mem_ends (mem_arcs.mpr (Or.inl he))
    exact ⟨hv _ hm.1, hv _ hm.2, fun h => hd e he e.swap (List.mem_map_of_mem he)
      (Prod.ext h h.symm), fun h => hd _ h e.swap (List.mem_map_of_mem he) rfl⟩

open Classical in
/-- In a simple edge list, a vertex occurs among the endpoints once for each of its neighbors. -/
private theorem degree_eq {n K : ℕ} {E : Edges} (hw : MaxCut.WellFormed (n, E, K)) (v : Fin n) :
    (edgeGraph n E).degree v = (ends E).count v.val := by
  -- The heads of the arcs that start at `v`.
  let N := ((arcs E).filter fun e => decide (e.1 = v.val)).map Prod.snd
  have hN : N.Nodup := by
    refine List.Nodup.map_on (fun x hx y hy h => Prod.ext ?_ h)
      ((wellFormed_iff.mp hw).1.filter _)
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    exact hx.2.trans hy.2.symm
  have hs : ((edgeGraph n E).neighborFinset v).map Fin.valEmbedding = N.toFinset := by
    ext w
    simp only [List.mem_toFinset, N, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h
      exact ⟨(v.val, u.val), ⟨mem_arcs.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hu).2, rfl⟩,
        rfl⟩
    · rintro ⟨⟨_, u⟩, ⟨hu, rfl⟩, rfl⟩
      have hu := mem_arcs.mp hu
      have h : u < n ∧ v.val ≠ u := by
        rcases hu with h | h
        exacts [⟨(hw.2 _ h).2.1, (hw.2 _ h).2.2.1⟩, ⟨(hw.2 _ h).1, (hw.2 _ h).2.2.1.symm⟩]
      exact Finset.mem_map.mpr ⟨⟨u, h.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ⟨fun he => h.2 (congrArg Fin.val he), hu⟩, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding, hs,
    List.toFinset_card_of_nodup hN, List.length_map, ← List.countP_eq_length_filter, ends,
    List.count, List.countP_map]
  rfl

/-- A cut with at least `K` edges amounts to a map to two values that separates the endpoints of at
least `K` edges. -/
private theorem feasible_iff {n K : ℕ} {E : Edges} (hw : MaxCut.WellFormed (n, E, K)) :
    MaxCutFeasible (n, E, K) ↔ ∃ a : ℕ → Bool, K ≤ cut a E := by
  constructor
  · rintro ⟨S, -, C, hs, hK, hC⟩
    refine ⟨fun v => decide (v ∈ S), hK.trans ?_⟩
    refine (List.countP_eq_length.mpr fun e he => ?_).symm.le.trans hs.countP_le
    rcases hC e he with h | h <;> simp [h.1, h.2]
  · rintro ⟨a, ha⟩
    refine ⟨(Finset.range n).filter fun v => a v, fun v hv => ?_, E.filter _, List.filter_sublist,
      ha.trans List.countP_eq_length_filter.le, fun e he => ?_⟩
    · exact Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    · obtain ⟨he, hc⟩ := List.mem_filter.mp he
      obtain ⟨h₁, h₂, -⟩ := hw.2 e he
      dsimp only at h₁ h₂
      cases h : a e.1 <;> cases h' : a e.2 <;> simp_all

/-! ### Numbering the vertices that lie on an edge -/

/-- The number of endpoints below `v`. -/
private def rank (E : Edges) (v : ℕ) : ℕ := (ends E).countP fun u => decide (u < v)

private theorem rank_lt_rank {E : Edges} {v w : ℕ} (hv : v ∈ ends E) (h : v < w) :
    rank E v < rank E w := by
  have key (L : List ℕ) : L.countP (fun u => decide (u < v)) + L.count v ≤
      L.countP fun u => decide (u < w) := by
    induction L with
    | nil => simp
    | cons u L ih =>
      simp only [List.countP_cons, List.count_cons, decide_eq_true_eq, beq_iff_eq]
      split_ifs <;> omega
  have := List.count_pos_iff.mpr hv
  have := key (ends E)
  unfold rank
  omega

private theorem rank_inj {E : Edges} {v w : ℕ} (hv : v ∈ ends E) (hw : w ∈ ends E)
    (h : rank E v = rank E w) : v = w := by
  rcases lt_trichotomy v w with hl | hl | hl
  · exact absurd h (rank_lt_rank hv hl).ne
  · exact hl
  · exact absurd h (rank_lt_rank hw hl).ne'

private theorem rank_lt {E : Edges} {v : ℕ} (hv : v ∈ ends E) : rank E v < (ends E).length :=
  List.countP_lt_length_iff.mpr ⟨v, hv, by simp⟩

/-- The degree of the vertex numbered `p`, or `0` if no vertex gets this number. -/
private def deg (E : Edges) (p : ℕ) : ℕ := ((ends E).map (rank E)).count p

private theorem deg_rank {E : Edges} {v : ℕ} (hv : v ∈ ends E) :
    deg E (rank E v) = (ends E).count v := by
  rw [deg, List.count, List.countP_map, List.count]
  refine List.countP_congr fun u hu => ?_
  simp only [Function.comp_apply, beq_iff_eq]
  exact ⟨rank_inj hu hv, congrArg _⟩

private theorem deg_le_iff (E : Edges) :
    (∀ p < (ends E).length, deg E p ≤ 3) ↔ ∀ v, (ends E).count v ≤ 3 := by
  constructor
  · intro h v
    by_cases hv : v ∈ ends E
    · exact (deg_rank hv).symm.trans_le (h _ (rank_lt hv))
    · simp [List.count_eq_zero_of_not_mem hv]
  · intro h p _
    by_cases hp : p ∈ (ends E).map (rank E)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      exact (deg_rank hv).trans_le (h v)
    · simp [deg, List.count_eq_zero_of_not_mem hp]

/-! ### The cubic graph -/

/-- Three disjoint perfect matchings between `0, 1, 2` and `3, 4, 5`: the entry `(k, b, c)` says
that the matching `k` joins `b` to `c`. -/
private def matchings : List (ℕ × ℕ × ℕ) :=
  [(1, 0, 3), (1, 1, 4), (1, 2, 5), (2, 0, 4), (2, 1, 5), (2, 2, 3), (3, 0, 5), (3, 1, 3),
    (3, 2, 4)]

/-- The edges of the matchings `d + 1, …, 3`. -/
private def link (d : ℕ) : Edges := (matchings.filter fun t => decide (d < t.1)).map Prod.snd

/-- Six copies of the graph, where the copy `b` of the vertex numbered `p` is `6 p + b`. -/
private def copies (E : Edges) : Edges :=
  (List.range 6).flatMap fun b => relabel (6 * rank E · + b) E

/-- The matchings added between the copies of each vertex. -/
private def joins (E : Edges) : Edges :=
  (List.range (ends E).length).flatMap fun p => relabel (6 * p + ·) (link (deg E p))

/-- The cubic graph with its threshold, or a malformed instance if the threshold is `0` or an
endpoint is out of range. -/
private def cubic (i : MaxCutInstance) : MaxCutInstance :=
  if 0 < i.2.2 ∧ ∀ v ∈ ends i.2.1, v < i.1 then
    (6 * (ends i.2.1).length, copies i.2.1 ++ joins i.2.1, 6 * i.2.2 + (joins i.2.1).length)
  else (0, [], 0)

private theorem link_spec (d : ℕ) : (arcs (link d)).Nodup ∧
    (∀ e ∈ link d, e.1 < 3 ∧ 3 ≤ e.2 ∧ e.2 < 6) ∧ ∀ b < 6, (ends (link d)).count b = 3 - d := by
  match d with
  | 0 | 1 | 2 => decide
  | d + 3 =>
    have h : link (d + 3) = [] := by simp [link, matchings]
    simp [h, arcs, ends]

private theorem mem_arcs_link {d : ℕ} {e : ℕ × ℕ} (he : e ∈ arcs (link d)) :
    e.1 < 6 ∧ e.2 < 6 ∧ (e.1 < 3 ↔ 3 ≤ e.2) := by
  rcases mem_arcs.mp he with h | h <;> have := (link_spec d).2.1 _ h
  · omega
  · simp only [Prod.fst_swap, Prod.snd_swap] at this
    omega

private theorem arcs_cubic (E : Edges) : arcs (copies E ++ joins E) =
    ((List.range 6).flatMap fun b => relabel (6 * rank E · + b) (arcs E)) ++
      (List.range (ends E).length).flatMap fun p =>
        relabel (6 * p + ·) (arcs (link (deg E p))) := by
  simp only [← arcs_relabel]
  exact List.flatMap_append.trans (congrArg₂ _ List.flatMap_assoc List.flatMap_assoc)

private theorem ends_cubic (E : Edges) : ends (copies E ++ joins E) =
    ((List.range 6).flatMap fun b => (ends E).map (6 * rank E · + b)) ++
      (List.range (ends E).length).flatMap fun p => (ends (link (deg E p))).map (6 * p + ·) := by
  simp only [← ends_relabel]
  simp only [ends, arcs_cubic, List.map_append, List.map_flatMap, arcs_relabel]

-- Lists with different values of a key are disjoint.
private theorem nodup_flatMap_of_key {l : List ℕ} {f : ℕ → Edges} (key : ℕ × ℕ → ℕ) (hl : l.Nodup)
    (hf : ∀ b ∈ l, (f b).Nodup) (h : ∀ b ∈ l, ∀ x ∈ f b, key x = b) : (l.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨hf, hl.pairwise_of_forall_ne fun b hb c hc hne x hx hx' =>
    hne ((h b hb x hx).symm.trans (h c hc x hx'))⟩

/-- The new edge list is simple exactly when the old one is. -/
private theorem nodup_arcs_iff (E : Edges) :
    (arcs (copies E ++ joins E)).Nodup ↔ (arcs E).Nodup := by
  rw [arcs_cubic, List.nodup_append]
  constructor
  · exact fun h => ((List.nodup_flatMap.mp h.1).1 0 (by simp)).of_map
  · intro h
    refine ⟨nodup_flatMap_of_key (fun e => e.1 % 6) List.nodup_range (fun b _ => ?_) ?_,
      nodup_flatMap_of_key (fun e => e.1 / 6) List.nodup_range (fun p _ => ?_) ?_, ?_⟩
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) h
      have hx := mem_ends hx
      have hy := mem_ends hy
      simp only [Prod.map, Prod.mk.injEq] at hxy
      exact Prod.ext (rank_inj hx.1 hy.1 (by omega)) (rank_inj hx.2 hy.2 (by omega))
    · intro b hb x hx
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hb
      simp only [Prod.map]
      omega
    · have hi : Function.Injective (6 * p + ·) := add_right_injective _
      exact (link_spec _).1.map (hi.prodMap hi)
    · intro p _ x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      have := mem_arcs_link he
      simp only [Prod.map]
      omega
    · -- Both ends of an arc in a copy lie in that copy, unlike those of an arc in a matching.
      rintro x hx _ hy rfl
      obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨p, -, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hy
      have := mem_arcs_link hf
      have := List.mem_range.mp hb
      simp only [Prod.map, Prod.mk.injEq] at hfe
      omega

private theorem ends_lt {E : Edges} {x : ℕ} (hx : x ∈ ends (copies E ++ joins E)) :
    x < 6 * (ends E).length := by
  rw [ends_cubic] at hx
  rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx <;>
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx <;> have hb := List.mem_range.mp hb
  · have := rank_lt hv
    omega
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    have := mem_arcs_link he
    omega

/-- Every copy of the vertex numbered `p` has degree 3, unless the degree of `p` is above 3. -/
private theorem count_ends {E : Edges} {p b : ℕ} (hp : p < (ends E).length) (hb : b < 6) :
    (ends (copies E ++ joins E)).count (6 * p + b) = deg E p + (3 - deg E p) := by
  rw [ends_cubic, List.count_append, List.count_flatMap, List.count_flatMap]
  simp only [Function.comp_def]
  rw [List.sum_map_eq_nsmul_single b, List.sum_map_eq_nsmul_single p,
    List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hb),
    List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hp), one_nsmul, one_nsmul,
    List.count_map_of_injective _ _ (add_right_injective _), (link_spec _).2.2 b hb, deg,
    List.count, List.count, List.countP_map, List.countP_map]
  · congr 2
    funext v
    simp only [Function.comp_apply, Bool.beq_eq_decide_eq, decide_eq_decide]
    omega
  · intro q _ _
    refine List.count_eq_zero_of_not_mem fun h => ?_
    obtain ⟨v, hv, h⟩ := List.mem_map.mp h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    have := mem_arcs_link he
    omega
  · intro c _ hc
    refine List.count_eq_zero_of_not_mem fun h => ?_
    obtain ⟨v, -, h⟩ := List.mem_map.mp h
    have := List.mem_range.mp hc
    omega

/-- Some cut of the new graph meets the new threshold exactly when some cut of the old graph meets
the old one. -/
private theorem exists_cut_iff (E : Edges) (K : ℕ) :
    (∃ a, 6 * K + (joins E).length ≤ cut a (copies E ++ joins E)) ↔ ∃ a, K ≤ cut a E := by
  have six (k : ℕ) : ((List.range 6).map fun _ => k).sum = 6 * k := by
    rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  have hc (a : ℕ → Bool) : cut a (copies E ++ joins E) =
      ((List.range 6).map fun b => cut (fun v => a (6 * rank E v + b)) E).sum +
        cut a (joins E) := by
    simp only [cut, copies, relabel, List.countP_append, List.countP_flatMap, List.countP_map,
      Function.comp_def, Prod.map]
  constructor
  · rintro ⟨a, ha⟩
    have hj : cut a (joins E) ≤ (joins E).length := List.countP_le_length
    rw [hc] at ha
    obtain ⟨b, -, hb⟩ := List.exists_le_of_sum_le (l := List.range 6) (by simp) (fun _ => K)
      (fun b => cut (fun v => a (6 * rank E v + b)) E) (by rw [six]; omega)
    exact ⟨_, hb⟩
  · rintro ⟨a, ha⟩
    -- Exchange the two sides in the copies `3, 4, 5`.
    let s : ℕ → Bool := fun x =>
      decide (∃ v ∈ ends E, rank E v = x / 6 ∧ a v = true) != decide (3 ≤ x % 6)
    have hs {v b : ℕ} (hv : v ∈ ends E) (hb : b < 6) :
        s (6 * rank E v + b) = (a v != decide (3 ≤ b)) := by
      have h₁ : (6 * rank E v + b) / 6 = rank E v := by omega
      have h₂ : (6 * rank E v + b) % 6 = b := by omega
      simp only [s, h₁, h₂]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨fun ⟨w, hw, h, hw'⟩ => rank_inj hw hv h ▸ hw', fun h => ⟨v, hv, rfl, h⟩⟩
    have hcopy : ∀ b ∈ List.range 6, cut (fun v => s (6 * rank E v + b)) E = cut a E := by
      intro b hb
      refine List.countP_congr fun e he => ?_
      have hm := mem_ends (mem_arcs.mpr (Or.inl he))
      dsimp only
      rw [hs hm.1 (List.mem_range.mp hb), hs hm.2 (List.mem_range.mp hb)]
      cases a e.1 <;> cases a e.2 <;> cases decide (3 ≤ b) <;> simp
    have hjoin : cut s (joins E) = (joins E).length := by
      refine List.countP_eq_length.mpr fun x hx => ?_
      obtain ⟨p, -, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hb, hc, hc'⟩ := (link_spec _).2.1 e he
      have h₁ : (6 * p + e.1) / 6 = p := by omega
      have h₂ : (6 * p + e.1) % 6 = e.1 := by omega
      have h₃ : (6 * p + e.2) / 6 = p := by omega
      have h₄ : (6 * p + e.2) % 6 = e.2 := by omega
      simp only [Prod.map, s, h₁, h₂, h₃, h₄, not_le.mpr hb, hc]
      cases decide (∃ v ∈ ends E, rank E v = p ∧ a v = true) <;> rfl
    refine ⟨s, ?_⟩
    rw [hc, List.map_congr_left hcopy, hjoin, six]
    omega

/-- The map to cubic graphs preserves the answer, also on malformed inputs. -/
private theorem cubic_correct (i : MaxCutInstance) :
    WellFormed (cubic i) ∧ MaxCutFeasible (cubic i) ↔
      SimpleMaxCutDegreeThree.WellFormed i ∧ MaxCutFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  by_cases h : 0 < K ∧ ∀ v ∈ ends E, v < n
  · rw [show cubic (n, E, K) = _ from ite_eq_left h]
    have hw : MaxCut.WellFormed (6 * (ends E).length, copies E ++ joins E,
        6 * K + (joins E).length) ↔ MaxCut.WellFormed (n, E, K) := by
      rw [wellFormed_iff, wellFormed_iff, nodup_arcs_iff]
      exact and_congr_right fun _ => ⟨fun _ => h.2, fun _ _ => ends_lt⟩
    simp only [WellFormed, SimpleMaxCutDegreeThree.WellFormed, hw, and_assoc]
    refine and_congr_right fun hw₁ => ?_
    have hw₂ := hw.mpr hw₁
    rw [feasible_iff hw₁, feasible_iff hw₂, exists_cut_iff]
    refine and_congr (Iff.trans ?_ ((deg_le_iff E).trans ?_))
      (and_congr_left fun _ => ⟨fun _ => h.1, fun _ => Nat.add_pos_left (by omega) _⟩)
    · constructor
      · intro hr p hp
        have hx := hr ⟨6 * p + 0, by omega⟩
        rw [degree_eq hw₂, count_ends hp (by omega)] at hx
        omega
      · intro hr x
        have hx : x.val < 6 * (ends E).length := x.isLt
        have := hr (x.val / 6) (by omega)
        rw [degree_eq hw₂, show x.val = 6 * (x.val / 6) + x.val % 6 by omega,
          count_ends (by omega) (by omega)]
        omega
    · constructor
      · exact fun hr v => (degree_eq hw₁ v).trans_le (hr v)
      · intro hr v
        by_cases hv : v ∈ ends E
        · exact (degree_eq hw₁ ⟨v, h.2 v hv⟩).symm.trans_le (hr ⟨v, h.2 v hv⟩)
        · simp [List.count_eq_zero_of_not_mem hv]
  · rw [show cubic (n, E, K) = _ from ite_eq_right h]
    exact ⟨fun h' => absurd h'.1.2.2 (lt_irrefl 0),
      fun h' => absurd ⟨h'.1.2.2, (wellFormed_iff.mp h'.1.1).2⟩ h⟩

/-! ### Polynomial time -/

open Cslib.Complexity.PolynomialEncoding
open PolyRaw (pair fst snd snd_fst snd_snd const singleton cons listMap listFlatMap natAdd natMul
  natLt natEq)

section

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyFilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).filter (p a) := by
  refine (listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (PolyRaw.ite hp (singleton snd) PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => cases h : p a b <;> simp [h, ih]

private theorem polyCountP {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).countP (p a) :=
  ((polyFilter hl hp).comp PolyRaw.length).congr fun _ => List.countP_eq_length_filter.symm

private theorem polyRelabel {l : α → Edges} {f : α → ℕ → ℕ} (hl : PolyRaw l)
    (hf : PolyRaw fun q : α × ℕ => f q.1 q.2) : PolyRaw fun a => relabel (f a) (l a) :=
  listMap (f := fun a => Prod.map (f a) (f a)) hl
    (pair ((pair fst snd_fst).comp hf) ((pair fst snd_snd).comp hf))

end

private theorem polyEnds : PolyRaw ends := by
  have h : PolyRaw arcs := listFlatMap (f := fun (_ : Edges) (e : ℕ × ℕ) => [e, e.swap]) PolyRaw.id
    (cons snd (singleton (pair snd_snd snd_fst)))
  exact listMap (f := fun (_ : Edges) => Prod.fst) h snd_fst

private theorem polyRank : PolyRaw fun q : Edges × ℕ => rank q.1 q.2 :=
  polyCountP (p := fun (q : Edges × ℕ) u => decide (u < q.2)) (fst.comp polyEnds)
    ((pair snd (fst.comp snd)).comp natLt)

private theorem polyDeg : PolyRaw fun q : Edges × ℕ => deg q.1 q.2 := by
  have h : PolyRaw fun q : Edges × ℕ => (ends q.1).map (rank q.1) :=
    listMap (f := fun q : Edges × ℕ => rank q.1) (fst.comp polyEnds)
      ((pair (fst.comp fst) snd).comp polyRank)
  exact polyCountP (p := fun (q : Edges × ℕ) u => u == q.2) h
    (((pair snd (fst.comp snd)).comp natEq).congr fun _ => (Bool.beq_eq_decide_eq _ _).symm)

private theorem polyLink : PolyRaw link :=
  listMap (f := fun (_ : ℕ) (t : ℕ × ℕ × ℕ) => t.2)
    (polyFilter (p := fun d (t : ℕ × ℕ × ℕ) => decide (d < t.1)) (const matchings)
      ((pair fst snd_fst).comp natLt)) snd_snd

private theorem polyCopies : PolyRaw copies :=
  listFlatMap (f := fun E b => relabel (6 * rank E · + b) E) (const (List.range 6))
    (polyRelabel (f := fun (q : Edges × ℕ) v => 6 * rank q.1 v + q.2) fst
      (natAdd (natMul (const 6) ((pair (fst.comp fst) snd).comp polyRank)) (fst.comp snd)))

private theorem polyJoins : PolyRaw joins :=
  listFlatMap (f := fun E p => relabel (6 * p + ·) (link (deg E p)))
    (polyEnds.comp PolyRaw.rangeLength)
    (polyRelabel (f := fun (q : Edges × ℕ) c => 6 * q.2 + c) (polyDeg.comp polyLink)
      (natAdd (natMul (const 6) (fst.comp snd)) snd))

private theorem polyCubic : PolyRaw cubic := by
  have hE : PolyRaw fun i : MaxCutInstance => i.2.1 := snd_fst
  have hL := hE.comp polyEnds
  have hJ := hE.comp polyJoins
  have hT : PolyRaw fun i : MaxCutInstance => decide (0 < i.2.2) &&
      decide ((ends i.2.1).countP (fun v => decide (v < i.1)) = (ends i.2.1).length) :=
    PolyRaw.boolOp (· && ·) ((pair (const 0) snd_snd).comp natLt)
      ((pair (polyCountP (p := fun (i : MaxCutInstance) v => decide (v < i.1)) hL
        ((pair snd (fst.comp fst)).comp natLt)) (hL.comp PolyRaw.length)).comp natEq)
  refine (PolyRaw.ite hT (pair (natMul (const 6) (hL.comp PolyRaw.length))
    (pair ((hE.comp polyCopies).append hJ)
      (natAdd (natMul (const 6) snd_snd) (hJ.comp PolyRaw.length)))) (const (0, [], 0))).congr
    fun i => ?_
  simp [cubic, List.countP_eq_length]

/-- **SAT reduces to SIMPLE MAX CUT on cubic graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Berman and Karpinski (1999); Díaz and Mertzios (2017),
citing Yannakakis (1978). -/
public theorem satDec_polyManyOneRed_simpleMaxCutCubic :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutCubicDec := by
  classical
  have hn := polyCanonical_nat
  have hd := FrameLoop.polyDecodable_nat
  have hg : Cslib.Complexity.IsPolyTime fun x : List Bool =>
      (bitDecode (α := MaxCutInstance) x).elim (0, [], 0) cubic :=
    PolyRaw.decodeElim (polyCanonical_prod hn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod hn hn)) hn)) (FrameLoop.polyDecodable_prod hd
        (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_prod hd hd)) hd)) polyCubic _
  refine SimpleMaxCutDegreeThree.satDec_polyManyOneRed_simpleMaxCutDegreeThree.trans
    ⟨_, hg.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  simp only [simpleMaxCutCubicDec, SimpleMaxCutDegreeThree.simpleMaxCutDegreeThreeDec,
    Function.comp_apply, bitDecode_bitEncode]
  cases bitDecode (α := MaxCutInstance) x with
  | none => exact (decide_eq_false fun h => Nat.lt_irrefl 0 h.1.2.2).symm
  | some i => exact decide_eq_decide.mpr (cubic_correct i).symm

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCubic
