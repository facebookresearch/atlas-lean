/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathwidthBipartiteDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PathwidthBagCertificates
import
  CSLibExt.Complexity.NPComplete.PathwidthChordalGraphsSatDecPolyManyOneRedPathwidthChordalGraphs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to PATHWIDTH on bipartite graphs

`satDec_polyManyOneRed_pathwidthBipartite` composes the reduction from SAT to PATHWIDTH on chordal
graphs with a polynomial-time map from graphs to bipartite graphs. Let `G` be a graph with `m`
edges and let `K` be the bound on its pathwidth. One side of the bipartite graph `H` has two copies
of each vertex of `G`. The other side has `4 * m + 4` hubs for each edge of `G`, all adjacent to
the four copies of the ends of that edge. Then `G` has pathwidth at most `K` if and only if `H` has
pathwidth at most `2 * K + 2`:

* From a path decomposition of `G`, double each bag and repeat it, adding one hub at a time.
* Conversely, take a path decomposition of `H` whose bags have at most `2 * K + 3` vertices. If the
  hubs of an edge do not fit in one bag, then some bag contains the four copies of its ends. So the
  vertices of `G` with both copies in a bag form the bags of a path decomposition of `G`, once each
  isolated vertex left out gets a bag of its own. If the hubs of an edge fit in one bag, then
  `K` is at least `2 * m`, and one bag can hold the ends of all the edges of `G`.

For the underlying NP-hardness result: T. Kloks, H. Bodlaender, H. Müller and D. Kratsch,
*Computing treewidth and minimum fill-in: all you need are the minimal separators*, Algorithms
(ESA '93), Lecture Notes in Computer Science 726 (1993), 260-271, doi:10.1007/3-540-57273-2_61, on
bipartite distance-hereditary graphs; Wikipedia, *Pathwidth* (section *Computing
path-decompositions*), records this result. The proof formalized here makes no claim of
independence or priority.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthBipartite

open Finset
open PathwidthChordalGraphs (PathwidthChordalGraphsInstance PathwidthChordalGraphsFeasible)

/-! ### Sequences of bags of labels -/

/-- Each listed edge has two distinct ends below `n`. -/
private def Valid (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

/-- The bags `P 0, P 1, …` have at most `B` labels each, each listed edge has both ends in a
common bag, and each label lies in consecutive bags. -/
private structure IsBagSequence (es : List (ℕ × ℕ)) (B : ℕ) (P : ℕ → Finset ℕ) : Prop where
  size : ∀ i, #(P i) ≤ B
  edge : ∀ e ∈ es, ∃ i, e.1 ∈ P i ∧ e.2 ∈ P i
  run : ∀ x i j k, i ≤ j → j ≤ k → x ∈ P i → x ∈ P k → x ∈ P j

-- Isolated vertices need no bag here: `feasible_of_bagsOK` adds one for each of them.
private theorem feasible_iff {n K : ℕ} {es : List (ℕ × ℕ)} (hes : Valid n es) :
    PathwidthChordalGraphsFeasible (n, es, K) ↔ ∃ P, IsBagSequence es (K + 1) P := by
  classical
  constructor
  · rintro ⟨r, X, ⟨-, edge, run⟩, size⟩
    let P (i : ℕ) : Finset ℕ := if h : i < r then (X ⟨i, h⟩).map Fin.valEmbedding else ∅
    have mem {x i : ℕ} : x ∈ P i ↔ ∃ (hi : i < r) (hx : x < n), (⟨x, hx⟩ : Fin n) ∈ X ⟨i, hi⟩ := by
      by_cases hi : i < r
      · simp only [P, hi, dite_true, mem_map, Fin.valEmbedding_apply, exists_true_left]
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨v.isLt, hv⟩
        · rintro ⟨hx, hv⟩
          exact ⟨_, hv, rfl⟩
      · simp [P, hi]
    refine ⟨P, fun i => ?_, fun e he => ?_, fun x i j k hij hjk hi hk => ?_⟩
    · by_cases hi : i < r
      · simpa [P, hi] using size ⟨i, hi⟩
      · simp [P, hi]
    · obtain ⟨h₁, h₂, hne⟩ := hes e he
      obtain ⟨t, ht₁, ht₂⟩ := edge ⟨e.1, h₁⟩ ⟨e.2, h₂⟩
        ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
      exact ⟨t, mem.mpr ⟨t.isLt, h₁, ht₁⟩, mem.mpr ⟨t.isLt, h₂, ht₂⟩⟩
    · obtain ⟨hi', hx, hi⟩ := mem.mp hi
      obtain ⟨hk', hx', hk⟩ := mem.mp hk
      exact mem.mpr ⟨hjk.trans_lt hk', hx, run _ ⟨i, hi'⟩ ⟨j, _⟩ ⟨k, hk'⟩ hij hjk hi hk⟩
  · rintro ⟨P, size, edge, run⟩
    choose! t ht using edge
    apply PathwidthBagCertificates.feasible_of_bagsOK (R := es.map fun e => (t e, (P (t e)).toList))
    simp only [PathwidthBagCertificates.bagsOK, Bool.and_eq_true, List.all_eq_true,
      List.any_eq_true, List.mem_map, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      mem_toList, length_toList, exists_exists_and_eq_and]
    refine ⟨⟨fun e he => ⟨e, he, ht e he⟩, fun e _ => size _⟩, fun a _ b _ c _ => ?_⟩
    by_cases h₁ : t b < t a
    · exact .inl (.inl h₁)
    by_cases h₂ : t c < t b
    · exact .inl (.inr h₂)
    refine .inr fun v hv => ?_
    by_cases hv' : v ∈ P (t c)
    · exact .inr (run v _ _ _ (not_lt.mp h₁) (not_lt.mp h₂) hv hv')
    · exact .inl hv'

/-- Let each label lie in consecutive bags. If each label of `A` shares a bag with each label of
`S`, then one bag contains all of `A` or one bag contains all of `S`. -/
private theorem subset_bag {P : ℕ → Finset ℕ} {A S : Finset ℕ}
    (run : ∀ x i j k, i ≤ j → j ≤ k → x ∈ P i → x ∈ P k → x ∈ P j)
    (h : ∀ a ∈ A, ∀ s ∈ S, ∃ i, a ∈ P i ∧ s ∈ P i) : ∃ i, A ⊆ P i ∨ S ⊆ P i := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨0, .inl (empty_subset _)⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨0, .inr (empty_subset _)⟩
  let first (a : ℕ) := sInf {i | a ∈ P i}
  have first_mem (a : ℕ) (ha : a ∈ A) : a ∈ P (first a) :=
    Nat.sInf_mem (s := {i | a ∈ P i}) ((h a ha s₀ hs₀).imp fun _ => And.left)
  have first_le (a i : ℕ) (hi : a ∈ P i) : first a ≤ i := Nat.sInf_le hi
  -- Let `a` be the label of `A` that appears last. If some `b ∈ A` is missing from the first bag
  -- of `a`, then `b` occurs only before it, so this bag contains every label of `S`.
  obtain ⟨a, ha, hmax⟩ := A.exists_max_image first hA
  refine ⟨first a, or_iff_not_imp_left.mpr fun hsub s hs => ?_⟩
  obtain ⟨b, hb, hmiss⟩ := not_subset.mp hsub
  obtain ⟨i, hbi, hsi⟩ := h b hb s hs
  obtain ⟨k, hak, hsk⟩ := h a ha s hs
  refine run s i (first a) k ?_ (first_le a k hak) hsi hsk
  by_contra hi
  exact hmiss (run b (first b) (first a) i (hmax b hb) (not_le.mp hi).le (first_mem b hb) hbi)

/-! ### Doubled vertices and hubs -/

/-- The number of hubs of each edge. -/
private def hubsPerEdge (es : List (ℕ × ℕ)) : ℕ := 4 * es.length + 4

/-- The number of hubs. The hubs of the edge at position `j` are the labels `a` with
`a / hubsPerEdge es = j`, and the copies of a vertex `v` are the labels `hubCount es + 2 * v` and
`hubCount es + (2 * v + 1)`. -/
private def hubCount (es : List (ℕ × ℕ)) : ℕ := es.length * hubsPerEdge es

/-- The edges between each hub and the four copies of the ends of its edge. -/
private def hubEdges (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (hubCount es)).flatMap fun a =>
    ((es.drop (a / hubsPerEdge es)).take 1).flatMap fun e =>
      [(a, hubCount es + 2 * e.1), (a, hubCount es + (2 * e.1 + 1)),
        (a, hubCount es + 2 * e.2), (a, hubCount es + (2 * e.2 + 1))]

private theorem hubsPerEdge_pos (es : List (ℕ × ℕ)) : 0 < hubsPerEdge es := Nat.succ_pos _

private theorem mem_hubEdges {es : List (ℕ × ℕ)} {a b : ℕ} :
    (a, b) ∈ hubEdges es ↔ ∃ e, es[a / hubsPerEdge es]? = some e ∧ ∃ v, (v = e.1 ∨ v = e.2) ∧
      (b = hubCount es + 2 * v ∨ b = hubCount es + (2 * v + 1)) := by
  have row {j : ℕ} {e : ℕ × ℕ} : e ∈ (es.drop j).take 1 ↔ es[j]? = some e := by
    rw [List.take_one, List.head?_drop, Option.mem_toList]
  simp only [hubEdges, List.mem_flatMap, List.mem_range, row, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a', -, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨e, he, _, .inl rfl, .inl rfl⟩, ⟨e, he, _, .inl rfl, .inr rfl⟩,
      ⟨e, he, _, .inr rfl, .inl rfl⟩, ⟨e, he, _, .inr rfl, .inr rfl⟩]
  · rintro ⟨e, he, v, hv, hb⟩
    refine ⟨a, (Nat.div_lt_iff_lt_mul (hubsPerEdge_pos es)).mp (List.getElem?_eq_some_iff.mp he).1,
      e, he, ?_⟩
    rcases hv with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private theorem hub_lt {es : List (ℕ × ℕ)} {a b : ℕ} (h : (a, b) ∈ hubEdges es) :
    a < hubCount es ∧ hubCount es ≤ b := by
  obtain ⟨e, he, v, -, hb⟩ := mem_hubEdges.mp h
  exact ⟨(Nat.div_lt_iff_lt_mul (hubsPerEdge_pos es)).mp (List.getElem?_eq_some_iff.mp he).1,
    by omega⟩

private theorem nodup_hubEdges {n : ℕ} {es : List (ℕ × ℕ)} (hes : Valid n es) :
    (hubEdges es).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a _ => ?_, ?_⟩
  · cases h : es.drop (a / hubsPerEdge es) with
    | nil => simp
    | cons e l =>
      have := (hes e (List.mem_of_mem_drop (h ▸ List.mem_cons_self))).2.2
      simp
      omega
  · refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_flatMap]
    rintro ⟨x, y⟩ ⟨e, -, h₁⟩ ⟨e', -, h₂⟩
    simp at h₁ h₂
    omega

private theorem valid_hubEdges {n : ℕ} {es : List (ℕ × ℕ)} (hes : Valid n es) :
    Valid (hubCount es + 2 * n) (hubEdges es) := by
  rintro ⟨a, b⟩ hab
  obtain ⟨e, he, v, hv, hb⟩ := mem_hubEdges.mp hab
  have := hes e (List.mem_of_getElem? he)
  have := hub_lt hab
  simp only
  omega

/-! ### Comparing the two pathwidths -/

private theorem exists_hubEdges_bags {es : List (ℕ × ℕ)} {B : ℕ} {P : ℕ → Finset ℕ}
    (h : IsBagSequence es B P) : ∃ Q, IsBagSequence (hubEdges es) (2 * B + 1) Q := by
  classical
  have time (a : ℕ) : ∃ t, ∀ e, es[a / hubsPerEdge es]? = some e → e.1 ∈ P t ∧ e.2 ∈ P t := by
    cases he : es[a / hubsPerEdge es]? with
    | none => exact ⟨0, by simp⟩
    | some e =>
      obtain ⟨i, hi⟩ := h.edge e (List.mem_of_getElem? he)
      exact ⟨i, by simpa using hi⟩
  choose t ht using time
  let L := hubCount es
  -- Double each bag and repeat it once for each hub `a`. Add `a` to its own repetition of the bag
  -- `P (t a)`, which contains the ends of the edge of `a`.
  let Q (i : ℕ) : Finset ℕ := (P (i / L)).biUnion (fun v => {L + 2 * v, L + (2 * v + 1)}) ∪
    ({i % L} : Finset ℕ).filter fun a => a < L ∧ t a = i / L
  have mem {x i : ℕ} : x ∈ Q i ↔
      (L ≤ x ∧ (x - L) / 2 ∈ P (i / L)) ∨ (x = i % L ∧ x < L ∧ t x = i / L) := by
    simp only [Q, mem_union, mem_biUnion, mem_insert, mem_singleton, mem_filter]
    refine or_congr ⟨?_, fun ⟨hx, hv⟩ => ⟨_, hv, by omega⟩⟩ Iff.rfl
    rintro ⟨v, hv, hx⟩
    have : (x - L) / 2 = v := by omega
    exact ⟨by omega, this ▸ hv⟩
  refine ⟨Q, fun i => ?_, fun ⟨a, b⟩ hab => ?_, fun x i j k hij hjk hi hk => ?_⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_filter_le _ _))
    refine (card_biUnion_le_card_mul _ _ 2 fun v _ => card_le_two).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left 2 (h.size _)
  · obtain ⟨e, he, v, hv, hb⟩ := mem_hubEdges.mp hab
    have ha : a < L := (hub_lt hab).1
    have hdiv : (L * t a + a) / L = t a := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, add_zero]
    have hmod : (L * t a + a) % L = a := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    refine ⟨L * t a + a, mem.mpr (.inr ⟨hmod.symm, ha, hdiv.symm⟩), mem.mpr (.inl ?_)⟩
    have : (b - L) / 2 = v := by change _ = L + _ ∨ _ = L + _ at hb; omega
    rw [this, hdiv]
    exact ⟨(hub_lt hab).2, hv.elim (· ▸ (ht a e he).1) (· ▸ (ht a e he).2)⟩
  · rcases mem.mp hi with ⟨hx, hi⟩ | ⟨hx, hlt, hi⟩ <;>
      rcases mem.mp hk with ⟨hx', hk⟩ | ⟨hx', hlt', hk⟩
    · exact mem.mpr (.inl ⟨hx, h.run _ _ _ _ (Nat.div_le_div_right hij)
        (Nat.div_le_div_right hjk) hi hk⟩)
    · omega
    · omega
    · have hik : i = k := by
        rw [← Nat.div_add_mod i L, ← Nat.div_add_mod k L, ← hi, ← hk, ← hx, ← hx']
      have : i = j := by omega
      exact this ▸ mem.mpr (.inr ⟨hx, hlt, hi⟩)

private theorem exists_bags_of_hubEdges {es : List (ℕ × ℕ)} {K : ℕ} {Q : ℕ → Finset ℕ}
    (h : IsBagSequence (hubEdges es) (2 * K + 3) Q) : ∃ P, IsBagSequence es (K + 1) P := by
  classical
  by_cases hK : hubsPerEdge es ≤ 2 * K + 3
  · -- One bag can hold the ends of all the edges.
    refine ⟨fun _ => (es.map Prod.fst ++ es.map Prod.snd).toFinset, fun _ => ?_,
      fun e he => ⟨0, ?_, ?_⟩, fun _ _ _ _ _ _ hx _ => hx⟩
    · refine (List.toFinset_card_le _).trans ?_
      simp only [List.length_append, List.length_map]
      unfold hubsPerEdge at hK
      omega
    · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem he))
    · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem he))
  let L := hubCount es
  -- Keep the vertices with both copies in the bag.
  let P (i : ℕ) : Finset ℕ := ((Q i).image fun x => (x - L) / 2).filter fun v =>
    L + 2 * v ∈ Q i ∧ L + (2 * v + 1) ∈ Q i
  have mem {v i : ℕ} : v ∈ P i ↔ L + 2 * v ∈ Q i ∧ L + (2 * v + 1) ∈ Q i := by
    simp only [P, mem_filter, mem_image, and_iff_right_iff_imp]
    exact fun hv => ⟨_, hv.1, by omega⟩
  refine ⟨P, fun i => ?_, fun e he => ?_, fun v i j k hij hjk hi hk =>
    mem.mpr ⟨h.run _ _ _ _ hij hjk (mem.mp hi).1 (mem.mp hk).1,
      h.run _ _ _ _ hij hjk (mem.mp hi).2 (mem.mp hk).2⟩⟩
  · have hcard : #(P i ×ˢ range 2) ≤ #(Q i) := by
      refine card_le_card_of_injOn (fun p => L + (2 * p.1 + p.2)) ?_ ?_
      · rintro ⟨v, b⟩ hp
        obtain ⟨hv, hb⟩ := mem_product.mp hp
        obtain rfl | rfl : b = 0 ∨ b = 1 := by have := mem_range.mp hb; omega
        exacts [(mem.mp hv).1, (mem.mp hv).2]
      · rintro ⟨v, b⟩ hp ⟨w, c⟩ hq heq
        have hb := mem_range.mp (mem_product.mp hp).2
        have hc := mem_range.mp (mem_product.mp hq).2
        simp only at heq hb hc
        exact Prod.ext (by simp only; omega) (by simp only; omega)
    rw [card_product, card_range] at hcard
    have := h.size i
    omega
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem he
    let M := hubsPerEdge es
    have near {a : ℕ} (ha : a ∈ Ico (j * M) (j * M + M)) : es[a / M]? = some e := by
      rw [mem_Ico] at ha
      rwa [Nat.div_eq_of_lt_le ha.1 (by rw [Nat.succ_mul]; exact ha.2)]
    obtain ⟨i, hi | hi⟩ := subset_bag h.run
      (A := {L + 2 * e.1, L + (2 * e.1 + 1), L + 2 * e.2, L + (2 * e.2 + 1)})
      (S := Ico (j * M) (j * M + M)) (by
        intro b hb a ha
        have hab : (a, b) ∈ hubEdges es := by
          refine mem_hubEdges.mpr ⟨e, near ha, ?_⟩
          simp only [mem_insert, mem_singleton] at hb
          rcases hb with hb | hb | hb | hb
          exacts [⟨_, .inl rfl, .inl hb⟩, ⟨_, .inl rfl, .inr hb⟩, ⟨_, .inr rfl, .inl hb⟩,
            ⟨_, .inr rfl, .inr hb⟩]
        exact (h.edge _ hab).imp fun _ => And.symm)
    · exact ⟨i, mem.mpr ⟨hi (by simp), hi (by simp)⟩, mem.mpr ⟨hi (by simp), hi (by simp)⟩⟩
    · have := (card_le_card hi).trans (h.size i)
      rw [Nat.card_Ico] at this
      omega

/-! ### The bipartite instance -/

/-- The bipartite graph on the hubs and the copies, with the bound `2 * K + 2`. -/
private def bipartiteInstance (i : PathwidthChordalGraphsInstance) :
    PathwidthChordalGraphsInstance :=
  (hubCount i.2.1 + 2 * i.1, hubEdges i.2.1, 2 * i.2.2 + 2)

private theorem wellFormed_bipartiteInstance {i : PathwidthChordalGraphsInstance}
    (hi : Valid i.1 i.2.1) : WellFormed (bipartiteInstance i) := by
  obtain ⟨n, es, K⟩ := i
  refine ⟨⟨nodup_hubEdges hi, fun e he => ?_⟩, ?_, Nat.succ_pos _⟩
  · obtain ⟨h₁, h₂, h₃⟩ := valid_hubEdges hi e he
    exact ⟨h₁, h₂, h₃, fun h => (hub_lt h).1.not_ge (hub_lt he).2⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun x => if x.val < hubCount es then 0 else 1) ?_⟩
    rintro x y ⟨-, h | h⟩ <;> simp [hub_lt h]

private theorem feasible_bipartiteInstance {i : PathwidthChordalGraphsInstance}
    (hi : Valid i.1 i.2.1) :
    PathwidthChordalGraphsFeasible (bipartiteInstance i) ↔ PathwidthChordalGraphsFeasible i := by
  obtain ⟨n, es, K⟩ := i
  exact (feasible_iff (valid_hubEdges hi)).trans
    (Iff.trans ⟨fun ⟨_, h⟩ => exists_bags_of_hubEdges h, fun ⟨_, h⟩ => exists_hubEdges_bags h⟩
      (feasible_iff hi).symm)

/-! ### Polynomial time -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open PolyRaw (const natAdd natMul natDiv)

private theorem polyRaw_hubsPerEdge : PolyRaw hubsPerEdge :=
  natAdd (natMul (const 4) PolyRaw.length) (const 4)

private theorem polyRaw_hubCount : PolyRaw hubCount :=
  natMul PolyRaw.length polyRaw_hubsPerEdge

private theorem polyRaw_hubEdges : PolyRaw hubEdges := by
  have labels : PolyRaw fun es => List.range (hubCount es) := by
    refine PolyRaw.range polyRaw_hubCount (Polynomial.X * (4 * Polynomial.X + 4)) fun es => ?_
    have := PolyRaw.length_le_encode_list es
    simp only [hubCount, hubsPerEdge, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_ofNat]
    gcongr
  have row : PolyRaw fun p : List (ℕ × ℕ) × ℕ => (p.1.drop (p.2 / hubsPerEdge p.1)).take 1 :=
    (PolyRaw.fst.pair (natDiv PolyRaw.snd (PolyRaw.fst.comp polyRaw_hubsPerEdge))).comp
      PolyRaw.dropTakeOne
  refine PolyRaw.listFlatMap labels (PolyRaw.listFlatMap row ?_)
  have a : PolyRaw fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have c : PolyRaw fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => hubCount p.1.1 :=
    (PolyRaw.fst.comp PolyRaw.fst).comp polyRaw_hubCount
  have u : PolyRaw fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => 2 * p.2.1 :=
    natMul (const 2) (PolyRaw.snd.comp PolyRaw.fst)
  have v : PolyRaw fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => 2 * p.2.2 :=
    natMul (const 2) (PolyRaw.snd.comp PolyRaw.snd)
  exact (a.pair (natAdd c u)).cons ((a.pair (natAdd c (u.comp PolyRaw.succ))).cons
    ((a.pair (natAdd c v)).cons (a.pair (natAdd c (v.comp PolyRaw.succ))).singleton))

private theorem polyRaw_bipartiteInstance : PolyRaw bipartiteInstance := by
  have es : PolyRaw fun i : PathwidthChordalGraphsInstance => i.2.1 := PolyRaw.snd.comp PolyRaw.fst
  exact (natAdd (es.comp polyRaw_hubCount) (natMul (const 2) PolyRaw.fst)).pair
    ((es.comp polyRaw_hubEdges).pair
      (natAdd (natMul (const 2) (PolyRaw.snd.comp PolyRaw.snd)) (const 2)))

/-- **SAT reduces to PATHWIDTH OF BIPARTITE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Kloks, Bodlaender, Müller and Kratsch (1993). -/
public theorem satDec_polyManyOneRed_pathwidthBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pathwidthBipartiteDec := by
  classical
  let red (x : List Bool) : PathwidthChordalGraphsInstance :=
    (bitDecode (α := PathwidthChordalGraphsInstance) x).elim (0, [], 0) bipartiteInstance
  have hred : IsPolyTime red := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat))
    polyRaw_bipartiteInstance _
  refine (PathwidthChordalGraphs.satDec_polyManyOneRed_of_chordal_agreement
    (L := fun x => pathwidthBipartiteDec (bitEncode (red x))) ?_ fun i hi => ?_).trans
      ⟨_, hred.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  · have : bitDecode (α := PathwidthChordalGraphsInstance) [] = none := rfl
    simp [red, this, pathwidthBipartiteDec, bitDecode_bitEncode, WellFormed]
  · have hes : Valid i.1 i.2.1 := fun e he => ⟨(hi.1.2 e he).1, (hi.1.2 e he).2.1,
      (hi.1.2 e he).2.2.1⟩
    simp only [red, bitDecode_bitEncode, Option.elim_some, pathwidthBipartiteDec,
      PathwidthChordalGraphs.pathwidthChordalGraphsDec, hi, wellFormed_bipartiteInstance hes,
      feasible_bipartiteInstance hes, true_and]

end MetaMathlibExt.Complexity.NPComplete.PathwidthBipartite
