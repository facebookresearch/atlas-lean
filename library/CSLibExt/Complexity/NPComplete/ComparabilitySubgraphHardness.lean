/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ComparabilitySubgraphDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to COMPARABILITY SUBGRAPH

Start from Karp's reduction of SAT to CLIQUE, which asks for `k` pairwise adjacent vertices. Let `H`
be the complement of its graph, with `n` vertices and `m` edges: the question is whether `H` has `k`
independent vertices. The output graph has the vertices of `H`, a reference vertex `n`, a vertex
`n + 1`, and the inner vertices of

* a path with three edges from `n` to each vertex of `H` and to `n + 1`;
* for each edge `uv` of `H`, a path with three edges from `u` to `v` and paths with two edges
  from `u` to `n` and from `v` to `n`.

This graph has no triangle. In a transitive orientation of a triangle-free graph no arc enters the
tail of another arc, so a set of edges forms a comparability graph exactly when some two-colouring
of the vertices separates the ends of each of them. A two-colouring extends to the inner vertices
of a path so as to separate the ends of all its edges but at most one, and of all its edges exactly
when the ends of the path have different colours (three edges) or the same colour (two edges).

Let `S` be the set of vertices of `H` coloured differently from `n`. Of the edges on the paths of an
edge `uv` of `H`, at most six are separated, and at most four if `u` and `v` are both in `S`. So at
most `2 * n + 6 * m + 3 + |S| - 2 * e` edges are separated, where `e` counts the edges of `H` inside
`S`, and some colouring with the same `S` attains this bound. Removing one end of each edge inside
`S` leaves at least `|S| - e` independent vertices. Hence `H` has `k` independent vertices exactly
when some two-colouring separates the ends of `2 * n + 6 * m + k + 3` edges, the threshold.

This construction is derived here.

Source for the underlying NP-hardness result:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT29] TRANSITIVE SUBGRAPH, comment;
M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of
the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264,
doi:10.1145/800133.804355 (Theorem 14);
M. Yannakakis, "Edge-deletion problems", SIAM Journal on Computing 10 (1981),
297-309, doi:10.1137/0210021.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ComparabilitySubgraph

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

private abbrev Edge := ℕ × ℕ

-- The two-colouring `c` separates the ends of `e`.
private def cut (c : ℕ → Bool) (e : Edge) : Bool := c e.1 != c e.2

/-! ### Comparability subgraphs of a triangle-free graph -/

private theorem feasible_iff_cut {N K : ℕ} {E : List Edge} (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < N)
    (tri : ∀ i j k, (i, j) ∈ E → (i, k) ∈ E → (j, k) ∈ E → False) :
    ComparabilitySubgraphFeasible (N, E, K) ↔ ∃ c, K ≤ E.countP (cut c) := by
  classical
  constructor
  · rintro ⟨F, hF, hK, r, hr, hadj⟩
    have edge {u v : Fin N} (h : r u v) : (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E :=
      ((SimpleGraph.fromRel_adj _ _ _).mp ((hadj u v).mpr (.inl h))).2.imp
        (hF.subset ·) (hF.subset ·)
    have noPath {u v w : Fin N} (h : r u v) (h' : r v w) : False := by
      rcases edge h with h₁ | h₁ <;> rcases edge h' with h₂ | h₂ <;>
        rcases edge (hr.trans _ _ _ h h') with h₃ | h₃ <;>
        first
        | exact tri _ _ _ h₁ h₂ h₃ | exact tri _ _ _ h₁ h₃ h₂ | exact tri _ _ _ h₂ h₁ h₃
        | exact tri _ _ _ h₂ h₃ h₁ | exact tri _ _ _ h₃ h₁ h₂ | exact tri _ _ _ h₃ h₂ h₁
        | have := hE _ h₁; have := hE _ h₂; have := hE _ h₃; omega
    -- Colour the heads of the arcs.
    let c (v : ℕ) : Bool := decide (∃ u w : Fin N, w.val = v ∧ r u w)
    have ends {u v : Fin N} (h : r u v) : c u = false ∧ c v = true := by
      refine ⟨decide_eq_false ?_, decide_eq_true ⟨u, v, rfl, h⟩⟩
      rintro ⟨w, u', hu, h'⟩
      exact noPath (Fin.ext hu ▸ h') h
    have all : ∀ e ∈ F, cut c e = true := by
      rintro ⟨a, b⟩ he
      obtain ⟨hab, hb⟩ := hE _ (hF.subset he)
      let u : Fin N := ⟨a, hab.trans hb⟩
      let v : Fin N := ⟨b, hb⟩
      change (c u != c v) = true
      rcases (hadj u v).mp ((SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun h => hab.ne (congrArg Fin.val h), .inl he⟩) with h | h <;> simp [ends h]
    exact ⟨c, hK.trans (List.countP_eq_length.mpr all ▸ hF.countP_le)⟩
  · rintro ⟨c, hc⟩
    refine ⟨E.filter (cut c), List.filter_sublist, by rwa [← List.countP_eq_length_filter],
      fun u v => (edgeGraph N (E.filter (cut c))).Adj u v ∧ c u = false ∧ c v = true,
      { irrefl := fun u h => by simp [h.2.1] at h
        trans := fun u v w h h' => by simp [h.2.2] at h' }, fun u v => ⟨fun h => ?_, ?_⟩⟩
    · have hne : c u ≠ c v := by
        rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h' | h'
        · simpa [cut] using (List.mem_filter.mp h').2
        · exact Ne.symm (by simpa [cut] using (List.mem_filter.mp h').2)
      cases hu : c u <;> cases hv : c v <;> simp_all [SimpleGraph.adj_comm]
    · rintro (h | h)
      exacts [h.1, h.1.symm]

/-! ### Joining pairs of vertices by paths -/

-- A pair of vertices, to be joined by a path with three edges (`true`) or two (`false`).
private abbrev Link := Edge × Bool

-- The path of `l`, with inner vertex `x` and, if it has three edges, `x + 1`.
private def path (x : ℕ) (l : Link) : List Edge :=
  if l.2 then [(l.1.1, x), (x, x + 1), (l.1.2, x + 1)] else [(l.1.1, x), (l.1.2, x)]

-- The paths of the links in `L`, with two new numbers for each, from `b` on.
private def paths (b : ℕ) (L : List Link) : List Edge :=
  L.zipIdx.flatMap fun p => path (b + 2 * p.2) p.1

private theorem paths_cons (b : ℕ) (l : Link) (L : List Link) :
    paths b (l :: L) = path b l ++ paths (b + 2) L := by
  simp only [paths, List.zipIdx_cons, List.zipIdx_succ, List.flatMap_cons, List.flatMap_map,
    Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm 2]

-- Some extension of `c` to the inner vertices separates the ends of every edge on the path of `l`.
private def kept (c : ℕ → Bool) (l : Link) : Bool := cut c l.1 == l.2

-- The links join distinct vertices below `o`, so numbers from `o` on are free for inner vertices.
private abbrev Below (o : ℕ) (L : List Link) : Prop :=
  ∀ l ∈ L, l.1.1 < o ∧ l.1.2 < o ∧ l.1.1 ≠ l.1.2

private theorem mem_path {x u v : ℕ} {l : Link} : (u, v) ∈ path x l ↔
    if l.2 then u = l.1.1 ∧ v = x ∨ u = x ∧ v = x + 1 ∨ u = l.1.2 ∧ v = x + 1
    else (u = l.1.1 ∨ u = l.1.2) ∧ v = x := by
  unfold path
  split_ifs <;> simp [or_and_right]

section

variable {o b : ℕ} {L : List Link}

private theorem paths_mem (hb : o ≤ b) (hL : Below o L) : ∀ e ∈ paths b L,
    (e.1 < o ∨ b ≤ e.1) ∧ e.1 < e.2 ∧ b ≤ e.2 ∧ e.2 < b + 2 * L.length := by
  induction L generalizing b with
  | nil => simp [paths]
  | cons l L ih =>
    obtain ⟨hl, hL⟩ := List.forall_mem_cons.mp hL
    rintro ⟨u, v⟩ he
    rw [paths_cons, List.mem_append] at he
    rw [List.length_cons]
    rcases he with he | he
    · rw [mem_path] at he
      split_ifs at he <;> dsimp only <;> omega
    · have := ih (b := b + 2) (by omega) hL _ he
      omega

private theorem paths_nodup (hb : o ≤ b) (hL : Below o L) : (paths b L).Nodup := by
  induction L generalizing b with
  | nil => exact .nil
  | cons l L ih =>
    obtain ⟨hl, hL⟩ := List.forall_mem_cons.mp hL
    rw [paths_cons, List.nodup_append]
    refine ⟨?_, ih (by omega) hL, ?_⟩
    · unfold path
      split_ifs <;> simp <;> omega
    · rintro ⟨u, v⟩ h _ h' rfl
      have := paths_mem (by omega) hL _ h'
      rw [mem_path] at h
      split_ifs at h <;> omega

private theorem paths_triangleFree (hb : o ≤ b) (hL : Below o L) (i j k : ℕ)
    (h₁ : (i, j) ∈ paths b L) (h₂ : (i, k) ∈ paths b L) (h₃ : (j, k) ∈ paths b L) : False := by
  induction L generalizing b with
  | nil => simp [paths] at h₁
  | cons l L ih =>
    obtain ⟨hl, hL⟩ := List.forall_mem_cons.mp hL
    have new := paths_mem (b := b + 2) (by omega) hL
    simp only [paths_cons, List.mem_append, mem_path] at h₁ h₂ h₃
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃
    case inr.inr.inr => exact ih (by omega) hL h₁ h₂ h₃
    all_goals
      try have := new _ h₁
      try have := new _ h₂
      try have := new _ h₃
      split_ifs at * <;> omega

private theorem countP_paths_le (c : ℕ → Bool) (b : ℕ) (L : List Link) :
    (paths b L).countP (cut c) ≤ L.length + L.countP Prod.snd + L.countP (kept c) := by
  induction L generalizing b with
  | nil => simp [paths]
  | cons l L ih =>
    have := ih (b + 2)
    have : (path b l).countP (cut c) ≤
        1 + (if l.2 then 1 else 0) + if kept c l then 1 else 0 := by
      obtain ⟨⟨u, v⟩, t⟩ := l
      cases t <;> cases hu : c u <;> cases hv : c v <;> cases hx : c b <;> cases hy : c (b + 1) <;>
        simp [path, kept, cut, hu, hv, hx, hy]
    simp only [paths_cons, List.countP_append, List.length_cons, List.countP_cons]
    omega

private theorem exists_countP_paths_ge (hb : o ≤ b) (hL : Below o L) (c : ℕ → Bool) :
    ∃ c' : ℕ → Bool, (∀ v < b, c' v = c v) ∧
      L.length + L.countP Prod.snd + L.countP (kept c) ≤ (paths b L).countP (cut c') := by
  induction L generalizing b c with
  | nil => exact ⟨c, fun _ _ => rfl, by simp [paths]⟩
  | cons l L ih =>
    obtain ⟨hl, hL⟩ := List.forall_mem_cons.mp hL
    let d (v : ℕ) : Bool := if v = b then !c l.1.1 else if v = b + 1 then c l.1.1 else c v
    have hd (v : ℕ) (hv : v < b) : d v = c v := by
      simp [d, show v ≠ b by omega, show v ≠ b + 1 by omega]
    obtain ⟨c', hc, h⟩ := ih (b := b + 2) (by omega) hL d
    have old (v : ℕ) (hv : v < b) : c' v = c v := (hc v (by omega)).trans (hd v hv)
    have h₀ : c' b = !c l.1.1 := (hc b (by omega)).trans (by simp [d])
    have h₁ : c' (b + 1) = c l.1.1 := (hc _ (by omega)).trans (by simp [d])
    have same : L.countP (kept d) = L.countP (kept c) := by
      refine List.countP_congr fun m hm => ?_
      obtain ⟨h₁, h₂, -⟩ := hL m hm
      simp only [kept, cut, hd _ (h₁.trans_le hb), hd _ (h₂.trans_le hb)]
    have : 1 + (if l.2 then 1 else 0) + (if kept c l then 1 else 0) ≤
        (path b l).countP (cut c') := by
      have hu := old _ (hl.1.trans_le hb)
      have hv := old _ (hl.2.1.trans_le hb)
      obtain ⟨⟨u, v⟩, t⟩ := l
      cases t <;> cases hu' : c u <;> cases hv' : c v <;> simp_all [path, kept, cut]
    refine ⟨c', old, ?_⟩
    simp only [paths_cons, List.countP_append, List.length_cons, List.countP_cons]
    omega

private theorem exists_cut_paths_iff (hb : o ≤ b) (hL : Below o L) {t : ℕ} :
    (∃ c, L.length + L.countP Prod.snd + t ≤ (paths b L).countP (cut c)) ↔
      ∃ c, t ≤ L.countP (kept c) := by
  constructor
  · rintro ⟨c, h⟩
    have := countP_paths_le c b L
    exact ⟨c, by omega⟩
  · rintro ⟨c, h⟩
    obtain ⟨c', -, h'⟩ := exists_countP_paths_ge hb hL c
    exact ⟨c', by omega⟩

end

/-! ### Links for an independent set -/

-- An edge `uv`: both ends to the reference vertex `n` by two edges, and `u` to `v` by three.
private def edgeLinks (n : ℕ) (e : Edge) : List Link :=
  [((e.1, n), false), ((e.2, n), false), (e, true)]

-- The extra vertex `n + 1` keeps the threshold positive when the graph is empty.
private def links (n : ℕ) (es : List Edge) : List Link :=
  ((n, n + 1), true) :: ((List.range n).map fun u => ((u, n), true)) ++ es.flatMap (edgeLinks n)

-- The graph on `0, …, n - 1` with edge list `es` has at least `k` independent vertices.
private def Indep (n k : ℕ) (es : List Edge) : Prop :=
  ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ k ≤ S.card ∧ ∀ e ∈ es, e.1 ∈ S → e.2 ∉ S

section

variable {n k : ℕ} {es : List Edge}

private theorem links_below (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    Below (n + 2) (links n es) := by
  intro l hl
  simp only [links, edgeLinks, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_range, List.mem_flatMap, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | ⟨u, hu, rfl⟩ | ⟨e, he, rfl | rfl | rfl⟩
  · simp
  · dsimp only; omega
  all_goals have := hes e he; dsimp only; omega

private theorem size_links (n : ℕ) (es : List Edge) : (links n es).length = n + 3 * es.length + 1 ∧
    (links n es).countP Prod.snd = n + es.length + 1 := by
  have h : (es.flatMap (edgeLinks n)).length = 3 * es.length ∧
      (es.flatMap (edgeLinks n)).countP Prod.snd = es.length := by
    induction es with
    | nil => simp
    | cons e es ih => simp [ih, edgeLinks]; omega
  have h' : (List.range n).countP (Prod.snd ∘ fun u => ((u, n), true)) = n := by
    simp [Function.comp_def]
  simp only [links, List.length_append, List.countP_append, h, h', List.length_cons,
    List.length_map, List.length_range, List.countP_cons, List.countP_map, ite_true]
  omega

-- Both ends of `e` are coloured differently from `n`.
private def both (c : ℕ → Bool) (n : ℕ) (e : Edge) : Bool := c e.1 != c n && c e.2 != c n

private theorem countP_links (c : ℕ → Bool) (n : ℕ) (es : List Edge) :
    (links n es).countP (kept c) + 2 * es.countP (both c n) =
      (if c n != c (n + 1) then 1 else 0) + (List.range n).countP (fun u => c u != c n) +
        2 * es.length := by
  have h : (es.flatMap (edgeLinks n)).countP (kept c) + 2 * es.countP (both c n) =
      2 * es.length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons, List.countP_append, List.countP_cons, List.length_cons]
      cases h₁ : c e.1 <;> cases h₂ : c e.2 <;> cases h₃ : c n <;>
        simp [edgeLinks, kept, cut, both, h₁, h₂, h₃] <;> omega
  have h' : (List.range n).countP (kept c ∘ fun u => ((u, n), true)) =
      (List.range n).countP (fun u => c u != c n) := by
    simp [Function.comp_def, kept, cut]
  simp only [links, List.countP_append, List.countP_cons, List.countP_map, h']
  simp only [kept, cut, beq_true]
  omega

private theorem exists_kept_links_iff (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    (∃ c, 2 * es.length + k + 1 ≤ (links n es).countP (kept c)) ↔ Indep n k es := by
  have card (p : ℕ → Bool) :
      (List.range n).countP p = ((Finset.range n).filter fun u => p u = true).card := by
    simpa [Nat.count] using Nat.count_eq_card_filter_range (fun u => p u = true) n
  constructor
  · rintro ⟨c, h⟩
    have count := countP_links c n es
    rw [card] at count
    set A := (Finset.range n).filter fun u => (c u != c n) = true
    let D := ((es.filter (both c n)).map Prod.fst).toFinset
    have hD : D.card ≤ es.countP (both c n) := by
      rw [List.countP_eq_length_filter]
      exact (List.toFinset_card_le _).trans (by rw [List.length_map])
    have := Finset.le_card_sdiff D A
    refine ⟨A \ D, fun v hv => ?_, by split_ifs at count <;> omega, fun e he h₁ h₂ => ?_⟩
    · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
    · obtain ⟨h₁, hd⟩ := Finset.mem_sdiff.mp h₁
      have h₁ := (Finset.mem_filter.mp h₁).2
      have h₂ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h₂).1).2
      exact hd (List.mem_toFinset.mpr (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨he, by simp only [both, h₁, h₂, Bool.and_self]⟩)))
  · rintro ⟨S, hS, hk, hi⟩
    let c (v : ℕ) : Bool := decide (v ∈ S ∨ v = n + 1)
    have hc (v : ℕ) (hv : v < n) : c v = decide (v ∈ S) := by
      simp [c, show v ≠ n + 1 by omega]
    have hn : c n = false := by simp [c, show n ∉ S from fun h => (hS n h).false]
    have hn' : c (n + 1) = true := by simp [c]
    have hb : es.countP (both c n) = 0 := List.countP_eq_zero.mpr fun e he => by
      have := hes e he
      simpa [both, hn, hc e.1 (by omega), hc e.2 (by omega)] using hi e he
    have hs : S = (Finset.range n).filter fun u => (c u != c n) = true := by
      ext v
      by_cases hv : v < n
      · simp [hv, hc v hv, hn]
      · simp [hv, mt (hS v) hv]
    have count := countP_links c n es
    rw [card, ← hs, hb, hn, hn'] at count
    exact ⟨c, by simp at count; omega⟩

/-! ### The instance -/

private def target (n k : ℕ) (es : List Edge) : ComparabilitySubgraphInstance :=
  (n + 2 + 2 * (links n es).length, paths (n + 2) (links n es), 2 * n + 6 * es.length + k + 3)

private theorem target_correct (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    comparabilitySubgraphDec (bitEncode (target n k es)) = true ↔ Indep n k es := by
  have hL := links_below hes
  have edge := paths_mem le_rfl hL
  obtain ⟨h₁, h₂⟩ := size_links n es
  have key : ComparabilitySubgraphFeasible (target n k es) ↔ Indep n k es := by
    rw [← exists_kept_links_iff hes, ← exists_cut_paths_iff le_rfl hL, target,
      feasible_iff_cut (fun e he => ⟨(edge e he).2.1, (edge e he).2.2.2⟩)
        (paths_triangleFree le_rfl hL),
      show 2 * n + 6 * es.length + k + 3 = (links n es).length + (links n es).countP Prod.snd +
        (2 * es.length + k + 1) by omega]
  rw [comparabilitySubgraphDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  rw [and_iff_right_of_imp, key]
  rintro ⟨F, hF, hK, -⟩
  refine ⟨⟨paths_nodup le_rfl hL, fun e he => ?_⟩, by simp [target], hK.trans hF.length_le⟩
  obtain ⟨-, hlt, -, hle⟩ := edge e he
  exact ⟨hlt.trans hle, hle, hlt.ne, fun h => hlt.not_gt (edge _ h).2.1⟩

private theorem cliqueDec_iff_indep {bits : List Bool} (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) = true ↔ Indep n k (edgesOfBits n (bits.map not)) := by
  have hb' : (bits.map not).length = (pairs n).length := by rw [List.length_map, hb]
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, exists_natClique_iff]
  constructor
  · rintro ⟨S, hS, hk, h⟩
    refine ⟨S, hS, hk.ge, fun ⟨u, v⟩ he hu hv => ?_⟩
    obtain ⟨huv, hvn⟩ := edge_increasing he
    have := (mem_edges hb' huv hvn).mp he
    rw [adjBits_map_not hb huv.ne (huv.trans hvn) hvn, h u hu v hv huv] at this
    exact Bool.false_ne_true this
  · rintro ⟨S, hS, hk, h⟩
    obtain ⟨T, hT, rfl⟩ := Finset.exists_subset_card_eq hk
    refine ⟨T, fun v hv => hS v (hT hv), rfl, fun u hu v hv huv => ?_⟩
    by_contra ha
    refine h (u, v) ((mem_edges hb' huv (hS v (hT hv))).mpr ?_) (hT hu) (hT hv)
    rw [adjBits_map_not hb huv.ne (hS u (hT hu)) (hS v (hT hv))]
    simpa using ha

end

/-! ### Polynomial-time construction -/

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

-- The tuple `(n, es, k, _)` that `cliqueToDensest` writes for a CLIQUE word, with that word. The
-- word has `n` in unary, so its length bounds `n`, which the tuple has in binary.
private abbrev Input := DensestKSubgraph.DensestKSubgraphInstance × List Bool

-- The number of vertices, capped to be polynomial in the length of every input.
private def order (a : Input) : ℕ := min a.1.1 a.2.length

private theorem poly_order : PolyRaw order := by
  have h : PolyRaw (fun a : Input => a.1.1) := PolyRaw.fst.comp PolyRaw.fst
  exact (h.natSub (h.natSub (PolyRaw.snd.comp PolyRaw.length))).congr fun a => by
    unfold order; omega

private theorem poly_edges : PolyRaw (fun a : Input => a.1.2.1) := PolyRaw.fst.comp PolyRaw.snd_fst

private theorem poly_links : PolyRaw (fun a : Input => links (order a) a.1.2.1) := by
  have range : PolyRaw (fun a : Input => List.range (order a)) :=
    poly_order.range Polynomial.X fun a => by
      have := PolyRaw.length_le_encode_list a.2
      rw [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append]
      unfold order
      omega
  have h₁ : PolyRaw (fun a : Input => ((order a, order a + 1), true)) :=
    (poly_order.pair (poly_order.comp .succ)).pair (.const true)
  have h₂ := range.listMap (f := fun a u => ((u, order a), true))
    ((PolyRaw.snd.pair (PolyRaw.fst.comp poly_order)).pair (.const true))
  have h₃ : PolyRaw (fun q : Input × Edge => edgeLinks (order q.1) q.2) := by
    have hn : PolyRaw (fun q : Input × Edge => order q.1) := PolyRaw.fst.comp poly_order
    exact ((PolyRaw.snd_fst.pair hn).pair (.const false)).cons
      (((PolyRaw.snd_snd.pair hn).pair (.const false)).cons
        (PolyRaw.snd.pair (.const true)).singleton)
  exact (h₁.cons h₂).append (poly_edges.listFlatMap (f := fun a => edgeLinks (order a)) h₃)

private theorem poly_paths :
    PolyRaw (fun a : Input => paths (order a + 2) (links (order a) a.1.2.1)) := by
  have hx : PolyRaw (fun q : Input × (Link × ℕ) => order q.1 + 2 + 2 * q.2.2) :=
    ((PolyRaw.fst.comp poly_order).natAdd (.const 2)).natAdd ((PolyRaw.const 2).natMul .snd_snd)
  have hy := hx.comp PolyRaw.succ
  have hu : PolyRaw (fun q : Input × (Link × ℕ) => q.2.1.1.1) :=
    PolyRaw.snd_fst.comp (PolyRaw.fst.comp PolyRaw.fst)
  have hv : PolyRaw (fun q : Input × (Link × ℕ) => q.2.1.1.2) :=
    PolyRaw.snd_fst.comp (PolyRaw.fst.comp PolyRaw.snd)
  exact poly_links.listFlatMapIdx (f := fun a p => path (order a + 2 + 2 * p.2) p.1)
    ((PolyRaw.snd_fst.comp PolyRaw.snd).ite
      ((hu.pair hx).cons ((hx.pair hy).cons (hv.pair hy).singleton))
      ((hu.pair hx).cons (hv.pair hx).singleton))

private theorem poly_target :
    PolyRaw (fun a : Input => target (order a) a.1.2.2.1 a.1.2.1) := by
  have hk : PolyRaw (fun a : Input => a.1.2.2.1) :=
    PolyRaw.fst.comp (PolyRaw.snd_snd.comp PolyRaw.fst)
  exact ((poly_order.natAdd (.const 2)).natAdd
    ((PolyRaw.const 2).natMul (poly_links.comp .length))).pair (poly_paths.pair
      (((((PolyRaw.const 2).natMul poly_order).natAdd
        ((PolyRaw.const 6).natMul (poly_edges.comp .length))).natAdd hk).natAdd (.const 3)))

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

/-- **SAT reduces to COMPARABILITY SUBGRAPH.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT29], comment; Yannakakis
(1978), Theorem 14; Yannakakis (1981). -/
public theorem satDec_polyManyOneRed_comparabilitySubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec comparabilitySubgraphDec := by
  obtain ⟨F, hF, spec⟩ := poly_target
  let w : List Bool → List Bool := flipKG ∘ reduceClique
  have hw : IsPolyTime w := isPolyTime_reduceClique.comp isPolyTime_flipKG
  refine ⟨fun x => F (delimit (cliqueToDensest (w x)) ++ bitEncode (w x)),
    (polyPack (hw.comp isPolyTime_cliqueToDensest) (hw.comp polyEncode)).comp hF, fun x => ?_⟩
  obtain ⟨k, n, bits, hx, hb⟩ : ∃ k n bits, reduceClique x = encodeKG k n bits ∧
      bits.length = (pairs n).length := by
    unfold reduceClique
    split
    exacts [⟨_, _, _, rfl, List.length_map _⟩, ⟨1, 0, [], rfl, rfl⟩]
  have hwx : w x = encodeKG k n (bits.map not) := by simp [w, hx, flipKG]
  let a : Input := ((n, edgesOfBits n (bits.map not), k, k.choose 2), w x)
  have ha : cliqueToDensest (w x) = bitEncode a.1 := by simp [hwx, cliqueToDensest, hb, a]
  have hn : order a = n := by simp [order, a, hwx, encodeKG]; omega
  have h : F (bitEncode a) = bitEncode (target n k a.1.2.1) := by simpa only [hn] using spec a
  dsimp only
  rw [satDec_eq_cliqueDec_reduceClique, hx, ha, ← PolyRaw.encode_prod a, h, Bool.eq_iff_iff,
    cliqueDec_iff_indep hb, target_correct fun e he => edge_increasing he]

end MetaMathlibExt.Complexity.NPComplete.ComparabilitySubgraph
