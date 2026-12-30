/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
public import CSLibExt.Computability.Complexity.Karp.HamPath
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Karp.HamPathCheck
import CSLibExt.Computability.Complexity.Karp.HamPathDetours

/-
Shared internal helpers for the undirected, bipartite and cubic Hamiltonian path hardness
reductions: edge-list nodup, natural-number path characterization, block-expansion forward and
backward lemmas, duplicate-free chain neighbourhood/forcing lemmas, the output range of
`Cslib.Complexity.Karp.reduceHam`, and unary finite-state scan lemmas. The path characterization
(`near`, `feasible_iff`), the neighbour lemmas (`neighbours`, `leaf_ends`), `ham_range` and
`scan_run` come from the private lemmas of
`CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected.Internal

open Cslib.Complexity Cslib.Complexity.Karp Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding.StreamScan

/- Adjacency in an undirected edge list on natural-number vertex labels. -/
def near (E : List (ℕ × ℕ)) (u v : ℕ) := (u, v) ∈ E ∨ (v, u) ∈ E

/- A split graph's edge list `(List.range n).flatMap links ++ (e₀ :: e₁ :: es.map f)` is
duplicate-free when each `links i` is duplicate-free, distinct blocks are disjoint, `f` is
injective on `es`, `e₀` and `e₁` are distinct and absent from `es.map f`, and no block edge
appears in the join list. -/
theorem nodup_split_edges {α : Type*} {n : ℕ} {links : ℕ → List α} {e₀ e₁ : α}
    {es : List (ℕ × ℕ)} {f : ℕ × ℕ → α} (hd : es.Nodup)
    (hlink : ∀ i < n, (links i).Nodup)
    (hdisj : ∀ i < n, ∀ j < n, i ≠ j → ∀ x ∈ links i, x ∉ links j)
    (hf : ∀ a ∈ es, ∀ b ∈ es, f a = f b → a = b)
    (he₀ : e₀ ≠ e₁ ∧ ∀ e ∈ es, f e ≠ e₀)
    (he₁ : ∀ e ∈ es, f e ≠ e₁)
    (hcross : ∀ i < n, ∀ x ∈ links i, x ≠ e₀ ∧ x ≠ e₁ ∧ ∀ e ∈ es, f e ≠ x) :
    ((List.range n).flatMap links ++ (e₀ :: e₁ :: es.map f)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.nodup_flatMap.mpr ⟨fun i hi => hlink i (List.mem_range.mp hi),
    List.nodup_range.pairwise_of_forall_ne fun i hi j hj hne =>
      List.disjoint_left.mpr fun x hxi hxj =>
        hdisj i (List.mem_range.mp hi) j (List.mem_range.mp hj) hne x hxi hxj⟩,
    ?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hd.map_on hf⟩
    · simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
      exact ⟨he₀.1, fun e he hfe => he₀.2 e he hfe⟩
    · simp only [List.mem_map, not_exists, not_and]
      exact fun e he hfe => he₁ e he hfe
  · rintro x hx _ hj rfl
    obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.mp hx
    obtain ⟨h0, h1, hm⟩ := hcross i (List.mem_range.mp hi) x hxi
    simp only [List.mem_cons, List.mem_map] at hj
    rcases hj with rfl | rfl | ⟨e, he, hfe⟩
    · exact h0 rfl
    · exact h1 rfl
    · exact hm e he hfe

/- Characterize `HamiltonianPathUndirectedFeasible` by a duplicate-free chain on `ℕ`. -/
theorem feasible_iff {g : HamiltonianPathUndirectedInstance} (hw : WellFormed g) :
    HamiltonianPathUndirectedFeasible g ↔ ∃ p : List ℕ, p.Nodup ∧ p.length = g.1 ∧
      (∀ v < g.1, v ∈ p) ∧ p.IsChain (near g.2) := by
  constructor
  · rintro ⟨p, hd, hl, hm, ha⟩
    refine ⟨p.map Fin.val, hd.map Fin.val_injective, by simpa, fun v h =>
      List.mem_map.mpr ⟨⟨v, h⟩, hm _, rfl⟩, ?_⟩
    rw [List.isChain_map, List.isChain_iff_getElem]
    exact fun i hi => ((SimpleGraph.fromRel_adj _ _ _).mp (ha i hi)).2
  · rintro ⟨p, hd, hl, hm, ha⟩
    have hp := ((List.nodup_range (n := g.1)).subperm (l₂ := p)
      (fun _ h => hm _ (List.mem_range.mp h))).perm_of_length_le (by simp [hl])
    have hb (x) (h : x ∈ p) : x < g.1 := List.mem_range.mp (hp.mem_iff.mpr h)
    let q : List (Fin g.1) := (p.attachWith (· < g.1) hb).map fun x => ⟨x.1, x.2⟩
    have hq : q.map Fin.val = p := by
      simp only [q, List.map_map, Function.comp_def]
      exact (List.attachWith_map_val (f := id) hb).trans (List.map_id _)
    rw [← hq] at hd hl hm ha
    refine ⟨q, List.Nodup.of_map _ hd, by simpa using hl, fun v => ?_, ?_⟩
    · obtain ⟨w, hw', he⟩ := List.mem_map.mp (hm v v.isLt)
      exact Fin.ext he ▸ hw'
    · rw [List.isChain_map, List.isChain_iff_getElem] at ha
      intro j hj
      apply (SimpleGraph.fromRel_adj _ _ _).mpr
      refine ⟨fun h => ?_, ha j hj⟩
      have h' := ha j hj
      rw [h] at h'
      exact (hw.2.2 _ (h'.elim id id)).2.2.1 rfl

/- Expand a directed `Path.arc` chain `u :: l` ending at `t` into a `near E`-chain
`(u :: l).flatMap block ++ [b]`. -/
theorem expand_blocks_chain {n t b : ℕ} {es E : List (ℕ × ℕ)} {block : ℕ → List ℕ}
    {first last : ℕ → ℕ}
    (hblock : ∀ u < n, (block u).IsChain (near E) ∧ (block u).head? = some (first u) ∧
      (block u).getLast? = some (last u))
    (hstep : ∀ u v, Path.arc n es u v → near E (last u) (first v))
    (hend : near E (last t) b)
    (u : ℕ) (l : List ℕ) (hb : ∀ v ∈ u :: l, v < n)
    (ht : (u :: l).getLast? = some t) (ha : (u :: l).IsChain (Path.arc n es)) :
    (((u :: l).flatMap block) ++ [b]).IsChain (near E) := by
  induction l generalizing u with
  | nil =>
    obtain rfl := Option.some.inj ht
    obtain ⟨hc, _, hlast⟩ := hblock u (hb u (by simp))
    simpa [List.flatMap_cons] using List.IsChain.append hc (List.isChain_singleton b) (by
      intro x hx y hy
      rw [hlast] at hx
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      exact hend)
  | cons v l ih =>
    obtain ⟨huv, htail⟩ := List.isChain_cons_cons.mp ha
    obtain ⟨hc, _, hlast⟩ := hblock u (hb u (by simp))
    have hrest := ih v (fun w hw => hb w (List.mem_cons_of_mem _ hw)) ht htail
    obtain ⟨_, hfirst, _⟩ := hblock v (hb v (by simp))
    have hhead : (((v :: l).flatMap block) ++ [b]).head? = some (first v) := by
      rw [List.flatMap_cons, List.append_assoc, List.head?_append_of_ne_nil]
      · exact hfirst
      · intro hnil; simp [hnil] at hfirst
    rw [List.flatMap_cons, List.append_assoc]
    exact List.IsChain.append hc hrest (by
      intro x hx y hy
      rw [hlast] at hx; rw [hhead] at hy
      obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hy
      exact hstep u v huv)

/- Expand a directed Hamiltonian path `p` into `HamiltonianPathUndirectedFeasible g` via
`a :: (p.flatMap block ++ [b])`. -/
theorem expand_blocks_feasible {n s t a b k : ℕ} {es : List (ℕ × ℕ)}
    {g : HamiltonianPathUndirectedInstance} {block : ℕ → List ℕ} {first last : ℕ → ℕ}
    (hw : WellFormed g) (hg1 : g.1 = k * n + 2)
    (hblen : ∀ u, (block u).length = k)
    (hblock : ∀ u < n, (block u).IsChain (near g.2) ∧ (block u).head? = some (first u) ∧
      (block u).getLast? = some (last u))
    (hstart : near g.2 a (first s))
    (hstep : ∀ u v, Path.arc n es u v → near g.2 (last u) (first v))
    (hend : near g.2 (last t) b)
    (hcover : ∀ v < k * n + 2, v = a ∨ v = b ∨ ∃ u < n, v ∈ block u)
    {p : List ℕ} (h : IsHamPath n es s t p) :
    HamiltonianPathUndirectedFeasible g := by
  let q := a :: (p.flatMap block ++ [b])
  have hl : q.length = g.1 := by
    rw [hg1]
    simp only [q, List.length_cons, List.length_append, List.length_flatMap, hblen,
      List.map_const', List.sum_replicate, smul_eq_mul, h.2.1, List.length_nil]
    rw [Nat.mul_comm]
  have hm (v : ℕ) (hv : v < g.1) : v ∈ q := by
    simp only [q, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false]
    rcases hcover v (hg1 ▸ hv) with rfl | rfl | ⟨u, hu, hvu⟩
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inl ⟨u, mem_of_isHamPath h hu, hvu⟩)
  have hd := ((List.nodup_range (n := g.1)).subperm (l₂ := q)
    (fun _ hv => hm _ (List.mem_range.mp hv))).perm_of_length_le (by simp [hl])
  refine (feasible_iff hw).mpr ⟨q, hd.nodup List.nodup_range, hl, hm, ?_⟩
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp h.2.2.2.1
  have hchain := expand_blocks_chain hblock hstep hend s l h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  have hfirst := (hblock s (h.2.2.1 s (by simp))).2.1
  have hhead : (((s :: l).flatMap block) ++ [b]).head? = some (first s) := by
    rw [List.flatMap_cons, List.append_assoc, List.head?_append_of_ne_nil]
    · exact hfirst
    · intro hnil; simp [hnil] at hfirst
  simpa [q] using List.IsChain.append (List.isChain_singleton a) hchain (by
    intro x hx y hy
    rw [hhead] at hy
    obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hy
    exact hstart)

/- An interior vertex of a duplicate-free chain has two distinct adjacent neighbours. -/
theorem neighbours {p : List ℕ} {E : List (ℕ × ℕ)} {v : ℕ} (hd : p.Nodup)
    (ha : p.IsChain (near E)) (hv : v ∈ p) (hh : p.head? ≠ some v)
    (hl : p.getLast? ≠ some v) :
    ∃ x y, [x, v] <:+: p ∧ [v, y] <:+: p ∧ x ≠ y ∧ near E v x ∧ near E v y := by
  obtain ⟨x, hx⟩ := exists_pair_infix_right (List.mem_reverse.mpr hv) (by simpa using hh)
  have hx' : [x, v] <:+: p := by simpa using hx.reverse
  obtain ⟨y, hy⟩ := exists_pair_infix_right hv hl
  exact ⟨x, y, hx', hy, fun h => not_pair_infix_swap hd hx' (h.symm ▸ hy),
    (List.isChain_pair.mp (ha.infix hx')).symm, List.isChain_pair.mp (ha.infix hy)⟩

/- A vertex with at most one neighbour in `E` must be an endpoint of any duplicate-free chain. -/
theorem leaf_ends {p : List ℕ} {E : List (ℕ × ℕ)} {v w : ℕ} (hd : p.Nodup)
    (ha : p.IsChain (near E)) (hv : v ∈ p) (h : ∀ u, near E v u → u = w) :
    p.head? = some v ∨ p.getLast? = some v := by
  by_contra! he
  obtain ⟨x, y, _, _, hne, hx, hy⟩ := neighbours hd ha hv he.1 he.2
  exact hne ((h _ hx).trans (h _ hy).symm)

/- Orient a duplicate-free chain on `0, ..., N - 1` so two distinct degree-1 leaves become
the head `a` and last element `b`. -/
theorem orient_path {p : List ℕ} {E : List (ℕ × ℕ)} {N a b wa wb : ℕ} (hne : a ≠ b)
    (ha_lt : a < N) (hb_lt : b < N) (hd : p.Nodup) (hl : p.length = N)
    (hm : ∀ v < N, v ∈ p) (hc : p.IsChain (near E))
    (ha_leaf : ∀ u, near E a u → u = wa) (hb_leaf : ∀ u, near E b u → u = wb) :
    ∃ q : List ℕ, q.Nodup ∧ q.length = N ∧ (∀ v < N, v ∈ q) ∧ q.IsChain (near E) ∧
      q.head? = some a ∧ q.getLast? = some b := by
  have ha := leaf_ends hd hc (hm a ha_lt) ha_leaf
  have hb := leaf_ends hd hc (hm b hb_lt) hb_leaf
  rcases ha with ha | ha
  · exact ⟨p, hd, hl, hm, hc, ha, hb.resolve_left fun h => hne (Option.some.inj (ha.symm.trans h))⟩
  · refine ⟨p.reverse, by simpa, by simpa, fun v hv => List.mem_reverse.mpr (hm v hv),
      List.isChain_reverse.mpr (hc.imp fun _ _ h => h.symm), by simpa, ?_⟩
    rw [List.getLast?_reverse]
    exact hb.resolve_right fun h => hne (Option.some.inj (ha.symm.trans h))

/- An interior degree-2 vertex `b` with neighbours `a, c` must be traversed `a, b, c` once `a` is
entered from some `z ≠ b`. -/
theorem deg2_forced {p : List ℕ} {E : List (ℕ × ℕ)} {a b c z : ℕ} (hd : p.Nodup)
    (ha : p.IsChain (near E)) (hb : b ∈ p) (hbh : p.head? ≠ some b) (hbl : p.getLast? ≠ some b)
    (hnear : ∀ u, near E b u → u = a ∨ u = c) (hz : z ≠ b) (hza : [z, a] <:+: p) :
    [a, b] <:+: p ∧ [b, c] <:+: p := by
  obtain ⟨x, y, hx, hy, hxy, ax, ay⟩ := neighbours hd ha hb hbh hbl
  rcases hnear _ ax with rfl | rfl <;> rcases hnear _ ay with rfl | rfl
  · exact (hxy rfl).elim
  · exact ⟨hx, hy⟩
  · exact (hz (pair_infix_left_unique hd hza hy)).elim
  · exact (hxy rfl).elim

/- In a duplicate-free list `a :: l`, if the last element is `a` then `l` is empty. -/
theorem nodup_tail_nil_of_getLast {α : Type*} {a : α} {l : List α}
    (hd : (a :: l).Nodup) (hl : (a :: l).getLast? = some a) : l = [] := by
  cases l with
  | nil => rfl
  | cons b l =>
    obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.mp (show (b :: l).getLast? = some a from hl)
    exact ((List.nodup_cons.mp hd).1 (by simp [hr])).elim

/- Prepend a vertex `i` to a recovered directed path tail `q` after peeling one block. -/
theorem contract_cons {n t e : ℕ} {es : List (ℕ × ℕ)} {block : ℕ → List ℕ}
    {i j : ℕ} {l q : List ℕ} (hi : i < n) (hij : (i, j) ∈ es)
    (hq : l = q.flatMap block ++ [e]) (hhead : q.head? = some j)
    (hlast : q.getLast? = some t) (hbound : ∀ u ∈ q, u < n)
    (hchain : q.IsChain (Path.arc n es)) :
    ∃ q' : List ℕ, block i ++ l = q'.flatMap block ++ [e] ∧ q'.head? = some i ∧
      q'.getLast? = some t ∧ (∀ u ∈ q', u < n) ∧ q'.IsChain (Path.arc n es) := by
  obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp hhead
  exact ⟨i :: j :: r, by rw [List.flatMap_cons, List.append_assoc, ← hq], rfl, hlast,
    by simpa using And.intro hi hbound,
    List.isChain_cons_cons.mpr ⟨⟨hij, hi, hbound j (by simp)⟩, hchain⟩⟩

/- Recover `IsHamPath` from a block expansion `a :: (r.flatMap block ++ [b])` of length
`k * n + 2`, where each `block u` has fixed length `k > 0`. -/
theorem isHamPath_of_blocks {n s t a b k : ℕ} {es : List (ℕ × ℕ)}
    {block : ℕ → List ℕ} {r : List ℕ} (hk : 0 < k)
    (hblen : ∀ u, (block u).length = k)
    (hd : (a :: (r.flatMap block ++ [b])).Nodup)
    (hl : (a :: (r.flatMap block ++ [b])).length = k * n + 2)
    (hrh : r.head? = some s) (hrt : r.getLast? = some t)
    (hrb : ∀ u ∈ r, u < n) (hra : r.IsChain (Path.arc n es)) :
    IsHamPath n es s t r := by
  refine ⟨?_, ?_, hrb, hrh, hrt, hra⟩
  · have hdis := (List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_cons.mp hd).2).1).2
    apply List.Pairwise.imp _ hdis
    intro x y hdis' he
    subst y
    obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos (l := block x) (by rw [hblen]; exact hk)
    exact (List.disjoint_left.mp hdis' hw) hw
  · rw [List.length_cons, List.length_append, List.length_flatMap] at hl
    have hsum : (r.map fun u => (block u).length).sum = r.length * k := by
      simp [hblen, List.map_const']
    rw [hsum, List.length_singleton, Nat.mul_comm k n] at hl
    exact Nat.eq_of_mul_eq_mul_right hk (by omega)

/- Finish or continue block peeling after reaching the exit of block `i`: if the successor `w` is
the end leaf `b` (with `i = t`), close with `[i]`; if `w = first j` along `(i, j) ∈ es`, invoke
the continuation `hrec` and prepend `i`. -/
theorem contract_step {n t b i w : ℕ} {es : List (ℕ × ℕ)} {block : ℕ → List ℕ}
    {first : ℕ → ℕ} {l : List ℕ} (hi : i < n)
    (hw_nd : (w :: l).Nodup) (ht : (w :: l).getLast? = some b)
    (hcase : (w = b ∧ i = t) ∨ ∃ j, (i, j) ∈ es ∧ w = first j)
    (hrec : ∀ j, (i, j) ∈ es → w = first j →
      ∃ q : List ℕ, first j :: l = q.flatMap block ++ [b] ∧ q.head? = some j ∧
        q.getLast? = some t ∧ (∀ u ∈ q, u < n) ∧ q.IsChain (Path.arc n es)) :
    ∃ q : List ℕ, block i ++ w :: l = q.flatMap block ++ [b] ∧ q.head? = some i ∧
      q.getLast? = some t ∧ (∀ u ∈ q, u < n) ∧ q.IsChain (Path.arc n es) := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨j, hij, rfl⟩
  · have he := nodup_tail_nil_of_getLast hw_nd ht
    subst he
    exact ⟨[i], by simp, rfl, rfl, by simpa, by simp⟩
  · obtain ⟨q, hq, hhead, hlast, hbound, hchain⟩ := hrec j hij rfl
    exact contract_cons hi hij hq hhead hlast hbound hchain

/- Recover `IsHamPath` from `HamiltonianPathUndirectedFeasible g` via degree-1 leaf orientation
and a block-peeling lemma `hpeel`. -/
theorem contract_blocks {n s t a b wb k : ℕ} {es : List (ℕ × ℕ)}
    {g : HamiltonianPathUndirectedInstance} {block : ℕ → List ℕ} {first : ℕ → ℕ}
    (hk : 0 < k) (hne : a ≠ b) (ha_lt : a < k * n + 2) (hb_lt : b < k * n + 2)
    (hw : WellFormed g) (hg1 : g.1 = k * n + 2)
    (hblen : ∀ u, (block u).length = k)
    (ha_leaf : ∀ u, near g.2 a u → u = first s)
    (hb_leaf : ∀ u, near g.2 b u → u = wb)
    (hpeel : ∀ {q : List ℕ} {l : List ℕ},
      q = a :: first s :: l → q.Nodup → q.IsChain (near g.2) →
      (∀ v < k * n + 2, v ∈ q) → (first s :: l).getLast? = some b →
      ∃ r : List ℕ, first s :: l = r.flatMap block ++ [b] ∧ r.head? = some s ∧
        r.getLast? = some t ∧ (∀ u ∈ r, u < n) ∧ r.IsChain (Path.arc n es))
    (h : HamiltonianPathUndirectedFeasible g) :
    ∃ p, IsHamPath n es s t p := by
  obtain ⟨p, hd, hl, hm, ha⟩ := (feasible_iff hw).mp h
  rw [hg1] at hl hm
  obtain ⟨q, hd', hl', hm', ha', hh, ht⟩ := orient_path hne ha_lt hb_lt hd hl hm ha ha_leaf hb_leaf
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hh
  obtain _ | ⟨x, l⟩ := l
  · exact absurd (Option.some.inj (by simpa using ht)) hne
  obtain rfl := ha_leaf x (List.isChain_cons_cons.mp ha').1
  obtain ⟨r, hr, hrh, hrt, hrb, hra⟩ := hpeel rfl hd' ha' hm' ht
  rw [hr] at hd' hl'
  exact ⟨r, isHamPath_of_blocks hk hblen hd' hl' hrh hrt hrb hra⟩

/- Even at a top shared by successive diamonds, the larger endpoint identifies the diamond. -/
private theorem diamond_interval {φ : CNF} {x i u v : ℕ} (h : (u, v) ∈ diamondEdges φ i x) :
    hpT φ.length i < max u v ∧ max u v ≤ hpT φ.length (i + 1) := by
  have := le_hpT φ.length i
  rw [hpT_succ]
  simp only [diamondEdges, hpR, hpT_succ, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.mem_ite_nil_right] at h
  rcases h with (h | ⟨l, hl, h⟩) | ⟨j, hj, h⟩ <;> omega

private theorem diamond_nodup (φ : CNF) (i x : ℕ) (hm : 0 < φ.length) :
    (diamondEdges φ i x).Nodup := by
  have := le_hpT φ.length i
  unfold diamondEdges
  dsimp only
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [hpR, hpT_succ, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
    omega
  · apply List.nodup_flatMap.mpr
    refine ⟨fun l _ => by simp [hpR], List.nodup_range.pairwise_of_forall_ne ?_⟩
    intro j _ k _ hjk
    apply List.disjoint_left.mpr
    rintro ⟨u, v⟩ hj hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, hpR] at hj hk
    omega
  · rintro ⟨u, v⟩ hu _ hv rfl
    obtain ⟨l, hl, hv⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_range, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      hpR, hpT_succ] at hu hv hl
    omega
  · apply List.nodup_flatMap.mpr
    refine ⟨?_, List.nodup_range.pairwise_of_forall_ne ?_⟩
    · intro j hj
      rw [List.mem_range] at hj
      split <;> split <;> simp only [hpR, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        List.nodup_nil, not_false_eq_true, and_true] <;> omega
    · intro j hj k hk hjk
      apply List.disjoint_left.mpr
      rintro ⟨u, v⟩ hu hv
      simp only [List.mem_range, List.mem_append, List.mem_ite_nil_right, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq, hpR] at hj hk hu hv
      omega
  · rintro ⟨u, v⟩ hu _ hv rfl
    obtain ⟨j, hj, hv⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_range, List.mem_append, List.mem_flatMap, List.mem_ite_nil_right,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, hpR, hpT_succ] at hu hj hv
    rcases hu with hu | ⟨l, hl, hu⟩ <;> omega

private theorem hamEdges_nodup (φ : CNF) : (hamEdges φ).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i hi
    apply diamond_nodup
    cases φ with
    | nil => simp [hamVars, Cslib.CookLevin.varsOf] at hi
    | cons => simp
  · apply List.pairwise_lt_range.imp_of_mem
    intro i j _ _ hij
    apply List.disjoint_left.mpr
    rintro ⟨u, v⟩ hi hj
    exact (diamond_interval hj).1.not_ge ((diamond_interval hi).2.trans (hpT_mono hij))

/- Output shape of `reduceHam`: valid endpoints and a duplicate-free, in-range arc list. -/
theorem ham_range (x : List Bool) :
    ∃ s t n es, reduceHam x = Path.encodeP s t n es ∧ s < n ∧ t < n ∧ es.Nodup ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
  unfold reduceHam
  split
  · rename_i φ _
    refine ⟨_, _, _, _, show toHam φ = _ from rfl, Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)),
      Nat.lt_succ_self _, hamEdges_nodup φ, ?_⟩
    rintro ⟨u, v⟩ h
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp h
    have hb := (diamond_interval he).2.trans (hpT_mono (List.mem_range.mp hi))
    exact ⟨Nat.lt_succ_of_le (le_trans (le_max_left _ _) hb),
      Nat.lt_succ_of_le (le_trans (le_max_right _ _) hb)⟩
  · exact ⟨0, 0, 2, [], rfl, by decide, by decide, List.nodup_nil, by simp⟩

/- Scanning a unary block of `n` ones terminated by `false` under a constant-emission step. -/
theorem scan_run {Q : Type} {step : Q → Bool → Q × List Bool} {q q' : Q} {k : ℕ}
    {a : Bool} {w : List Bool}
    (h : step q true = (q, List.replicate k a)) (h' : step q false = (q', w))
    (n : ℕ) (r : List Bool) : scan step (fun _ => []) q
      (List.replicate n true ++ false :: r) = List.replicate (k * n) a ++ w ++
        scan step (fun _ => []) q' r := by
  induction n with
  | zero => simp [scan, h']
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan, h, Nat.mul_succ, Nat.add_comm,
      List.replicate_add]
    simp only [ih, List.append_assoc]

/- A finite-state scan stuck in an absorbing silent state outputs nothing. -/
theorem scan_skip {Q : Type} {step : Q → Bool → Q × List Bool} {q : Q}
    (h : ∀ b, step q b = (q, [])) (r : List Bool) :
    scan step (fun _ => []) q r = [] := by
  induction r with
  | nil => rfl
  | cons b r ih => rw [scan, h b, List.nil_append, ih]

/- The unary edge encoding of `m` copies of `(0, 0)` is `2 * m` false bits. -/
theorem edgeBits_replicate_zero (m : ℕ) :
    edgeBits (List.replicate m (0, 0)) = List.replicate (2 * m) false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, Nat.mul_succ, Nat.add_comm, List.replicate_add, ← ih]
    rfl

/- Scanning `edgeBits es` with a 2-state loop that scales each endpoint by `k` and adds offsets
`c₁, c₂` emits `edgeBits (es.map fun e => (k * e.1 + c₁, k * e.2 + c₂))`. -/
theorem scan_edgeBits {Q : Type} {step : Q → Bool → Q × List Bool} {q₁ q₂ : Q} {k c₁ c₂ : ℕ}
    (h1t : step q₁ true = (q₁, List.replicate k true))
    (h1f : step q₁ false = (q₂, List.replicate c₁ true ++ [false]))
    (h2t : step q₂ true = (q₂, List.replicate k true))
    (h2f : step q₂ false = (q₁, List.replicate c₂ true ++ [false])) (es : List (ℕ × ℕ)) :
    scan step (fun _ => []) q₁ (edgeBits es) =
      edgeBits (es.map fun e => (k * e.1 + c₁, k * e.2 + c₂)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    rw [HamVerify.edgeBits_cons, scan_run h1t h1f, scan_run h2t h2f, ih, List.map_cons,
      HamVerify.edgeBits_cons]
    simp only [List.replicate_add, List.append_assoc, List.cons_append, List.nil_append]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected.Internal
