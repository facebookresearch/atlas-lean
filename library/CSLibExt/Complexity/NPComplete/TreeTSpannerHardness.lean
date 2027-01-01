/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreeTSpannerDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to TREE t-SPANNER (fixed t ≥ 4)

This module proves `satDec_polyManyOneRed_treeTSpanner`: for every fixed integer `t ≥ 4`, there is
a polynomial-time many-one reduction from `Cslib.CookLevin.satDec` to `treeTSpannerDec t`. The
reduction is derived here.

## References

* [L. Cai and D. G. Corneil, *Tree spanners*, SIAM Journal on Discrete Mathematics 8 (1995),
  359-387 (NP-completeness for fixed `t ≥ 4`)][cai1995treespanners] (not read; unverified).
* [I. Papoutsakis, *Tree spanners of bounded degree graphs*, arXiv:1503.06822v5 (Section 1,
  attribution of NP-completeness for each `t ≥ 4`; Section 2, Definition 1, definition of a tree
  `t`-spanner)][papoutsakis2016bounded] (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreeTSpanner

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability SimpleGraph
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- Proof overview: compose the repository's SAT-to-3-COLOR reduction
-- (`Cslib.Complexity.Karp.reduceCol`) with a polynomial-time bit-string map (`reduceColToTS`) that
-- preserves 3-colorability on the loop-free, in-range `encodeE n es` outputs produced by
-- `reduceCol` (every `e ∈ es` satisfies `e.1 < n`, `e.2 < n` and `e.1 ≠ e.2`; it is not a
-- standalone reduction from `col3Dec` on arbitrary bit strings). Write `t = d + 2` with `d ≥ 2`.
-- Given such a graph on `n` vertices with edge list `es`, the construction builds an unweighted
-- simple graph `G` as follows:
-- - Forced edges: replacing an edge `(u, v)` by a forced edge attaches two private internally
--   vertex-disjoint paths of length `t` (`d + 1` degree-2 internal vertices each) between `u` and
--   `v`. Every tree `t`-spanner of `G` must include every forced edge.
-- - Root and depth-2 gadget: a root vertex `r = 0` has two internally vertex-disjoint forced paths
--   of length `d = t - 2` ending at vertices `z₀` and `z₁`. Because `2d + 1 > t`, any vertex
--   outside these two branches that is adjacent to both `z₀` and `z₁` must lie at tree distance at
--   most `2` from `r`.
-- - Variable gadgets: for each input vertex `v < n` and color `c ∈ {0, 1, 2}`, vertices `p_{v,c}`
--   and `n_{v,c}` are joined by a forced edge and each is adjacent to `r`, `z₀` and `z₁`. In any
--   tree `t`-spanner, `r` is adjacent to exactly one of `p_{v,c}` and `n_{v,c}`.
-- - Clause vertices: each input vertex `v` gets a vertex `q_v` adjacent to `z₀`, `z₁` and
--   `p_{v,0}, p_{v,1}, p_{v,2}`, forcing at least one color to be active for `v`. Each edge entry
--   `es[k] = (u, v)` and color `c` gets a vertex `w_{k,c}` adjacent to `z₀`, `z₁`, `n_{u,c}` and
--   `n_{v,c}`, forbidding `u` and `v` from sharing color `c`.
-- In the forward direction, every non-tree clause-literal edge joins two vertices at depth at most
-- `2` from `r`, giving tree distance at most `2 + 2 = 4 ≤ t`; non-tree edges from `z₀` or `z₁` to
-- literal or clause vertices join depth `d` to depth at most `2` (tree distance at most
-- `d + 2 = t`), non-tree edges from `r` to literal vertices have tree distance `2 ≤ t`, and each
-- non-tree auxiliary-path edge has tree distance at most `d + 2 = t`. The polynomial-time encoder
-- `reduceColToTS` is correct on loop-free, in-range `encodeE n es` encodings as produced by
-- `reduceCol` and emits canonical binary instances.

/-! ### Abstract tree and forced-edge lemmas -/

private theorem start_notMem_support_dropUntil {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v x : V} {p : G.Walk u v} (hp : p.IsPath) (hx : x ∈ p.support) (hxu : x ≠ u) :
    u ∉ (p.dropUntil x hx).support := by
  intro hu
  cases p with
  | nil => exact hxu (List.mem_singleton.mp hx)
  | @cons _ w _ hadj q =>
    have hx' : x ∈ q.support := by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      exact hx.resolve_left hxu
    have hdrop : (SimpleGraph.Walk.cons hadj q).dropUntil x hx = q.dropUntil x hx' := by
      simp only [SimpleGraph.Walk.dropUntil, Ne.symm hxu, ↓reduceDIte]
    have huq : u ∈ q.support :=
      (SimpleGraph.Walk.support_dropUntil_subset_support q hx') (hdrop ▸ hu)
    have hnd := hp.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 huq

private theorem walk_cross {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ x ∈ p.support ∧ y ∈ p.support := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ S
    · obtain ⟨x, hx, y, hy, hadj, hxp, hyp⟩ := ih hb hv
      exact ⟨x, hx, y, hy, hadj, List.mem_cons_of_mem _ hxp, List.mem_cons_of_mem _ hyp⟩
    · exact ⟨a, hu, b, hb, hab, List.mem_cons_self, List.mem_cons_of_mem _ p.start_mem_support⟩

private theorem isTree_of_parent {V : Type*} [Nonempty V] (r : V) (parent : V → V) (depth : V → ℕ)
    (hdec : ∀ x, x ≠ r → depth (parent x) < depth x) :
    (SimpleGraph.fromRel fun x y => x ≠ r ∧ parent x = y).IsTree := by
  let T : SimpleGraph V := SimpleGraph.fromRel fun x y => x ≠ r ∧ parent x = y
  have hadj : ∀ x y, T.Adj x y ↔ (x ≠ r ∧ parent x = y) ∨ (y ≠ r ∧ parent y = x) := by
    intro x y
    rw [SimpleGraph.fromRel_adj]
    constructor
    · exact fun h => h.2
    · rintro (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
      · exact ⟨fun h => lt_irrefl (depth x) (by have := hdec x hx; rwa [← h] at this),
          Or.inl ⟨hx, rfl⟩⟩
      · exact ⟨fun h => lt_irrefl (depth y) (by have := hdec y hy; rwa [h] at this),
          Or.inr ⟨hy, rfl⟩⟩
  have hreach : ∀ x, T.Reachable x r := by
    intro x
    induction hn : depth x using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      by_cases hxr : x = r
      · rw [hxr]
      · have hlt : depth (parent x) < k := hn ▸ hdec x hxr
        have hstep : T.Adj x (parent x) := (hadj x (parent x)).mpr (Or.inl ⟨hxr, rfl⟩)
        exact hstep.reachable.trans (ih (depth (parent x)) hlt (parent x) rfl)
  refine ⟨⟨fun u v => (hreach u).trans (hreach v).symm⟩, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  classical
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨x, hxmem, hxmax⟩ := Finset.exists_max_image c.support.toFinset depth hne
  have hx : x ∈ c.support := List.mem_toFinset.mp hxmem
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hx).mpr hc
  have hmax : ∀ y ∈ c'.support, depth y ≤ depth x := by
    intro y hy
    have hyc : y ∈ c.support := (SimpleGraph.Walk.mem_support_rotate_iff c x hx).mp hy
    exact hxmax y (List.mem_toFinset.mpr hyc)
  have hparent_of_adj : ∀ y, T.Adj x y → depth y ≤ depth x → parent x = y := by
    intro y hxy hdy
    rcases (hadj x y).mp hxy with ⟨-, h⟩ | ⟨hy, h⟩
    · exact h
    · have := hdec y hy
      rw [h] at this
      omega
  have hsnd_adj : T.Adj x c'.snd := c'.adj_snd hc'.not_nil
  have hpen_adj : T.Adj c'.penultimate x := c'.adj_penultimate hc'.not_nil
  have hsnd_mem : c'.snd ∈ c'.support := SimpleGraph.Walk.getVert_mem_support c' 1
  have hpen_mem : c'.penultimate ∈ c'.support :=
    SimpleGraph.Walk.getVert_mem_support c' (c'.length - 1)
  have h1 : parent x = c'.snd := hparent_of_adj c'.snd hsnd_adj (hmax _ hsnd_mem)
  have h2 : parent x = c'.penultimate :=
    hparent_of_adj c'.penultimate hpen_adj.symm (hmax _ hpen_mem)
  exact hc'.snd_ne_penultimate (h1.symm.trans h2)

private theorem edist_le_depth_of_parent {V : Type*} (r : V) (parent : V → V) (depth : V → ℕ)
    (T : SimpleGraph V)
    (hstep : ∀ x, x ≠ r → T.Adj x (parent x) ∧ depth (parent x) + 1 = depth x) :
    ∀ x, T.edist r x ≤ depth x := by
  intro x
  induction hn : depth x using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hxr : x = r
    · rw [hxr]; simp
    · obtain ⟨ha, hd⟩ := hstep x hxr
      have hlt : depth (parent x) < k := by omega
      have hp := ih (depth (parent x)) hlt (parent x) rfl
      rw [← hn]
      calc T.edist r x ≤ T.edist r (parent x) + T.edist (parent x) x := SimpleGraph.edist_triangle
        _ ≤ depth (parent x) + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha.symm]
          exact add_le_add hp le_rfl
        _ = (depth x : ℕ∞) := by norm_cast

private theorem isTree_edist_eq_length_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) : T.edist u v = p.length := by
  have hreach : T.Reachable u v := hT.connected u v
  rw [← hreach.coe_dist_eq_edist]
  congr 1
  obtain ⟨q, hq_len⟩ := hreach.exists_walk_length_eq_dist
  have hqp : q.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist q hq_len
  have heq : (⟨p, hp⟩ : T.Path u v) = ⟨q, hqp⟩ := (hT.isAcyclic.subsingleton_path u v).elim _ _
  exact (congrArg (fun w : T.Path u v => (w : T.Walk u v).length) heq).trans hq_len |>.symm

private def walkOfChain {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    (a k : ℕ) → (∀ i, a ≤ i → i < a + k → G.Adj (f i) (f (i + 1))) → G.Walk (f a) (f (a + k))
  | a, 0, _ => SimpleGraph.Walk.nil
  | a, k + 1, h =>
    (walkOfChain f a k (fun i h1 h2 => h i h1 (by omega))).concat
      (h (a + k) (by omega) (by omega))

private theorem length_walkOfChain {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (a k : ℕ)
    (h : ∀ i, a ≤ i → i < a + k → G.Adj (f i) (f (i + 1))) :
    (walkOfChain f a k h).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [walkOfChain, ih]

private theorem support_walkOfChain {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (a k : ℕ)
    (h : ∀ i, a ≤ i → i < a + k → G.Adj (f i) (f (i + 1))) :
    (walkOfChain f a k h).support = (List.range (k + 1)).map (fun i => f (a + i)) := by
  induction k with
  | zero => simp [walkOfChain]
  | succ k ih =>
    simp only [walkOfChain, SimpleGraph.Walk.support_concat, ih, List.range_succ, List.map_append,
      List.map_singleton, Nat.add_assoc]

private theorem isPath_walkOfChain {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (a k : ℕ)
    (h : ∀ i, a ≤ i → i < a + k → G.Adj (f i) (f (i + 1)))
    (hinj : ∀ i j, a ≤ i → i ≤ a + k → a ≤ j → j ≤ a + k → f i = f j → i = j) :
    (walkOfChain f a k h).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, support_walkOfChain]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj heq
  simp only [List.mem_range] at hi hj
  have := hinj (a + i) (a + j) (by omega) (by omega) (by omega) (by omega) heq
  omega

private theorem forced_edge_in_spanner {V : Type*} {G T : SimpleGraph V} (t : ℕ) (ht : 2 ≤ t)
    (hle : T ≤ G) (hT : T.IsTree) (hspan : ∀ x y, G.Adj x y → T.edist x y ≤ t)
    {u v : V} (huv : u ≠ v) (f : Fin 2 → ℕ → V)
    (h0 : ∀ b, f b 0 = u) (ht_end : ∀ b, f b t = v)
    (hG : ∀ b i, i < t → G.Adj (f b i) (f b (i + 1)))
    (hinj : ∀ b₁ b₂ i₁ i₂, 0 < i₁ → i₁ < t → 0 < i₂ → i₂ < t →
      f b₁ i₁ = f b₂ i₂ → b₁ = b₂ ∧ i₁ = i₂)
    (hne_u : ∀ b i, 0 < i → i < t → f b i ≠ u)
    (hne_v : ∀ b i, 0 < i → i < t → f b i ≠ v)
    (hdeg : ∀ b i w, 0 < i → i < t → G.Adj (f b i) w → w = f b (i - 1) ∨ w = f b (i + 1)) :
    T.Adj u v := by
  classical
  by_contra hnot
  have hchain_inj (b : Fin 2) : ∀ i j, 0 ≤ i → i ≤ t → 0 ≤ j → j ≤ t → f b i = f b j → i = j := by
    intro i j _ hi _ hj heq
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0 <;>
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
    · rfl
    · rcases eq_or_lt_of_le hj with rfl | hjt
      · exact (huv ((h0 b).symm.trans (heq.trans (ht_end b)))).elim
      · exact (hne_u b j hj0 hjt (heq.symm.trans (h0 b))).elim
    · rcases eq_or_lt_of_le hi with rfl | hit
      · exact (huv (((ht_end b).symm.trans (heq.trans (h0 b))).symm)).elim
      · exact (hne_u b i hi0 hit (heq.trans (h0 b))).elim
    · rcases eq_or_lt_of_le hi with rfl | hit <;> rcases eq_or_lt_of_le hj with rfl | hjt
      · rfl
      · exact (hne_v b j hj0 hjt (heq.symm.trans (ht_end b))).elim
      · exact (hne_v b i hi0 hit (heq.trans (ht_end b))).elim
      · exact (hinj b b i j hi0 hit hj0 hjt heq).2
  have hex : ∃ b : Fin 2, ∃ k < t, ¬ T.Adj (f b k) (f b (k + 1)) := by
    by_contra hall
    push Not at hall
    let P (b : Fin 2) : T.Walk u v :=
      (walkOfChain (G := T) (f b) 0 t (fun i _ hi => hall b i (by omega))).copy (h0 b)
        (by simpa using ht_end b)
    have hP (b : Fin 2) : (P b).IsPath :=
      (SimpleGraph.Walk.isPath_copy _ _ _).mpr
        (isPath_walkOfChain (G := T) (f b) 0 t _ (by simpa using hchain_inj b))
    have heq : P 0 = P 1 :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u v).elim ⟨P 0, hP 0⟩ ⟨P 1, hP 1⟩)
    have hsup := congrArg SimpleGraph.Walk.support heq
    have h1 : (P 0).support[1]? = some (f 0 1) := by
      simp [P, support_walkOfChain, show 1 < t + 1 by omega]
    have h2 : (P 1).support[1]? = some (f 1 1) := by
      simp [P, support_walkOfChain, show 1 < t + 1 by omega]
    rw [hsup] at h1
    have hf1 : f 0 1 = f 1 1 := Option.some.inj (h1.symm.trans h2)
    have h01 := (hinj 0 1 1 1 (by omega) (by omega) (by omega) (by omega) hf1).1
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  obtain ⟨b, k, hk, hmiss⟩ := hex
  have hrest : ∀ m < t, m ≠ k → T.Adj (f b m) (f b (m + 1)) := by
    intro m hm hne
    by_contra hmiss2
    have hpair : ∃ a c, a < c ∧ c < t ∧
        ¬ T.Adj (f b a) (f b (a + 1)) ∧ ¬ T.Adj (f b c) (f b (c + 1)) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨m, k, hlt, hk, hmiss2, hmiss⟩
      · exact ⟨k, m, hgt, hm, hmiss, hmiss2⟩
    obtain ⟨a, c, hac, hct, ha, hc⟩ := hpair
    let S : Set V := {w | ∃ i, a < i ∧ i ≤ c ∧ w = f b i}
    have hmem : f b (a + 1) ∈ S := ⟨a + 1, by omega, by omega, rfl⟩
    have hunot : u ∉ S := by
      rintro ⟨i, hi1, hi2, hu⟩
      exact hne_u b i (by omega) (by omega) hu.symm
    obtain ⟨w⟩ := hT.connected (f b (a + 1)) u
    obtain ⟨x, ⟨i, hi1, hi2, rfl⟩, y, hyS, hxy, -, -⟩ := walk_cross w hmem hunot
    rcases hdeg b i y (by omega) (by omega) (hle hxy) with rfl | rfl
    · have hi_eq : i - 1 = a := by
        by_contra hne'
        exact hyS ⟨i - 1, by omega, by omega, rfl⟩
      have hi1' : i = a + 1 := by omega
      rw [hi_eq, hi1'] at hxy
      exact ha hxy.symm
    · have hi_eq : i = c := by
        by_contra hne'
        exact hyS ⟨i + 1, by omega, by omega, rfl⟩
      rw [hi_eq] at hxy
      exact hc hxy
  obtain ⟨Q, hQp, -⟩ := hT.existsUnique_path u v
  have hQlen : 2 ≤ Q.length := by
    by_contra hlt
    have hcases : Q.length = 0 ∨ Q.length = 1 := by omega
    rcases hcases with h0' | h1'
    · exact huv (SimpleGraph.Walk.eq_of_length_eq_zero h0')
    · exact hnot (SimpleGraph.Walk.adj_of_length_eq_one h1')
  have hQno : ∀ i, 0 < i → i < t → f b i ∉ Q.support := by
    intro i hi0 hit hmem
    by_cases hik : i ≤ k
    · let L : Set V := {w | ∃ j, 0 < j ∧ j ≤ k ∧ w = f b j}
      have hiL : f b i ∈ L := ⟨i, hi0, hik, rfl⟩
      have hvL : v ∉ L := by
        rintro ⟨j, hj1, hj2, hv⟩
        exact hne_v b j hj1 (by omega) hv.symm
      let Q' := Q.dropUntil (f b i) hmem
      have hu_not_Q' : u ∉ Q'.support :=
        start_notMem_support_dropUntil hQp hmem (hne_u b i hi0 hit)
      obtain ⟨x, ⟨j, hj1, hj2, rfl⟩, y, hyL, hxy, -, hyQ'⟩ := walk_cross Q' hiL hvL
      rcases hdeg b j y hj1 (by omega) (hle hxy) with rfl | rfl
      · have hj_eq : j = 1 := by
          by_contra hne'
          exact hyL ⟨j - 1, by omega, by omega, rfl⟩
        rw [hj_eq] at hyQ'
        simp only [Nat.sub_self, h0] at hyQ'
        exact hu_not_Q' hyQ'
      · have hj_eq : j = k := by
          by_contra hne'
          exact hyL ⟨j + 1, by omega, by omega, rfl⟩
        rw [hj_eq] at hxy
        exact hmiss hxy
    · let R : Set V := {w | ∃ j, k < j ∧ j < t ∧ w = f b j}
      have hiR : f b i ∈ R := ⟨i, by omega, hit, rfl⟩
      have huR : u ∉ R := by
        rintro ⟨j, hj1, hj2, hu⟩
        exact hne_u b j (by omega) hj2 hu.symm
      let Q' := (Q.takeUntil (f b i) hmem).reverse
      have hv_not_Q' : v ∉ Q'.support := by
        simp only [Q', SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact SimpleGraph.Walk.endpoint_notMem_support_takeUntil hQp hmem (hne_v b i hi0 hit).symm
      obtain ⟨x, ⟨j, hj1, hj2, rfl⟩, y, hyR, hxy, -, hyQ'⟩ := walk_cross Q' hiR huR
      rcases hdeg b j y (by omega) hj2 (hle hxy) with rfl | rfl
      · have hj_eq : j = k + 1 := by
          by_contra hne'
          exact hyR ⟨j - 1, by omega, by omega, rfl⟩
        rw [hj_eq, Nat.add_sub_cancel] at hxy
        exact hmiss hxy.symm
      · have hj_eq : j + 1 = t := by
          by_contra hne'
          exact hyR ⟨j + 1, by omega, by omega, rfl⟩
        rw [hj_eq, ht_end] at hyQ'
        exact hv_not_Q' hyQ'
  let WL : T.Walk (f b k) u :=
    ((walkOfChain (G := T) (f b) 0 k (fun i _ hi => hrest i (by omega) (by omega))).copy
      (h0 b) (by simp)).reverse
  let WR : T.Walk v (f b (k + 1)) :=
    ((walkOfChain (G := T) (f b) (k + 1) (t - 1 - k)
      (fun i h1 h2 => hrest i (by omega) (by omega))).copy
      rfl (by rw [show k + 1 + (t - 1 - k) = t by omega, ht_end])).reverse
  let W : T.Walk (f b k) (f b (k + 1)) := WL.append (Q.append WR)
  have hWL_sup : WL.support = ((List.range (k + 1)).map (fun i => f b i)).reverse := by
    simp [WL, support_walkOfChain]
  have hWR_sup : WR.support =
      ((List.range (t - 1 - k + 1)).map (fun i => f b (k + 1 + i))).reverse := by
    simp [WR, support_walkOfChain]
  have hWp : W.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hWL_nodup : WL.support.Nodup := by
      rw [hWL_sup, List.nodup_reverse]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj heq
      simp only [List.mem_range] at hi hj
      exact hchain_inj b i j (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) heq
    have hWR_nodup : WR.support.Nodup := by
      rw [hWR_sup, List.nodup_reverse]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj heq
      simp only [List.mem_range] at hi hj
      have := hchain_inj b (k + 1 + i) (k + 1 + j) (Nat.zero_le _) (by omega)
        (Nat.zero_le _) (by omega) heq
      omega
    have hQWR : (Q.append WR).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      refine List.nodup_append.mpr ⟨hQp.support_nodup, hWR_nodup.tail, ?_⟩
      intro x hxQ y hyWR heq
      subst heq
      have hxWR' : x ∈ WR.support := List.mem_of_mem_tail hyWR
      have hne_v' : x ≠ v := by
        intro hxv
        have hnd : (v :: WR.support.tail).Nodup := WR.cons_tail_support.symm ▸ hWR_nodup
        exact (List.nodup_cons.mp hnd).1 (hxv ▸ hyWR)
      rw [hWR_sup, List.mem_reverse, List.mem_map] at hxWR'
      obtain ⟨j, hj, rfl⟩ := hxWR'
      simp only [List.mem_range] at hj
      have hlt' : k + 1 + j < t := by
        by_contra hge
        have heq : k + 1 + j = t := by omega
        exact hne_v' (heq ▸ ht_end b)
      exact hQno (k + 1 + j) (by omega) hlt' hxQ
    rw [SimpleGraph.Walk.support_append]
    refine List.nodup_append.mpr ⟨hWL_nodup, hQWR.support_nodup.tail, ?_⟩
    intro x hxWL y hyQWR heq
    subst heq
    have hxQWR' : x ∈ (Q.append WR).support := List.mem_of_mem_tail hyQWR
    have hne_u' : x ≠ u := by
      intro hxu
      have hnd : (u :: (Q.append WR).support.tail).Nodup :=
        (Q.append WR).cons_tail_support.symm ▸ hQWR.support_nodup
      exact (List.nodup_cons.mp hnd).1 (hxu ▸ hyQWR)
    rw [hWL_sup, List.mem_reverse, List.mem_map] at hxWL
    obtain ⟨j, hj, rfl⟩ := hxWL
    simp only [List.mem_range] at hj
    have hj0 : 0 < j := by
      by_contra h0j
      have : j = 0 := by omega
      exact hne_u' (this ▸ h0 b)
    rw [SimpleGraph.Walk.mem_support_append_iff] at hxQWR'
    rcases hxQWR' with hxQ | hxWR
    · exact hQno j hj0 (by omega) hxQ
    · rw [hWR_sup, List.mem_reverse, List.mem_map] at hxWR
      obtain ⟨m, hm, heqm⟩ := hxWR
      simp only [List.mem_range] at hm
      have := hchain_inj b (k + 1 + m) j (Nat.zero_le _) (by omega)
        (Nat.zero_le _) (by omega) heqm
      omega
  have hWlen : W.length = t - 1 + Q.length := by
    simp only [W, WL, WR, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_copy, length_walkOfChain]
    omega
  have hed : T.edist (f b k) (f b (k + 1)) = (W.length : ℕ∞) :=
    isTree_edist_eq_length_of_isPath hT hWp
  have hle_t : T.edist (f b k) (f b (k + 1)) ≤ (t : ℕ∞) := hspan _ _ (hG b k hk)
  rw [hed, hWlen] at hle_t
  have hnat : t - 1 + Q.length ≤ t := Nat.cast_le.mp hle_t
  omega

/-! ### Reduction graph layout and well-formedness -/

private def auxLen (d : ℕ) : ℕ := d + 1
private def auxBlock (d : ℕ) : ℕ := 2 * auxLen d
private def varColStride (d : ℕ) : ℕ := 2 + auxBlock d
private def varStride (d : ℕ) : ℕ := 3 * varColStride d + 1
private def globalBackbone (d : ℕ) : ℕ := 1 + 2 * d
private def globalCount (d : ℕ) : ℕ := globalBackbone d + 2 * d * auxBlock d
private def numVerts (d n m : ℕ) : ℕ := globalCount d + n * varStride d + 3 * m

private def spine (d s j : ℕ) : ℕ := if j = 0 then 0 else 1 + s * d + (j - 1)
private def z0 (d : ℕ) : ℕ := spine d 0 d
private def z1 (d : ℕ) : ℕ := spine d 1 d
private def auxG (d s j b m : ℕ) : ℕ :=
  globalBackbone d + (s * d + j) * auxBlock d + b * auxLen d + m
private def varBase (d v : ℕ) : ℕ := globalCount d + v * varStride d
private def colBase (d v c : ℕ) : ℕ := varBase d v + c * varColStride d
private def pV (d v c : ℕ) : ℕ := colBase d v c
private def nV (d v c : ℕ) : ℕ := colBase d v c + 1
private def auxV (d v c b m : ℕ) : ℕ := colBase d v c + 2 + b * auxLen d + m
private def qV (d v : ℕ) : ℕ := varBase d v + 3 * varColStride d
private def wE (d n k c : ℕ) : ℕ := globalCount d + n * varStride d + 3 * k + c

private def pathAuxEdges (d u v start : ℕ) : List (ℕ × ℕ) :=
  (u, start) :: ((List.range d).map fun m => (start + m, start + m + 1)) ++ [(v, start + d)]

private def forcedEdges (d u v base : ℕ) : List (ℕ × ℕ) :=
  (u, v) :: (pathAuxEdges d u v base ++ pathAuxEdges d u v (base + auxLen d))

private def globalSideEdges (d s : ℕ) : List (ℕ × ℕ) :=
  (List.range d).flatMap fun j =>
    forcedEdges d (spine d s j) (spine d s (j + 1))
      (globalBackbone d + (s * d + j) * auxBlock d)

private def globalEdges (d : ℕ) : List (ℕ × ℕ) :=
  globalSideEdges d 0 ++ globalSideEdges d 1

private def varColorEdges (d v c : ℕ) : List (ℕ × ℕ) :=
  let p := pV d v c
  let n := nV d v c
  [(0, p), (z0 d, p), (z1 d, p), (0, n), (z0 d, n), (z1 d, n)] ++
    forcedEdges d p n (colBase d v c + 2)

private def varEdges (d v : ℕ) : List (ℕ × ℕ) :=
  varColorEdges d v 0 ++ varColorEdges d v 1 ++ varColorEdges d v 2 ++
    [(z0 d, qV d v), (z1 d, qV d v),
      (pV d v 0, qV d v), (pV d v 1, qV d v), (pV d v 2, qV d v)]

private def clauseColorEdges (d n k c : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  let w := wE d n k c
  [(z0 d, w), (z1 d, w), (nV d e.1 c, w), (nV d e.2 c, w)]

private def clauseEdges (d n k : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  clauseColorEdges d n k 0 e ++ clauseColorEdges d n k 1 e ++ clauseColorEdges d n k 2 e

private def allEdges (d n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  globalEdges d ++
    (List.range n).flatMap (varEdges d) ++
    (List.range es.length).flatMap fun k => clauseEdges d n k (es.getD k (0, 0))

private def buildInstance (d n : ℕ) (es : List (ℕ × ℕ)) : TreeTSpannerInstance :=
  (numVerts d n es.length, allEdges d n es)

private theorem spine_succ (d s j : ℕ) : spine d s (j + 1) = 1 + s * d + j := rfl

private theorem spine_lt_succ {d s j : ℕ} : spine d s j < spine d s (j + 1) := by
  rw [spine_succ]
  unfold spine
  split <;> omega

private theorem spine_succ_lt_backbone {d s j : ℕ} (hs : s < 2) (hj : j < d) :
    spine d s (j + 1) < globalBackbone d := by
  rw [spine_succ]
  unfold globalBackbone
  nlinarith

private theorem pathAuxEdges_bounds {d u v start : ℕ} (hd : 2 ≤ d) (hu : u < start)
    (hv : v < start) {e : ℕ × ℕ} (he : e ∈ pathAuxEdges d u v start) :
    e.1 < e.2 ∧ start ≤ e.2 ∧ e.2 < start + auxLen d := by
  simp only [pathAuxEdges, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_range, List.not_mem_nil, or_false] at he
  rcases he with rfl | ⟨m, hm, rfl⟩ | rfl <;> unfold auxLen <;> omega

private theorem pathAuxEdges_nodup {d u v start : ℕ} (hd : 2 ≤ d) (hv : v < start) :
    (pathAuxEdges d u v start).Nodup := by
  simp only [pathAuxEdges, List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
    List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    not_false_eq_true, and_true]
  refine ⟨?_, ?_, trivial, ?_⟩
  · rintro (⟨m, -, h⟩ | h)
    · have := congrArg Prod.snd h; simp at this; omega
    · have := congrArg Prod.snd h; simp at this; omega
  · refine List.Nodup.map (fun a b h => by have := congrArg Prod.fst h; simp at this; omega)
      List.nodup_range
  · rintro ⟨a, b⟩ ⟨m, -, h⟩ _ rfl
    have h1 := congrArg Prod.fst h
    simp only at h1
    intro heq
    have h2 := congrArg Prod.fst heq
    simp only at h2
    omega

private theorem forcedEdges_bounds {d u v base : ℕ} (hd : 2 ≤ d) (huv : u < v) (hvb : v < base)
    {e : ℕ × ℕ} (he : e ∈ forcedEdges d u v base) :
    e.1 < e.2 ∧ (e = (u, v) ∨ (base ≤ e.2 ∧ e.2 < base + auxBlock d)) := by
  simp only [forcedEdges, List.mem_cons, List.mem_append] at he
  rcases he with rfl | h1 | h2
  · exact ⟨huv, Or.inl rfl⟩
  · obtain ⟨h1, h2, h3⟩ := pathAuxEdges_bounds hd (by omega) hvb h1
    exact ⟨h1, Or.inr ⟨h2, by unfold auxBlock auxLen at *; omega⟩⟩
  · obtain ⟨h1, h2, h3⟩ := pathAuxEdges_bounds hd (by unfold auxLen; omega)
      (by unfold auxLen; omega) h2
    exact ⟨h1, Or.inr ⟨by unfold auxLen at *; omega, by unfold auxBlock auxLen at *; omega⟩⟩

private theorem forcedEdges_nodup {d u v base : ℕ} (hd : 2 ≤ d) (huv : u < v) (hvb : v < base) :
    (forcedEdges d u v base).Nodup := by
  simp only [forcedEdges, List.nodup_cons, List.mem_append, List.nodup_append]
  refine ⟨?_, pathAuxEdges_nodup hd hvb, pathAuxEdges_nodup hd (by unfold auxLen; omega), ?_⟩
  · rintro (h | h)
    · have := (pathAuxEdges_bounds hd (by omega) hvb h).2.1; omega
    · have := (pathAuxEdges_bounds hd (by unfold auxLen; omega)
        (by unfold auxLen; omega) h).2.1
      unfold auxLen at this; omega
  · intro e1 h1 e2 h2 heq
    subst heq
    have b1 := (pathAuxEdges_bounds hd (by omega) hvb h1).2.2
    have b2 := (pathAuxEdges_bounds hd (by unfold auxLen; omega)
      (by unfold auxLen; omega) h2).2.1
    omega

private theorem globalSideEdges_bounds {d s : ℕ} (hd : 2 ≤ d) (hs : s < 2) {e : ℕ × ℕ}
    (he : e ∈ globalSideEdges d s) :
    e.1 < e.2 ∧
      ((1 + s * d ≤ e.2 ∧ e.2 < 1 + (s + 1) * d) ∨
        (globalBackbone d + s * d * auxBlock d ≤ e.2 ∧
          e.2 < globalBackbone d + (s + 1) * d * auxBlock d)) := by
  simp only [globalSideEdges, List.mem_flatMap, List.mem_range] at he
  obtain ⟨j, hj, he⟩ := he
  have hlt : spine d s j < spine d s (j + 1) := spine_lt_succ
  have hvb : spine d s (j + 1) < globalBackbone d + (s * d + j) * auxBlock d :=
    lt_of_lt_of_le (spine_succ_lt_backbone hs hj) (Nat.le_add_right _ _)
  obtain ⟨h1, rfl | ⟨h2, h3⟩⟩ := forcedEdges_bounds hd hlt hvb he
  · refine ⟨h1, Or.inl ?_⟩
    rw [spine_succ]
    constructor <;> nlinarith
  · refine ⟨h1, Or.inr ?_⟩
    have hmul : (s + 1) * d * auxBlock d = (s * d + d) * auxBlock d := by ring
    have hj1 : (s * d + j) * auxBlock d + auxBlock d = (s * d + (j + 1)) * auxBlock d := by ring
    have hle : (s * d + (j + 1)) * auxBlock d ≤ (s * d + d) * auxBlock d :=
      Nat.mul_le_mul_right _ (by omega)
    have hge : s * d * auxBlock d ≤ (s * d + j) * auxBlock d :=
      Nat.mul_le_mul_right _ (by omega)
    omega

private theorem globalSideEdges_nodup {d s : ℕ} (hd : 2 ≤ d) (hs : s < 2) :
    (globalSideEdges d s).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro j hj
    simp only [List.mem_range] at hj
    have hvb : spine d s (j + 1) < globalBackbone d + (s * d + j) * auxBlock d :=
      lt_of_lt_of_le (spine_succ_lt_backbone hs hj) (Nat.le_add_right _ _)
    exact forcedEdges_nodup hd spine_lt_succ hvb
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro j1 j2 hj1 hj2 hne
    simp only [List.mem_range] at hj1 hj2
    intro e he1 he2
    have hvb1 : spine d s (j1 + 1) < globalBackbone d + (s * d + j1) * auxBlock d :=
      lt_of_lt_of_le (spine_succ_lt_backbone hs hj1) (Nat.le_add_right _ _)
    have hvb2 : spine d s (j2 + 1) < globalBackbone d + (s * d + j2) * auxBlock d :=
      lt_of_lt_of_le (spine_succ_lt_backbone hs hj2) (Nat.le_add_right _ _)
    obtain ⟨-, rfl | ⟨a1, b1⟩⟩ := forcedEdges_bounds hd spine_lt_succ hvb1 he1 <;>
    obtain ⟨-, h2 | ⟨a2, b2⟩⟩ := forcedEdges_bounds hd spine_lt_succ hvb2 he2
    · have := congrArg Prod.snd h2
      rw [spine_succ, spine_succ] at this
      omega
    · have := spine_succ_lt_backbone hs hj1; omega
    · rw [h2] at a1; have := spine_succ_lt_backbone hs hj2; omega
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (s * d + j1) * auxBlock d + auxBlock d ≤ (s * d + j2) * auxBlock d := by
          have : s * d + j1 + 1 ≤ s * d + j2 := by omega
          nlinarith [show 0 < auxBlock d by unfold auxBlock auxLen; omega]
        omega
      · have : (s * d + j2) * auxBlock d + auxBlock d ≤ (s * d + j1) * auxBlock d := by
          have : s * d + j2 + 1 ≤ s * d + j1 := by omega
          nlinarith [show 0 < auxBlock d by unfold auxBlock auxLen; omega]
        omega

private theorem globalEdges_bounds {d : ℕ} (hd : 2 ≤ d) {e : ℕ × ℕ} (he : e ∈ globalEdges d) :
    e.1 < e.2 ∧ e.2 < globalCount d := by
  simp only [globalEdges, List.mem_append] at he
  rcases he with h | h
  · obtain ⟨hlt, ⟨-, h⟩ | ⟨-, h⟩⟩ := globalSideEdges_bounds hd (by omega) h <;>
      exact ⟨hlt, by unfold globalCount globalBackbone auxBlock auxLen at *; nlinarith⟩
  · obtain ⟨hlt, ⟨-, h⟩ | ⟨-, h⟩⟩ := globalSideEdges_bounds hd (by omega) h <;>
      exact ⟨hlt, by unfold globalCount globalBackbone auxBlock auxLen at *; nlinarith⟩

private theorem globalEdges_nodup {d : ℕ} (hd : 2 ≤ d) : (globalEdges d).Nodup := by
  refine List.nodup_append.mpr ⟨globalSideEdges_nodup hd (by omega),
    globalSideEdges_nodup hd (by omega), ?_⟩
  intro e1 h1 e2 h2 heq; subst heq
  obtain ⟨-, ⟨a1, b1⟩ | ⟨a1, b1⟩⟩ := globalSideEdges_bounds hd (by omega) h1 <;>
  obtain ⟨-, ⟨a2, b2⟩ | ⟨a2, b2⟩⟩ := globalSideEdges_bounds hd (by omega) h2
  · omega
  · unfold globalBackbone at a2; omega
  · unfold globalBackbone at a1; omega
  · simp only [zero_add, one_mul] at b1 a2; omega

private theorem z0_lt_z1 {d : ℕ} (hd : 2 ≤ d) : 0 < z0 d ∧ z0 d < z1 d ∧ z1 d < globalCount d := by
  have h0 : z0 d = d := by unfold z0 spine; split <;> omega
  have h1 : z1 d = 2 * d := by unfold z1 spine; split <;> omega
  rw [h0, h1]; unfold globalCount globalBackbone auxBlock auxLen
  refine ⟨by omega, by omega, by nlinarith⟩

private theorem varColorEdges_bounds {d v c : ℕ} (hd : 2 ≤ d) {e : ℕ × ℕ}
    (he : e ∈ varColorEdges d v c) :
    e.1 < e.2 ∧ colBase d v c ≤ e.2 ∧ e.2 < colBase d v c + varColStride d := by
  have hz := z0_lt_z1 hd
  have hcb : globalCount d ≤ colBase d v c := by unfold colBase varBase; omega
  have hcs : 2 < varColStride d := by unfold varColStride auxBlock auxLen; omega
  simp only [varColorEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (rfl | rfl | rfl | rfl | rfl | rfl) | hf
  · exact ⟨by unfold pV; omega, by unfold pV; omega, by unfold pV; omega⟩
  · exact ⟨by unfold pV; omega, by unfold pV; omega, by unfold pV; omega⟩
  · exact ⟨by unfold pV; omega, by unfold pV; omega, by unfold pV; omega⟩
  · exact ⟨by unfold nV; omega, by unfold nV; omega, by unfold nV; omega⟩
  · exact ⟨by unfold nV; omega, by unfold nV; omega, by unfold nV; omega⟩
  · exact ⟨by unfold nV; omega, by unfold nV; omega, by unfold nV; omega⟩
  · obtain ⟨h1, rfl | ⟨h2, h3⟩⟩ := forcedEdges_bounds hd (by unfold pV nV; omega)
      (by unfold nV; omega) hf
    · exact ⟨h1, by unfold nV; omega, by unfold nV varColStride auxBlock auxLen; omega⟩
    · exact ⟨h1, by omega, by unfold varColStride; omega⟩

private theorem varColorEdges_nodup {d v c : ℕ} (hd : 2 ≤ d) : (varColorEdges d v c).Nodup := by
  have hz := z0_lt_z1 hd
  have hcb : globalCount d ≤ colBase d v c := by unfold colBase varBase; omega
  unfold varColorEdges
  refine List.nodup_append.mpr ⟨?_, forcedEdges_nodup hd (by unfold pV nV; omega)
    (by unfold nV; omega), ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      Prod.mk.injEq, not_false_eq_true, and_true]
    unfold pV nV; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro e1 h1 e2 h2 heq; subst heq
    obtain ⟨-, rfl | ⟨ha, -⟩⟩ := forcedEdges_bounds hd (by unfold pV nV; omega)
      (by unfold nV; omega) h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      unfold pV nV at h1; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [pV, nV] at ha <;> omega

private theorem varEdges_bounds {d v : ℕ} (hd : 2 ≤ d) {e : ℕ × ℕ} (he : e ∈ varEdges d v) :
    e.1 < e.2 ∧ varBase d v ≤ e.2 ∧ e.2 < varBase d (v + 1) := by
  have hz := z0_lt_z1 hd
  have hvb : globalCount d ≤ varBase d v := by unfold varBase; omega
  have hcs : 0 < varColStride d := by unfold varColStride auxBlock auxLen; omega
  have hnext : varBase d (v + 1) = varBase d v + varStride d := by unfold varBase; ring
  simp only [varEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((h | h) | h) | (rfl | rfl | rfl | rfl | rfl)
  · obtain ⟨a, b, c⟩ := varColorEdges_bounds hd h
    exact ⟨a, by unfold colBase at b; omega, by rw [hnext]; unfold colBase varStride at *; omega⟩
  · obtain ⟨a, b, c⟩ := varColorEdges_bounds hd h
    exact ⟨a, by unfold colBase at b; omega, by rw [hnext]; unfold colBase varStride at *; omega⟩
  · obtain ⟨a, b, c⟩ := varColorEdges_bounds hd h
    exact ⟨a, by unfold colBase at b; omega, by rw [hnext]; unfold colBase varStride at *; omega⟩
  all_goals exact ⟨by simp only [pV, qV, colBase]; omega, by unfold qV; omega,
    by rw [hnext]; unfold qV varStride; omega⟩

private theorem varEdges_nodup {d v : ℕ} (hd : 2 ≤ d) : (varEdges d v).Nodup := by
  have hz := z0_lt_z1 hd
  have hvb : globalCount d ≤ varBase d v := by unfold varBase; omega
  have hcs : 0 < varColStride d := by unfold varColStride auxBlock auxLen; omega
  unfold varEdges
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨varColorEdges_nodup hd, varColorEdges_nodup hd, ?_⟩, varColorEdges_nodup hd, ?_⟩, ?_, ?_⟩
  · intro e1 h1 e2 h2 heq; subst heq
    have b1 := (varColorEdges_bounds hd h1).2.2; have b2 := (varColorEdges_bounds hd h2).2.1
    unfold colBase at b1 b2; omega
  · intro e1 h1 e2 h2 heq; subst heq
    have b2 := (varColorEdges_bounds hd h2).2.1
    simp only [List.mem_append] at h1
    rcases h1 with h | h <;>
      (have b1 := (varColorEdges_bounds hd h).2.2; unfold colBase at b1 b2; omega)
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      Prod.mk.injEq, not_false_eq_true, and_true]
    unfold pV colBase; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · intro e1 h1 e2 h2 heq; subst heq
    have he2 : e1.2 = qV d v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl <;> rfl
    simp only [List.mem_append] at h1
    rcases h1 with (h | h) | h <;>
      (have := (varColorEdges_bounds hd h).2.2; unfold colBase qV at *; omega)

private theorem clauseColorEdges_bounds {d n k c : ℕ} {e : ℕ × ℕ} (hd : 2 ≤ d)
    (he1 : e.1 < n) (he2 : e.2 < n) {p : ℕ × ℕ} (hp : p ∈ clauseColorEdges d n k c e)
    (hc : c < 3) : p.1 < p.2 ∧ p.2 = wE d n k c := by
  have hz := z0_lt_z1 hd
  have hnv (u : ℕ) (hu : u < n) : nV d u c < globalCount d + n * varStride d := by
    unfold nV colBase varBase varStride
    have h1 : (u + 1) * (3 * varColStride d + 1) ≤ n * (3 * varColStride d + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : c * varColStride d + 1 < 3 * varColStride d + 1 := by
      have : 0 < varColStride d := by unfold varColStride auxBlock auxLen; omega
      nlinarith
    nlinarith
  simp only [clauseColorEdges, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by unfold wE; omega, rfl⟩
  · exact ⟨by unfold wE; omega, rfl⟩
  · exact ⟨by have := hnv e.1 he1; unfold wE; omega, rfl⟩
  · exact ⟨by have := hnv e.2 he2; unfold wE; omega, rfl⟩

private theorem clauseColorEdges_nodup {d n k c : ℕ} {e : ℕ × ℕ} (hd : 2 ≤ d)
    (hne : e.1 ≠ e.2) : (clauseColorEdges d n k c e).Nodup := by
  have hz := z0_lt_z1 hd
  have hcs : 0 < varColStride d := by unfold varColStride auxBlock auxLen; omega
  have hnv_ne : nV d e.1 c ≠ nV d e.2 c := by
    intro h; unfold nV colBase varBase varStride at h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_lt_mul_of_pos_right hlt (show 0 < 3 * varColStride d + 1 by omega); omega
    · have := Nat.mul_lt_mul_of_pos_right hgt (show 0 < 3 * varColStride d + 1 by omega); omega
  have hge1 : globalCount d ≤ nV d e.1 c := by unfold nV colBase varBase; omega
  have hge2 : globalCount d ≤ nV d e.2 c := by unfold nV colBase varBase; omega
  simp only [clauseColorEdges, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, Prod.mk.injEq, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem clauseEdges_bounds {d n k : ℕ} {e : ℕ × ℕ} (hd : 2 ≤ d)
    (he1 : e.1 < n) (he2 : e.2 < n) {p : ℕ × ℕ} (hp : p ∈ clauseEdges d n k e) :
    p.1 < p.2 ∧ globalCount d + n * varStride d + 3 * k ≤ p.2 ∧
      p.2 < globalCount d + n * varStride d + 3 * (k + 1) := by
  simp only [clauseEdges, List.mem_append] at hp
  rcases hp with (h | h) | h <;>
    (obtain ⟨a, b⟩ := clauseColorEdges_bounds hd he1 he2 h (by omega);
      exact ⟨a, by unfold wE at b; omega, by unfold wE at b; omega⟩)

private theorem clauseEdges_nodup {d n k : ℕ} {e : ℕ × ℕ} (hd : 2 ≤ d)
    (he1 : e.1 < n) (he2 : e.2 < n) (hne : e.1 ≠ e.2) : (clauseEdges d n k e).Nodup := by
  unfold clauseEdges
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨clauseColorEdges_nodup hd hne, clauseColorEdges_nodup hd hne, ?_⟩,
    clauseColorEdges_nodup hd hne, ?_⟩
  · intro p1 h1 p2 h2 heq; subst heq
    have b1 := (clauseColorEdges_bounds hd he1 he2 h1 (by omega)).2
    have b2 := (clauseColorEdges_bounds hd he1 he2 h2 (by omega)).2
    unfold wE at b1 b2; omega
  · intro p1 h1 p2 h2 heq; subst heq
    have b2 := (clauseColorEdges_bounds hd he1 he2 h2 (by omega)).2
    simp only [List.mem_append] at h1
    rcases h1 with h | h <;>
      (have b1 := (clauseColorEdges_bounds hd he1 he2 h (by omega)).2; unfold wE at b1 b2; omega)

private theorem allEdges_lt {d n : ℕ} {es : List (ℕ × ℕ)} (hd : 2 ≤ d)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {p : ℕ × ℕ} (hp : p ∈ allEdges d n es) :
    p.1 < p.2 ∧ p.2 < numVerts d n es.length := by
  simp only [allEdges, List.mem_append, List.mem_flatMap, List.mem_range] at hp
  rcases hp with (hg | ⟨v, hv, hp⟩) | ⟨k, hk, hp⟩
  · obtain ⟨a, b⟩ := globalEdges_bounds hd hg
    exact ⟨a, by unfold numVerts; omega⟩
  · obtain ⟨a, -, c⟩ := varEdges_bounds hd hp
    have hle : varBase d (v + 1) ≤ globalCount d + n * varStride d := by
      unfold varBase
      have : (v + 1) * varStride d ≤ n * varStride d := Nat.mul_le_mul_right _ (by omega)
      omega
    exact ⟨a, by unfold numVerts; omega⟩
  · have hmem : es.getD k (0, 0) ∈ es := by
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    obtain ⟨h1, h2, -⟩ := hes _ hmem
    obtain ⟨a, -, c⟩ := clauseEdges_bounds hd h1 h2 hp
    exact ⟨a, by unfold numVerts; omega⟩

private theorem buildInstance_wellFormed {d n : ℕ} {es : List (ℕ × ℕ)} (hd : 2 ≤ d)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (buildInstance d n es) := by
  refine ⟨?_, ?_⟩
  · unfold buildInstance allEdges
    have hvars : ((List.range n).flatMap (varEdges d)).Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun v _ => varEdges_nodup hd, ?_⟩
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro v1 v2 _ _ hne p hp1 hp2
      obtain ⟨-, a1, b1⟩ := varEdges_bounds hd hp1
      obtain ⟨-, a2, b2⟩ := varEdges_bounds hd hp2
      unfold varBase at a1 b1 a2 b2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (v1 + 1) * varStride d ≤ v2 * varStride d := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : (v2 + 1) * varStride d ≤ v1 * varStride d := Nat.mul_le_mul_right _ (by omega)
        omega
    have hclauses :
        ((List.range es.length).flatMap fun k => clauseEdges d n k (es.getD k (0, 0))).Nodup := by
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro k hk
        simp only [List.mem_range] at hk
        have hmem : es.getD k (0, 0) ∈ es := by
          rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
        obtain ⟨h1, h2, hne⟩ := hes _ hmem
        exact clauseEdges_nodup hd h1 h2 hne
      · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
        intro k1 k2 hk1 hk2 hne p hp1 hp2
        simp only [List.mem_range] at hk1 hk2
        have hm1 : es.getD k1 (0, 0) ∈ es := by
          rw [List.getD_eq_getElem _ _ hk1]; exact List.getElem_mem hk1
        have hm2 : es.getD k2 (0, 0) ∈ es := by
          rw [List.getD_eq_getElem _ _ hk2]; exact List.getElem_mem hk2
        obtain ⟨-, a1, b1⟩ := clauseEdges_bounds hd (hes _ hm1).1 (hes _ hm1).2.1 hp1
        obtain ⟨-, a2, b2⟩ := clauseEdges_bounds hd (hes _ hm2).1 (hes _ hm2).2.1 hp2
        omega
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨globalEdges_nodup hd, hvars, ?_⟩,
      hclauses, ?_⟩
    · intro p1 h1 p2 h2 heq; subst heq
      have b1 := (globalEdges_bounds hd h1).2
      simp only [List.mem_flatMap, List.mem_range] at h2
      obtain ⟨v, -, h2⟩ := h2
      have a2 := (varEdges_bounds hd h2).2.1
      unfold varBase at a2; omega
    · intro p1 h1 p2 h2 heq; subst heq
      simp only [List.mem_flatMap, List.mem_range] at h2
      obtain ⟨k, hk, h2⟩ := h2
      have hm : es.getD k (0, 0) ∈ es := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      have a2 := (clauseEdges_bounds hd (hes _ hm).1 (hes _ hm).2.1 h2).2.1
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at h1
      rcases h1 with h | ⟨v, hv, h⟩
      · have b1 := (globalEdges_bounds hd h).2; omega
      · have b1 := (varEdges_bounds hd h).2.2
        unfold varBase at b1
        have : (v + 1) * varStride d ≤ n * varStride d := Nat.mul_le_mul_right _ (by omega)
        omega
  · intro e he
    obtain ⟨h1, h2⟩ := allEdges_lt hd hes he
    refine ⟨by unfold buildInstance; omega, h2, by omega, ?_⟩
    intro hrev
    have := (allEdges_lt hd hes hrev).1
    omega

/-! ### Forward direction: 3-colorability implies tree `t`-spanner -/

private theorem edist_aux_chain {V : Type*} {T : SimpleGraph V} (u v : V) (f : ℕ → V) (d : ℕ)
    (huv : T.Adj u v) (hlast : T.Adj (f d) v) (hstep : ∀ m < d, T.Adj (f m) (f (m + 1))) :
    T.edist u (f 0) ≤ (d + 2 : ℕ) := by
  have hchain : ∀ m ≤ d, T.edist (f m) (f 0) ≤ (m : ℕ∞) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      calc T.edist (f (m + 1)) (f 0)
          ≤ T.edist (f (m + 1)) (f m) + T.edist (f m) (f 0) := SimpleGraph.edist_triangle
        _ ≤ 1 + (m : ℕ∞) := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hstep m (by omega)).symm]
          exact add_le_add le_rfl (ih (by omega))
        _ = ((m + 1 : ℕ) : ℕ∞) := by norm_cast; ring
  calc T.edist u (f 0)
      ≤ T.edist u v + T.edist v (f 0) := SimpleGraph.edist_triangle
    _ ≤ 1 + (T.edist v (f d) + T.edist (f d) (f 0)) := by
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr huv]
      exact add_le_add le_rfl SimpleGraph.edist_triangle
    _ ≤ 1 + (1 + (d : ℕ∞)) := by
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hlast.symm]
      exact add_le_add le_rfl (add_le_add le_rfl (hchain d le_rfl))
    _ = ((d + 2 : ℕ) : ℕ∞) := by norm_cast; ring

private theorem mul_add_div_mod {q b r : ℕ} (hr : r < b) :
    (q * b + r) / b = q ∧ (q * b + r) % b = r := by
  have hb : 0 < b := by omega
  rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, zero_add]
  exact ⟨rfl, rfl⟩

private inductive Vert
  | root
  | spine (s j : ℕ)
  | auxG (s j b m : ℕ)
  | pV (v col : ℕ)
  | nV (v col : ℕ)
  | auxV (v col b m : ℕ)
  | qV (v : ℕ)
  | wE (k col : ℕ)
  deriving DecidableEq

private def ValidVert (d n m : ℕ) : Vert → Prop
  | .root => True
  | .spine s j => s < 2 ∧ j < d
  | .auxG s j b r => s < 2 ∧ j < d ∧ b < 2 ∧ r < auxLen d
  | .pV v col => v < n ∧ col < 3
  | .nV v col => v < n ∧ col < 3
  | .auxV v col b r => v < n ∧ col < 3 ∧ b < 2 ∧ r < auxLen d
  | .qV v => v < n
  | .wE k col => k < m ∧ col < 3

private def encodeVert (d n : ℕ) : Vert → ℕ
  | .root => 0
  | .spine s j => spine d s (j + 1)
  | .auxG s j b r => auxG d s j b r
  | .pV v col => pV d v col
  | .nV v col => nV d v col
  | .auxV v col b r => auxV d v col b r
  | .qV v => qV d v
  | .wE k col => wE d n k col

private def decodeVar (d off : ℕ) : Vert :=
  if off % varStride d = 3 * varColStride d then .qV (off / varStride d)
  else if (off % varStride d) % varColStride d = 0 then
    .pV (off / varStride d) ((off % varStride d) / varColStride d)
  else if (off % varStride d) % varColStride d = 1 then
    .nV (off / varStride d) ((off % varStride d) / varColStride d)
  else
    .auxV (off / varStride d) ((off % varStride d) / varColStride d)
      (((off % varStride d) % varColStride d - 2) / auxLen d)
      (((off % varStride d) % varColStride d - 2) % auxLen d)

private def decodeVert (d n : ℕ) (x : ℕ) : Vert :=
  if x = 0 then .root
  else if x < globalBackbone d then
    .spine ((x - 1) / d) ((x - 1) % d)
  else if x < globalCount d then
    .auxG (((x - globalBackbone d) / auxBlock d) / d)
      (((x - globalBackbone d) / auxBlock d) % d)
      (((x - globalBackbone d) % auxBlock d) / auxLen d)
      (((x - globalBackbone d) % auxBlock d) % auxLen d)
  else if x < globalCount d + n * varStride d then
    decodeVar d (x - globalCount d)
  else
    .wE ((x - (globalCount d + n * varStride d)) / 3)
      ((x - (globalCount d + n * varStride d)) % 3)

private theorem encodeVert_lt {d n m : ℕ} (hd : 2 ≤ d) {u : Vert} (hu : ValidVert d n m u) :
    encodeVert d n u < numVerts d n m := by
  have hal : auxLen d = d + 1 := rfl
  have hab : auxBlock d = 2 * auxLen d := rfl
  have hcs : varColStride d = 2 + auxBlock d := rfl
  have hvs : varStride d = 3 * varColStride d + 1 := rfl
  have hgb : globalBackbone d = 1 + 2 * d := rfl
  have hgc : globalCount d = globalBackbone d + 2 * d * auxBlock d := rfl
  have hnv : numVerts d n m = globalCount d + n * varStride d + 3 * m := rfl
  cases u with
  | root => simp only [encodeVert]; omega
  | spine s j =>
    obtain ⟨hs, hj⟩ := hu
    simp only [encodeVert, spine_succ]; nlinarith
  | auxG s j b r =>
    obtain ⟨hs, hj, hb, hr⟩ := hu
    simp only [encodeVert, auxG]
    have h1 : s * d + j + 1 ≤ 2 * d := by nlinarith
    have h2 : (s * d + j) * auxBlock d + auxBlock d ≤ 2 * d * auxBlock d := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
    have h3 : b * auxLen d + r < auxBlock d := by nlinarith
    omega
  | pV v col =>
    obtain ⟨hv, hcol⟩ := hu
    simp only [encodeVert, pV, colBase, varBase]
    have h1 : (v + 1) * varStride d ≤ n * varStride d := Nat.mul_le_mul_right _ (by omega)
    have h2 : col * varColStride d < varStride d := by nlinarith
    nlinarith
  | nV v col =>
    obtain ⟨hv, hcol⟩ := hu
    simp only [encodeVert, nV, colBase, varBase]
    have h1 : (v + 1) * varStride d ≤ n * varStride d := Nat.mul_le_mul_right _ (by omega)
    have h2 : col * varColStride d + 1 < varStride d := by nlinarith
    nlinarith
  | auxV v col b r =>
    obtain ⟨hv, hcol, hb, hr⟩ := hu
    simp only [encodeVert, auxV, colBase, varBase]
    have h1 : (v + 1) * varStride d ≤ n * varStride d := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 + b * auxLen d + r < varColStride d := by nlinarith
    have h3 : col * varColStride d + varColStride d ≤ 3 * varColStride d := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  | qV v =>
    simp only [ValidVert] at hu
    simp only [encodeVert, qV, varBase]
    have h1 : (v + 1) * varStride d ≤ n * varStride d := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  | wE k col =>
    obtain ⟨hk, hcol⟩ := hu
    simp only [encodeVert, wE]; omega

private theorem decodeVert_spec {d n m : ℕ} (hd : 2 ≤ d) {x : ℕ} (hx : x < numVerts d n m) :
    ValidVert d n m (decodeVert d n x) ∧ encodeVert d n (decodeVert d n x) = x := by
  have hal : 0 < auxLen d := by unfold auxLen; omega
  have hab : 0 < auxBlock d := by unfold auxBlock auxLen; omega
  have hcs : 2 < varColStride d := by unfold varColStride auxBlock auxLen; omega
  have hvs : 0 < varStride d := by unfold varStride; omega
  by_cases h0 : x = 0
  · simp [decodeVert, encodeVert, ValidVert, h0]
  by_cases hgb : x < globalBackbone d
  · simp only [decodeVert, h0, hgb, ↓reduceIte]
    have hdiv : (x - 1) / d < 2 := by
      unfold globalBackbone at hgb; exact Nat.div_lt_of_lt_mul (by omega)
    have hmod : (x - 1) % d < d := Nat.mod_lt _ (by omega)
    refine ⟨⟨hdiv, hmod⟩, ?_⟩
    simp only [encodeVert, spine_succ]
    have := Nat.div_add_mod (x - 1) d
    rw [mul_comm] at this; omega
  by_cases hgc : x < globalCount d
  · simp only [decodeVert, h0, hgb, hgc, ↓reduceIte]
    let off := x - globalBackbone d
    let idx := off / auxBlock d
    let rem := off % auxBlock d
    have hidx : idx < 2 * d := by
      unfold globalCount at hgc; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hrem : rem < auxBlock d := Nat.mod_lt _ hab
    have hs : idx / d < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hj : idx % d < d := Nat.mod_lt _ (by omega)
    have hb : rem / auxLen d < 2 := by
      unfold auxBlock at hrem; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hm : rem % auxLen d < auxLen d := Nat.mod_lt _ hal
    refine ⟨⟨hs, hj, hb, hm⟩, ?_⟩
    simp only [encodeVert, auxG]
    have h1 : idx / d * d + idx % d = idx := by rw [mul_comm]; exact Nat.div_add_mod idx d
    have h2 : rem / auxLen d * auxLen d + rem % auxLen d = rem := by
      rw [mul_comm]; exact Nat.div_add_mod rem (auxLen d)
    have h3 : idx * auxBlock d + rem = off := by
      rw [mul_comm]; exact Nat.div_add_mod off (auxBlock d)
    rw [h1, Nat.add_assoc, h2]; omega
  by_cases hgv : x < globalCount d + n * varStride d
  · simp only [decodeVert, h0, hgb, hgc, hgv, ↓reduceIte, decodeVar]
    have hv : (x - globalCount d) / varStride d < n :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hr : (x - globalCount d) % varStride d < varStride d := Nat.mod_lt _ hvs
    have h1 : (x - globalCount d) / varStride d * varStride d +
        (x - globalCount d) % varStride d = x - globalCount d := by
      rw [mul_comm]; exact Nat.div_add_mod (x - globalCount d) (varStride d)
    by_cases hq : (x - globalCount d) % varStride d = 3 * varColStride d
    · simp only [hq, ↓reduceIte, ValidVert, encodeVert, qV, varBase]
      exact ⟨hv, by omega⟩
    · have hvs_eq : varStride d = 3 * varColStride d + 1 := rfl
      have hr3 : (x - globalCount d) % varStride d < 3 * varColStride d := by omega
      have hcol : (x - globalCount d) % varStride d / varColStride d < 3 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have hrem : (x - globalCount d) % varStride d % varColStride d < varColStride d :=
        Nat.mod_lt _ (by omega)
      have h2 : (x - globalCount d) % varStride d / varColStride d * varColStride d +
          (x - globalCount d) % varStride d % varColStride d =
          (x - globalCount d) % varStride d := by
        rw [mul_comm]; exact Nat.div_add_mod _ (varColStride d)
      simp only [hq, ↓reduceIte]
      by_cases hrem0 : (x - globalCount d) % varStride d % varColStride d = 0
      · simp only [hrem0, ↓reduceIte, ValidVert, encodeVert, pV, colBase, varBase]
        exact ⟨⟨hv, hcol⟩, by omega⟩
      by_cases hrem1 : (x - globalCount d) % varStride d % varColStride d = 1
      · split_ifs
        simp only [ValidVert, encodeVert, nV, colBase, varBase]
        rw [hrem1] at h2
        exact ⟨⟨hv, hcol⟩, by omega⟩
      · simp only [hrem0, hrem1, ↓reduceIte, ValidVert, encodeVert, auxV, colBase, varBase]
        have hcs_eq : varColStride d = 2 + 2 * auxLen d := rfl
        have hb : ((x - globalCount d) % varStride d % varColStride d - 2) / auxLen d < 2 := by
          exact Nat.div_lt_of_lt_mul (by omega)
        have hm : ((x - globalCount d) % varStride d % varColStride d - 2) % auxLen d <
            auxLen d := Nat.mod_lt _ hal
        have h3 : ((x - globalCount d) % varStride d % varColStride d - 2) / auxLen d * auxLen d +
            ((x - globalCount d) % varStride d % varColStride d - 2) % auxLen d =
            (x - globalCount d) % varStride d % varColStride d - 2 := by
          rw [mul_comm]; exact Nat.div_add_mod _ (auxLen d)
        exact ⟨⟨hv, hcol, hb, hm⟩, by omega⟩
  · simp only [decodeVert, h0, hgb, hgc, hgv, ↓reduceIte]
    let off := x - (globalCount d + n * varStride d)
    have hk : off / 3 < m := by
      unfold numVerts at hx; exact Nat.div_lt_of_lt_mul (by omega)
    have hcol : off % 3 < 3 := Nat.mod_lt _ (by omega)
    refine ⟨⟨hk, hcol⟩, ?_⟩
    simp only [encodeVert, wE]
    have h1 : off / 3 * 3 + off % 3 = off := by rw [mul_comm]; exact Nat.div_add_mod off 3
    omega

private theorem decodeVert_encodeVert {d n m : ℕ} (hd : 2 ≤ d) {u : Vert}
    (hu : ValidVert d n m u) : decodeVert d n (encodeVert d n u) = u := by
  have hal : 0 < auxLen d := by unfold auxLen; omega
  have hab : 0 < auxBlock d := by unfold auxBlock auxLen; omega
  have hcs : 2 < varColStride d := by unfold varColStride auxBlock auxLen; omega
  have hvs : 0 < varStride d := by unfold varStride; omega
  have hvar_dec {x : ℕ} (h1 : globalCount d ≤ x) (h2 : x < globalCount d + n * varStride d) :
      decodeVert d n x = decodeVar d (x - globalCount d) := by
    have h0 : x ≠ 0 := by unfold globalCount globalBackbone at h1; omega
    have hgb : ¬ x < globalBackbone d := by unfold globalCount at h1; omega
    have hgc : ¬ x < globalCount d := by omega
    simp only [decodeVert, h0, hgb, hgc, h2, ↓reduceIte]
  cases u with
  | root => simp [encodeVert, decodeVert]
  | spine s j =>
    obtain ⟨hs, hj⟩ := hu
    have hlt : spine d s (j + 1) < globalBackbone d := spine_succ_lt_backbone hs hj
    have h0 : spine d s (j + 1) ≠ 0 := by rw [spine_succ]; omega
    simp only [encodeVert, decodeVert, h0, hlt, ↓reduceIte]
    have hsub : spine d s (j + 1) - 1 = s * d + j := by rw [spine_succ]; omega
    obtain ⟨h1, h2⟩ := mul_add_div_mod (q := s) hj
    rw [hsub, h1, h2]
  | auxG s j b r =>
    obtain ⟨hs, hj, hb, hr⟩ := hu
    have hrem : b * auxLen d + r < auxBlock d := by unfold auxBlock auxLen at *; nlinarith
    have hlt : auxG d s j b r < globalCount d := by
      unfold auxG globalCount
      have h1 : (s * d + j) * auxBlock d + auxBlock d ≤ 2 * d * auxBlock d := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by nlinarith)
      omega
    have h0 : auxG d s j b r ≠ 0 := by unfold auxG globalBackbone; omega
    have hgb : ¬ auxG d s j b r < globalBackbone d := by unfold auxG; omega
    simp only [encodeVert, decodeVert, h0, hgb, hlt, ↓reduceIte]
    have hsub : auxG d s j b r - globalBackbone d =
        (s * d + j) * auxBlock d + (b * auxLen d + r) := by unfold auxG; omega
    obtain ⟨h1, h2⟩ := mul_add_div_mod (q := s * d + j) hrem
    obtain ⟨h3, h4⟩ := mul_add_div_mod (q := s) hj
    obtain ⟨h5, h6⟩ := mul_add_div_mod (q := b) hr
    rw [hsub, h1, h2, h3, h4, h5, h6]
  | pV v col =>
    obtain ⟨hv, hcol⟩ := hu
    have hlt : pV d v col < globalCount d + n * varStride d := by
      unfold pV colBase varBase varStride
      have := Nat.mul_le_mul_right (3 * varColStride d + 1) (show v + 1 ≤ n by omega); nlinarith
    have hsub : pV d v col - globalCount d = v * varStride d + col * varColStride d := by
      unfold pV colBase varBase; omega
    obtain ⟨h1, h2⟩ := mul_add_div_mod (q := v)
      (show col * varColStride d < varStride d by unfold varStride; nlinarith)
    obtain ⟨h3, h4⟩ := mul_add_div_mod (q := col) (b := varColStride d) (r := 0) (by omega)
    rw [add_zero] at h3 h4
    change decodeVert d n (pV d v col) = .pV v col
    rw [hvar_dec (by unfold pV colBase varBase; omega) hlt, hsub]
    simp only [decodeVar, h1, h2, show col * varColStride d ≠ 3 * varColStride d by nlinarith,
      ↓reduceIte, h3, h4]
  | nV v col =>
    obtain ⟨hv, hcol⟩ := hu
    have hlt : nV d v col < globalCount d + n * varStride d := by
      unfold nV colBase varBase varStride
      have := Nat.mul_le_mul_right (3 * varColStride d + 1) (show v + 1 ≤ n by omega); nlinarith
    have hsub : nV d v col - globalCount d = v * varStride d + (col * varColStride d + 1) := by
      unfold nV colBase varBase; omega
    obtain ⟨h1, h2⟩ := mul_add_div_mod (q := v)
      (show col * varColStride d + 1 < varStride d by unfold varStride; nlinarith)
    obtain ⟨h3, h4⟩ := mul_add_div_mod (q := col) (b := varColStride d) (r := 1) (by omega)
    change decodeVert d n (nV d v col) = .nV v col
    rw [hvar_dec (by unfold nV colBase varBase; omega) hlt, hsub]
    simp only [decodeVar, h1, h2, show col * varColStride d + 1 ≠ 3 * varColStride d by nlinarith,
      ↓reduceIte, h3, h4, one_ne_zero]
  | auxV v col b r =>
    obtain ⟨hv, hcol, hb, hr⟩ := hu
    have hrem2 : 2 + b * auxLen d + r < varColStride d := by
      unfold varColStride auxBlock auxLen at *; nlinarith
    have hr_lt : col * varColStride d + (2 + b * auxLen d + r) < varStride d := by
      unfold varStride; nlinarith
    have hlt : auxV d v col b r < globalCount d + n * varStride d := by
      unfold auxV colBase varBase
      have := Nat.mul_le_mul_right (varStride d) (show v + 1 ≤ n by omega); nlinarith
    have hsub : auxV d v col b r - globalCount d =
        v * varStride d + (col * varColStride d + (2 + b * auxLen d + r)) := by
      unfold auxV colBase varBase; omega
    obtain ⟨h1, h2⟩ := mul_add_div_mod (q := v) hr_lt
    obtain ⟨h3, h4⟩ := mul_add_div_mod (q := col) hrem2
    obtain ⟨h5, h6⟩ := mul_add_div_mod (q := b) hr
    have hsub2 : 2 + b * auxLen d + r - 2 = b * auxLen d + r := by omega
    change decodeVert d n (auxV d v col b r) = .auxV v col b r
    rw [hvar_dec (by unfold auxV colBase varBase; omega) hlt, hsub]
    simp only [decodeVar, h1, h2,
      show col * varColStride d + (2 + b * auxLen d + r) ≠ 3 * varColStride d by nlinarith,
      ↓reduceIte, h3, h4, hsub2, h5, h6,
      show 2 + b * auxLen d + r ≠ 0 by omega, show 2 + b * auxLen d + r ≠ 1 by omega]
  | qV v =>
    simp only [ValidVert] at hu
    have hlt : qV d v < globalCount d + n * varStride d := by
      unfold qV varBase varStride
      have := Nat.mul_le_mul_right (3 * varColStride d + 1) (show v + 1 ≤ n by omega); nlinarith
    have hsub : qV d v - globalCount d = v * varStride d + 3 * varColStride d := by
      unfold qV varBase; omega
    obtain ⟨h1, h2⟩ := mul_add_div_mod (q := v) (b := varStride d) (r := 3 * varColStride d)
      (by unfold varStride; omega)
    change decodeVert d n (qV d v) = .qV v
    rw [hvar_dec (by unfold qV varBase; omega) hlt, hsub]
    simp only [decodeVar, h1, h2, ↓reduceIte]
  | wE k col =>
    obtain ⟨hk, hcol⟩ := hu
    have hge : globalCount d + n * varStride d ≤ wE d n k col := by unfold wE; omega
    have h0 : wE d n k col ≠ 0 := by unfold globalCount globalBackbone at hge; omega
    have hgb : ¬ wE d n k col < globalBackbone d := by unfold globalCount at hge; omega
    simp only [encodeVert, decodeVert, h0, hgb, show ¬ wE d n k col < globalCount d by omega,
      show ¬ wE d n k col < globalCount d + n * varStride d by omega, ↓reduceIte]
    have hsub : wE d n k col - (globalCount d + n * varStride d) = k * 3 + col := by
      unfold wE; omega
    obtain ⟨h1, h2⟩ := mul_add_div_mod (q := k) hcol
    rw [hsub, h1, h2]

private theorem encodeVert_inj {d n m : ℕ} (hd : 2 ≤ d) {u₁ u₂ : Vert}
    (h1 : ValidVert d n m u₁) (h2 : ValidVert d n m u₂)
    (heq : encodeVert d n u₁ = encodeVert d n u₂) : u₁ = u₂ := by
  have := congrArg (decodeVert d n) heq
  rwa [decodeVert_encodeVert hd h1, decodeVert_encodeVert hd h2] at this

private theorem mem_allEdges_of_global {d n : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (h : e ∈ globalEdges d) : e ∈ allEdges d n es := by simp [allEdges, h]

private theorem mem_allEdges_of_var {d n v : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hv : v < n) (h : e ∈ varEdges d v) : e ∈ allEdges d n es := by
  simp only [allEdges, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨v, hv, h⟩)

private theorem mem_allEdges_of_clause {d n k : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hk : k < es.length) (h : e ∈ clauseEdges d n k (es.getD k (0, 0))) : e ∈ allEdges d n es := by
  simp only [allEdges, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inr ⟨k, hk, h⟩

private theorem mem_pathAuxEdges_first (d u v start : ℕ) :
    (u, start) ∈ pathAuxEdges d u v start := by simp [pathAuxEdges]

private theorem mem_pathAuxEdges_step {d u v start m : ℕ} (hm : m < d) :
    (start + m, start + m + 1) ∈ pathAuxEdges d u v start := by
  simp only [pathAuxEdges, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_range]; exact Or.inr (Or.inl ⟨m, hm, rfl⟩)

private theorem mem_pathAuxEdges_last (d u v start : ℕ) :
    (v, start + d) ∈ pathAuxEdges d u v start := by simp [pathAuxEdges]

private theorem mem_forcedEdges_main (d u v base : ℕ) :
    (u, v) ∈ forcedEdges d u v base := by simp [forcedEdges]

private theorem mem_forcedEdges_aux {d u v base b : ℕ} {e : ℕ × ℕ} (hb : b < 2)
    (he : e ∈ pathAuxEdges d u v (base + b * auxLen d)) : e ∈ forcedEdges d u v base := by
  simp only [forcedEdges, List.mem_cons, List.mem_append]
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · exact Or.inr (Or.inl (by simpa using he))
  · exact Or.inr (Or.inr (by simpa using he))

private theorem mem_globalEdges_of_forced {d s j : ℕ} {e : ℕ × ℕ} (hs : s < 2) (hj : j < d)
    (he : e ∈ forcedEdges d (spine d s j) (spine d s (j + 1))
      (globalBackbone d + (s * d + j) * auxBlock d)) : e ∈ globalEdges d := by
  simp only [globalEdges, List.mem_append, globalSideEdges, List.mem_flatMap, List.mem_range]
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
  · exact Or.inl ⟨j, hj, he⟩
  · exact Or.inr ⟨j, hj, he⟩

private theorem mem_varEdges_of_col {d v c : ℕ} {e : ℕ × ℕ} (hc : c < 3)
    (he : e ∈ varColorEdges d v c) : e ∈ varEdges d v := by
  simp only [varEdges, List.mem_append]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> simp [he]

private theorem mem_clauseEdges_of_col {d n k c : ℕ} {e p : ℕ × ℕ} (hc : c < 3)
    (hp : p ∈ clauseColorEdges d n k c e) : p ∈ clauseEdges d n k e := by
  simp only [clauseEdges, List.mem_append]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> simp [hp]

private def vParent (d : ℕ) (es : List (ℕ × ℕ)) (c : ℕ → Fin 3) : Vert → Vert
  | .root => .root
  | .spine _ 0 => .root
  | .spine s (j + 1) => .spine s j
  | .auxG s j b m => if m < d then .auxG s j b (m + 1) else .spine s j
  | .pV v col => if (c v).val = col then .root else .nV v col
  | .nV v col => if (c v).val = col then .pV v col else .root
  | .auxV v col b m => if m < d then .auxV v col b (m + 1) else .nV v col
  | .qV v => .pV v (c v).val
  | .wE k col =>
    if (c (es.getD k (0, 0)).1).val ≠ col then .nV (es.getD k (0, 0)).1 col
    else .nV (es.getD k (0, 0)).2 col

private def vDepth (d : ℕ) (c : ℕ → Fin 3) : Vert → ℕ
  | .root => 0
  | .spine _ j => j + 1
  | .auxG _ j _ m => (j + 1) + (auxLen d - m)
  | .pV v col => if (c v).val = col then 1 else 2
  | .nV v col => if (c v).val = col then 2 else 1
  | .auxV v col _ m => (if (c v).val = col then 2 else 1) + (auxLen d - m)
  | .qV _ => 2
  | .wE _ _ => 2

private theorem vParent_step {d n : ℕ} {es : List (ℕ × ℕ)} {c : ℕ → Fin 3}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hc : ColProper c es)
    {u : Vert} (hu : ValidVert d n es.length u) (hroot : u ≠ .root) :
    ValidVert d n es.length (vParent d es c u) ∧
      ((encodeVert d n (vParent d es c u), encodeVert d n u) ∈ allEdges d n es ∨
        (encodeVert d n u, encodeVert d n (vParent d es c u)) ∈ allEdges d n es) ∧
      vDepth d c (vParent d es c u) + 1 = vDepth d c u := by
  cases u with
  | root => exact (hroot rfl).elim
  | spine s j =>
    obtain ⟨hs, hj⟩ := hu
    cases j with
    | zero =>
      refine ⟨trivial, Or.inl ?_, rfl⟩
      exact mem_allEdges_of_global (mem_globalEdges_of_forced hs hj
        (mem_forcedEdges_main d _ _ _))
    | succ j =>
      refine ⟨⟨hs, by omega⟩, Or.inl ?_, by simp [vParent, vDepth]⟩
      exact mem_allEdges_of_global (mem_globalEdges_of_forced hs hj
        (mem_forcedEdges_main d _ _ _))
  | auxG s j b m =>
    obtain ⟨hs, hj, hb, hm⟩ := hu
    by_cases hmd : m < d
    · simp only [vParent, hmd, ↓reduceIte]
      refine ⟨⟨hs, hj, hb, by unfold auxLen at *; omega⟩, Or.inr ?_, ?_⟩
      · simp only [encodeVert, auxG]
        refine mem_allEdges_of_global (mem_globalEdges_of_forced hs hj
          (mem_forcedEdges_aux hb ?_))
        simpa [Nat.add_assoc] using mem_pathAuxEdges_step (d := d)
          (u := spine d s j) (v := spine d s (j + 1))
          (start := globalBackbone d + (s * d + j) * auxBlock d + b * auxLen d) hmd
      · simp only [vDepth]; unfold auxLen at *; omega
    · have hmeq : m = d := by unfold auxLen at hm; omega
      simp only [vParent, hmd, ↓reduceIte]
      refine ⟨⟨hs, hj⟩, Or.inl ?_, ?_⟩
      · simp only [encodeVert, auxG, hmeq]
        exact mem_allEdges_of_global (mem_globalEdges_of_forced hs hj
          (mem_forcedEdges_aux hb (mem_pathAuxEdges_last d _ _ _)))
      · simp only [vDepth, hmeq]; unfold auxLen; omega
  | pV v col =>
    obtain ⟨hv, hcol⟩ := hu
    by_cases heq : (c v).val = col <;> simp only [vParent, heq, ↓reduceIte]
    · exact ⟨trivial, Or.inl (by
        simp only [encodeVert]
        exact mem_allEdges_of_var hv (mem_varEdges_of_col hcol (by simp [varColorEdges]))),
        by simp [vDepth, heq]⟩
    · refine ⟨⟨hv, hcol⟩, Or.inr ?_, by simp [vDepth, heq]⟩
      simp only [encodeVert]
      refine mem_allEdges_of_var hv (mem_varEdges_of_col hcol ?_)
      simp only [varColorEdges, List.mem_append]; exact Or.inr (mem_forcedEdges_main d _ _ _)
  | nV v col =>
    obtain ⟨hv, hcol⟩ := hu
    by_cases heq : (c v).val = col <;> simp only [vParent, heq, ↓reduceIte]
    · refine ⟨⟨hv, hcol⟩, Or.inl ?_, by simp [vDepth, heq]⟩
      simp only [encodeVert]
      refine mem_allEdges_of_var hv (mem_varEdges_of_col hcol ?_)
      simp only [varColorEdges, List.mem_append]; exact Or.inr (mem_forcedEdges_main d _ _ _)
    · exact ⟨trivial, Or.inl (by
        simp only [encodeVert]
        exact mem_allEdges_of_var hv (mem_varEdges_of_col hcol (by simp [varColorEdges]))),
        by simp [vDepth, heq]⟩
  | auxV v col b m =>
    obtain ⟨hv, hcol, hb, hm⟩ := hu
    by_cases hmd : m < d <;> simp only [vParent, hmd, ↓reduceIte]
    · refine ⟨⟨hv, hcol, hb, by unfold auxLen at *; omega⟩, Or.inr ?_,
        by simp only [vDepth]; unfold auxLen at *; omega⟩
      simp only [encodeVert, auxV]
      refine mem_allEdges_of_var hv (mem_varEdges_of_col hcol ?_)
      simp only [varColorEdges, List.mem_append]
      exact Or.inr (mem_forcedEdges_aux hb (by
        simpa [Nat.add_assoc] using mem_pathAuxEdges_step (d := d)
          (u := pV d v col) (v := nV d v col) (start := colBase d v col + 2 + b * auxLen d) hmd))
    · have hmeq : m = d := by unfold auxLen at hm; omega
      refine ⟨⟨hv, hcol⟩, Or.inl ?_, by simp only [vDepth, hmeq]; unfold auxLen; omega⟩
      simp only [encodeVert, auxV, hmeq]
      refine mem_allEdges_of_var hv (mem_varEdges_of_col hcol ?_)
      simp only [varColorEdges, List.mem_append]
      exact Or.inr (mem_forcedEdges_aux hb (mem_pathAuxEdges_last d _ _ _))
  | qV v =>
    simp only [ValidVert] at hu
    refine ⟨⟨hu, (c v).isLt⟩, Or.inl ?_, by simp [vParent, vDepth]⟩
    simp only [vParent, encodeVert]
    refine mem_allEdges_of_var hu ?_
    simp only [varEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    right; have hcv := (c v).isLt
    rcases (by omega : (c v).val = 0 ∨ (c v).val = 1 ∨ (c v).val = 2) with h | h | h <;> simp [h]
  | wE k col =>
    obtain ⟨hk, hcol⟩ := hu
    have hmem : es.getD k (0, 0) ∈ es := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    obtain ⟨he1, he2, -⟩ := hes _ hmem
    by_cases hne1 : (c (es.getD k (0, 0)).1).val ≠ col
    · simp only [vParent]; split_ifs
      exact ⟨⟨he1, hcol⟩, Or.inl (by
        simp only [encodeVert]
        exact mem_allEdges_of_clause hk (mem_clauseEdges_of_col hcol (by simp [clauseColorEdges]))),
        by simp only [vDepth]; split <;> omega⟩
    · have hne2 : (c (es.getD k (0, 0)).2).val ≠ col := by
        have hce := hc _ hmem; intro h2; exact hce (Fin.ext (by omega))
      simp only [vParent]; split_ifs
      exact ⟨⟨he2, hcol⟩, Or.inl (by
        simp only [encodeVert]
        exact mem_allEdges_of_clause hk (mem_clauseEdges_of_col hcol (by simp [clauseColorEdges]))),
        by simp only [vDepth]; split <;> omega⟩

private theorem feasible_of_colProper {d n : ℕ} {es : List (ℕ × ℕ)} (hd : 2 ≤ d)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {c : ℕ → Fin 3} (hc : ColProper c es) :
    TreeTSpannerFeasible (d + 2) (buildInstance d n es) := by
  let N := numVerts d n es.length
  have hNpos : 0 < N := by unfold N numVerts globalCount globalBackbone; omega
  let toFin : ∀ u : Vert, ValidVert d n es.length u → Fin N :=
    fun u hu => ⟨encodeVert d n u, encodeVert_lt hd hu⟩
  let rootF : Fin N := toFin .root trivial
  let parentF : Fin N → Fin N := fun x =>
    if hx : decodeVert d n x.val = .root then rootF
    else
      let hu := (decodeVert_spec hd x.isLt).1
      toFin (vParent d es c (decodeVert d n x.val)) (vParent_step hes hc hu hx).1
  let depthF : Fin N → ℕ := fun x => vDepth d c (decodeVert d n x.val)
  let T : SimpleGraph (Fin N) := SimpleGraph.fromRel fun x y => x ≠ rootF ∧ parentF x = y
  have hdec_root : ∀ x : Fin N, decodeVert d n x.val = .root ↔ x = rootF := by
    intro x
    constructor
    · intro h
      have he := (decodeVert_spec hd x.isLt).2
      rw [h] at he; exact Fin.ext he.symm
    · intro h; rw [h]; exact decodeVert_encodeVert hd (m := es.length) (u := .root) trivial
  have hstep : ∀ x : Fin N, x ≠ rootF →
      T.Adj x (parentF x) ∧ depthF (parentF x) + 1 = depthF x := by
    intro x hxr
    have hnr : decodeVert d n x.val ≠ .root := fun h => hxr ((hdec_root x).mp h)
    have hu := (decodeVert_spec hd x.isLt).1
    have hs := vParent_step hes hc hu hnr
    have hpx : parentF x = toFin (vParent d es c (decodeVert d n x.val)) hs.1 := by
      simp [parentF, hnr]
    have hdep : depthF (parentF x) + 1 = depthF x := by
      simp only [depthF, hpx, toFin]
      rw [decodeVert_encodeVert hd hs.1]
      exact hs.2.2
    refine ⟨?_, hdep⟩
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h => by rw [← h] at hdep; omega, Or.inl ⟨hxr, rfl⟩⟩
  have htree : T.IsTree := by
    have : Nonempty (Fin N) := ⟨rootF⟩
    exact isTree_of_parent rootF parentF depthF (fun x hx => by have := (hstep x hx).2; omega)
  have hle : T ≤ Graph (buildInstance d n es) := by
    intro x y hxy
    rw [SimpleGraph.fromRel_adj] at hxy
    change (edgeGraph N (allEdges d n es)).Adj x y
    rw [edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨hxy.1, ?_⟩
    rcases hxy.2 with ⟨hxr, rfl⟩ | ⟨hyr, rfl⟩
    · have hnr : decodeVert d n x.val ≠ .root := fun h => hxr ((hdec_root x).mp h)
      have hspec := decodeVert_spec hd x.isLt
      have hs := vParent_step hes hc hspec.1 hnr
      have hpx : (parentF x).val = encodeVert d n (vParent d es c (decodeVert d n x.val)) := by
        simp [parentF, hnr, toFin]
      simpa only [hpx, hspec.2] using hs.2.1.symm
    · have hnr : decodeVert d n y.val ≠ .root := fun h => hyr ((hdec_root y).mp h)
      have hspec := decodeVert_spec hd y.isLt
      have hs := vParent_step hes hc hspec.1 hnr
      have hpy : (parentF y).val = encodeVert d n (vParent d es c (decodeVert d n y.val)) := by
        simp [parentF, hnr, toFin]
      simpa only [hpy, hspec.2] using hs.2.1
  have hdepth_edist : ∀ x : Fin N, T.edist rootF x ≤ depthF x :=
    edist_le_depth_of_parent rootF parentF depthF T hstep
  have hT_vParent : ∀ {u : Vert} (hu : ValidVert d n es.length u) (hnr : u ≠ .root),
      T.Adj (toFin u hu) (toFin (vParent d es c u) (vParent_step hes hc hu hnr).1) := by
    intro u hu hnr
    have hxf : toFin u hu ≠ rootF := by
      intro h
      exact hnr (by have := (hdec_root _).mpr h; rwa [decodeVert_encodeVert hd hu] at this)
    have h1 := (hstep (toFin u hu) hxf).1
    have h2 : parentF (toFin u hu) =
        toFin (vParent d es c u) (vParent_step hes hc hu hnr).1 := by
      ext
      simp only [parentF, toFin, decodeVert_encodeVert hd hu, hnr, dite_false]
    rwa [h2] at h1
  have hpair_v : ∀ {u₁ u₂ : Vert} (h1 : ValidVert d n es.length u₁)
      (h2 : ValidVert d n es.length u₂),
      vDepth d c u₁ + vDepth d c u₂ ≤ d + 2 →
      T.edist (toFin u₁ h1) (toFin u₂ h2) ≤ (d + 2 : ℕ) := by
    intro u₁ u₂ h1 h2 hsum
    have hd1 : depthF (toFin u₁ h1) = vDepth d c u₁ := by
      simp [depthF, toFin, decodeVert_encodeVert hd h1]
    have hd2 : depthF (toFin u₂ h2) = vDepth d c u₂ := by
      simp [depthF, toFin, decodeVert_encodeVert hd h2]
    calc T.edist (toFin u₁ h1) (toFin u₂ h2)
        ≤ T.edist (toFin u₁ h1) rootF + T.edist rootF (toFin u₂ h2) := SimpleGraph.edist_triangle
      _ = T.edist rootF (toFin u₁ h1) + T.edist rootF (toFin u₂ h2) := by
        rw [SimpleGraph.edist_comm]
      _ ≤ (vDepth d c u₁ : ℕ∞) + (vDepth d c u₂ : ℕ∞) := by
        rw [← hd1, ← hd2]; exact add_le_add (hdepth_edist _) (hdepth_edist _)
      _ = ((vDepth d c u₁ + vDepth d c u₂ : ℕ) : ℕ∞) := by norm_cast
      _ ≤ ((d + 2 : ℕ) : ℕ∞) := by exact_mod_cast hsum
  have hT_edge : ∀ {u₁ u₂ : Vert} (h1 : ValidVert d n es.length u₁)
      (h2 : ValidVert d n es.length u₂),
      (u₁ ≠ .root ∧ vParent d es c u₁ = u₂) ∨ (u₂ ≠ .root ∧ vParent d es c u₂ = u₁) →
      T.Adj (toFin u₁ h1) (toFin u₂ h2) := by
    intro u₁ u₂ h1 h2 h
    rcases h with ⟨hnr, rfl⟩ | ⟨hnr, rfl⟩
    · exact hT_vParent h1 hnr
    · exact (hT_vParent h2 hnr).symm
  have hfin_edist : ∀ {a b : ℕ} {u₁ u₂ : Vert} (h1 : ValidVert d n es.length u₁)
      (h2 : ValidVert d n es.length u₂) (ha : a < N) (hb : b < N),
      encodeVert d n u₁ = a → encodeVert d n u₂ = b →
      T.edist (toFin u₁ h1) (toFin u₂ h2) ≤ (d + 2 : ℕ) →
      T.edist ⟨a, ha⟩ ⟨b, hb⟩ ≤ (d + 2 : ℕ) := by
    intro a b u₁ u₂ h1 h2 ha hb e1 e2 hle'
    have hfa : toFin u₁ h1 = ⟨a, ha⟩ := Fin.ext e1
    have hfb : toFin u₂ h2 = ⟨b, hb⟩ := Fin.ext e2
    rwa [hfa, hfb] at hle'
  have hz_valid (s : ℕ) (hs : s < 2) : ValidVert d n es.length (.spine s (d - 1)) :=
    ⟨hs, by omega⟩
  have hz_enc (s : ℕ) : encodeVert d n (.spine s (d - 1)) = spine d s d := by
    simp only [encodeVert, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hspan_edge : ∀ e ∈ allEdges d n es, ∀ (ha : e.1 < N) (hb : e.2 < N),
      T.edist ⟨e.1, ha⟩ ⟨e.2, hb⟩ ≤ (d + 2 : ℕ) := by
    intro e he ha hb
    simp only [allEdges, List.mem_append, List.mem_flatMap, List.mem_range] at he
    have hpath_aux {uV vV : Vert} (huV : ValidVert d n es.length uV)
        (hvV : ValidVert d n es.length vV) {uN vN base : ℕ}
        (hu_enc : encodeVert d n uV = uN) (hv_enc : encodeVert d n vV = vN)
        (huvT : T.Adj (toFin uV huV) (toFin vV hvV))
        (mkAux : ℕ → Vert) (hmkV : ∀ m < auxLen d, ValidVert d n es.length (mkAux m))
        (hmkE : ∀ m < auxLen d, encodeVert d n (mkAux m) = base + m)
        (hmkStep : ∀ (m : ℕ) (hm : m < d),
          T.Adj (toFin (mkAux m) (hmkV m (by unfold auxLen; omega)))
            (toFin (mkAux (m + 1)) (hmkV (m + 1) (by unfold auxLen; omega))))
        (hmkEnd : T.Adj (toFin (mkAux d) (hmkV d (by unfold auxLen; omega))) (toFin vV hvV))
        (hp : e ∈ pathAuxEdges d uN vN base) : T.edist ⟨e.1, ha⟩ ⟨e.2, hb⟩ ≤ (d + 2 : ℕ) := by
      simp only [pathAuxEdges, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_range, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | ⟨m, hm, rfl⟩ | rfl
      · let fV : ℕ → Fin N := fun m =>
          if h : m < auxLen d then toFin (mkAux m) (hmkV m h) else rootF
        have hf (m : ℕ) (hm' : m < auxLen d) : fV m = toFin (mkAux m) (hmkV m hm') := by
          simp [fV, hm']
        have hf0 : fV 0 = ⟨base, hb⟩ := by
          ext; rw [hf 0 (by unfold auxLen; omega)]
          exact (hmkE 0 (by unfold auxLen; omega)).trans (add_zero base)
        have hfu : toFin uV huV = ⟨uN, ha⟩ := Fin.ext hu_enc
        rw [← hfu, ← hf0]
        refine edist_aux_chain (toFin uV huV) (toFin vV hvV) fV d huvT
          (by rw [hf d (by unfold auxLen; omega)]; exact hmkEnd)
          (fun m hm' => by
            rw [hf m (by unfold auxLen; omega), hf (m + 1) (by unfold auxLen; omega)]
            exact hmkStep m hm')
      · refine hfin_edist (hmkV m (by unfold auxLen; omega))
          (hmkV (m + 1) (by unfold auxLen; omega)) ha hb
          (hmkE m (by unfold auxLen; omega))
          ((hmkE (m + 1) (by unfold auxLen; omega)).trans (Nat.add_assoc _ _ _).symm) ?_
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hmkStep m hm)]
        exact_mod_cast (by omega : 1 ≤ d + 2)
      · refine hfin_edist hvV (hmkV d (by unfold auxLen; omega)) ha hb hv_enc
          (hmkE d (by unfold auxLen; omega)) ?_
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hmkEnd.symm]
        exact_mod_cast (by omega : 1 ≤ d + 2)
    rcases he with (hg | ⟨v, hv, he⟩) | ⟨k, hk, he⟩
    · -- Global edges
      have hside (s : ℕ) (hs : s < 2) (hgs : e ∈ globalSideEdges d s) :
          T.edist ⟨e.1, ha⟩ ⟨e.2, hb⟩ ≤ (d + 2 : ℕ) := by
        simp only [globalSideEdges, List.mem_flatMap, List.mem_range] at hgs
        obtain ⟨j, hj, hf⟩ := hgs
        let uV : Vert := if j = 0 then .root else .spine s (j - 1)
        have huV : ValidVert d n es.length uV := by
          unfold uV
          by_cases hj0 : j = 0
          · simp [hj0, ValidVert]
          · simp only [hj0, ↓reduceIte, ValidVert]; exact ⟨hs, by omega⟩
        have hu_enc : encodeVert d n uV = spine d s j := by
          unfold uV; cases j <;> simp [encodeVert, spine]
        have hvV : ValidVert d n es.length (.spine s j) := ⟨hs, hj⟩
        have huvT : T.Adj (toFin uV huV) (toFin (.spine s j) hvV) := by
          refine hT_edge huV hvV (Or.inr ⟨Vert.noConfusion, ?_⟩)
          unfold uV; cases j <;> rfl
        have hpath (b : ℕ) (hb2 : b < 2)
            (hp : e ∈ pathAuxEdges d (spine d s j) (spine d s (j + 1))
              (globalBackbone d + (s * d + j) * auxBlock d + b * auxLen d)) :
            T.edist ⟨e.1, ha⟩ ⟨e.2, hb⟩ ≤ (d + 2 : ℕ) :=
          hpath_aux huV hvV hu_enc rfl huvT (fun m => .auxG s j b m)
            (fun _ hm => ⟨hs, hj, hb2, hm⟩) (fun _ _ => rfl)
            (fun m hm => hT_edge (u₁ := .auxG s j b m) (u₂ := .auxG s j b (m + 1))
              ⟨hs, hj, hb2, by unfold auxLen; omega⟩ ⟨hs, hj, hb2, by unfold auxLen; omega⟩
              (Or.inl ⟨Vert.noConfusion, by simp [vParent, hm]⟩))
            (hT_edge (u₁ := .auxG s j b d) ⟨hs, hj, hb2, by unfold auxLen; omega⟩ hvV
              (Or.inl ⟨Vert.noConfusion, by simp [vParent]⟩)) hp
        simp only [forcedEdges, List.mem_cons, List.mem_append] at hf
        rcases hf with rfl | h0 | h1
        · refine hfin_edist huV hvV ha hb hu_enc rfl ?_
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr huvT]; exact_mod_cast (by omega : 1 ≤ d + 2)
        · exact hpath 0 (by omega) (by simpa using h0)
        · exact hpath 1 (by omega) (by simpa using h1)
      simp only [globalEdges, List.mem_append] at hg
      rcases hg with h0 | h1
      · exact hside 0 (by omega) h0
      · exact hside 1 (by omega) h1
    · -- Variable block edges for vertex v
      have hcol_edge (col : ℕ) (hcol : col < 3) (hce : e ∈ varColorEdges d v col) :
          T.edist ⟨e.1, ha⟩ ⟨e.2, hb⟩ ≤ (d + 2 : ℕ) := by
        have hpV : ValidVert d n es.length (.pV v col) := ⟨hv, hcol⟩
        have hnV : ValidVert d n es.length (.nV v col) := ⟨hv, hcol⟩
        have hpnT : T.Adj (toFin (.pV v col) hpV) (toFin (.nV v col) hnV) := by
          by_cases heq : (c v).val = col
          · exact hT_edge hpV hnV (Or.inr ⟨Vert.noConfusion, by simp [vParent, heq]⟩)
          · exact hT_edge hpV hnV (Or.inl ⟨Vert.noConfusion, by simp [vParent, heq]⟩)
        simp only [varColorEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hce
        rcases hce with (rfl | rfl | rfl | rfl | rfl | rfl) | hf
        · exact hfin_edist (u₁ := .root) trivial hpV ha hb rfl rfl
            (hpair_v (u₁ := .root) trivial hpV (by simp only [vDepth]; split <;> omega))
        · exact hfin_edist (hz_valid 0 (by omega)) hpV ha hb (hz_enc 0) rfl
            (hpair_v (hz_valid 0 (by omega)) hpV (by simp only [vDepth]; split <;> omega))
        · exact hfin_edist (hz_valid 1 (by omega)) hpV ha hb (hz_enc 1) rfl
            (hpair_v (hz_valid 1 (by omega)) hpV (by simp only [vDepth]; split <;> omega))
        · exact hfin_edist (u₁ := .root) trivial hnV ha hb rfl rfl
            (hpair_v (u₁ := .root) trivial hnV (by simp only [vDepth]; split <;> omega))
        · exact hfin_edist (hz_valid 0 (by omega)) hnV ha hb (hz_enc 0) rfl
            (hpair_v (hz_valid 0 (by omega)) hnV (by simp only [vDepth]; split <;> omega))
        · exact hfin_edist (hz_valid 1 (by omega)) hnV ha hb (hz_enc 1) rfl
            (hpair_v (hz_valid 1 (by omega)) hnV (by simp only [vDepth]; split <;> omega))
        · have hpath (b : ℕ) (hb2 : b < 2)
              (hp : e ∈ pathAuxEdges d (pV d v col) (nV d v col)
                (colBase d v col + 2 + b * auxLen d)) :
              T.edist ⟨e.1, ha⟩ ⟨e.2, hb⟩ ≤ (d + 2 : ℕ) :=
            hpath_aux hpV hnV rfl rfl hpnT (fun m => .auxV v col b m)
              (fun _ hm => ⟨hv, hcol, hb2, hm⟩) (fun _ _ => rfl)
              (fun m hm => hT_edge (u₁ := .auxV v col b m) (u₂ := .auxV v col b (m + 1))
                ⟨hv, hcol, hb2, by unfold auxLen; omega⟩ ⟨hv, hcol, hb2, by unfold auxLen; omega⟩
                (Or.inl ⟨Vert.noConfusion, by simp [vParent, hm]⟩))
              (hT_edge (u₁ := .auxV v col b d) ⟨hv, hcol, hb2, by unfold auxLen; omega⟩ hnV
                (Or.inl ⟨Vert.noConfusion, by simp [vParent]⟩)) hp
          simp only [forcedEdges, List.mem_cons, List.mem_append] at hf
          rcases hf with rfl | h0 | h1
          · refine hfin_edist hpV hnV ha hb rfl rfl ?_
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hpnT]; exact_mod_cast (by omega : 1 ≤ d + 2)
          · exact hpath 0 (by omega) (by simpa using h0)
          · exact hpath 1 (by omega) (by simpa using h1)
      simp only [varEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ((h0 | h1) | h2) | (rfl | rfl | rfl | rfl | rfl)
      · exact hcol_edge 0 (by omega) h0
      · exact hcol_edge 1 (by omega) h1
      · exact hcol_edge 2 (by omega) h2
      · exact hfin_edist (hz_valid 0 (by omega)) (u₂ := .qV v) hv ha hb (hz_enc 0) rfl
          (hpair_v (hz_valid 0 (by omega)) (u₂ := .qV v) hv (by simp only [vDepth]; omega))
      · exact hfin_edist (hz_valid 1 (by omega)) (u₂ := .qV v) hv ha hb (hz_enc 1) rfl
          (hpair_v (hz_valid 1 (by omega)) (u₂ := .qV v) hv (by simp only [vDepth]; omega))
      · exact hfin_edist (u₁ := .pV v 0) ⟨hv, by omega⟩ (u₂ := .qV v) hv ha hb rfl rfl
          (hpair_v (u₁ := .pV v 0) ⟨hv, by omega⟩ (u₂ := .qV v) hv
            (by simp only [vDepth]; split <;> omega))
      · exact hfin_edist (u₁ := .pV v 1) ⟨hv, by omega⟩ (u₂ := .qV v) hv ha hb rfl rfl
          (hpair_v (u₁ := .pV v 1) ⟨hv, by omega⟩ (u₂ := .qV v) hv
            (by simp only [vDepth]; split <;> omega))
      · exact hfin_edist (u₁ := .pV v 2) ⟨hv, by omega⟩ (u₂ := .qV v) hv ha hb rfl rfl
          (hpair_v (u₁ := .pV v 2) ⟨hv, by omega⟩ (u₂ := .qV v) hv
            (by simp only [vDepth]; split <;> omega))
    · -- Clause edges for edge k
      have hmem_e : es.getD k (0, 0) ∈ es := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      obtain ⟨he1, he2, -⟩ := hes _ hmem_e
      have hce (col : ℕ) (hcol : col < 3)
          (h : e ∈ clauseColorEdges d n k col (es.getD k (0, 0))) :
          T.edist ⟨e.1, ha⟩ ⟨e.2, hb⟩ ≤ (d + 2 : ℕ) := by
        simp only [clauseColorEdges, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact hfin_edist (hz_valid 0 (by omega)) (u₂ := .wE k col) ⟨hk, hcol⟩ ha hb (hz_enc 0) rfl
            (hpair_v (hz_valid 0 (by omega)) (u₂ := .wE k col) ⟨hk, hcol⟩
              (by simp only [vDepth]; omega))
        · exact hfin_edist (hz_valid 1 (by omega)) (u₂ := .wE k col) ⟨hk, hcol⟩ ha hb (hz_enc 1) rfl
            (hpair_v (hz_valid 1 (by omega)) (u₂ := .wE k col) ⟨hk, hcol⟩
              (by simp only [vDepth]; omega))
        · exact hfin_edist (u₁ := .nV (es.getD k (0, 0)).1 col) ⟨he1, hcol⟩
            (u₂ := .wE k col) ⟨hk, hcol⟩ ha hb rfl rfl
            (hpair_v (u₁ := .nV (es.getD k (0, 0)).1 col) ⟨he1, hcol⟩
              (u₂ := .wE k col) ⟨hk, hcol⟩ (by simp only [vDepth]; split <;> omega))
        · exact hfin_edist (u₁ := .nV (es.getD k (0, 0)).2 col) ⟨he2, hcol⟩
            (u₂ := .wE k col) ⟨hk, hcol⟩ ha hb rfl rfl
            (hpair_v (u₁ := .nV (es.getD k (0, 0)).2 col) ⟨he2, hcol⟩
              (u₂ := .wE k col) ⟨hk, hcol⟩ (by simp only [vDepth]; split <;> omega))
      simp only [clauseEdges, List.mem_append] at he
      rcases he with (h0 | h1) | h2
      · exact hce 0 (by omega) h0
      · exact hce 1 (by omega) h1
      · exact hce 2 (by omega) h2
  refine ⟨T, hle, htree, edist_le_mul_of_adj_le (by omega) ?_⟩
  intro x y hxy
  have hxy' : x ≠ y ∧ ((x.val, y.val) ∈ allEdges d n es ∨ (y.val, x.val) ∈ allEdges d n es) :=
    (SimpleGraph.fromRel_adj _ x y).mp hxy
  rcases hxy'.2 with h | h
  · exact hspan_edge (x.val, y.val) h x.isLt y.isLt
  · exact (SimpleGraph.edist_comm (G := T)).trans_le (hspan_edge (y.val, x.val) h y.isLt x.isLt)

/-! ### Reverse direction: tree `t`-spanner implies 3-colorability -/

private def vEdge (d : ℕ) (es : List (ℕ × ℕ)) : Vert → Vert → Prop
  | .root, .spine _ j => j = 0
  | .spine s j, .spine s' j' => s = s' ∧ j + 1 = j'
  | .root, .auxG _ j _ m => j = 0 ∧ m = 0
  | .spine s j, .auxG s' j' _ m => s = s' ∧ ((j + 1 = j' ∧ m = 0) ∨ (j = j' ∧ m = d))
  | .auxG s j b m, .auxG s' j' b' m' => s = s' ∧ j = j' ∧ b = b' ∧ m + 1 = m'
  | .root, .pV _ _ => True
  | .spine _ j, .pV _ _ => j = d - 1
  | .root, .nV _ _ => True
  | .spine _ j, .nV _ _ => j = d - 1
  | .pV v col, .nV v' col' => v = v' ∧ col = col'
  | .pV v col, .auxV v' col' _ m => v = v' ∧ col = col' ∧ m = 0
  | .auxV v col b m, .auxV v' col' b' m' => v = v' ∧ col = col' ∧ b = b' ∧ m + 1 = m'
  | .nV v col, .auxV v' col' _ m => v = v' ∧ col = col' ∧ m = d
  | .spine _ j, .qV _ => j = d - 1
  | .pV v _, .qV v' => v = v'
  | .spine _ j, .wE _ _ => j = d - 1
  | .nV v col, .wE k col' =>
      col = col' ∧ (v = (es.getD k (0, 0)).1 ∨ v = (es.getD k (0, 0)).2)
  | _, _ => False

private def vAdj (d : ℕ) (es : List (ℕ × ℕ)) (u w : Vert) : Prop :=
  vEdge d es u w ∨ vEdge d es w u

private theorem vEdge_of_mem_allEdges {d n : ℕ} {es : List (ℕ × ℕ)} (hd : 2 ≤ d)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {u₁ u₂ : Vert} (h1 : ValidVert d n es.length u₁) (h2 : ValidVert d n es.length u₂)
    (h : (encodeVert d n u₁, encodeVert d n u₂) ∈ allEdges d n es) :
    vEdge d es u₁ u₂ := by
  have hit {w₁ w₂ : Vert} (hw1 : ValidVert d n es.length w₁) (hw2 : ValidVert d n es.length w₂)
      (he : (encodeVert d n u₁, encodeVert d n u₂) = (encodeVert d n w₁, encodeVert d n w₂))
      (hv : vEdge d es w₁ w₂) : vEdge d es u₁ u₂ := by
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    rw [encodeVert_inj hd h1 hw1 e1, encodeVert_inj hd h2 hw2 e2]
    exact hv
  have hz_enc (s : ℕ) : spine d s d = encodeVert d n (.spine s (d - 1)) := by
    simp only [encodeVert, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hmem_pa {u v start : ℕ} {p : ℕ × ℕ} (hp : p ∈ pathAuxEdges d u v start) :
      p = (u, start) ∨ (∃ m < d, p = (start + m, start + m + 1)) ∨ p = (v, start + d) := by
    simp only [pathAuxEdges, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_range, List.not_mem_nil, or_false] at hp
    rcases hp with h0 | ⟨m, hm, h1⟩ | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨m, hm, h1.symm⟩)
    · exact Or.inr (Or.inr h2)
  simp only [allEdges, List.mem_append, List.mem_flatMap, List.mem_range] at h
  rcases h with (hg | ⟨v, hv, hve⟩) | ⟨k, hk, hc⟩
  · have hside (s : ℕ) (hs : s < 2)
        (hgs : (encodeVert d n u₁, encodeVert d n u₂) ∈ globalSideEdges d s) :
        vEdge d es u₁ u₂ := by
      simp only [globalSideEdges, List.mem_flatMap, List.mem_range] at hgs
      obtain ⟨j, hj, hf⟩ := hgs
      have hpa (b : ℕ) (hb : b < 2)
          (hp : (encodeVert d n u₁, encodeVert d n u₂) ∈ pathAuxEdges d (spine d s j)
            (spine d s (j + 1)) (globalBackbone d + (s * d + j) * auxBlock d + b * auxLen d)) :
          vEdge d es u₁ u₂ := by
        rcases hmem_pa hp with h0 | ⟨m, hm, h1⟩ | h2
        · cases j with
          | zero =>
            exact hit (w₁ := .root) (w₂ := .auxG s 0 b 0) trivial
              ⟨hs, hj, hb, by unfold auxLen; omega⟩ (by simpa [encodeVert, spine, auxG] using h0)
              ⟨rfl, rfl⟩
          | succ j =>
            exact hit (w₁ := .spine s j) (w₂ := .auxG s (j + 1) b 0) ⟨hs, by omega⟩
              ⟨hs, hj, hb, by unfold auxLen; omega⟩ (by simpa [encodeVert, auxG] using h0)
              ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exact hit (w₁ := .auxG s j b m) (w₂ := .auxG s j b (m + 1))
            ⟨hs, hj, hb, by unfold auxLen; omega⟩ ⟨hs, hj, hb, by unfold auxLen; omega⟩
            (by simpa [encodeVert, auxG, Nat.add_assoc] using h1) ⟨rfl, rfl, rfl, rfl⟩
        · exact hit (w₁ := .spine s j) (w₂ := .auxG s j b d) ⟨hs, hj⟩
            ⟨hs, hj, hb, by unfold auxLen; omega⟩ (by simpa [encodeVert, auxG] using h2)
            ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
      simp only [forcedEdges, List.mem_cons, List.mem_append] at hf
      rcases hf with h0 | h1 | h2
      · cases j with
        | zero =>
          exact hit (w₁ := .root) (w₂ := .spine s 0) trivial ⟨hs, hj⟩
            (by simpa [encodeVert, spine] using h0) rfl
        | succ j =>
          exact hit (w₁ := .spine s j) (w₂ := .spine s (j + 1)) ⟨hs, by omega⟩ ⟨hs, hj⟩
            (by simpa [encodeVert] using h0) ⟨rfl, rfl⟩
      · exact hpa 0 (by omega) (by simpa using h1)
      · exact hpa 1 (by omega) (by simpa using h2)
    simp only [globalEdges, List.mem_append] at hg
    rcases hg with h0 | h1
    · exact hside 0 (by omega) h0
    · exact hside 1 (by omega) h1
  · have hvc (col : ℕ) (hcol : col < 3)
        (hce : (encodeVert d n u₁, encodeVert d n u₂) ∈ varColorEdges d v col) :
        vEdge d es u₁ u₂ := by
      simp only [varColorEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with (h0 | h1 | h2 | h3 | h4 | h5) | hf
      · exact hit (w₁ := .root) (w₂ := .pV v col) trivial ⟨hv, hcol⟩ h0 trivial
      · exact hit (w₁ := .spine 0 (d - 1)) (w₂ := .pV v col) ⟨by omega, by omega⟩ ⟨hv, hcol⟩
          (by rw [z0, hz_enc 0] at h1; exact h1) rfl
      · exact hit (w₁ := .spine 1 (d - 1)) (w₂ := .pV v col) ⟨by omega, by omega⟩ ⟨hv, hcol⟩
          (by rw [z1, hz_enc 1] at h2; exact h2) rfl
      · exact hit (w₁ := .root) (w₂ := .nV v col) trivial ⟨hv, hcol⟩ h3 trivial
      · exact hit (w₁ := .spine 0 (d - 1)) (w₂ := .nV v col) ⟨by omega, by omega⟩ ⟨hv, hcol⟩
          (by rw [z0, hz_enc 0] at h4; exact h4) rfl
      · exact hit (w₁ := .spine 1 (d - 1)) (w₂ := .nV v col) ⟨by omega, by omega⟩ ⟨hv, hcol⟩
          (by rw [z1, hz_enc 1] at h5; exact h5) rfl
      · have hpa (b : ℕ) (hb : b < 2)
            (hp : (encodeVert d n u₁, encodeVert d n u₂) ∈ pathAuxEdges d (pV d v col)
              (nV d v col) (colBase d v col + 2 + b * auxLen d)) : vEdge d es u₁ u₂ := by
          rcases hmem_pa hp with h0 | ⟨m, hm, h1⟩ | h2
          · exact hit (w₁ := .pV v col) (w₂ := .auxV v col b 0) ⟨hv, hcol⟩
              ⟨hv, hcol, hb, by unfold auxLen; omega⟩ (by simpa [encodeVert, auxV] using h0)
              ⟨rfl, rfl, rfl⟩
          · exact hit (w₁ := .auxV v col b m) (w₂ := .auxV v col b (m + 1))
              ⟨hv, hcol, hb, by unfold auxLen; omega⟩ ⟨hv, hcol, hb, by unfold auxLen; omega⟩
              (by simpa [encodeVert, auxV, Nat.add_assoc] using h1) ⟨rfl, rfl, rfl, rfl⟩
          · exact hit (w₁ := .nV v col) (w₂ := .auxV v col b d) ⟨hv, hcol⟩
              ⟨hv, hcol, hb, by unfold auxLen; omega⟩ (by simpa [encodeVert, auxV] using h2)
              ⟨rfl, rfl, rfl⟩
        simp only [forcedEdges, List.mem_cons, List.mem_append] at hf
        rcases hf with h0 | h1 | h2
        · exact hit (w₁ := .pV v col) (w₂ := .nV v col) ⟨hv, hcol⟩ ⟨hv, hcol⟩ h0 ⟨rfl, rfl⟩
        · exact hpa 0 (by omega) (by simpa using h1)
        · exact hpa 1 (by omega) (by simpa using h2)
    simp only [varEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hve
    rcases hve with ((h0 | h1) | h2) | (h3 | h4 | h5 | h6 | h7)
    · exact hvc 0 (by omega) h0
    · exact hvc 1 (by omega) h1
    · exact hvc 2 (by omega) h2
    · exact hit (w₁ := .spine 0 (d - 1)) (w₂ := .qV v) ⟨by omega, by omega⟩ hv
        (by rw [z0, hz_enc 0] at h3; exact h3) rfl
    · exact hit (w₁ := .spine 1 (d - 1)) (w₂ := .qV v) ⟨by omega, by omega⟩ hv
        (by rw [z1, hz_enc 1] at h4; exact h4) rfl
    · exact hit (w₁ := .pV v 0) (w₂ := .qV v) ⟨hv, by omega⟩ hv h5 rfl
    · exact hit (w₁ := .pV v 1) (w₂ := .qV v) ⟨hv, by omega⟩ hv h6 rfl
    · exact hit (w₁ := .pV v 2) (w₂ := .qV v) ⟨hv, by omega⟩ hv h7 rfl
  · have hmem : es.getD k (0, 0) ∈ es := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    obtain ⟨he1, he2, -⟩ := hes _ hmem
    have hcc (col : ℕ) (hcol : col < 3)
        (hce : (encodeVert d n u₁, encodeVert d n u₂) ∈
          clauseColorEdges d n k col (es.getD k (0, 0))) : vEdge d es u₁ u₂ := by
      simp only [clauseColorEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with h0 | h1 | h2 | h3
      · exact hit (w₁ := .spine 0 (d - 1)) (w₂ := .wE k col) ⟨by omega, by omega⟩ ⟨hk, hcol⟩
          (by rw [z0, hz_enc 0] at h0; exact h0) rfl
      · exact hit (w₁ := .spine 1 (d - 1)) (w₂ := .wE k col) ⟨by omega, by omega⟩ ⟨hk, hcol⟩
          (by rw [z1, hz_enc 1] at h1; exact h1) rfl
      · exact hit (w₁ := .nV (es.getD k (0, 0)).1 col) (w₂ := .wE k col) ⟨he1, hcol⟩ ⟨hk, hcol⟩
          h2 ⟨rfl, Or.inl rfl⟩
      · exact hit (w₁ := .nV (es.getD k (0, 0)).2 col) (w₂ := .wE k col) ⟨he2, hcol⟩ ⟨hk, hcol⟩
          h3 ⟨rfl, Or.inr rfl⟩
    simp only [clauseEdges, List.mem_append] at hc
    rcases hc with (h0 | h1) | h2
    · exact hcc 0 (by omega) h0
    · exact hcc 1 (by omega) h1
    · exact hcc 2 (by omega) h2

private def inBranchV (s : ℕ) : Vert → Prop
  | .spine s' _ => s' = s
  | .auxG s' _ _ _ => s' = s
  | _ => False

private theorem vAdj_auxG {d s j b m : ℕ} {es : List (ℕ × ℕ)} {w : Vert}
    (h : vAdj d es (.auxG s j b m) w) :
    (w = .root ∧ j = 0 ∧ m = 0) ∨
      (∃ j', w = .spine s j' ∧ ((j' + 1 = j ∧ m = 0) ∨ (j' = j ∧ m = d))) ∨
      (∃ m', w = .auxG s j b m' ∧ (m + 1 = m' ∨ m' + 1 = m)) := by
  cases w <;> simp only [vAdj, vEdge] at h
  · rcases h with h | ⟨rfl, rfl⟩
    · exact h.elim
    · exact Or.inl ⟨rfl, rfl, rfl⟩
  · rcases h with h | ⟨rfl, h⟩
    · exact h.elim
    · exact Or.inr (Or.inl ⟨_, rfl, h⟩)
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨_, rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl, Or.inr rfl⟩)
  all_goals rcases h with h | h <;> exact h.elim

private theorem vAdj_auxV {d v col b m : ℕ} {es : List (ℕ × ℕ)} {w : Vert}
    (h : vAdj d es (.auxV v col b m) w) :
    (w = .pV v col ∧ m = 0) ∨ (w = .nV v col ∧ m = d) ∨
      (∃ m', w = .auxV v col b m' ∧ (m + 1 = m' ∨ m' + 1 = m)) := by
  cases w <;> simp only [vAdj, vEdge] at h
  · rcases h with h | h <;> exact h.elim
  · rcases h with h | h <;> exact h.elim
  · rcases h with h | h <;> exact h.elim
  · rcases h with h | ⟨rfl, rfl, rfl⟩
    · exact h.elim
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases h with h | ⟨rfl, rfl, rfl⟩
    · exact h.elim
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨_, rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl, Or.inr rfl⟩)
  all_goals rcases h with h | h <;> exact h.elim

private theorem vAdj_branch_exit {d : ℕ} {es : List (ℕ × ℕ)} {a b : Vert}
    (ha : inBranchV 0 a) (hb : ¬ inBranchV 0 b) (h : vAdj d es a b) :
    b = .root ∨ a = .spine 0 (d - 1) := by
  cases a <;> simp only [inBranchV] at ha
  · subst ha
    cases b <;> simp only [vAdj, vEdge, inBranchV] at h hb
    · exact Or.inl rfl
    · exfalso; rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hb h1.symm
      · exact hb h1
    · exfalso; rcases h with ⟨h1, -⟩ | h
      · exact hb h1.symm
      · exact h.elim
    · rcases h with rfl | h; · exact Or.inr rfl
      · exact h.elim
    · rcases h with rfl | h; · exact Or.inr rfl
      · exact h.elim
    · rcases h with h | h <;> exact h.elim
    · rcases h with rfl | h; · exact Or.inr rfl
      · exact h.elim
    · rcases h with rfl | h; · exact Or.inr rfl
      · exact h.elim
  · subst ha
    cases b <;> simp only [vAdj, vEdge, inBranchV] at h hb
    · exact Or.inl rfl
    · exfalso; rcases h with h | ⟨h1, -⟩
      · exact h.elim
      · exact hb h1
    · exfalso; rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hb h1.symm
      · exact hb h1
    all_goals rcases h with h | h <;> exact h.elim

private theorem vAdj_common_pV {d v col : ℕ} {es : List (ℕ × ℕ)} {y : Vert} (hd : 2 ≤ d)
    (h1 : vAdj d es .root y) (h2 : vAdj d es y (.pV v col)) : y = .nV v col := by
  cases y <;> simp only [vAdj, vEdge] at h1 h2
  · rcases h1 with h | h <;> exact h.elim
  · exfalso; rcases h1 with h0 | h0
    · rcases h2 with hdm | h
      · omega
      · exact h.elim
    · exact h0.elim
  · rcases h2 with h | h <;> exact h.elim
  · rcases h2 with h | h <;> exact h.elim
  · rcases h2 with h | ⟨rfl, rfl⟩
    · exact h.elim
    · rfl
  all_goals rcases h1 with h | h <;> exact h.elim

private theorem vAdj_common_qV {d v : ℕ} {es : List (ℕ × ℕ)} {y : Vert} (hd : 2 ≤ d)
    (h1 : vAdj d es .root y) (h2 : vAdj d es y (.qV v)) : ∃ col, y = .pV v col := by
  cases y <;> simp only [vAdj, vEdge] at h1 h2
  · rcases h1 with h | h <;> exact h.elim
  · exfalso; rcases h1 with h0 | h0
    · rcases h2 with hdm | h
      · omega
      · exact h.elim
    · exact h0.elim
  · rcases h2 with h | h <;> exact h.elim
  · rcases h2 with rfl | h
    · exact ⟨_, rfl⟩
    · exact h.elim
  · rcases h2 with h | h <;> exact h.elim
  all_goals rcases h1 with h | h <;> exact h.elim

private theorem vAdj_common_wE {d k col : ℕ} {es : List (ℕ × ℕ)} {y : Vert} (hd : 2 ≤ d)
    (h1 : vAdj d es .root y) (h2 : vAdj d es y (.wE k col)) :
    y = .nV (es.getD k (0, 0)).1 col ∨ y = .nV (es.getD k (0, 0)).2 col := by
  cases y <;> simp only [vAdj, vEdge] at h1 h2
  · rcases h1 with h | h <;> exact h.elim
  · exfalso; rcases h1 with h0 | h0
    · rcases h2 with hdm | h
      · omega
      · exact h.elim
    · exact h0.elim
  · rcases h2 with h | h <;> exact h.elim
  · rcases h2 with h | h <;> exact h.elim
  · rcases h2 with ⟨rfl, rfl | rfl⟩ | h
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact h.elim
  all_goals rcases h1 with h | h <;> exact h.elim

private theorem colProper_of_feasible {d n : ℕ} {es : List (ℕ × ℕ)} (hd : 2 ≤ d)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hfeas : TreeTSpannerFeasible (d + 2) (buildInstance d n es)) :
    ∃ c : ℕ → Fin 3, ColProper c es := by
  classical
  let N := (buildInstance d n es).1
  let G := Graph (buildInstance d n es)
  obtain ⟨T, hle, hT, hstretch⟩ := hfeas
  have hspan : ∀ u v : Fin (buildInstance d n es).1, G.Adj u v → T.edist u v ≤ (d + 2 : ℕ) := by
    intro u v huv
    have h := hstretch u v
    rwa [SimpleGraph.edist_eq_one_iff_adj.mpr huv, mul_one] at h
  have hG_of_mem : ∀ {x y : Fin (buildInstance d n es).1},
      (x.val, y.val) ∈ allEdges d n es → G.Adj x y := by
    intro x y h
    change (edgeGraph (buildInstance d n es).1 (allEdges d n es)).Adj x y
    rw [edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun he => by have := (allEdges_lt hd hes h).1; rw [he] at this; omega, Or.inl h⟩
  have hAdj_to_vAdj : ∀ {x y : Fin (buildInstance d n es).1}, G.Adj x y →
      vAdj d es (decodeVert d n x.val) (decodeVert d n y.val) := by
    intro x y h
    have hxy : x ≠ y ∧ ((x.val, y.val) ∈ allEdges d n es ∨ (y.val, x.val) ∈ allEdges d n es) :=
      (SimpleGraph.fromRel_adj _ x y).mp h
    have hx := decodeVert_spec hd x.isLt
    have hy := decodeVert_spec hd y.isLt
    rcases hxy.2 with h1 | h2
    · exact Or.inl (vEdge_of_mem_allEdges hd hes hx.1 hy.1 (by rwa [hx.2, hy.2]))
    · exact Or.inr (vEdge_of_mem_allEdges hd hes hy.1 hx.1 (by rwa [hx.2, hy.2]))
  let toFin : ∀ u : Vert, ValidVert d n es.length u → Fin (buildInstance d n es).1 :=
    fun u hu => ⟨encodeVert d n u, encodeVert_lt hd hu⟩
  have hdec_toFin : ∀ {u : Vert} (hu : ValidVert d n es.length u),
      decodeVert d n (toFin u hu).val = u := fun hu => decodeVert_encodeVert hd hu
  have hAdj_finL : ∀ {u : Vert} (hu : ValidVert d n es.length u) {y : Fin N},
      G.Adj (toFin u hu) y → vAdj d es u (decodeVert d n y.val) := by
    intro u hu y h
    have hv := hAdj_to_vAdj h
    rwa [hdec_toFin hu] at hv
  have hAdj_finR : ∀ {x : Fin N} {u : Vert} (hu : ValidVert d n es.length u),
      G.Adj x (toFin u hu) → vAdj d es (decodeVert d n x.val) u := by
    intro x u hu h
    have hv := hAdj_to_vAdj h
    rwa [hdec_toFin hu] at hv
  have hAdj_fin2 : ∀ {u₁ u₂ : Vert} (h1 : ValidVert d n es.length u₁)
      (h2 : ValidVert d n es.length u₂), G.Adj (toFin u₁ h1) (toFin u₂ h2) → vAdj d es u₁ u₂ := by
    intro u₁ u₂ h1 h2 h
    have hv := hAdj_finL h1 h
    rwa [hdec_toFin h2] at hv
  have hfin_of_dec : ∀ {x : Fin (buildInstance d n es).1} {u : Vert}
      (_ : decodeVert d n x.val = u) (hu : ValidVert d n es.length u), x = toFin u hu := by
    intro x u h hu
    apply Fin.ext
    have := (decodeVert_spec hd x.isLt).2
    rw [h] at this; exact this.symm
  let rootF : Fin (buildInstance d n es).1 := toFin .root trivial
  have hz_valid (s : ℕ) (hs : s < 2) : ValidVert d n es.length (.spine s (d - 1)) := ⟨hs, by omega⟩
  let zF (s : ℕ) (hs : s < 2) : Fin (buildInstance d n es).1 :=
    toFin (.spine s (d - 1)) (hz_valid s hs)
  have hzF_val (s : ℕ) (hs : s < 2) : (zF s hs).val = spine d s d := by
    simp only [zF, toFin, encodeVert, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  -- Step 1: Every spine edge is forced into T.
  let spineF (s : ℕ) (hs : s < 2) (j : ℕ) : Fin (buildInstance d n es).1 :=
    if hj : j = 0 then rootF
    else if hjd : j ≤ d then toFin (.spine s (j - 1)) ⟨hs, by omega⟩
    else rootF
  have htoFin_ne_root : ∀ {u : Vert} (hu : ValidVert d n es.length u),
      u ≠ .root → toFin u hu ≠ rootF := by
    intro u hu hne h
    have := congrArg (decodeVert d n ∘ Fin.val) h
    simp only [Function.comp_apply, rootF, hdec_toFin] at this
    exact hne this
  have hspineF_val (s : ℕ) (hs : s < 2) (j : ℕ) (hj : j ≤ d) :
      (spineF s hs j).val = spine d s j := by
    cases j with
    | zero => rfl
    | succ j =>
      simp only [spineF, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hj,
        Nat.add_sub_cancel, toFin, encodeVert]
  have hspine_in_T : ∀ (s j : ℕ) (hs : s < 2) (hj : j < d),
      T.Adj (spineF s hs j) (spineF s hs (j + 1)) := by
    intro s j hs hj
    let f : Fin 2 → ℕ → Fin N := fun b i =>
      if i = 0 then spineF s hs j
      else if hi : i ≤ d + 1 then
        toFin (.auxG s j b.val (i - 1)) ⟨hs, hj, b.isLt, by unfold auxLen; omega⟩
      else spineF s hs (j + 1)
    have hf_mid (b : Fin 2) (i : ℕ) (h1 : 0 < i) (h2 : i ≤ d + 1) :
        f b i = toFin (.auxG s j b.val (i - 1)) ⟨hs, hj, b.isLt, by unfold auxLen; omega⟩ := by
      simp only [f, show i ≠ 0 by omega, h2, ↓reduceIte, ↓reduceDIte]
    refine forced_edge_in_spanner (d + 2) (by omega) hle hT hspan
      (by intro h; have := congrArg Fin.val h
          rw [hspineF_val s hs j (by omega), hspineF_val s hs (j + 1) (by omega)] at this
          have := spine_lt_succ (d := d) (s := s) (j := j); omega)
      f (fun b => by simp [f]) (fun b => by simp [f])
      ?_ ?_ ?_ ?_ ?_
    · intro b i hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [show f b 0 = spineF s hs j by simp [f], hf_mid b 1 (by omega) (by omega)]
        refine hG_of_mem (mem_allEdges_of_global (mem_globalEdges_of_forced hs hj
          (mem_forcedEdges_aux b.isLt ?_)))
        rw [hspineF_val s hs j (by omega)]
        simpa [toFin, encodeVert, auxG] using mem_pathAuxEdges_first d (spine d s j)
          (spine d s (j + 1)) (globalBackbone d + (s * d + j) * auxBlock d + b.val * auxLen d)
      · by_cases hid : i = d + 1
        · subst hid
          rw [hf_mid b (d + 1) (by omega) le_rfl,
            show f b (d + 2) = spineF s hs (j + 1) by simp [f]]
          refine (hG_of_mem (mem_allEdges_of_global (mem_globalEdges_of_forced hs hj
            (mem_forcedEdges_aux b.isLt ?_)))).symm
          rw [hspineF_val s hs (j + 1) (by omega)]
          simpa [toFin, encodeVert, auxG] using mem_pathAuxEdges_last d (spine d s j)
            (spine d s (j + 1)) (globalBackbone d + (s * d + j) * auxBlock d + b.val * auxLen d)
        · rw [hf_mid b i (by omega) (by omega), hf_mid b (i + 1) (by omega) (by omega)]
          refine hG_of_mem (mem_allEdges_of_global (mem_globalEdges_of_forced hs hj
            (mem_forcedEdges_aux b.isLt ?_)))
          have hm : i - 1 < d := by omega
          have heq : i - 1 + 1 = i := by omega
          simpa [toFin, encodeVert, auxG, Nat.add_assoc, heq] using
            mem_pathAuxEdges_step (d := d) (u := spine d s j) (v := spine d s (j + 1))
              (start := globalBackbone d + (s * d + j) * auxBlock d + b.val * auxLen d) hm
    · intro b₁ b₂ i₁ i₂ h1a h1b h2a h2b heq
      rw [hf_mid b₁ i₁ h1a (by omega), hf_mid b₂ i₂ h2a (by omega)] at heq
      have hinj := encodeVert_inj (d := d) (n := n) (m := es.length) hd
        (u₁ := .auxG s j b₁.val (i₁ - 1)) (u₂ := .auxG s j b₂.val (i₂ - 1))
        ⟨hs, hj, b₁.isLt, by unfold auxLen; omega⟩ ⟨hs, hj, b₂.isLt, by unfold auxLen; omega⟩
        (congrArg Fin.val heq)
      have hb : b₁.val = b₂.val := by injection hinj
      have hi : i₁ - 1 = i₂ - 1 := by injection hinj
      exact ⟨Fin.ext hb, by omega⟩
    · intro b i hi0 hit heq
      rw [hf_mid b i hi0 (by omega)] at heq
      have hval := congrArg Fin.val heq
      rw [hspineF_val s hs j (by omega)] at hval
      simp only [toFin, encodeVert, auxG] at hval
      have := lt_trans (spine_lt_succ (d := d) (s := s) (j := j)) (spine_succ_lt_backbone hs hj)
      omega
    · intro b i hi0 hit heq
      rw [hf_mid b i hi0 (by omega)] at heq
      have hval := congrArg Fin.val heq
      rw [hspineF_val s hs (j + 1) (by omega)] at hval
      simp only [toFin, encodeVert, auxG] at hval
      have := spine_succ_lt_backbone hs hj
      omega
    · intro b i w hi0 hit hadj
      rw [hf_mid b i hi0 (by omega)] at hadj
      have hv := hAdj_finL (u := .auxG s j b.val (i - 1))
        ⟨hs, hj, b.isLt, by unfold auxLen; omega⟩ hadj
      have hwd := (decodeVert_spec hd w.isLt).1
      rcases vAdj_auxG hv with ⟨hw, hj0, hm0⟩ | ⟨j', hw, ⟨hj1, hm0⟩ | ⟨hj1, hmd⟩⟩ |
          ⟨m', hw, hm1 | hm2⟩
      · left
        have hi1 : i = 1 := by omega
        subst hi1; subst hj0
        simp only [f, Nat.sub_self, ↓reduceIte, spineF, ↓reduceDIte]
        exact hfin_of_dec hw trivial
      · left
        have hi1 : i = 1 := by omega
        subst hi1
        simp only [f, Nat.sub_self, ↓reduceIte, spineF, show j ≠ 0 by omega,
          show j ≤ d by omega, ↓reduceDIte]
        have hw' : decodeVert d n w.val = .spine s (j - 1) := by
          rw [hw, show j - 1 = j' by omega]
        exact hfin_of_dec hw' ⟨hs, by omega⟩
      · right
        have hid : i = d + 1 := by omega
        subst hid; subst j'
        have hj1' : j + 1 ≤ d := by omega
        simp only [f, show d + 1 + 1 ≠ 0 by omega, show ¬ d + 1 + 1 ≤ d + 1 by omega,
          ↓reduceIte, spineF, Nat.add_eq_zero_iff, one_ne_zero, and_false, hj1',
          ↓reduceDIte, Nat.add_sub_cancel]
        exact hfin_of_dec hw ⟨hs, hj⟩
      · rw [hw] at hwd
        have hm'_lt : m' < auxLen d := hwd.2.2.2
        have hi_le : i + 1 ≤ d + 1 := by unfold auxLen at hm'_lt; omega
        right
        rw [hf_mid b (i + 1) (by omega) hi_le]
        have hw' : decodeVert d n w.val = .auxG s j b.val (i + 1 - 1) := by
          rw [hw, show m' = i + 1 - 1 by omega]
        exact hfin_of_dec hw' ⟨hs, hj, b.isLt, by unfold auxLen; omega⟩
      · left
        rw [hf_mid b (i - 1) (by omega) (by omega)]
        have hw' : decodeVert d n w.val = .auxG s j b.val (i - 1 - 1) := by
          rw [hw, show m' = i - 1 - 1 by omega]
        exact hfin_of_dec hw' ⟨hs, hj, b.isLt, by unfold auxLen; omega⟩
  -- Step 2: Every variable edge (pV, nV) is forced into T.
  have hvar_in_T : ∀ (v col : ℕ) (hv : v < n) (hcol : col < 3),
      T.Adj (toFin (.pV v col) ⟨hv, hcol⟩) (toFin (.nV v col) ⟨hv, hcol⟩) := by
    intro v col hv hcol
    let uF := toFin (.pV v col) ⟨hv, hcol⟩
    let vF := toFin (.nV v col) ⟨hv, hcol⟩
    let f : Fin 2 → ℕ → Fin N := fun b i =>
      if i = 0 then uF
      else if hi : i ≤ d + 1 then
        toFin (.auxV v col b.val (i - 1)) ⟨hv, hcol, b.isLt, by unfold auxLen; omega⟩
      else vF
    have hf_mid (b : Fin 2) (i : ℕ) (h1 : 0 < i) (h2 : i ≤ d + 1) :
        f b i = toFin (.auxV v col b.val (i - 1)) ⟨hv, hcol, b.isLt, by unfold auxLen; omega⟩ := by
      simp only [f, show i ≠ 0 by omega, h2, ↓reduceIte, ↓reduceDIte]
    refine forced_edge_in_spanner (d + 2) (by omega) hle hT hspan
      (by intro h; have := congrArg Fin.val h; simp [toFin, encodeVert, pV, nV] at this)
      f (fun b => by simp [f, uF]) (fun b => by simp [f, vF])
      ?_ ?_ ?_ ?_ ?_
    · intro b i hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [show f b 0 = uF by simp [f], hf_mid b 1 (by omega) (by omega)]
        refine hG_of_mem (mem_allEdges_of_var hv (mem_varEdges_of_col hcol ?_))
        simp only [varColorEdges, List.mem_append]
        refine Or.inr (mem_forcedEdges_aux b.isLt ?_)
        simpa [uF, toFin, encodeVert, auxV] using mem_pathAuxEdges_first d (pV d v col)
          (nV d v col) (colBase d v col + 2 + b.val * auxLen d)
      · by_cases hid : i = d + 1
        · subst hid
          rw [hf_mid b (d + 1) (by omega) le_rfl, show f b (d + 2) = vF by simp [f]]
          refine (hG_of_mem (mem_allEdges_of_var hv (mem_varEdges_of_col hcol ?_))).symm
          simp only [varColorEdges, List.mem_append]
          refine Or.inr (mem_forcedEdges_aux b.isLt ?_)
          simpa [vF, toFin, encodeVert, auxV] using mem_pathAuxEdges_last d (pV d v col)
            (nV d v col) (colBase d v col + 2 + b.val * auxLen d)
        · rw [hf_mid b i (by omega) (by omega), hf_mid b (i + 1) (by omega) (by omega)]
          refine hG_of_mem (mem_allEdges_of_var hv (mem_varEdges_of_col hcol ?_))
          simp only [varColorEdges, List.mem_append]
          refine Or.inr (mem_forcedEdges_aux b.isLt ?_)
          have hm : i - 1 < d := by omega
          have heq : i - 1 + 1 = i := by omega
          simpa [toFin, encodeVert, auxV, Nat.add_assoc, heq] using
            mem_pathAuxEdges_step (d := d) (u := pV d v col) (v := nV d v col)
              (start := colBase d v col + 2 + b.val * auxLen d) hm
    · intro b₁ b₂ i₁ i₂ h1a h1b h2a h2b heq
      rw [hf_mid b₁ i₁ h1a (by omega), hf_mid b₂ i₂ h2a (by omega)] at heq
      have hinj := encodeVert_inj (d := d) (n := n) (m := es.length) hd
        (u₁ := .auxV v col b₁.val (i₁ - 1)) (u₂ := .auxV v col b₂.val (i₂ - 1))
        ⟨hv, hcol, b₁.isLt, by unfold auxLen; omega⟩
        ⟨hv, hcol, b₂.isLt, by unfold auxLen; omega⟩ (congrArg Fin.val heq)
      have hb : b₁.val = b₂.val := by injection hinj
      have hi : i₁ - 1 = i₂ - 1 := by injection hinj
      exact ⟨Fin.ext hb, by omega⟩
    · intro b i hi0 hit heq
      rw [hf_mid b i hi0 (by omega)] at heq
      have hval := congrArg Fin.val heq
      simp only [toFin, encodeVert, auxV, pV] at hval; omega
    · intro b i hi0 hit heq
      rw [hf_mid b i hi0 (by omega)] at heq
      have hval := congrArg Fin.val heq
      simp only [toFin, encodeVert, auxV, nV] at hval; omega
    · intro b i w hi0 hit hadj
      rw [hf_mid b i hi0 (by omega)] at hadj
      have hv' := hAdj_finL (u := .auxV v col b.val (i - 1))
        ⟨hv, hcol, b.isLt, by unfold auxLen; omega⟩ hadj
      have hwd := (decodeVert_spec hd w.isLt).1
      rcases vAdj_auxV hv' with ⟨hw, hm0⟩ | ⟨hw, hmd⟩ | ⟨m', hw, hm1 | hm2⟩
      · left
        have hi1 : i = 1 := by omega
        subst hi1
        simp only [f, Nat.sub_self, ↓reduceIte]
        exact hfin_of_dec hw ⟨hv, hcol⟩
      · right
        have hid : i = d + 1 := by omega
        subst hid
        simp only [f, show d + 1 + 1 ≠ 0 by omega, show ¬ d + 1 + 1 ≤ d + 1 by omega,
          ↓reduceIte, ↓reduceDIte]
        exact hfin_of_dec hw ⟨hv, hcol⟩
      · rw [hw] at hwd
        have hm'_lt : m' < auxLen d := hwd.2.2.2
        have hi_le : i + 1 ≤ d + 1 := by unfold auxLen at hm'_lt; omega
        right
        rw [hf_mid b (i + 1) (by omega) hi_le]
        have hw' : decodeVert d n w.val = .auxV v col b.val (i + 1 - 1) := by
          rw [hw, show m' = i + 1 - 1 by omega]
        exact hfin_of_dec hw' ⟨hv, hcol, b.isLt, by unfold auxLen; omega⟩
      · left
        rw [hf_mid b (i - 1) (by omega) (by omega)]
        have hw' : decodeVert d n w.val = .auxV v col b.val (i - 1 - 1) := by
          rw [hw, show m' = i - 1 - 1 by omega]
        exact hfin_of_dec hw' ⟨hv, hcol, b.isLt, by unfold auxLen; omega⟩
  -- Step 3: Spine paths P₀, P₁ in T from rootF to zF 0, zF 1.
  let P (s : ℕ) (hs : s < 2) : T.Walk rootF (zF s hs) :=
    (walkOfChain (G := T) (spineF s hs) 0 d (fun i _ hi => hspine_in_T s i hs (by omega))).copy
      (by simp [spineF])
      (by ext; rw [Nat.zero_add, hspineF_val s hs d le_rfl, hzF_val s hs])
  have hP_len (s : ℕ) (hs : s < 2) : (P s hs).length = d := by
    simp only [P, SimpleGraph.Walk.length_copy, length_walkOfChain]
  have hP_sup (s : ℕ) (hs : s < 2) :
      (P s hs).support = (List.range (d + 1)).map (fun i => spineF s hs i) := by
    simp only [P, SimpleGraph.Walk.support_copy, support_walkOfChain, Nat.zero_add]
  have hP_path (s : ℕ) (hs : s < 2) : (P s hs).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hP_sup s hs]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj heq
    simp only [List.mem_range] at hi hj
    have hv := congrArg Fin.val heq
    rw [hspineF_val s hs i (by omega), hspineF_val s hs j (by omega)] at hv
    unfold spine at hv; split at hv <;> split at hv <;> omega
  have hwalk_snd : ∀ {a b : Fin N} (w : T.Walk a b), 1 ≤ w.length → w.support[1]? = some w.snd := by
    intro a b w hw
    cases w with
    | nil => simp at hw
    | cons _ q => cases q <;> rfl
  have hP_snd (s : ℕ) (hs : s < 2) : (P s hs).snd = spineF s hs 1 := by
    have h1 : (P s hs).support[1]? = some (spineF s hs 1) := by
      rw [hP_sup s hs]; simp [show 1 < d + 1 by omega]
    have h2 : (P s hs).support[1]? = some (P s hs).snd :=
      hwalk_snd (P s hs) (by rw [hP_len s hs]; omega)
    exact Option.some.inj (h2.symm.trans h1)
  -- Step 4: Depth-2 lemma for any vertex outside both branches adjacent to z₀ and z₁.
  have hdepth2 : ∀ x : Fin N, x ≠ rootF →
      ¬ inBranchV 0 (decodeVert d n x.val) → ¬ inBranchV 1 (decodeVert d n x.val) →
      G.Adj (zF 0 (by omega)) x → G.Adj (zF 1 (by omega)) x →
      ∃ Q : T.Walk rootF x, Q.IsPath ∧ Q.length ≤ 2 := by
    intro x _ hx0 hx1 hzx0 hzx1
    obtain ⟨Q, hQp, -⟩ := hT.existsUnique_path rootF x
    have hdisj_append : ∀ (s : ℕ) (hs : s < 2),
        (∀ y ∈ Q.support, y ∈ (P s hs).support → y = rootF) →
        (Q.reverse.append (P s hs)).IsPath := by
      intro s hs hinter
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      refine List.nodup_append.mpr
        ⟨hQp.reverse.support_nodup, (hP_path s hs).support_nodup.tail, ?_⟩
      intro a ha b hb heq
      subst heq
      have ha' : a ∈ Q.support := by simpa using ha
      have hb' : a ∈ (P s hs).support := List.mem_of_mem_tail hb
      have har : a = rootF := hinter a ha' hb'
      subst har
      have hnd : (rootF :: (P s hs).support.tail).Nodup :=
        (P s hs).cons_tail_support.symm ▸ (hP_path s hs).support_nodup
      exact (List.nodup_cons.mp hnd).1 hb
    have hno_z : ∀ (s : ℕ) (hs : s < 2), zF s hs ∉ Q.support := by
      intro s hs hzQ
      let s' := 1 - s
      have hs' : s' < 2 := by omega
      have hQ1 : Q.takeUntil (zF s hs) hzQ = P s hs :=
        congrArg Subtype.val ((hT.isAcyclic.subsingleton_path rootF (zF s hs)).elim
          ⟨Q.takeUntil (zF s hs) hzQ, hQp.takeUntil hzQ⟩ ⟨P s hs, hP_path s hs⟩)
      have hQsnd : Q.snd = spineF s hs 1 := by
        have hne : zF s hs ≠ rootF := htoFin_ne_root (hz_valid s hs) Vert.noConfusion
        rw [← SimpleGraph.Walk.snd_takeUntil hne Q hzQ, hQ1, hP_snd s hs]
      have hinter : ∀ y ∈ Q.support, y ∈ (P s' hs').support → y = rootF := by
        intro y hyQ hyP
        by_contra hyr
        have hQy : Q.takeUntil y hyQ = (P s' hs').takeUntil y hyP :=
          congrArg Subtype.val ((hT.isAcyclic.subsingleton_path rootF y).elim
            ⟨Q.takeUntil y hyQ, hQp.takeUntil hyQ⟩
            ⟨(P s' hs').takeUntil y hyP, (hP_path s' hs').takeUntil hyP⟩)
        have hs1 : (Q.takeUntil y hyQ).snd = Q.snd := SimpleGraph.Walk.snd_takeUntil hyr Q hyQ
        have hs2 : ((P s' hs').takeUntil y hyP).snd = (P s' hs').snd :=
          SimpleGraph.Walk.snd_takeUntil hyr (P s' hs') hyP
        have heq_snd : spineF s hs 1 = spineF s' hs' 1 := by
          rw [← hQsnd, ← hs1, hQy, hs2, hP_snd s' hs']
        have hv := congrArg Fin.val heq_snd
        rw [hspineF_val s hs 1 (by omega), hspineF_val s' hs' 1 (by omega),
          spine_succ, spine_succ] at hv
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [s'] at hv <;> omega
      have hpath := hdisj_append s' hs' hinter
      have hQlen_ge : d + 1 ≤ Q.length := by
        have hlt := SimpleGraph.Walk.length_takeUntil_lt_length hzQ (by
          intro h; subst h
          have hin : inBranchV s (decodeVert d n (zF s hs).val) := by
            dsimp only [zF]; rw [hdec_toFin (hz_valid s hs)]; rfl
          rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
          · exact hx0 hin
          · exact hx1 hin)
        rw [hQ1, hP_len s hs] at hlt; omega
      have hed : T.edist x (zF s' hs') = ((Q.reverse.append (P s' hs')).length : ℕ∞) :=
        isTree_edist_eq_length_of_isPath hT hpath
      have hle_t : T.edist x (zF s' hs') ≤ (d + 2 : ℕ) := by
        refine (SimpleGraph.edist_comm (G := T)).trans_le ?_
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · exact hspan _ _ hzx1
        · exact hspan _ _ hzx0
      rw [hed, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
        hP_len s' hs'] at hle_t
      have hnat : Q.length + d ≤ d + 2 := Nat.cast_le.mp hle_t
      omega
    have hinter0 : ∀ y ∈ Q.support, y ∈ (P 0 (by omega)).support → y = rootF := by
      intro y hyQ hyP
      by_contra hyr
      have hy0 : inBranchV 0 (decodeVert d n y.val) := by
        rw [hP_sup 0 (by omega), List.mem_map] at hyP
        obtain ⟨i, hi, hy_eq⟩ := hyP
        simp only [List.mem_range] at hi
        rw [← hy_eq]
        cases i with
        | zero => exact (hyr (by rw [← hy_eq]; simp [spineF])).elim
        | succ i =>
          have hi_le : i + 1 ≤ d := by omega
          simp only [spineF, Nat.add_eq_zero_iff, one_ne_zero, and_false, hi_le, ↓reduceDIte,
            Nat.add_sub_cancel]
          rw [hdec_toFin (u := .spine 0 i) ⟨by omega, by omega⟩]; rfl
      let Q' := Q.dropUntil y hyQ
      have hroot_not_Q' : rootF ∉ Q'.support :=
        start_notMem_support_dropUntil hQp hyQ hyr
      obtain ⟨a, ha0, b, hb0, hab, haQ', hbQ'⟩ :=
        walk_cross (S := {w : Fin N | inBranchV 0 (decodeVert d n w.val)}) Q' hy0 hx0
      have hv := hAdj_to_vAdj (hle hab)
      change inBranchV 0 (decodeVert d n a.val) at ha0
      change ¬ inBranchV 0 (decodeVert d n b.val) at hb0
      have hcases := vAdj_branch_exit ha0 hb0 hv
      rcases hcases with hbr | haz
      · have : b = rootF := hfin_of_dec hbr trivial
        exact hroot_not_Q' (this ▸ hbQ')
      · have haQ : a ∈ Q.support := (SimpleGraph.Walk.support_dropUntil_subset_support Q hyQ) haQ'
        have : a = zF 0 (by omega) := hfin_of_dec haz (hz_valid 0 (by omega))
        exact hno_z 0 (by omega) (this ▸ haQ)
    have hpath0 := hdisj_append 0 (by omega) hinter0
    have hed0 : T.edist x (zF 0 (by omega)) = ((Q.reverse.append (P 0 (by omega))).length : ℕ∞) :=
      isTree_edist_eq_length_of_isPath hT hpath0
    have hle0 : T.edist x (zF 0 (by omega)) ≤ (d + 2 : ℕ) :=
      (SimpleGraph.edist_comm (G := T)).trans_le (hspan _ _ hzx0)
    rw [hed0, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      hP_len 0 (by omega)] at hle0
    have hnat : Q.length + d ≤ d + 2 := Nat.cast_le.mp hle0
    exact ⟨Q, hQp, by omega⟩
  have hlen2_mid : ∀ {x : Fin N} (Q : T.Walk rootF x), Q.length = 2 →
      ∃ y : Fin N, T.Adj rootF y ∧ T.Adj y x := by
    intro x Q hQ2
    cases Q with
    | nil => simp at hQ2
    | @cons _ y _ h1 Q1 =>
      cases Q1 with
      | nil => simp at hQ2
      | @cons _ z _ h2 Q2 =>
        cases Q2 with
        | nil => exact ⟨y, h1, h2⟩
        | cons _ _ => simp at hQ2
  -- Step 5: For every v < n and col < 3, T.Adj rootF nV ↔ ¬ T.Adj rootF pV.
  have hlit_xor : ∀ (v col : ℕ) (hv : v < n) (hcol : col < 3),
      T.Adj rootF (toFin (.nV v col) ⟨hv, hcol⟩) ↔
        ¬ T.Adj rootF (toFin (.pV v col) ⟨hv, hcol⟩) := by
    intro v col hv hcol
    let pF := toFin (.pV v col) ⟨hv, hcol⟩
    let nF := toFin (.nV v col) ⟨hv, hcol⟩
    have hpnT : T.Adj pF nF := hvar_in_T v col hv hcol
    constructor
    · intro hnT hpT
      let W1 : T.Walk rootF pF := hpT.toWalk
      let W2 : T.Walk rootF pF := SimpleGraph.Walk.cons hnT hpnT.symm.toWalk
      have hW1 : W1.IsPath := hpT.isPath_toWalk
      have hW2 : W2.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp only [W2, SimpleGraph.Walk.support_cons, SimpleGraph.Adj.toWalk,
          SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨not_or.mpr ⟨hnT.ne, hpT.ne⟩, hpnT.ne.symm⟩
      have heq : W1 = W2 :=
        congrArg Subtype.val ((hT.isAcyclic.subsingleton_path rootF pF).elim ⟨W1, hW1⟩ ⟨W2, hW2⟩)
      have := congrArg SimpleGraph.Walk.length heq
      simp [W1, W2] at this
    · intro hnotp
      have hp_not_b (s : ℕ) : ¬ inBranchV s (decodeVert d n pF.val) := by
        dsimp only [pF]; rw [hdec_toFin (u := .pV v col) ⟨hv, hcol⟩]; exact id
      have hp_ne_r : pF ≠ rootF := htoFin_ne_root (u := .pV v col) ⟨hv, hcol⟩ Vert.noConfusion
      have hzp0 : G.Adj (zF 0 (by omega)) pF := by
        refine hG_of_mem (mem_allEdges_of_var hv (mem_varEdges_of_col hcol ?_))
        rw [hzF_val 0 (by omega)]; simp [varColorEdges, pF, toFin, encodeVert, z0]
      have hzp1 : G.Adj (zF 1 (by omega)) pF := by
        refine hG_of_mem (mem_allEdges_of_var hv (mem_varEdges_of_col hcol ?_))
        rw [hzF_val 1 (by omega)]; simp [varColorEdges, pF, toFin, encodeVert, z1]
      obtain ⟨Q, -, hQle⟩ := hdepth2 pF hp_ne_r (hp_not_b 0) (hp_not_b 1) hzp0 hzp1
      have hQ2 : Q.length = 2 := by
        by_contra hne2
        rcases (by omega : Q.length = 0 ∨ Q.length = 1) with h0 | h1
        · exact hp_ne_r (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
        · exact hnotp (SimpleGraph.Walk.adj_of_length_eq_one h1)
      obtain ⟨y, h1, h2⟩ := hlen2_mid Q hQ2
      have hv1 := hAdj_finL (u := .root) trivial (hle h1)
      have hv2 := hAdj_finR (u := .pV v col) ⟨hv, hcol⟩ (hle h2)
      have hyd : decodeVert d n y.val = .nV v col := vAdj_common_pV hd hv1 hv2
      exact (hfin_of_dec hyd ⟨hv, hcol⟩) ▸ h1
  -- Step 6: Common depth-2 midpoint helper for qV and wE.
  have hmid_of_not_root : ∀ {u : Vert} (hu : ValidVert d n es.length u),
      u ≠ .root → (∀ s, ¬ inBranchV s u) → ¬ vAdj d es .root u →
      G.Adj (zF 0 (by omega)) (toFin u hu) → G.Adj (zF 1 (by omega)) (toFin u hu) →
      ∃ y : Fin N, T.Adj rootF y ∧ T.Adj y (toFin u hu) := by
    intro u hu hne hnb hnr h0 h1
    have hnb' (s : ℕ) : ¬ inBranchV s (decodeVert d n (toFin u hu).val) := by
      rw [hdec_toFin hu]; exact hnb s
    obtain ⟨Q, -, hQle⟩ := hdepth2 (toFin u hu) (htoFin_ne_root hu hne) (hnb' 0) (hnb' 1) h0 h1
    have hQ2 : Q.length = 2 := by
      by_contra hne2
      rcases (by omega : Q.length = 0 ∨ Q.length = 1) with h0' | h1'
      · exact htoFin_ne_root hu hne (SimpleGraph.Walk.eq_of_length_eq_zero h0').symm
      · exact hnr (hAdj_fin2 (u₁ := .root) trivial hu
          (hle (SimpleGraph.Walk.adj_of_length_eq_one h1')))
    exact hlen2_mid Q hQ2
  have hcolor_exists : ∀ (v : ℕ) (hv : v < n),
      ∃ col : Fin 3, T.Adj rootF (toFin (.pV v col.val) ⟨hv, col.isLt⟩) := by
    intro v hv
    obtain ⟨y, h1, h2⟩ := hmid_of_not_root (u := .qV v) hv Vert.noConfusion (fun _ => id)
      (by rintro (h | h) <;> exact h.elim)
      (hG_of_mem (mem_allEdges_of_var hv
        (by rw [hzF_val 0 (by omega)]; simp [varEdges, toFin, encodeVert, z0])))
      (hG_of_mem (mem_allEdges_of_var hv
        (by rw [hzF_val 1 (by omega)]; simp [varEdges, toFin, encodeVert, z1])))
    obtain ⟨coly, hy⟩ := vAdj_common_qV hd (hAdj_finL (u := .root) trivial (hle h1))
      (hAdj_finR (u := .qV v) hv (hle h2))
    have hy_val := (decodeVert_spec hd y.isLt).1; rw [hy] at hy_val
    exact ⟨⟨coly, hy_val.2⟩, hfin_of_dec hy ⟨hv, hy_val.2⟩ ▸ h1⟩
  -- Step 7: Define the 3-coloring and verify ColProper.
  let c : ℕ → Fin 3 := fun v =>
    if hv : v < n then Classical.choose (hcolor_exists v hv) else 0
  have hc_adj : ∀ v (hv : v < n), T.Adj rootF (toFin (.pV v (c v).val) ⟨hv, (c v).isLt⟩) := by
    intro v hv; simp only [c, hv, ↓reduceDIte]; exact Classical.choose_spec (hcolor_exists v hv)
  refine ⟨c, ?_⟩
  intro e he
  obtain ⟨k, hk, hek⟩ := List.getElem_of_mem he
  have hget : es.getD k (0, 0) = e := by rw [List.getD_eq_getElem _ _ hk]; exact hek
  obtain ⟨he1, he2, -⟩ := hes e he
  intro hceq
  let col := (c e.1).val; have hcol : col < 3 := (c e.1).isLt
  have hnot_n1 : ¬ T.Adj rootF (toFin (.nV e.1 col) ⟨he1, hcol⟩) :=
    fun h => (hlit_xor e.1 col he1 hcol).mp h (hc_adj e.1 he1)
  have hnot_n2 : ¬ T.Adj rootF (toFin (.nV e.2 col) ⟨he2, hcol⟩) :=
    fun h => (hlit_xor e.2 col he2 hcol).mp h (by simpa only [col, hceq] using hc_adj e.2 he2)
  obtain ⟨y, h1, h2⟩ := hmid_of_not_root (u := .wE k col) ⟨hk, hcol⟩ Vert.noConfusion
    (fun _ => id) (by rintro (h | h) <;> exact h.elim)
    (hG_of_mem (mem_allEdges_of_clause hk (mem_clauseEdges_of_col hcol
      (by rw [hzF_val 0 (by omega)]; simp [clauseColorEdges, toFin, encodeVert, z0]))))
    (hG_of_mem (mem_allEdges_of_clause hk (mem_clauseEdges_of_col hcol
      (by rw [hzF_val 1 (by omega)]; simp [clauseColorEdges, toFin, encodeVert, z1]))))
  rcases vAdj_common_wE hd (hAdj_finL (u := .root) trivial (hle h1))
      (hAdj_finR (u := .wE k col) ⟨hk, hcol⟩ (hle h2)) with hy1 | hy2
  · rw [hget] at hy1; exact hnot_n1 (hfin_of_dec hy1 ⟨he1, hcol⟩ ▸ h1)
  · rw [hget] at hy2; exact hnot_n2 (hfin_of_dec hy2 ⟨he2, hcol⟩ ▸ h1)

/-! ### Polynomial-time encoding and main theorem -/

section PolyTime

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Computability (encodeNat decodeNat decode_encodeNat)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)

private theorem polyEncodeLength : IsPolyTime (fun x : List Bool => encodeNat x.length) := by
  have h := polyFramedLength.comp polyFirstFrame
  convert h using 2 with x
  simpa using (firstFrame_delimit (encodeNat x.length) []).symm

private theorem polyNatAdd {a b : List Bool → ℕ}
    (ha : IsPolyTime fun s => encodeNat (a s)) (hb : IsPolyTime fun s => encodeNat (b s)) :
    IsPolyTime fun s => encodeNat (a s + b s) := by
  convert polyEncodeAdd ha hb using 2 with s
  simp only [decode_encodeNat]

private theorem polyNatMul {a b : List Bool → ℕ}
    (ha : IsPolyTime fun s => encodeNat (a s)) (hb : IsPolyTime fun s => encodeNat (b s)) :
    IsPolyTime fun s => encodeNat (a s * b s) := by
  convert polyEncodeMul ha hb using 2 with s
  simp only [decode_encodeNat]

private theorem polyEdge {u v : List Bool → ℕ}
    (hu : IsPolyTime fun s => encodeNat (u s)) (hv : IsPolyTime fun s => encodeNat (v s)) :
    IsPolyTime fun s => delimit (bitEncode (u s, v s)) :=
  (polyPack hu hv).comp polyDelimit

private theorem polyPathAuxEdges (d : ℕ) {u v start : List Bool → ℕ}
    (hu : IsPolyTime fun s => encodeNat (u s)) (hv : IsPolyTime fun s => encodeNat (v s))
    (hs : IsPolyTime fun s => encodeNat (start s)) :
    IsPolyTime fun s => bitEncode (pathAuxEdges d (u s) (v s) (start s)) := by
  have hrange : ∀ k : ℕ, IsPolyTime fun s =>
      bitEncode ((List.range k).map (fun m => (start s + m, start s + m + 1))) := by
    intro k
    induction k with
    | zero => simpa [bitEncode_eq_flatMap] using polyConst []
    | succ k ih =>
      have hstep : IsPolyTime fun s =>
          bitEncode ((List.range k).map (fun m => (start s + m, start s + m + 1))) ++
          delimit (bitEncode (start s + k, start s + k + 1)) :=
        polyAppend ih (polyEdge (polyNatAdd hs (polyConst (encodeNat k)))
          (polyNatAdd (polyNatAdd hs (polyConst (encodeNat k))) (polyConst (encodeNat 1))))
      convert hstep using 2 with s
      simp only [List.range_succ, List.map_append, bitEncode_eq_flatMap, List.flatMap_append,
        List.map_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hfull := polyAppend (polyEdge hu hs)
    (polyAppend (hrange d) (polyEdge hv (polyNatAdd hs (polyConst (encodeNat d)))))
  convert hfull using 2 with s
  simp only [pathAuxEdges, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem polyForcedEdges (d : ℕ) {u v start : List Bool → ℕ}
    (hu : IsPolyTime fun s => encodeNat (u s)) (hv : IsPolyTime fun s => encodeNat (v s))
    (hs : IsPolyTime fun s => encodeNat (start s)) :
    IsPolyTime fun s => bitEncode (forcedEdges d (u s) (v s) (start s)) := by
  have hfull := polyAppend (polyEdge hu hv)
    (polyAppend (polyPathAuxEdges d hu hv hs)
      (polyPathAuxEdges d hu hv (polyNatAdd hs (polyConst (encodeNat (auxLen d))))))
  convert hfull using 2 with s
  simp only [forcedEdges, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_append]

private theorem polyColBase (d col : ℕ) {v : List Bool → ℕ}
    (hv : IsPolyTime fun s => encodeNat (v s)) :
    IsPolyTime fun s => encodeNat (colBase d (v s) col) := by
  unfold colBase varBase
  exact polyNatAdd (polyNatAdd (polyConst (encodeNat (globalCount d)))
    (polyNatMul hv (polyConst (encodeNat (varStride d)))))
    (polyConst (encodeNat (col * varColStride d)))

private theorem polyVarColorEdges (d col : ℕ) {v : List Bool → ℕ}
    (hv : IsPolyTime fun s => encodeNat (v s)) :
    IsPolyTime fun s => bitEncode (varColorEdges d (v s) col) := by
  have hcb := polyColBase d col hv
  have hpV : IsPolyTime fun s => encodeNat (pV d (v s) col) := hcb
  have hnV : IsPolyTime fun s => encodeNat (nV d (v s) col) :=
    polyNatAdd hcb (polyConst (encodeNat 1))
  have hs := polyNatAdd hcb (polyConst (encodeNat 2))
  have hfull :=
    polyAppend (polyEdge (polyConst (encodeNat 0)) hpV)
    (polyAppend (polyEdge (polyConst (encodeNat (z0 d))) hpV)
    (polyAppend (polyEdge (polyConst (encodeNat (z1 d))) hpV)
    (polyAppend (polyEdge (polyConst (encodeNat 0)) hnV)
    (polyAppend (polyEdge (polyConst (encodeNat (z0 d))) hnV)
    (polyAppend (polyEdge (polyConst (encodeNat (z1 d))) hnV)
      (polyForcedEdges d hpV hnV hs))))))
  convert hfull using 2 with s
  simp only [varColorEdges, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem polyVarEdges (d : ℕ) {v : List Bool → ℕ}
    (hv : IsPolyTime fun s => encodeNat (v s)) :
    IsPolyTime fun s => bitEncode (varEdges d (v s)) := by
  have hqV : IsPolyTime fun s => encodeNat (qV d (v s)) := by
    unfold qV varBase
    exact polyNatAdd (polyNatAdd (polyConst (encodeNat (globalCount d)))
      (polyNatMul hv (polyConst (encodeNat (varStride d)))))
      (polyConst (encodeNat (3 * varColStride d)))
  have hp (c : ℕ) : IsPolyTime fun s => encodeNat (pV d (v s) c) := polyColBase d c hv
  have hfull :=
    polyAppend (polyVarColorEdges d 0 hv)
    (polyAppend (polyVarColorEdges d 1 hv)
    (polyAppend (polyVarColorEdges d 2 hv)
    (polyAppend (polyEdge (polyConst (encodeNat (z0 d))) hqV)
    (polyAppend (polyEdge (polyConst (encodeNat (z1 d))) hqV)
    (polyAppend (polyEdge (hp 0) hqV)
    (polyAppend (polyEdge (hp 1) hqV) (polyEdge (hp 2) hqV)))))))
  convert hfull using 2 with s
  simp only [varEdges, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem polyClauseColorEdges (d col : ℕ) {n k u v : List Bool → ℕ}
    (hn : IsPolyTime fun s => encodeNat (n s)) (hk : IsPolyTime fun s => encodeNat (k s))
    (hu : IsPolyTime fun s => encodeNat (u s)) (hv : IsPolyTime fun s => encodeNat (v s)) :
    IsPolyTime fun s => bitEncode (clauseColorEdges d (n s) (k s) col (u s, v s)) := by
  have hw : IsPolyTime fun s => encodeNat (wE d (n s) (k s) col) := by
    unfold wE
    exact polyNatAdd (polyNatAdd (polyNatAdd (polyConst (encodeNat (globalCount d)))
      (polyNatMul hn (polyConst (encodeNat (varStride d)))))
      (polyNatMul (polyConst (encodeNat 3)) hk)) (polyConst (encodeNat col))
  have hnu : IsPolyTime fun s => encodeNat (nV d (u s) col) :=
    polyNatAdd (polyColBase d col hu) (polyConst (encodeNat 1))
  have hnv : IsPolyTime fun s => encodeNat (nV d (v s) col) :=
    polyNatAdd (polyColBase d col hv) (polyConst (encodeNat 1))
  have hfull :=
    polyAppend (polyEdge (polyConst (encodeNat (z0 d))) hw)
    (polyAppend (polyEdge (polyConst (encodeNat (z1 d))) hw)
    (polyAppend (polyEdge hnu hw) (polyEdge hnv hw)))
  convert hfull using 2 with s
  simp only [clauseColorEdges, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

private theorem polyClauseEdges (d : ℕ) {n k u v : List Bool → ℕ}
    (hn : IsPolyTime fun s => encodeNat (n s)) (hk : IsPolyTime fun s => encodeNat (k s))
    (hu : IsPolyTime fun s => encodeNat (u s)) (hv : IsPolyTime fun s => encodeNat (v s)) :
    IsPolyTime fun s => bitEncode (clauseEdges d (n s) (k s) (u s, v s)) := by
  have hfull :=
    polyAppend (polyClauseColorEdges d 0 hn hk hu hv)
    (polyAppend (polyClauseColorEdges d 1 hn hk hu hv)
      (polyClauseColorEdges d 2 hn hk hu hv))
  convert hfull using 2 with s
  simp only [clauseEdges, bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc]

private def u2fStep : Unit → Bool → Unit × List Bool
  | (), true => ((), [true, false])
  | (), false => ((), [false])

private def unaryToFrames : List Bool → List Bool := scan u2fStep (fun _ => []) ()

private def edgeFrames (x : List Bool) : List Bool := afterFrame (unaryToFrames x)

private theorem unaryToFrames_append (x y : List Bool) :
    unaryToFrames (x ++ y) = unaryToFrames x ++ unaryToFrames y := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    unfold unaryToFrames at ih ⊢
    cases b <;> simp [scan, u2fStep, ih]

private theorem unaryToFrames_rep_true (k : ℕ) :
    unaryToFrames (List.replicate k true ++ [false]) = delimit (List.replicate k false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa [List.replicate_succ, unaryToFrames, scan, u2fStep, delimit] using ih

private theorem unaryToFrames_edgeBits (es : List (ℕ × ℕ)) :
    unaryToFrames (Cslib.Complexity.Karp.edgeBits es) =
      ((es.flatMap fun e => [List.replicate e.1 false, List.replicate e.2 false]).map
        delimit).flatten := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h1 : Cslib.Complexity.Karp.edgeBits (e :: es) =
        (List.replicate e.1 true ++ [false]) ++ (List.replicate e.2 true ++ [false]) ++
        Cslib.Complexity.Karp.edgeBits es := by
      simp [Cslib.Complexity.Karp.edgeBits, List.append_assoc]
    rw [h1, unaryToFrames_append, unaryToFrames_append, unaryToFrames_rep_true,
      unaryToFrames_rep_true, ih]
    simp [List.flatMap_cons, List.append_assoc]

private theorem edgeFrames_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeFrames (Cslib.Complexity.Karp.encodeE n es) =
      ((es.flatMap fun e => [List.replicate e.1 false, List.replicate e.2 false]).map
        delimit).flatten := by
  have h1 : Cslib.Complexity.Karp.encodeE n es =
      (List.replicate n true ++ [false]) ++ Cslib.Complexity.Karp.edgeBits es := by
    simp [Cslib.Complexity.Karp.encodeE_eq, List.append_assoc]
  unfold edgeFrames
  rw [h1, unaryToFrames_append, unaryToFrames_rep_true, unaryToFrames_edgeBits, afterFrame_delimit]

private def readNStep : Bool → Bool → Bool × List Bool
  | false, true => (false, [false])
  | false, false => (true, [])
  | true, _ => (true, [])

private def readNUnary : List Bool → List Bool := scan readNStep (fun _ => []) false

private def readN (x : List Bool) : ℕ := (readNUnary x).length

private theorem readNUnary_all_false : ∀ (q : Bool) (x : List Bool),
    scan readNStep (fun _ => []) q x =
      List.replicate (scan readNStep (fun _ => []) q x).length false
  | _, [] => rfl
  | false, true :: x => by
    simp only [scan, readNStep, List.cons_append, List.nil_append, List.length_cons,
      List.replicate_succ]
    exact congrArg (false :: ·) (readNUnary_all_false false x)
  | false, false :: x => by
    simpa [scan, readNStep] using readNUnary_all_false true x
  | true, b :: x => by
    simpa [scan, readNStep] using readNUnary_all_false true x

private theorem readNUnary_true_nil : ∀ x : List Bool, scan readNStep (fun _ => []) true x = []
  | [] => rfl
  | _ :: x => readNUnary_true_nil x

private theorem readNUnary_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readNUnary (Cslib.Complexity.Karp.encodeE n es) = List.replicate n false := by
  unfold readNUnary
  rw [Cslib.Complexity.Karp.encodeE_eq]
  induction n with
  | zero => simpa [scan, readNStep] using readNUnary_true_nil _
  | succ n ih =>
    simpa [List.replicate_succ, scan, readNStep] using ih

private theorem readN_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readN (Cslib.Complexity.Karp.encodeE n es) = n := by
  simp [readN, readNUnary_encodeE]

private def readMStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [])
  | 1, false => (2, [])
  | 2, true => (2, [])
  | 2, false => (1, [false])

private def readMUnary : List Bool → List Bool := scan readMStep (fun _ => []) 0

private def readM (x : List Bool) : ℕ := (readMUnary x).length

private theorem readMUnary_all_false : ∀ (q : Fin 3) (x : List Bool),
    scan readMStep (fun _ => []) q x =
      List.replicate (scan readMStep (fun _ => []) q x).length false
  | _, [] => rfl
  | 0, true :: x => by simpa [scan, readMStep] using readMUnary_all_false 0 x
  | 0, false :: x => by simpa [scan, readMStep] using readMUnary_all_false 1 x
  | 1, true :: x => by simpa [scan, readMStep] using readMUnary_all_false 1 x
  | 1, false :: x => by simpa [scan, readMStep] using readMUnary_all_false 2 x
  | 2, true :: x => by simpa [scan, readMStep] using readMUnary_all_false 2 x
  | 2, false :: x => by
    simp only [scan, readMStep, List.cons_append, List.nil_append, List.length_cons,
      List.replicate_succ]
    exact congrArg (false :: ·) (readMUnary_all_false 1 x)

private theorem scan_readM_rep_true (q : Fin 3) (k : ℕ) (r : List Bool) :
    scan readMStep (fun _ => []) q (List.replicate k true ++ r) =
      scan readMStep (fun _ => []) q r := by
  induction k with
  | zero => rfl
  | succ k ih => fin_cases q <;> simpa [List.replicate_succ, scan, readMStep] using ih

private theorem scan_readM_edgeBits (es : List (ℕ × ℕ)) :
    scan readMStep (fun _ => []) 1 (Cslib.Complexity.Karp.edgeBits es) =
      List.replicate es.length false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h1 : Cslib.Complexity.Karp.edgeBits (e :: es) =
        List.replicate e.1 true ++ (false :: (List.replicate e.2 true ++
        (false :: Cslib.Complexity.Karp.edgeBits es))) := by
      simp [Cslib.Complexity.Karp.edgeBits, List.append_assoc]
    rw [h1, scan_readM_rep_true]
    simp only [scan, readMStep, List.nil_append]
    rw [scan_readM_rep_true]
    simp only [scan, readMStep, List.cons_append, List.nil_append, List.length_cons,
      List.replicate_succ, ih]

private theorem readMUnary_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readMUnary (Cslib.Complexity.Karp.encodeE n es) = List.replicate es.length false := by
  unfold readMUnary
  rw [Cslib.Complexity.Karp.encodeE_eq, scan_readM_rep_true]
  simpa [scan, readMStep] using scan_readM_edgeBits es

private theorem readM_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readM (Cslib.Complexity.Karp.encodeE n es) = es.length := by
  simp [readM, readMUnary_encodeE]

private def readEdgeU (x : List Bool) (k : ℕ) : ℕ :=
  (frameAt (encodeNat (2 * k)) (edgeFrames x)).length

private def readEdgeV (x : List Bool) (k : ℕ) : ℕ :=
  (frameAt (encodeNat (2 * k + 1)) (edgeFrames x)).length

private theorem flatMap_pair_getD_even (es : List (ℕ × ℕ)) (k : ℕ) :
    (es.flatMap fun e => [List.replicate e.1 false, List.replicate e.2 false]).getD (2 * k) [] =
      List.replicate (es.getD k (0, 0)).1 false := by
  induction es generalizing k with
  | nil => simp
  | cons e es ih =>
    cases k with
    | zero => simp
    | succ k =>
      have : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      simpa [this, List.flatMap_cons] using ih k

private theorem flatMap_pair_getD_odd (es : List (ℕ × ℕ)) (k : ℕ) :
    (es.flatMap fun e => [List.replicate e.1 false, List.replicate e.2 false]).getD (2 * k + 1) [] =
      List.replicate (es.getD k (0, 0)).2 false := by
  induction es generalizing k with
  | nil => simp
  | cons e es ih =>
    cases k with
    | zero => simp
    | succ k =>
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      simpa [this, List.flatMap_cons] using ih k

private theorem readEdgeU_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    readEdgeU (Cslib.Complexity.Karp.encodeE n es) k = (es.getD k (0, 0)).1 := by
  simp only [readEdgeU, edgeFrames_encodeE, frameAt, undelimitBlocks_flatten_delimit,
    decode_encodeNat, flatMap_pair_getD_even, List.length_replicate]

private theorem readEdgeV_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    readEdgeV (Cslib.Complexity.Karp.encodeE n es) k = (es.getD k (0, 0)).2 := by
  simp only [readEdgeV, edgeFrames_encodeE, frameAt, undelimitBlocks_flatten_delimit,
    decode_encodeNat, flatMap_pair_getD_odd, List.length_replicate]

private def reduceColToTS (d : ℕ) (x : List Bool) : List Bool :=
  delimit (encodeNat (numVerts d (readN x) (readM x))) ++
    bitEncode (globalEdges d) ++
    (List.range (readN x)).flatMap (fun v => bitEncode (varEdges d v)) ++
    (List.range (readM x)).flatMap (fun k =>
      bitEncode (clauseEdges d (readN x) k (readEdgeU x k, readEdgeV x k)))

private theorem reduceColToTS_encodeE (d n : ℕ) (es : List (ℕ × ℕ)) :
    reduceColToTS d (Cslib.Complexity.Karp.encodeE n es) =
      bitEncode (buildInstance d n es) := by
  have heq : bitEncode (buildInstance d n es) =
      delimit (encodeNat (numVerts d n es.length)) ++
        bitEncode (globalEdges d) ++
        (List.range n).flatMap (fun v => bitEncode (varEdges d v)) ++
        (List.range es.length).flatMap (fun k =>
          bitEncode (clauseEdges d n k (es.getD k (0, 0)))) := by
    change delimit (encodeNat (numVerts d n es.length)) ++ bitEncode (allEdges d n es) = _
    simp only [allEdges, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_assoc,
      List.append_assoc]
  rw [heq]
  simp only [reduceColToTS, readN_encodeE, readM_encodeE, readEdgeU_encodeE, readEdgeV_encodeE,
    Prod.mk.eta]

private theorem isPolyTime_reduceColToTS (d : ℕ) : IsPolyTime (reduceColToTS d) := by
  have hreadN_u : IsPolyTime readNUnary := polyScan readNStep (fun _ => []) false
  have hreadM_u : IsPolyTime readMUnary := polyScan readMStep (fun _ => []) 0
  have hreadN_rep : IsPolyTime fun x => List.replicate (readN x) false := by
    convert hreadN_u using 2 with x; exact (readNUnary_all_false false x).symm
  have hreadM_rep : IsPolyTime fun x => List.replicate (readM x) false := by
    convert hreadM_u using 2 with x; exact (readMUnary_all_false 0 x).symm
  have hreadN_bin : IsPolyTime fun x => encodeNat (readN x) := hreadN_u.comp polyEncodeLength
  have hreadM_bin : IsPolyTime fun x => encodeNat (readM x) := hreadM_u.comp polyEncodeLength
  have hEF : IsPolyTime edgeFrames := (polyScan u2fStep (fun _ => []) ()).comp polyAfterFrame
  have hNV : IsPolyTime fun x => delimit (encodeNat (numVerts d (readN x) (readM x))) := by
    have h := (polyNatAdd (polyNatAdd (polyConst (encodeNat (globalCount d)))
      (polyNatMul hreadN_bin (polyConst (encodeNat (varStride d)))))
      (polyNatMul (polyConst (encodeNat 3)) hreadM_bin)).comp polyDelimit
    simpa only [Function.comp_def, numVerts] using h
  have hG : IsPolyTime fun _ : List Bool => bitEncode (globalEdges d) :=
    polyConst (bitEncode (globalEdges d))
  have hV : IsPolyTime fun x =>
      (List.range (readN x)).flatMap (fun v => bitEncode (varEdges d v)) :=
    polyFlatMapRange hreadN_rep (polyVarEdges d (polyFirstFrame.comp polyEncodeLength))
  have hC : IsPolyTime fun x => (List.range (readM x)).flatMap (fun k =>
      bitEncode (clauseEdges d (readN x) k (readEdgeU x k, readEdgeV x k))) := by
    have hk : IsPolyTime fun s => encodeNat (firstFrame s).length :=
      polyFirstFrame.comp polyEncodeLength
    have hn : IsPolyTime fun s => encodeNat (readN (afterFrame s)) :=
      polyAfterFrame.comp hreadN_bin
    have h2k : IsPolyTime fun s => encodeNat (2 * (firstFrame s).length) :=
      polyNatMul (polyConst (encodeNat 2)) hk
    have h2k1 : IsPolyTime fun s => encodeNat (2 * (firstFrame s).length + 1) :=
      polyNatAdd h2k (polyConst (encodeNat 1))
    have hEFs : IsPolyTime fun s => edgeFrames (afterFrame s) := polyAfterFrame.comp hEF
    have hu : IsPolyTime fun s => encodeNat (readEdgeU (afterFrame s) (firstFrame s).length) :=
      (polyFrameAt h2k hEFs).comp polyEncodeLength
    have hv : IsPolyTime fun s => encodeNat (readEdgeV (afterFrame s) (firstFrame s).length) :=
      (polyFrameAt h2k1 hEFs).comp polyEncodeLength
    exact polyFlatMapRange hreadM_rep (polyClauseEdges d hn hk hu hv)
  exact polyAppend (polyAppend (polyAppend hNV hG) hV) hC

private theorem reduceCol_wellFormed (x : List Bool) :
    ∃ n es, Cslib.Complexity.Karp.reduceCol x = Cslib.Complexity.Karp.encodeE n es ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold Cslib.Complexity.Karp.reduceCol
  cases h : Cslib.CookLevin.decodeCNF x with
  | none =>
    exact ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl, by decide⟩
  | some φ =>
    refine ⟨(Cslib.Complexity.Karp.colSt φ).next,
      (Cslib.Complexity.Karp.colSt φ).em.reverse, rfl, ?_⟩
    intro e he
    exact (Cslib.Complexity.Karp.colGood_colSt φ).em_lt e (List.mem_reverse.mp he)

end PolyTime

/-- **SAT reduces to TREE t-SPANNER for every fixed integer `t ≥ 4`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Cai and Corneil (1995); Papoutsakis, Section 1. -/
public theorem satDec_polyManyOneRed_treeTSpanner (t : ℕ) (_ht : 4 ≤ t) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (treeTSpannerDec t) := by
  classical
  let d := t - 2
  have hd : 2 ≤ d := by omega
  have htd : d + 2 = t := by omega
  refine ⟨fun x => reduceColToTS d (Cslib.Complexity.Karp.reduceCol x),
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp (isPolyTime_reduceColToTS d), ?_⟩
  intro x
  dsimp only
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol x]
  obtain ⟨n, es, hx, hes⟩ := reduceCol_wellFormed x
  rw [hx, reduceColToTS_encodeE, ← htd]
  unfold treeTSpannerDec
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  have hwf : WellFormed (buildInstance d n es) := buildInstance_wellFormed hd hes
  have hiff : (WellFormed (buildInstance d n es) ∧
      TreeTSpannerFeasible (d + 2) (buildInstance d n es)) ↔
      (Cslib.Complexity.Karp.edgeGraph n es).Colorable 3 := by
    rw [and_iff_right hwf, Cslib.Complexity.Karp.colorable_iff_exists_colProper hes]
    exact ⟨colProper_of_feasible hd hes, fun ⟨c, hc⟩ => feasible_of_colProper hd hes hc⟩
  apply Bool.eq_iff_iff.mpr
  rw [Cslib.Complexity.Karp.col3Dec_encodeE_eq_true, decide_eq_true_iff,
    and_iff_right (fun e he => ⟨(hes e he).1, (hes e he).2.1⟩)]
  exact hiff.symm

end MetaMathlibExt.Complexity.NPComplete.TreeTSpanner
