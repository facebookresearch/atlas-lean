/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Long paths in sparse random graphs (Erdős Problem 900)

Erdős Problem 900: there is a function `f : (1/2, ∞) → ℝ` such that `f(c) → 0` as `c → 1/2` and
`f(c) → 1` as `c → ∞`, and every random graph with `n` vertices and `c n` edges has (with high
probability) a path of length at least `f(c) n`.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Cast
import MathlibExt.Probability.Distributions.Hypergeometric

@[expose] public section

namespace MathlibExt.GraphTheory.RandomGraphLongPathErdosProblem900Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #900, https://www.erdosproblems.com/900 (status
PROVED). UnsolvedMath record UM-30007077 (`EP-900`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The random graph is the uniform model `G(n, ⌊c n⌋)` on `Fin n`; with high probability is probability
tending to `1`. `f(c) > 0` for every `c > 1/2` is required: without it `f ≤ 0` near `1/2` would make
the statement empty there. A path of length `L` has `L` edges. formal-conjectures has no statement
of this problem.
-/

open Classical in
/-- The proportion of the graphs on `Fin n` with exactly `m` edges (the uniform model `G(n, m)`)
that contain a path of length at least `x`. For `m > n.choose 2` there is no such graph, and the
value `0` is a convention (division by zero). -/
noncomputable def longPathProportion (n m : ℕ) (x : ℝ) : ℝ :=
  ((Finset.univ.filter fun G : SimpleGraph (Fin n) => G.edgeFinset.card = m ∧
      ∃ (u v : Fin n) (p : G.Walk u v), p.IsPath ∧ x ≤ p.length).card : ℝ) /
    (Finset.univ.filter fun G : SimpleGraph (Fin n) => G.edgeFinset.card = m).card

/-- Erdős Problem 900: there is `f` with `f(c) > 0` for `c > 1/2`, `f(c) → 0` as `c → 1/2⁺` and
`f(c) → 1` as `c → ∞`, such that for every `c > 1/2` the random graph with `n` vertices and
`⌊c n⌋` edges has a path of length at least `f(c) n` with probability tending to `1`. -/
def randomGraphLinearPath : Prop :=
  ∃ f : ℝ → ℝ, (∀ c, 1 / 2 < c → 0 < f c) ∧
    Filter.Tendsto f (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0) ∧
    Filter.Tendsto f Filter.atTop (nhds 1) ∧
    ∀ c : ℝ, 1 / 2 < c →
      Filter.Tendsto (fun n : ℕ => longPathProportion n ⌊c * n⌋₊ (f c * n)) Filter.atTop (nhds 1)

open Finset SimpleGraph Filter Topology ProbabilityTheory

/-
We allow K queries of potential edges during depth-first search. Each positive
answer adds a new vertex. Once the visited set has size a, all pairs joining finished to
undiscovered vertices have already been queried, so the stack must be long when
K < (a - x - 1)(n - a). Thus graphs with no long path yield fewer than a hits.

To account for adaptivity, bound the number of such graphs recursively, splitting
on the next query. The same recurrence counts strings with fewer than a hits in
their first K positions. Dividing by the number of m-edge graphs gives precisely
a hypergeometric tail, which is small if a is well below the mean mK / (n choose 2).
-/

-- Number of completions of a search with `q` questions left and `b` edges never
-- queried, `r` more edges to place, and fewer than `a` positive answers in total.
private def shortCount (b q r p a : ℕ) : ℕ :=
  ∑ j ∈ range (r + 1), if p + j < a then q.choose j * b.choose (r - j) else 0

private lemma shortCount_succ (b q r p a : ℕ) :
    shortCount b (q + 1) (r + 1) p a =
      shortCount b q r (p + 1) a + shortCount b q (r + 1) p a := by
  unfold shortCount
  rw [sum_range_succ', sum_range_succ' _ (r + 1), ← add_assoc, ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [Nat.choose_succ_succ', show p + 1 + i = p + (i + 1) by omega,
      Nat.add_sub_add_right, add_mul]
    split <;> simp
  · simp

private abbrev Long {n : ℕ} (G : SimpleGraph (Fin n)) (x : ℝ) :=
  ∃ (u v : Fin n) (w : G.Walk u v), w.IsPath ∧ x ≤ w.length

private lemma chainWalk {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} {l : List (Fin n)}
    (h : (v :: l).IsChain G.Adj) : ∃ w, ∃ p : G.Walk v w, p.support = v :: l := by
  induction l generalizing v with
  | nil => exact ⟨v, .nil, rfl⟩
  | cons w l ih =>
    obtain ⟨hvw, h'⟩ := List.isChain_cons_cons.mp h
    obtain ⟨u, p, hp⟩ := ih h'
    exact ⟨u, .cons hvw p, by rw [Walk.support_cons, hp]⟩

-- At the first visit to the a-th vertex every pair from a finished vertex
-- to an undiscovered one has been queried. A short stack would cost too many queries.
private lemma visited_lt {n K a : ℕ} {x : ℝ} (hx : 0 < x) (ha : a < n)
    (hcut : (K : ℝ) < (a - x - 1) * (n - (a : ℝ)))
    {G : SimpleGraph (Fin n)} (hbad : ¬Long G x)
    {Q : Finset (Sym2 (Fin n))} {U : Finset (Fin n)} {l : List (Fin n)}
    (hq : #Q ≤ K) (hu : n ≤ a + #U) (hl : l.Nodup)
    (hd : ∀ v ∈ l, v ∉ U) (hc : l.IsChain G.Adj)
    (hs : ∀ v ∉ U, v ∉ l → ∀ w ∈ U, s(v, w) ∈ Q) : n < a + #U := by
  have hlen : (l.length : ℝ) < x + 1 := by
    cases l with
    | nil => simpa using (show (0 : ℝ) < x + 1 by linarith)
    | cons v l =>
      obtain ⟨w, p, hp⟩ := chainWalk hc
      have hp' : (p.length : ℝ) < x :=
        lt_of_not_ge fun h => hbad ⟨v, w, p, p.isPath_def.mpr (hp.symm ▸ hl), h⟩
      rw [← hp, Walk.length_support, Nat.cast_add, Nat.cast_one]
      exact add_lt_add_left hp' _
  by_contra! h
  have hu' : #U = n - a := by omega
  let S := Uᶜ \ l.toFinset
  have hsub : l.toFinset ⊆ Uᶜ := fun v hv => mem_compl.mpr (hd v (List.mem_toFinset.mp hv))
  have hS : #S + l.length = a := by
    have hle := card_le_card hsub
    rw [List.toFinset_card_of_nodup hl, card_compl, Fintype.card_fin] at hle
    dsimp [S]
    rw [card_sdiff_of_subset hsub, List.toFinset_card_of_nodup hl, card_compl, Fintype.card_fin]
    omega
  have hpairs : #S * #U ≤ #Q := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun z : Fin n × Fin n => s(z.1, z.2)) ?_ ?_
    · rintro ⟨v, w⟩ hz
      obtain ⟨hv, hw⟩ := mem_product.mp hz
      obtain ⟨hv', hv''⟩ := mem_sdiff.mp hv
      exact hs v (mem_compl.mp hv') (by simpa using hv'') w hw
    · rintro ⟨v, w⟩ hv ⟨y, z⟩ hy he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (mem_compl.mp (mem_sdiff.mp (mem_product.mp hv).1).1
          (mem_product.mp hy).2).elim
  have hs' : (#S : ℝ) + l.length = a := by exact_mod_cast hS
  have hu'' : (#U : ℝ) = n - (a : ℝ) := by rw [hu', Nat.cast_sub ha.le]
  apply hcut.not_ge
  rw [← hu'']
  calc
    _ ≤ (#S : ℝ) * #U := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (K : ℝ) := by exact_mod_cast hpairs.trans hq

-- The unqueried portion of the edge set determines the graph within this branch.
open Classical in
private lemma completion_bound {n r : ℕ} {F : Finset (SimpleGraph (Fin n))}
    {Q : Finset (Sym2 (Fin n))} (hQ : Q ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset)
    (hag : ∀ G ∈ F, ∀ H ∈ F, ∀ e ∈ Q, e ∈ G.edgeFinset ↔ e ∈ H.edgeFinset)
    (hr : ∀ G ∈ F, #(G.edgeFinset \ Q) = r) : #F ≤ (n.choose 2 - #Q).choose r := by
  have he : #(⊤ : SimpleGraph (Fin n)).edgeFinset = n.choose 2 := by
    simpa only [Fintype.card_fin] using card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  rw [← he, ← card_sdiff_of_subset hQ, ← card_powersetCard]
  refine card_le_card_of_injOn (fun G : SimpleGraph (Fin n) => G.edgeFinset \ Q) ?_ ?_
  · intro G hG
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (edgeFinset_mono le_top) (Subset.refl _),
      hr G hG⟩
  · intro G hG H hH he
    apply edgeFinset_inj.mp
    apply Finset.ext
    intro e
    by_cases h : e ∈ Q
    · exact hag _ hG _ hH e h
    · simpa [h] using (Finset.ext_iff.mp he e)

-- Depth-first search. All graphs in F agree on the answers to the queries Q.
-- U is the set of undiscovered vertices; l is the current search path, top first.
open Classical in
private lemma dfs {n K a b : ℕ} {x : ℝ} (hx : 0 < x) (ha : a < n)
    (hN : n.choose 2 = b + K) (hcut : (K : ℝ) < (a - x - 1) * (n - (a : ℝ)))
    (F : Finset (SimpleGraph (Fin n))) (Q : Finset (Sym2 (Fin n)))
    (U : Finset (Fin n)) (l : List (Fin n)) (q r p : ℕ)
    (hbad : ∀ G ∈ F, ¬Long G x) (hQ : Q ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset)
    (hag : ∀ G ∈ F, ∀ H ∈ F, ∀ e ∈ Q, e ∈ G.edgeFinset ↔ e ∈ H.edgeFinset)
    (hr : ∀ G ∈ F, #(G.edgeFinset \ Q) = r) (hq : #Q + q = K)
    (hp : p + #U ≤ n) (hu : n ≤ a + #U) (hl : l.Nodup)
    (hd : ∀ v ∈ l, v ∉ U) (hc : ∀ G ∈ F, l.IsChain G.Adj)
    (hs : ∀ v ∉ U, v ∉ l → ∀ w ∈ U, s(v, w) ∈ Q)
    (fuel : ℕ) (hf : q + 2 * #U + l.length ≤ fuel) :
    #F ≤ shortCount b q r p a := by
  induction fuel generalizing F Q U l q r p with
  | zero =>
    omega
  | succ fuel ih =>
    obtain hF | ⟨G, hG⟩ := F.eq_empty_or_nonempty
    · simp [hF]
    have hu' := visited_lt hx ha hcut (hbad G hG) (by omega : #Q ≤ K) hu hl hd (hc G hG) hs
    have hpa : p < a := by omega
    have hh := completion_bound hQ hag hr
    cases q with
    | zero =>
      rw [show n.choose 2 - #Q = b by omega] at hh
      simpa [shortCount, sum_range_succ', hpa] using hh
    | succ q =>
      cases r with
      | zero => simpa [shortCount, hpa] using hh
      | succ r =>
        cases l with
        | nil =>
          -- Start a fresh tree.
          obtain ⟨v, hv⟩ := card_pos.mp (show 0 < #U by omega)
          have he := card_erase_add_one hv
          refine ih F Q (U.erase v) [v] (q + 1) (r + 1) p hbad hQ hag hr hq
            (by omega) (by omega) (by simp) (by simp) (by simp) ?_ (by simp at hf ⊢; omega)
          intro y hy hyl z hz
          have hyv : y ≠ v := by simpa using hyl
          exact hs y (fun h => hy (mem_erase.mpr ⟨hyv, h⟩)) (by simp) z (mem_erase.mp hz).2
        | cons v l =>
          by_cases h : ∀ w ∈ U, s(v, w) ∈ Q
          · -- Pop a vertex with no remaining questions.
            refine ih F Q U l (q + 1) (r + 1) p hbad hQ hag hr hq hp hu
              (List.nodup_cons.mp hl).2 (fun w hw => hd w (by simp [hw]))
              (fun H hH => (hc H hH).tail) ?_ (by simp only [List.length_cons] at hf; omega)
            intro y hy hyl z hz
            by_cases hyv : y = v
            · exact hyv.symm ▸ h z hz
            · exact hs y hy (by simp [hyv, hyl]) z hz
          push Not at h
          obtain ⟨w, hw, he⟩ := h
          let e := s(v, w)
          have hv := hd v (by simp)
          have hvw : v ≠ w := fun h => hv (h.symm ▸ hw)
          have hwe := card_erase_add_one hw
          have hn : e ∉ Q := he
          have hQ' : insert e Q ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
            insert_subset (mem_edgeFinset.mpr ((mem_edgeSet _).mpr ((top_adj v w).mpr hvw))) hQ
          have hq' : #(insert e Q) + q = K := by rw [card_insert_of_notMem hn]; omega
          let P := fun H : SimpleGraph (Fin n) => e ∈ H.edgeFinset
          rw [← card_filter_add_card_filter_not (s := F) P, shortCount_succ]
          apply Nat.add_le_add
          · -- A positive answer pushes the new vertex.
            refine ih _ (insert e Q) (U.erase w) (w :: v :: l) q r (p + 1)
              (fun H hH => hbad H (mem_filter.mp hH).1) hQ' ?_ ?_ hq'
              (by omega) (by omega) ?_ ?_ ?_ ?_ (by simp only [List.length_cons] at hf ⊢; omega)
            · intro H hH J hJ f hf'
              rcases mem_insert.mp hf' with rfl | hf'
              · exact iff_of_true (mem_filter.mp hH).2 (mem_filter.mp hJ).2
              · exact hag H (mem_filter.mp hH).1 J (mem_filter.mp hJ).1 f hf'
            · intro H hH
              obtain ⟨hHF, hHP⟩ := mem_filter.mp hH
              have hmem : e ∈ H.edgeFinset \ Q := mem_sdiff.mpr ⟨hHP, hn⟩
              rw [sdiff_insert, card_erase_of_mem hmem, hr H hHF]
              exact Nat.add_sub_cancel _ _
            · exact List.nodup_cons.mpr ⟨fun hw' => hd w hw' hw, hl⟩
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · exact notMem_erase _ _
              · exact fun hy' => hd y hy (mem_erase.mp hy').2
            · intro H hH
              obtain ⟨hHF, hHP⟩ := mem_filter.mp hH
              exact List.IsChain.cons_cons ((mem_edgeSet H).mp (mem_edgeFinset.mp hHP)).symm
                (hc H hHF)
            · intro y hy hyl z hz
              rw [List.mem_cons, not_or] at hyl
              exact mem_insert_of_mem (hs y (fun h => hy (mem_erase.mpr ⟨hyl.1, h⟩)) hyl.2 z
                (mem_erase.mp hz).2)
          · -- A negative answer changes only the query set and the family.
            refine ih _ (insert e Q) U (v :: l) q (r + 1) p
              (fun H hH => hbad H (mem_filter.mp hH).1) hQ' ?_ ?_ hq' hp hu hl hd
              (fun H hH => hc H (mem_filter.mp hH).1)
              (fun y hy hyl z hz => mem_insert_of_mem (hs y hy hyl z hz)) (by omega)
            · intro H hH J hJ f hf'
              rcases mem_insert.mp hf' with rfl | hf'
              · exact iff_of_false (mem_filter.mp hH).2 (mem_filter.mp hJ).2
              · exact hag H (mem_filter.mp hH).1 J (mem_filter.mp hJ).1 f hf'
            · intro H hH
              obtain ⟨hHF, hHP⟩ := mem_filter.mp hH
              rw [sdiff_insert_of_notMem (show e ∉ H.edgeFinset from hHP), hr H hHF]

open Classical in
private lemma graphCount (n m : ℕ) :
    #{G : SimpleGraph (Fin n) | #G.edgeFinset = m} = (n.choose 2).choose m := by
  let E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hE : #E = n.choose 2 := by
    simpa only [Fintype.card_fin] using card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  rw [← hE, ← card_powersetCard]
  refine card_bij (fun G _ => G.edgeFinset) (fun G hG =>
    mem_powersetCard.mpr ⟨edgeFinset_mono le_top, (mem_filter.mp hG).2⟩)
    (fun _ _ _ _ h => edgeFinset_inj.mp h) ?_
  intro S hS
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hS
  let G := fromEdgeSet (S : Set (Sym2 (Fin n)))
  have he : ∀ H : SimpleGraph (Fin n), H.edgeSet = G.edgeSet → H.edgeFinset = S := by
    intro H hH
    apply Finset.ext
    intro e
    rw [mem_edgeFinset, hH, show G.edgeSet = _ from edgeSet_fromEdgeSet _, Set.mem_sdiff]
    exact ⟨fun h => h.1, fun h => ⟨h, by
      have := mem_edgeFinset.mp (hs h)
      rwa [edgeSet_top] at this⟩⟩
  exact ⟨G, mem_filter.mpr ⟨mem_univ _, (congrArg Finset.card (he G rfl)).trans hc⟩, he G rfl⟩

private lemma tailBound {N K m a : ℕ} (hN : 1 < N) (hK : K ≤ N) (hm : m ≤ N)
    (hgap : (a : ℝ) < (m : ℝ) * K / N) :
    (shortCount (N - K) K m 0 a : ℝ) / N.choose m ≤
      2 * m / ((m : ℝ) * K / N - a) ^ 2 := by
  apply (le_div_iff₀ (pow_pos (sub_pos.mpr hgap) 2)).mpr
  rw [shortCount, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
  refine le_trans ?_ ((sum_sq_sub_mean_mul_hypergeometricReal hN hK hm).le.trans ?_)
  · apply sum_le_sum
    intro j hj
    have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    have hpos := hypergeometricReal_nonneg N K m j
    split
    next hj' =>
      have hja : (j : ℝ) < a := by exact_mod_cast (show j < a by omega)
      rw [Nat.cast_mul, ← hypergeometricReal_of_le hjm, mul_comm]
      apply mul_le_mul_of_nonneg_right _ hpos
      rw [sub_sq_comm (j : ℝ)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    next => simp only [Nat.cast_zero, zero_div, zero_mul]; positivity
  · have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hk : (K : ℝ) ≤ N := by exact_mod_cast hK
    have hm' : (m : ℝ) ≤ N := by exact_mod_cast hm
    apply (div_le_iff₀ (mul_pos (by positivity) (by linarith))).mpr
    calc
      _ ≤ (m : ℝ) * N * N * N := by gcongr <;> linarith
      _ ≤ 2 * (m : ℝ) * ((N : ℝ) ^ 2 * (N - 1 : ℝ)) := by
        linear_combination (m : ℝ) * N ^ 2 * hn

private lemma pathBounds {n K m a : ℕ} {x : ℝ} (hx : 0 < x) (ha : a < n)
    (hN : 1 < n.choose 2) (hK : K ≤ n.choose 2) (hm : m ≤ n.choose 2)
    (hcut : (K : ℝ) < (a - x - 1) * (n - (a : ℝ)))
    (hgap : (a : ℝ) < (m : ℝ) * K / n.choose 2) :
    1 - 2 * m / ((m : ℝ) * K / n.choose 2 - a) ^ 2 ≤ longPathProportion n m x ∧
      longPathProportion n m x ≤ 1 := by
  classical
  let F := univ.filter (fun G : SimpleGraph (Fin n) => #G.edgeFinset = m)
  let bad := F.filter (fun G => ¬Long G x)
  have hb : #bad ≤ shortCount (n.choose 2 - K) K m 0 a := by
    refine dfs hx ha (Nat.sub_add_cancel hK).symm hcut bad ∅ univ [] K m 0
      (fun G hG => (mem_filter.mp hG).2) (empty_subset _) (by simp) ?_ (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (K + 2 * n) (by simp)
    intro G hG
    rw [sdiff_empty]
    exact (mem_filter.mp (mem_filter.mp hG).1).2
  have hF : #F = (n.choose 2).choose m := graphCount n m
  have hpos : (0 : ℝ) < #F := by rw [hF]; exact_mod_cast Nat.choose_pos hm
  have hsum : (F.filter (fun G => Long G x)).card + #bad = #F :=
    card_filter_add_card_filter_not _
  have he : longPathProportion n m x = 1 - (#bad : ℝ) / #F := by
    have he' : (#(F.filter (fun G => Long G x)) : ℝ) + #bad = #F := by exact_mod_cast hsum
    rw [← div_self hpos.ne', ← sub_div, ← eq_sub_of_add_eq he']
    simp only [F, filter_filter, longPathProportion, Long]
  rw [he]
  refine ⟨sub_le_sub_left ?_ _, sub_le_self _ (by positivity)⟩
  rw [hF]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)).trans
    (tailBound hN hK hm hgap)

private lemma scaledFloor {d : ℝ} (hd : 0 < d) {u : ℕ → ℝ} (h : Tendsto u atTop atTop) :
    Tendsto (fun n => (⌊d * u n⌋₊ : ℝ) / u n) atTop (𝓝 d) := by
  have he := (tendsto_nat_floor_div_atTop.comp (h.const_mul_atTop hd)).mul_const d
  rw [one_mul] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [mul_comm d (u n), ← div_div, div_mul_cancel₀ _ hd.ne']

-- Normalise the edge budget by n and the query budget by n². The two strict
-- inequalities leave room for rounding and for one fewer edge than vertices.
private lemma pathLimit {c f a t : ℝ} (hc : 0 < c) (hf : 0 < f) (ha : 0 < a)
    (ha' : a < 1) (ht : 0 < t) (ht' : t < 1 / 2)
    (hcut : t < (a - f) * (1 - a)) (hgap : a < 2 * c * t) :
    Tendsto (fun n : ℕ => longPathProportion n ⌊c * n⌋₊ (f * n)) atTop (𝓝 1) := by
  let m (n : ℕ) := ⌊c * n⌋₊
  let K (n : ℕ) := ⌊t * (n : ℝ) ^ 2⌋₊
  let A (n : ℕ) := ⌊a * n⌋₊
  let μ (n : ℕ) := (m n : ℝ) * K n / n.choose 2
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n := hn.eventually (eventually_gt_atTop 0)
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 c) := scaledFloor hc hn
  have hA : Tendsto (fun n : ℕ => (A n : ℝ) / n) atTop (𝓝 a) := scaledFloor ha hn
  have hK : Tendsto (fun n : ℕ => (K n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 t) :=
    scaledFloor ht ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn)
  have hm₂ : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [div_div, sq] using hm.div_atTop hn
  have hN : Tendsto (fun n : ℕ => (n.choose 2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
    have h := (h1.sub (h1.div_atTop hn)).div_const 2
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hpos] with n hn'
    rw [Nat.cast_choose_two]
    field_simp
  have hμ : Tendsto (fun n : ℕ => μ n / n) atTop (𝓝 (2 * c * t)) := by
    have h := (hm.mul hK).div hN (by norm_num)
    rw [show c * t / (1 / 2) = 2 * c * t by ring] at h
    refine h.congr' ?_
    filter_upwards [hpos] with n hn'
    dsimp only [μ]
    rw [Pi.div_apply, ← mul_div_assoc, div_div_div_cancel_right₀ (by positivity : (n : ℝ) ^ 2 ≠ 0)]
    ring
  have hcap : Tendsto (fun n : ℕ =>
      ((A n : ℝ) - f * n - 1) * ((n : ℝ) - A n) / (n : ℝ) ^ 2) atTop
      (𝓝 ((a - f) * (1 - a))) := by
    have h := ((hA.sub (tendsto_const_nhds (x := f))).sub (h1.div_atTop hn)).mul (h1.sub hA)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hpos] with n hn'
    field_simp
  have herr : Tendsto (fun n : ℕ => 2 * (m n : ℝ) / (μ n - A n) ^ 2) atTop (𝓝 0) := by
    have h := (hm₂.const_mul 2).div ((hμ.sub hA).pow 2) (pow_ne_zero _ (sub_pos.mpr hgap).ne')
    rw [mul_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [hpos] with n hn'
    rw [Pi.div_apply, ← mul_div_assoc, ← sub_div, div_pow,
      div_div_div_cancel_right₀ (by positivity)]
  have hb : ∀ᶠ n : ℕ in atTop,
      1 - 2 * (m n : ℝ) / (μ n - A n) ^ 2 ≤ longPathProportion n (m n) (f * n) ∧
      longPathProportion n (m n) (f * n) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 3, hpos, hA.eventually_lt_const ha',
      hK.eventually_lt hN ht', hm₂.eventually_lt hN (by norm_num),
      hK.eventually_lt hcap hcut, hA.eventually_lt hμ hgap] with n h3 hn' hA' hK' hm' ht'' hg
    have hn₂ := pow_pos hn' 2
    apply pathBounds (K := K n) (a := A n) (mul_pos hf hn')
    · exact_mod_cast (div_lt_one hn').mp hA'
    · exact lt_of_lt_of_le (by decide : 1 < Nat.choose 3 2) (Nat.choose_le_choose 2 h3)
    · exact_mod_cast ((div_lt_div_iff_of_pos_right hn₂).mp hK').le
    · exact_mod_cast ((div_lt_div_iff_of_pos_right hn₂).mp hm').le
    · exact (div_lt_div_iff_of_pos_right hn₂).mp ht''
    · exact (div_lt_div_iff_of_pos_right hn').mp hg
  have h := h1.sub herr
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h h1 (hb.mono fun _ => And.left)
    (hb.mono fun _ => And.right)

private lemma parameters {c : ℝ} (hc : 1 / 2 < c) :
    let a := 1 - 1 / Real.sqrt (2 * c)
    0 < a ∧ a < 1 ∧ ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧
      t < (a - a ^ 3) * (1 - a) ∧ a < 2 * c * t := by
  let d := Real.sqrt (2 * c)
  have h1 : 1 < d := by
    simpa [d] using Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)
      (show 1 < 2 * c by linarith)
  have hd : 0 < d := by linarith
  let a := 1 - 1 / d
  have ha : 0 < a := sub_pos.mpr ((div_lt_iff₀ hd).mpr (by linarith))
  have ha' : a < 1 := sub_lt_self 1 (by positivity)
  have hc' : 0 < 2 * c := by linarith
  have he : 2 * c * (1 - a) ^ 2 = 1 := by
    have hs : d ^ 2 = 2 * c := Real.sq_sqrt hc'.le
    dsimp [a]
    rw [sub_sub_cancel, div_pow, hs]
    field_simp
  have he' : a / (2 * c) < (a - a ^ 3) * (1 - a) := by
    apply (div_lt_iff₀ hc').mpr
    calc
      a < a * (1 + a) := by nlinarith
      _ = (a - a ^ 3) * (1 - a) * (2 * c) := by
        linear_combination -a * (1 + a) * he
  obtain ⟨t, ht, ht'⟩ := exists_between he'
  refine ⟨ha, ha', t, lt_trans (div_pos ha hc') ht, ?_, ht', ?_⟩
  · have h := mul_pos (pow_pos ha 3) (sub_pos.mpr ha')
    nlinarith [sq_nonneg (a - 1 / 2)]
  · rw [mul_comm (2 * c) t]
    exact (div_lt_iff₀ hc').mp ht

private lemma lowerLimit :
    Tendsto (fun c : ℝ => (1 - 1 / Real.sqrt (2 * c)) ^ 3) (𝓝[>] (1 / 2)) (𝓝 0) := by
  have hi : Tendsto (fun c : ℝ => c) (𝓝[>] (1 / 2)) (𝓝 (1 / 2)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun c : ℝ => Real.sqrt (2 * c)) (𝓝[>] (1 / 2)) (𝓝 1) := by
    simpa using (hi.const_mul 2).sqrt
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div h one_ne_zero)).pow 3

private lemma upperLimit :
    Tendsto (fun c : ℝ => (1 - 1 / Real.sqrt (2 * c)) ^ 3) atTop (𝓝 1) := by
  have h := Real.tendsto_sqrt_atTop.comp
    (tendsto_id.atTop_mul_const (show (0 : ℝ) < 2 by norm_num))
  simpa [Function.comp_def, mul_comm] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h)).pow 3

/--
Resolved true: Ajtai, Komlós and Szemerédi proved that a random graph with `(1 + ε) n / 2` edges has
a path of length `c n` with probability tending to `1`, settling Erdős's conjecture (Szemerédi had
believed the longest path is `o(n)`), and, as Frieze records, they and Fernandez de la Vega showed
that the attainable proportion tends to `1` as the edge density grows; erdosproblems.com/900 lists
the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #900,
https://www.erdosproblems.com/900 (status PROVED); resolution: M. Ajtai, J. Komlós and E. Szemerédi,
The longest path in a random graph, Combinatorica 1 (1981), 1-12; A. M. Frieze, On large matchings
and cycles in sparse random graphs, Discrete Math. 59 (1986), 243-256, AKS abstract: a random graph
with (1 + ε) n/2 edges contains a path of length cn, settling a conjecture of Erdős; Frieze, Section
1: 'Ajtai, Komlós and Szemerédi and Fernandez de la Vega showed that β(c) → 1 as c → ∞', β(c) being
the supremum of the β such that G(n, c/n) almost surely has a cycle on at least βn vertices, and
Frieze's Theorem 1.2 gives β(c) = 1 - (1 + ε(c)) c e^{-c}, https://doi.org/10.1007/BF02579172.
-/
public theorem randomGraphLinearPath_holds : randomGraphLinearPath := by
  refine ⟨fun c => (1 - 1 / Real.sqrt (2 * c)) ^ 3, fun c hc =>
    pow_pos (parameters hc).1 _, lowerLimit, upperLimit, ?_⟩
  intro c hc
  obtain ⟨ha, ha', t, ht, ht', hcut, hgap⟩ := parameters hc
  exact pathLimit (by linarith) (pow_pos ha 3) ha ha' ht ht' hcut hgap

end MathlibExt.GraphTheory.RandomGraphLongPathErdosProblem900Wanted
