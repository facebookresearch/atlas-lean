/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LocalConnectionGame
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

public section

namespace MathlibExt.GameTheory.LocalConnection

open Finset SimpleGraph
open scoped ENNReal NNReal

variable {V : Type*} [Fintype V]

private noncomputable def m (G : SimpleGraph V) : ℝ := Nat.card G.edgeSet
private noncomputable def value (a : ℝ≥0) (G : SimpleGraph V) : ℝ :=
  a * m G + ∑ u, ∑ v, (G.dist u v : ℝ)

private theorem value_nn (a : ℝ≥0) (G : SimpleGraph V) : 0 ≤ value a G := by
  unfold value m; positivity

private theorem cost_connected (a : ℝ≥0) (G : SimpleGraph V) (h : G.Connected) :
    networkCost a G = ENNReal.ofReal (value a G) := by
  unfold value networkCost m totalDistance distanceCost
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul a.coe_nonneg,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  simp only [ENNReal.ofReal_coe_nnreal]
  congr 1
  apply sum_congr rfl; intro u _
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  apply sum_congr rfl; intro v _
  rw [← (h u v).coe_dist_eq_edist, ENat.toENNReal_coe, ENNReal.ofReal_natCast]

private theorem cost_disconnected [Nonempty V] (a : ℝ≥0) (G : SimpleGraph V) (h : ¬G.Connected) :
    networkCost a G = ⊤ := by
  have hn : ¬∀ u v, G.Reachable u v := fun e => h ⟨e⟩
  push Not at hn; obtain ⟨u,v,h⟩ := hn
  have dm : distanceCost G u = ⊤ := ENNReal.sum_eq_top.mpr
    ⟨v, mem_univ _, by rw [edist_eq_top_of_not_reachable h, ENat.toENNReal_top]⟩
  have td : totalDistance G = ⊤ := ENNReal.sum_eq_top.mpr ⟨u, mem_univ _, dm⟩
  simp [networkCost, td]

private noncomputable def base (G : SimpleGraph V) (u v : V) : ℝ := by
  classical exact 2 - (if u = v then 2 else 0) - (if G.Adj u v then 1 else 0)

omit [Fintype V] in
private theorem pair_bound (G : SimpleGraph V) (h : G.Connected) (u v : V) :
    base G u v ≤ G.dist u v ∧ (base G u v = G.dist u v ↔ G.dist u v ≤ 2) := by
  classical
  by_cases eq : u = v
  · subst v; simp [base]
  by_cases edge : G.Adj u v
  · norm_num [base, eq, edge, dist_eq_one_iff_adj.mpr edge]
  have nz : G.dist u v ≠ 0 := by
    intro hd; apply eq; apply (edist_eq_zero_iff (G := G)).mp
    rw [← (h u v).coe_dist_eq_edist, hd]; rfl
  have no := mt (dist_eq_one_iff_adj (G := G) (u := u) (v := v)).mp edge
  simp only [base, ite_eq_right eq, ite_eq_right edge, sub_zero]
  exact ⟨by exact_mod_cast (show 2 ≤ G.dist u v by omega), by norm_cast; omega⟩

private theorem base_sum (G : SimpleGraph V) : (∑ u, ∑ v, base G u v) =
    2 * (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * m G := by
  classical
  have row (u : V) : ∑ v, base G u v = (Fintype.card V : ℝ) * 2 - 2 - G.degree u := by
    simp only [base, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq, mem_univ,
      ite_true, sum_boole, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]
  simp_rw [row]; rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hs := congrArg Nat.cast (α := ℕ) (β := ℝ) G.sum_degrees_eq_twice_card_edges
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, edgeFinset_card] at hs
  rw [hs]; simp only [m, Nat.card_eq_fintype_card]; ring

private noncomputable def lower (a : ℝ≥0) (G : SimpleGraph V) : ℝ :=
  ((a : ℝ) - 2) * m G + 2 * (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ)

private theorem price_bound (a : ℝ≥0) (G : SimpleGraph V) (h : G.Connected) :
    lower a G ≤ value a G ∧ (value a G = lower a G ↔ ∀ u v, G.dist u v ≤ 2) := by
  let e (u v : V) := (G.dist u v : ℝ) - base G u v
  have en u v : 0 ≤ e u v := sub_nonneg.mpr (pair_bound G h u v).1
  have sn u : 0 ≤ ∑ v, e u v := sum_nonneg fun v _ => en u v
  have S := sum_nonneg (fun u (_ : u ∈ univ) => sn u)
  have id : (∑ u, ∑ v, e u v) = value a G - lower a G := by
    simp only [e, sum_sub_distrib, base_sum, value, lower]; ring
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he u v
    have h₁ := (sum_eq_zero_iff_of_nonneg (fun u _ => sn u)).mp (show (∑ u, ∑ v, e u v) = 0 by
      linarith) u (mem_univ _)
    have h₂ := (sum_eq_zero_iff_of_nonneg (fun v _ => en u v)).mp h₁ v (mem_univ _)
    exact (pair_bound G h u v).2.mp (sub_eq_zero.mp h₂).symm
  · intro hd
    have ez u v : e u v = 0 := sub_eq_zero.mpr ((pair_bound G h u v).2.mpr (hd u v)).symm
    simpa [ez] using id.symm.trans (by simp [ez] : (∑ u, ∑ v, e u v) = 0) |> sub_eq_zero.mp

omit [Fintype V] in
private theorem star_small (c u v : V) : (starGraph c).dist u v ≤ 2 := by
  let G := starGraph c
  have toC x : G.edist x c ≤ 1 := by
    by_cases eq : x = c
    · subst x; simp
    · exact (edist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨eq, Or.inr rfl⟩)).le
  have h := G.edist_triangle (u := u) (v := c) (w := v)
  rw [edist_comm (G := G) (u := c) (v := v)] at h
  have bound : G.edist u v ≤ (2 : ℕ∞) := h.trans (add_le_add (toC u) (toC v))
  rw [← ((isTree_starGraph c).connected u v).coe_dist_eq_edist] at bound
  exact_mod_cast bound

omit [Fintype V] in
private theorem top_small (u v : V) : (⊤ : SimpleGraph V).dist u v ≤ 2 := by
  by_cases h : u = v
  · subst v; simp
  rw [dist_eq_one_iff_adj.mpr ((top_adj u v).mpr h)]; decide

omit [Fintype V] in
private theorem edge_mono [Finite V] {G H : SimpleGraph V} (h : G ≤ H) : m G ≤ m H := by
  classical
  let _ := Fintype.ofFinite V
  unfold m
  exact_mod_cast (show Nat.card G.edgeSet ≤ Nat.card H.edgeSet by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, ← edgeFinset_card]
    exact card_le_card (edgeFinset_mono h))

private theorem tree_count {G : SimpleGraph V} (ht : G.IsTree) : m G + 1 = Fintype.card V := by
  classical
  have hc := ht.card_edgeFinset; rw [edgeFinset_card, ← Nat.card_eq_fintype_card] at hc
  unfold m
  exact_mod_cast hc

omit [Fintype V] in
private theorem minimal_edges [Finite V] (G : SimpleGraph V) (h : G.Connected) (c : V) :
    m (starGraph c) ≤ m G := by
  let _ := Fintype.ofFinite V
  obtain ⟨T,hT,tree⟩ := h.exists_isTree_le
  have he : m (starGraph c) = m T := by linarith [tree_count tree, tree_count (isTree_starGraph c)]
  exact he.le.trans (edge_mono hT)

/-- **Link price determines whether stars or the complete network are optimal.**
On a finite nonempty set of players, suppose a nonnegative real price $a$ is paid once for
each undirected edge. Add shortest-path distances over all ordered vertex pairs, charging
infinite cost to disconnected pairs. For $a\le 2$, no network costs less than the complete
graph. For $a\ge 2$, no network costs less than a star with any specified center. Both
conclusions apply at price two.

Source: E. Tardos and T. Wexler, [*Network Formation Games and the Potential Function Method*](http://www.cs.cornell.edu/people/eva/agtchap19.pdf),
*Algorithmic Game Theory*, Cambridge University Press, 2007, §19.2.2, Lemma 19.1, p. 488, gives
optimality of stars for prices at least two and the complete graph for prices at most two. The
graph-cost comparison counting each link once, including singleton and disconnected competitors
where applicable, is the formulation here. -/
theorem optimal_complete_or_star (a : ℝ≥0) (c : V) (G : SimpleGraph V) :
    (a ≤ 2 → networkCost a (⊤ : SimpleGraph V) ≤ networkCost a G) ∧
    (2 ≤ a → networkCost a (starGraph c) ≤ networkCost a G) := by
  classical
  let _ : Nonempty V := ⟨c⟩
  by_cases h : G.Connected
  · have low := (price_bound a G h).1
    have ct : (⊤ : SimpleGraph V).Connected := connected_top
    have ht := (price_bound a _ ct).2.mpr top_small
    have hs := (price_bound a _ (isTree_starGraph c).connected).2.mpr (star_small c)
    simp only [cost_connected _ _ h, cost_connected _ _ ct,
      cost_connected _ _ (isTree_starGraph c).connected,
      ENNReal.ofReal_le_ofReal_iff (value_nn a G)]
    constructor
    · intro ha; rw [ht]; apply le_trans _ low
      dsimp only [lower]; have ep := edge_mono (G := G) (H := ⊤) le_top
      have hα : (a : ℝ) ≤ 2 := by exact_mod_cast ha
      nlinarith [mul_nonneg (sub_nonneg.mpr hα) (sub_nonneg.mpr ep)]
    · intro ha; rw [hs]; apply le_trans _ low
      dsimp only [lower]; have ep := minimal_edges G h c
      have hα : (2 : ℝ) ≤ a := by exact_mod_cast ha
      nlinarith [mul_nonneg (sub_nonneg.mpr hα) (sub_nonneg.mpr ep)]
  · simp [cost_disconnected a G h]

omit [Fintype V] in
private theorem graph_eq_of_edge_count [Finite V] {G H : SimpleGraph V}
    (h : G ≤ H) (he : m H ≤ m G) : G = H := by
  classical
  let _ := Fintype.ofFinite V
  apply edgeFinset_inj.mp
  apply eq_of_subset_of_card_le (edgeFinset_mono h)
  simp only [edgeFinset_card, ← Nat.card_eq_fintype_card]
  unfold m at he; exact_mod_cast he

omit [Fintype V] in
private theorem star_of_sparse_diameter [Finite V] (G : SimpleGraph V) (h : G.Connected) (r : V)
    (hm : m G ≤ m (starGraph r)) (small : ∀ u v, G.dist u v ≤ 2) : ∃ c, G = starGraph c := by
  classical
  let _ := Fintype.ofFinite V
  by_cases one : ∀ u, r = u
  · refine ⟨r, SimpleGraph.ext (by funext u v; rw [← one u, ← one v]; simp)⟩
  obtain ⟨w,hw⟩ := not_forall.mp one
  have adj (u : V) : ∃ v, G.Adj u v := by
    obtain ⟨v, hv⟩ : ∃ v, u ≠ v := by
      by_cases eq : u = r <;> first | exact ⟨r,eq⟩ | exact ⟨w,eq ▸ hw⟩
    obtain ⟨p⟩ := h u v
    obtain ⟨z,e,_,_⟩ := p.exists_eq_cons_of_ne hv
    exact ⟨z,e⟩
  have ed : G.edgeFinset.card + 1 = Fintype.card V := by
    have eq := le_antisymm hm (minimal_edges G h r)
    have hs := tree_count (isTree_starGraph r); rw [← eq] at hs
    unfold m at hs; rw [Nat.card_eq_fintype_card, ← edgeFinset_card] at hs; exact_mod_cast hs
  obtain ⟨u,hu⟩ : ∃ u, G.degree u = 1 := by
    by_contra! none
    have sum := sum_le_sum (s := (univ : Finset V)) (fun u _ => show 2 ≤ G.degree u by
      have := (G.degree_pos_iff_exists_adj u).mpr (adj u); specialize none u; omega)
    rw [G.sum_degrees_eq_twice_card_edges] at sum; simp at sum; omega
  obtain ⟨c,hc⟩ := card_eq_one.mp ((G.card_neighborFinset_eq_degree u).trans hu)
  have onlyC v (hv : G.Adj u v) : v = c := by
    have H := (G.mem_neighborFinset u v).mpr hv; rw [hc,mem_singleton] at H; exact H
  have uc : G.Adj u c := (G.mem_neighborFinset u c).mp (hc ▸ mem_singleton_self c)
  have sub : starGraph c ≤ G := starGraph_le_iff.mpr (by
    intro v hcv; by_cases uv : u = v
    · simpa [← uv] using uc.symm
    obtain ⟨p,hp⟩ := (h u v).exists_walk_length_eq_dist
    obtain ⟨z,e,t,rfl⟩ := p.exists_eq_cons_of_ne uv
    obtain rfl := onlyC z e
    have k : t.length ≤ 1 := by have := small u v; rw [Walk.length_cons] at hp; omega
    obtain ⟨y,f,q,eq⟩ := t.exists_eq_cons_of_ne hcv
    have kt : t.length = 1 := by rw [eq, Walk.length_cons] at k ⊢; omega
    exact t.adj_of_length_eq_one kt)
  have count := tree_count (isTree_starGraph c)
  exact ⟨c,(graph_eq_of_edge_count sub (by linarith [tree_count (isTree_starGraph r)])).symm⟩

/-- **The sharp distance lower bound and the cost of a star.**
For a finite connected simple graph on $n$ vertices with $e$ edges, let $a$ be the nonnegative
real edge price. The total of ordered-pair distances plus $ae$ is at least
$2n(n-1)+(a-2)e$, with equality exactly when every pair has distance at most two. On a star
with any specified center the cost is $a(n-1)+2(n-1)^2$. The cardinalities in these formulas
are viewed as real numbers.

Source: Tardos and Wexler, [author-hosted chapter](http://www.cs.cornell.edu/people/eva/agtchap19.pdf),
2007, §19.2.2, proof of Lemma 19.1, p. 488, gives the ordered-pair lower bound and says the star
attains it. Its explicit star-cost expression and the criterion for every graph attaining
equality are derived here. -/
theorem sharp_network_cost (a : ℝ≥0) (G : SimpleGraph V) (h : G.Connected) (c : V) :
    let n : ℝ := Fintype.card V
    let L := 2*n*(n-1)+((a : ℝ)-2)*Nat.card G.edgeSet
    ENNReal.ofReal L ≤ networkCost a G ∧
      (networkCost a G = ENNReal.ofReal L ↔ ∀ u v, G.dist u v ≤ 2) ∧
      networkCost a (starGraph c) = ENNReal.ofReal ((a : ℝ)*(n-1)+2*(n-1)^2) := by
  dsimp only
  have eq : 2*(Fintype.card V : ℝ)*(Fintype.card V-1)+((a : ℝ)-2)*Nat.card G.edgeSet =
      lower a G := add_comm ..
  rw [eq, cost_connected _ _ h, cost_connected _ _ (isTree_starGraph c).connected]
  have bound := price_bound a G h
  have lnn : 0 ≤ lower a G := by
    unfold lower; rw [show ((a : ℝ)-2)*m G + 2*(Fintype.card V : ℝ)*(Fintype.card V-1) =
        a*m G + (∑ u, ∑ v, base G u v) by rw [base_sum]; ring]
    have nn u v : 0 ≤ base G u v := by
      classical
      by_cases eq : u = v
      · subst v; simp [base]
      · simp only [base, ite_eq_right eq, sub_zero]; split_ifs <;> norm_num
    exact add_nonneg (mul_nonneg a.coe_nonneg (by unfold m; positivity))
      (sum_nonneg fun u _ => sum_nonneg fun v _ => nn u v)
  refine ⟨ENNReal.ofReal_le_ofReal bound.1, ?_, ?_⟩
  · rw [ENNReal.ofReal_eq_ofReal_iff (value_nn a G) lnn]; exact bound.2
  · rw [(price_bound a _ (isTree_starGraph c).connected).2.mpr (star_small c)]
    congr 1; dsimp only [lower]; have mstar := tree_count (isTree_starGraph c)
    rw [show m (starGraph c) = (Fintype.card V : ℝ)-1 by linarith]; ring

/-- **All socially optimal networks, including the threshold case.**
On a finite nonempty vertex set, networks are simple undirected graphs. Pay a nonnegative
real edge price $a$ once per link plus the sum of all ordered-pair distances, using infinity
between disconnected vertices. The only optimum for $a<2$ is the complete graph. For $a>2$
the minimizing graphs are exactly the stars. When $a=2$ they are precisely the connected
graphs in which every pair is at distance at most two.

Source: Tardos and Wexler, [author-hosted chapter](http://www.cs.cornell.edu/people/eva/agtchap19.pdf),
2007, §19.2.2, Lemma 19.1 and its edge-count bound. The full classification of equality
cases, including price two, is proved here. -/
theorem optimal_network_iff [Nonempty V] (a : ℝ≥0) (G : SimpleGraph V) :
    (∀ H : SimpleGraph V, networkCost a G ≤ networkCost a H) ↔
      if a < 2 then G = ⊤ else if 2 < a then ∃ c, G = starGraph c else
        G.Connected ∧ ∀ u v, G.dist u v ≤ 2 := by
  classical
  let r : V := Classical.arbitrary V
  have ct : (⊤ : SimpleGraph V).Connected := connected_top
  have st := (isTree_starGraph r).connected
  have ht := (price_bound a _ ct).2.mpr top_small
  have hs := (price_bound a _ st).2.mpr (star_small r)
  constructor
  · intro opt
    have h : G.Connected := by
      by_contra no
      have p := opt ⊤; rw [cost_disconnected a G no, cost_connected a _ ct] at p
      exact ENNReal.ofReal_ne_top (top_le_iff.mp p)
    have lo := (price_bound a G h).1
    have ub := opt ⊤; rw [cost_connected a _ h, cost_connected a _ ct,
      ENNReal.ofReal_le_ofReal_iff (value_nn a _), ht] at ub
    have us := opt (starGraph r); rw [cost_connected a _ h, cost_connected a _ st,
      ENNReal.ofReal_le_ofReal_iff (value_nn a _), hs] at us
    split_ifs with small large
    · apply graph_eq_of_edge_count le_top
      by_contra! bad
      have ha : (a : ℝ) < 2 := by exact_mod_cast small
      unfold lower at ub lo
      nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr bad)]
    · have ha : (2 : ℝ) < a := by exact_mod_cast large
      have ec : m G ≤ m (starGraph r) := by
        by_contra! bad; unfold lower at us lo
        nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr bad)]
      apply star_of_sparse_diameter G h r ec
      apply (price_bound a G h).2.mp; apply le_antisymm _ lo
      exact us.trans (by unfold lower; have eq := le_antisymm ec (minimal_edges G h r); rw [eq])
    · have ha : a = 2 := le_antisymm (not_lt.mp large) (not_lt.mp small)
      refine ⟨h,(price_bound a G h).2.mp (le_antisymm (ub.trans ?_) lo)⟩
      simp [ha, lower]
  · split_ifs with small large
    · rintro rfl H; exact (optimal_complete_or_star a r H).1 small.le
    · rintro ⟨c,rfl⟩ H; exact (optimal_complete_or_star a c H).2 large.le
    · rintro ⟨con,sm⟩ H
      have ha : a = 2 := le_antisymm (not_lt.mp large) (not_lt.mp small)
      have eq : networkCost a G = networkCost a (⊤ : SimpleGraph V) := by
        rw [cost_connected a _ con, cost_connected a _ ct,
          (price_bound a _ con).2.mpr sm,ht]; simp [ha,lower]
      rw [eq]; exact (optimal_complete_or_star a r H).1 ha.le

end MathlibExt.GameTheory.LocalConnection
