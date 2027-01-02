/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph shattering after a randomized pre-shattering phase

The shattering lemma of M. Fischer and M. Ghaffari (DISC 2017, arXiv:1705.04840v2, Lemma 2.3), with
(P1) stated for sets of vertices that are pairwise at distance at least $2c_2 + 1$ in $G$, and
with $c_3 < c_1 - 4c_2 - 3 - \log_\Delta 4$.

The graph is a `SimpleGraph` on a finite type `V`, with `n = Fintype.card V` vertices and maximum
degree `Δ = G.maxDegree`. Distances are `SimpleGraph.edist`, which is `⊤` between vertices in
different components. Vertex `v` draws its randomness from a probability space `(Ω v, μ v)`
independently of the other vertices, so the randomness of all vertices has the product law
`Measure.pi μ`. The random set is a function `B` of the randomness of all vertices, and each event
`{ω | v ∈ B ω}` is measurable. The locality condition, that whether `v ∈ B ω` holds is decided by
the coordinates `ω u` with `G.edist u v ≤ c₂`, is
`DependsOn (fun ω ↦ v ∈ B ω) {u | G.edist u v ≤ c₂}`. The
graph $H = G^{[2c_2+1,\, 4c_2+2]}$ is given by its adjacency relation. Logarithms to base `Δ` are
`Real.logb Δ`, the powers `Δ ^ (-c₁)` and `n ^ (-c₃)` are real powers, and the `O(·)` bound of
(P2) is a constant `C > 0` that depends only on `c₁`, `c₂` and `c₃`.
-/

namespace Cslib.Distributed.Shattering

open MeasureTheory

section Geometry

open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V}

-- A predicate preserved by each edge propagates along a walk.
private lemma propagate {x y : V} (h : G.Reachable x y) {P : V → Prop}
    (hx : P x) (step : ∀ u v, P u → G.Adj u v → P v) : P y := by
  rw [G.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ he ih => exact step _ _ ih he

private lemma nearer_neighbor {x v : V} (hne : x ≠ v) (h : G.edist x v ≠ ⊤) :
    ∃ y, G.Adj x y ∧ G.edist y v < G.edist x v := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top h
  cases p with
  | nil => exact (hne rfl).elim
  | cons hxy q =>
    refine ⟨_, hxy, q.edist_le.trans_lt ?_⟩
    rw [← hp, Walk.length_cons]
    exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _)

private lemma ncard_cover_le [Finite V] {s t : Set V} (f : V → Set V) (b : ℕ)
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) (hb : ∀ i ∈ t, (f i).ncard ≤ b) :
    s.ncard ≤ t.ncard * b := by
  let ft := Fintype.ofFinite t
  have hsub : s ⊆ ⋃ i : t, f i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := h _ hx
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  calc
    s.ncard ≤ (⋃ i : t, f i).ncard := Set.ncard_le_ncard hsub
    _ ≤ ∑ i : t, (f i).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _i : t, b := Finset.sum_le_sum fun i _ ↦ hb i i.property
    _ = t.ncard * b := by
      rw [Finset.sum_const, Finset.card_univ, Set.fintypeCard_eq_ncard, smul_eq_mul]

variable [Fintype V] [DecidableRel G.Adj]

-- Sum over *all* noncentral vertices of the smaller ball. Each of them has at least
-- one edge going inward, leaving at most Δ - 1 choices for an outward edge.
private lemma punctured_ball_bound (hΔ : 2 ≤ G.maxDegree) (v : V) (r : ℕ) :
    {x | x ≠ v ∧ G.edist x v ≤ r}.ncard ≤ G.maxDegree ^ r := by
  let B (i : ℕ) := {x | x ≠ v ∧ G.edist x v ≤ i}
  let out (y : V) := {x | G.Adj y x ∧ G.edist y v < G.edist x v}
  have deg (y : V) : (G.neighborSet y).ncard ≤ G.maxDegree := by
    rw [ncard_neighborSet]
    exact G.degree_le_maxDegree y
  have step (i : ℕ) : (B (i + 1)).ncard ≤ G.maxDegree + (B i).ncard * (G.maxDegree - 1) := by
    have h : (B (i + 1) \ G.neighborSet v).ncard ≤ (B i).ncard * (G.maxDegree - 1) := by
      apply ncard_cover_le out
      · rintro x ⟨⟨hx, hd⟩, hna⟩
        obtain ⟨y, hxy, hy⟩ := nearer_neighbor hx (hd.trans_lt (ENat.natCast_lt_top _)).ne
        refine ⟨y, ⟨?_, ?_⟩, hxy.symm, hy⟩
        · rintro rfl
          exact hna hxy.symm
        · by_contra! hlt
          have hl := Order.add_one_le_of_lt hlt
          rw [Nat.cast_add, Nat.cast_one] at hd
          exact (hy.trans_le hd).not_ge hl
      · rintro y ⟨hy, hd⟩
        obtain ⟨z, hyz, hz⟩ := nearer_neighbor hy (hd.trans_lt (ENat.natCast_lt_top _)).ne
        have hlt : (out y).ncard < (G.neighborSet y).ncard := by
          refine Set.ncard_lt_ncard ?_
          exact ⟨fun _ hx ↦ hx.1, fun hsub ↦ hz.not_ge (hsub hyz).2.le⟩
        exact Nat.le_sub_one_of_lt (hlt.trans_le (deg y))
    have hsub : B (i + 1) ⊆ G.neighborSet v ∪ (B (i + 1) \ G.neighborSet v) := by
      intro x hx
      exact or_iff_not_imp_left.mpr fun hn ↦ ⟨hx, hn⟩
    exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans (add_le_add (deg v) h))
  have base : B 0 = ∅ := by ext; simp [B]
  change (B r).ncard ≤ _
  induction r with
  | zero => simp [base]
  | succ i ih =>
    refine (step i).trans ?_
    by_cases hi : i = 0
    · simp [hi, base]
    have hpow := Nat.le_self_pow hi G.maxDegree
    calc
      _ ≤ G.maxDegree ^ i + G.maxDegree ^ i * (G.maxDegree - 1) :=
        add_le_add hpow (Nat.mul_le_mul_right _ ih)
      _ = G.maxDegree ^ (i + 1) := by
        rw [pow_succ, ← mul_one_add, Nat.add_sub_of_le (show 1 ≤ G.maxDegree by omega)]

private lemma ball_bound (hΔ : 2 ≤ G.maxDegree) (v : V) (r : ℕ) :
    {x | G.edist x v ≤ r}.ncard ≤ 2 * G.maxDegree ^ r := by
  have hsub : {x | G.edist x v ≤ r} ⊆ insert v {x | x ≠ v ∧ G.edist x v ≤ r} := by
    intro x hx
    exact or_iff_not_imp_left.mpr fun hn ↦ ⟨hn, hx⟩
  refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (punctured_ball_bound hΔ v r) (one_le_pow₀ (by omega))

end Geometry

section Cover

open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {c : ℕ}

-- Grow a separated, H-connected set through a prescribed root. Its closed 2c-balls
-- cover the root's component: coverage propagates across every edge of G[B].
private lemma component_cover [Finite V] (hH : ∀ u v, H.Adj u v ↔
    ((2 * c + 1 : ℕ) : ℕ∞) ≤ G.edist u v ∧ G.edist u v ≤ ((4 * c + 2 : ℕ) : ℕ∞))
    {B : Set V} (S : (G.induce B).ConnectedComponent) :
    ∃ U ⊆ B, U.Pairwise (fun u w ↦ ((2 * c + 1 : ℕ) : ℕ∞) ≤ G.edist u w) ∧
      (H.induce U).Connected ∧ ∀ x ∈ S.supp, ∃ u ∈ U, G.edist x.val u ≤ ↑(2 * c) := by
  classical
  obtain ⟨x₀, hx₀⟩ := S.nonempty_supp
  let A := {U : Set V | x₀.val ∈ U ∧ U ⊆ B ∧
    U.Pairwise (fun u w ↦ ((2 * c + 1 : ℕ) : ℕ∞) ≤ G.edist u w) ∧ (H.induce U).Connected}
  have hstart : {x₀.val} ∈ A :=
    ⟨Set.mem_singleton _, Set.singleton_subset_iff.mpr x₀.property,
      Set.pairwise_singleton _ _, Connected.of_subsingleton⟩
  obtain ⟨U, hU, hmax⟩ := A.toFinite.toFinset.exists_max_image Set.ncard
    ⟨_, A.toFinite.mem_toFinset.mpr hstart⟩
  obtain ⟨hroot, hUB, hsep, hconn⟩ := A.toFinite.mem_toFinset.mp hU
  refine ⟨U, hUB, hsep, hconn, fun x hx ↦ ?_⟩
  refine propagate (S.reachable_of_mem_supp hx₀ hx)
    (P := fun y : B ↦ ∃ u ∈ U, G.edist y.val u ≤ ↑(2 * c)) ⟨_, hroot, by simp⟩ ?_
  rintro y z ⟨u, hu, hy⟩ hyz
  by_contra hmiss
  have hfar (v : V) (hv : v ∈ U) : ((2 * c + 1 : ℕ) : ℕ∞) ≤ G.edist z.val v := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt (lt_of_not_ge fun h ↦ hmiss ⟨v, hv, h⟩)
  have hzu : H.Adj z.val u := by
    refine (hH _ _).mpr ⟨hfar _ hu, G.edist_triangle (v := y.val) |>.trans ?_⟩
    have hzy : G.Adj z.val y.val := hyz.symm
    rw [edist_eq_one_iff_adj.mpr hzy]
    refine (add_le_add_right hy 1).trans ?_
    exact_mod_cast (show 1 + 2 * c ≤ 4 * c + 2 by omega)
  have hz : z.val ∉ U := fun hz ↦ hmiss ⟨_, hz, by simp⟩
  have hins : insert z.val U ∈ A := by
    refine ⟨Set.mem_insert_of_mem _ hroot, Set.insert_subset z.property hUB,
      hsep.insert (fun w hw _ ↦ ⟨hfar w hw, ?_⟩), ?_⟩
    · rw [edist_comm]; exact hfar w hw
    · rw [← Set.singleton_union]
      exact connected_induce_union Preconnected.of_subsingleton hconn.preconnected
        (Set.mem_singleton _) hu hzu
  have hle := hmax _ (A.toFinite.mem_toFinset.mpr hins)
  rw [Set.ncard_insert_of_notMem hz] at hle
  exact Nat.not_succ_le_self _ hle

private lemma small_components [Fintype V] [DecidableRel G.Adj] (hΔ : 2 ≤ G.maxDegree)
    (hH : ∀ u v, H.Adj u v ↔
      ((2 * c + 1 : ℕ) : ℕ∞) ≤ G.edist u v ∧ G.edist u v ≤ ((4 * c + 2 : ℕ) : ℕ∞))
    {B : Set V} {L : ℝ}
    (h : ¬ ∃ U ⊆ B, U.Pairwise (fun u w ↦ ((2 * c + 1 : ℕ) : ℕ∞) ≤ G.edist u w) ∧
      (H.induce U).Connected ∧ L ≤ U.ncard) (S : (G.induce B).ConnectedComponent) :
    (S.supp.ncard : ℝ) ≤ 2 * (L * (G.maxDegree : ℝ) ^ (2 * c)) := by
  obtain ⟨U, hUB, hsep, hconn, hcover⟩ := component_cover hH S
  have hu : (U.ncard : ℝ) < L := lt_of_not_ge fun hle ↦ h ⟨U, hUB, hsep, hconn, hle⟩
  have hc : S.supp.ncard ≤ U.ncard * (2 * G.maxDegree ^ (2 * c)) := by
    rw [← Set.ncard_image_of_injective S.supp Subtype.val_injective]
    apply ncard_cover_le (fun v ↦ {x | G.edist x v ≤ ↑(2 * c)})
    · rintro _ ⟨x, hx, rfl⟩
      exact hcover _ hx
    · exact fun v _ ↦ ball_bound hΔ v _
  calc
    _ ≤ (U.ncard : ℝ) * (2 * (G.maxDegree : ℝ) ^ (2 * c)) := by exact_mod_cast hc
    _ ≤ L * (2 * (G.maxDegree : ℝ) ^ (2 * c)) := by gcongr
    _ = _ := by ring

end Cover

section Codes

variable {V : Type*} {D : ℕ} {H : SimpleGraph V}

-- Give each neighbor a distinct label. Unused labels can point back to the vertex.
private lemma neighbor_labels [Finite V] (hD : ∀ v, (H.neighborSet v).ncard ≤ D) :
    ∃ next : V → Fin D → V, ∀ x y, H.Adj x y → ∃ j, next x j = y := by
  classical
  let ft := Fintype.ofFinite V
  have emb (x : V) : Nonempty (H.neighborSet x ↪ Fin D) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
    exact hD x
  let e (x : V) := Classical.choice (emb x)
  refine ⟨fun x ↦ Function.extend (e x) Subtype.val (fun _ ↦ x), ?_⟩
  intro x y hxy
  exact ⟨e x ⟨y, hxy⟩, (e x).injective.extend_apply _ _ _⟩

-- At each step, work on a fixed choice of active vertex. A true bit discovers
-- a new vertex via a labeled edge; a false bit retires the current vertex.
-- Only discoveries consume labels. The decoder needs no knowledge of the target set.
open scoped Classical in
private noncomputable def explore (next : V → Fin D → V) :
    (m k : ℕ) → (Fin m → Bool) → (Fin k → Fin D) → Set V → Set V → Set V
  | 0, _, _, _, seen, _ => seen
  | _ + 1, 0, _, _, seen, _ => seen
  | m + 1, k + 1, bits, labels, seen, active =>
    if h : active.Nonempty then
      let x := h.choose
      if bits 0 then
        let y := next x (labels 0)
        explore next m k (Fin.tail bits) (Fin.tail labels) (insert y seen) (insert y active)
      else
        explore next m (k + 1) (Fin.tail bits) labels seen (active \ {x})
    else seen

variable [Finite V]

-- If more vertices are needed, some active vertex remains: the retired vertices
-- have no edges to undiscovered vertices of U, and U is connected.
private lemma active_nonempty {U seen active : Set V} (hc : (H.induce U).Connected)
    (hs : seen ⊆ U) (hne : seen.Nonempty) (hlt : seen.ncard < U.ncard)
    (closed : ∀ x ∈ seen, x ∉ active → ∀ y ∈ U, H.Adj x y → y ∈ seen) : active.Nonempty := by
  by_contra h
  obtain ⟨x, hx⟩ := hne
  have hsub : U ⊆ seen := by
    intro y hy
    exact propagate (hc ⟨x, hs hx⟩ ⟨y, hy⟩) (P := fun z ↦ z.val ∈ seen) hx
      fun u v hu huv ↦ closed u hu (fun ha ↦ h ⟨_, ha⟩) v v.property huv
  exact hlt.not_ge (Set.ncard_le_ncard hsub)

-- A discovery and a retirement each decrease 2k + |active| by one, where k is
-- the number of discoveries still needed. Stop as soon as k = 0, even if U is larger.
private lemma explore_complete (next : V → Fin D → V)
    (hn : ∀ x y, H.Adj x y → ∃ j, next x j = y) {U : Set V} (hc : (H.induce U).Connected)
    (m k : ℕ) (seen active : Set V) (hs : seen ⊆ U) (hne : seen.Nonempty)
    (ha : active ⊆ seen) (hsize : seen.ncard + k ≤ U.ncard)
    (hf : 2 * k + active.ncard ≤ m + 1)
    (closed : ∀ x ∈ seen, x ∉ active → ∀ y ∈ U, H.Adj x y → y ∈ seen) :
    ∃ bits labels, explore next m k bits labels seen active ⊆ U ∧
      (explore next m k bits labels seen active).ncard = seen.ncard + k := by
  induction m generalizing k seen active with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    exact ⟨Fin.elim0, Fin.elim0, hs, rfl⟩
  | succ m ih =>
    cases k with
    | zero => exact ⟨fun _ ↦ false, Fin.elim0, hs, rfl⟩
    | succ k =>
      have hact := active_nonempty hc hs hne (by omega) closed
      let x := hact.choose
      have hx : x ∈ active := hact.choose_spec
      by_cases h : ∃ y ∈ U, H.Adj x y ∧ y ∉ seen
      · obtain ⟨y, hy, hxy, hnew⟩ := h
        obtain ⟨j, hj⟩ := hn _ _ hxy
        have hcard := Set.ncard_insert_of_notMem hnew
        have hcard' := Set.ncard_insert_le y active
        have hclosed : ∀ z ∈ insert y seen, z ∉ insert y active →
            ∀ w ∈ U, H.Adj z w → w ∈ insert y seen := by
          intro z hz hz' w hw hzw
          rcases hz with rfl | hz
          · exact (hz' (Set.mem_insert _ _)).elim
          exact Set.mem_insert_of_mem _ (closed z hz (fun hza ↦ hz' (Or.inr hza)) w hw hzw)
        obtain ⟨b, l, hsub, hnum⟩ := ih k (insert y seen) (insert y active)
          (Set.insert_subset hy hs) (Set.insert_nonempty _ _) (Set.insert_subset_insert ha)
          (by omega) (by omega) hclosed
        refine ⟨Fin.cons true b, Fin.cons j l, ?_⟩
        have heq : (insert y seen).ncard + k = seen.ncard + (k + 1) := by omega
        rw [heq] at hnum
        simpa only [explore, dite_eq_left hact, Fin.cons_zero, Fin.tail_cons, ite_true, x, hj]
          using And.intro hsub hnum
      · have hclosed : ∀ z ∈ seen, z ∉ active \ {x} → ∀ w ∈ U, H.Adj z w → w ∈ seen := by
          intro z hz hz' w hw hzw
          by_cases heq : z = x
          · subst z
            exact by_contra fun hw' ↦ h ⟨w, hw, hzw, hw'⟩
          exact closed z hz (fun hza ↦ hz' ⟨hza, heq⟩) w hw hzw
        have hcard := Set.ncard_sdiff_singleton_add_one hx
        obtain ⟨b, l, hsub, hnum⟩ := ih (k + 1) seen (active \ {x}) hs hne
          (fun _ hz ↦ ha hz.1) hsize (by omega) hclosed
        refine ⟨Fin.cons false b, l, ?_⟩
        simpa only [explore, dite_eq_left hact, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true,
          ite_false, x] using And.intro hsub hnum

private lemma explore_root (next : V → Fin D → V)
    (hn : ∀ x y, H.Adj x y → ∃ j, next x j = y) {U : Set V} (hc : (H.induce U).Connected)
    {k : ℕ} (hk : k + 1 ≤ U.ncard) :
    ∃ x bits labels, explore next (2 * k) k bits labels {x} {x} ⊆ U ∧
      (explore next (2 * k) k bits labels {x} {x}).ncard = k + 1 := by
  obtain ⟨x⟩ := hc.nonempty
  refine ⟨x.val, ?_⟩
  have hs := Set.singleton_subset_iff.mpr x.property
  simpa only [Set.ncard_singleton, Nat.add_comm 1] using
    explore_complete next hn hc (2 * k) k {x.val} {x.val} hs (Set.singleton_nonempty _)
      Set.Subset.rfl (by simpa [Nat.add_comm] using hk) (by simp)
      (fun _ hz hz' ↦ (hz' hz).elim)

end Codes

section Probability

open ProbabilityTheory

variable {V : Type*} {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)]

-- A measurable section of the coordinate projection gives a measurable event on
-- the block itself. No countability or singleton-measurability of the Ω v is needed.
private lemma block_event (ω₀ : ∀ v, Ω v) {s : Set V} {A : Set (∀ v, Ω v)}
    (hm : MeasurableSet A) (hd : DependsOn (fun ω ↦ ω ∈ A) s) :
    ∃ a : Set (∀ i : s, Ω i), MeasurableSet a ∧
      A = (fun (ω : ∀ v, Ω v) (i : s) ↦ ω i) ⁻¹' a := by
  classical
  let pad : (∀ i : s, Ω i) → ∀ v, Ω v := fun w v ↦ if h : v ∈ s then w ⟨v, h⟩ else ω₀ v
  have hp : Measurable pad := by
    apply Measurable.of_eval
    intro v
    by_cases h : v ∈ s
    · simp only [pad, dite_eq_left h]
      exact measurable_pi_apply (X := fun i : s ↦ Ω i) ⟨v, h⟩
    · simp only [pad, dite_eq_right h]
      exact measurable_const
  refine ⟨pad ⁻¹' A, hm.preimage hp, ?_⟩
  ext ω
  change ω ∈ A ↔ pad (fun i ↦ ω i) ∈ A
  exact Iff.of_eq (hd (x := ω) (y := pad (fun i ↦ ω i)) fun i hi ↦ by simp [pad, hi])

variable [Fintype V] (μ : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (μ v)]

private lemma disjoint_block_inter {s t : Set V} (hst : Disjoint s t)
    {A F : Set (∀ v, Ω v)} (hA : MeasurableSet A) (hF : MeasurableSet F)
    (dA : DependsOn (fun ω ↦ ω ∈ A) s) (dF : DependsOn (fun ω ↦ ω ∈ F) t) :
    (Measure.pi μ).real (A ∩ F) = (Measure.pi μ).real A * (Measure.pi μ).real F := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  obtain ⟨a, ha, ea⟩ := block_event ω₀ hA dA
  obtain ⟨f, hf, ef⟩ := block_event ω₀ hF dF
  have hi : iIndepFun (fun v (ω : ∀ i, Ω i) ↦ ω v) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hind := hi.indepFun_set s t hst (fun i ↦ measurable_pi_apply i)
  rw [ea, ef, measureReal_def, measureReal_def, measureReal_def,
    hind.measure_inter_preimage_eq_mul a f ha hf, ENNReal.toReal_mul]

-- Separate one ball from the union of all remaining balls at each induction step.
private lemma separated_probability {G : SimpleGraph V} {c : ℕ} {p : ℝ}
    (B : (∀ v, Ω v) → Set V) (hm : ∀ v, MeasurableSet {ω | v ∈ B ω})
    (hp : ∀ v, (Measure.pi μ).real {ω | v ∈ B ω} ≤ p)
    (hd : ∀ v, DependsOn (fun ω ↦ v ∈ B ω) {u | G.edist u v ≤ c})
    {U : Set V} (hs : U.Pairwise (fun u w ↦ ((2 * c + 1 : ℕ) : ℕ∞) ≤ G.edist u w)) :
    (Measure.pi μ).real {ω | U ⊆ B ω} ≤ p ^ U.ncard := by
  have hfin := U.toFinite
  induction U, hfin using Set.Finite.induction_on with
  | empty => simp
  | @insert x s hx _ ih =>
    let T := {u | ∃ y ∈ s, G.edist u y ≤ c}
    have hdis : Disjoint {u | G.edist u x ≤ c} T := by
      rw [Set.disjoint_left]
      rintro z hz ⟨y, hy, hzy⟩
      have hxy := hs (Set.mem_insert x s) (Set.mem_insert_of_mem x hy)
        (ne_of_mem_of_not_mem hy hx).symm
      have hxz : G.edist x z ≤ c := by rw [SimpleGraph.edist_comm]; exact hz
      have hle := hxy.trans (G.edist_triangle.trans (add_le_add hxz hzy))
      have : 2 * c + 1 ≤ c + c := by exact_mod_cast hle
      omega
    have hms : MeasurableSet {ω | s ⊆ B ω} := by
      have he : {ω | s ⊆ B ω} = ⋂ y : s, {ω | y.val ∈ B ω} := by
        ext ω
        simp [Set.subset_def]
      rw [he]
      exact MeasurableSet.iInter fun y ↦ hm y
    have hds : DependsOn (fun ω ↦ s ⊆ B ω) T := by
      intro ω ω' h
      have eq (y : V) (hy : y ∈ s) : (y ∈ B ω) = (y ∈ B ω') :=
        hd y (fun z hz ↦ h z ⟨y, hy, hz⟩)
      exact propext ⟨fun hsub y hy ↦ (eq y hy).mp (hsub hy),
        fun hsub y hy ↦ (eq y hy).mpr (hsub hy)⟩
    have he : {ω | insert x s ⊆ B ω} = {ω | x ∈ B ω} ∩ {ω | s ⊆ B ω} := by
      ext; exact Set.insert_subset_iff
    rw [he, disjoint_block_inter μ hdis (hm x) hms (hd x) hds,
      Set.ncard_insert_of_notMem hx, pow_succ']
    exact mul_le_mul (hp x) (ih (hs.mono (Set.subset_insert _ _))) measureReal_nonneg
      (measureReal_nonneg.trans (hp x))

end Probability

-- We count exploration codes, not arbitrary walks. Events attached to invalid
-- codes are empty, and a larger connected witness can be stopped at size k + 1.
private lemma coded_union_bound {V W : Type*} [Fintype V] [MeasurableSpace W]
    (μ : Measure W) [IsProbabilityMeasure μ] (B : W → Set V) (P : Set V → Prop)
    {H : SimpleGraph V} {D k : ℕ} (hD : ∀ v, (H.neighborSet v).ncard ≤ D)
    (hmono : ∀ {s t}, s ⊆ t → P t → P s) {q : ℝ} (hq : 0 ≤ q)
    (hsmall : ∀ s : Set V, s.ncard = k + 1 → P s → μ.real {ω | s ⊆ B ω} ≤ q) :
    μ.real {ω | ∃ U ⊆ B ω, P U ∧ (H.induce U).Connected ∧ k + 1 ≤ U.ncard} ≤
      Fintype.card V * (4 * (D : ℝ)) ^ k * q := by
  classical
  obtain ⟨next, hn⟩ := neighbor_labels hD
  let Code := V × (Fin (2 * k) → Bool) × (Fin k → Fin D)
  let pick (a : Code) := explore next (2 * k) k a.2.1 a.2.2 {a.1} {a.1}
  let E (a : Code) := {ω | (pick a).ncard = k + 1 ∧ P (pick a) ∧ pick a ⊆ B ω}
  have hsub : {ω | ∃ U ⊆ B ω, P U ∧ (H.induce U).Connected ∧ k + 1 ≤ U.ncard} ⊆
      ⋃ a, E a := by
    rintro ω ⟨U, hUB, hP, hc, hk⟩
    obtain ⟨x, bits, labels, hs, hnum⟩ := explore_root next hn hc hk
    exact Set.mem_iUnion.mpr ⟨(x, bits, labels), hnum, hmono hs hP, hs.trans hUB⟩
  have hE (a : Code) : μ.real (E a) ≤ q := by
    by_cases h : (E a).Nonempty
    · obtain ⟨ω, hn, hP, _⟩ := h
      exact (measureReal_mono (show E a ⊆ {ω | pick a ⊆ B ω} from fun _ hω ↦ hω.2.2)).trans
        (hsmall _ hn hP)
    · simpa [Set.not_nonempty_iff_eq_empty.mp h] using hq
  have hcount : (Fintype.card Code : ℝ) = Fintype.card V * (4 * (D : ℝ)) ^ k := by
    simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul, mul_pow]
    norm_num
  calc
    _ ≤ μ.real (⋃ a, E a) := measureReal_mono hsub
    _ ≤ ∑ a, μ.real (E a) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _a : Code, q := Finset.sum_le_sum fun a _ ↦ hE a
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcount]

private lemma shattering_arithmetic {n d c₁ c₃ : ℝ} {c k : ℕ}
    (hn : 1 < n) (hd : 1 < d) (hc : 0 < c₃)
    (hr : c₃ < c₁ - 4 * c - 3 - Real.logb d 4) (hk : Real.logb d n ≤ ↑(k + 1)) :
    n * (4 * d ^ (4 * c + 2)) ^ k * (d ^ (-c₁)) ^ (k + 1) ≤ n ^ (-c₃) := by
  have hd' := zero_lt_one.trans hd
  have hn' := zero_lt_one.trans hn
  have hbase : 4 * d ^ (4 * c + 2) * d ^ (-c₁) ≤ d ^ (-1 - c₃) := by
    calc
      _ = d ^ (Real.logb d 4 + ↑(4 * c + 2 : ℕ) + -c₁) := by
        rw [Real.rpow_add hd', Real.rpow_add hd', Real.rpow_logb hd' hd.ne' (by norm_num),
          Real.rpow_natCast]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hd.le
        push_cast
        linarith
  have hdn : n ≤ d ^ (k + 1) := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow hd hn').mp hk
  have hfour : 1 ≤ 4 * d ^ (4 * c + 2) := one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ hd.le)
  calc
    _ ≤ n * (4 * d ^ (4 * c + 2)) ^ (k + 1) * (d ^ (-c₁)) ^ (k + 1) := by gcongr; omega
    _ = n * (4 * d ^ (4 * c + 2) * d ^ (-c₁)) ^ (k + 1) := by rw [mul_assoc, ← mul_pow]
    _ ≤ n * (d ^ (-1 - c₃)) ^ (k + 1) := by gcongr
    _ = n * (d ^ (k + 1)) ^ (-1 - c₃) := by
      rw [← Real.rpow_mul_natCast hd'.le, mul_comm (-1 - c₃), Real.rpow_natCast_mul hd'.le]
    _ ≤ n * n ^ (-1 - c₃) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hn' hdn (by linarith)) hn'.le
    _ = n ^ (-c₃) := by
      calc
        _ = n ^ ((1 : ℝ) + (-1 - c₃)) := by rw [Real.rpow_add hn', Real.rpow_one]
        _ = _ := by ring_nf

-- Subadditivity suffices even without a measurability proof for the success event.
private lemma success_probability {W : Type*} [MeasurableSpace W] {μ : Measure W}
    [IsProbabilityMeasure μ] {bad good : Set W} {p : ℝ} (hbad : μ.real bad ≤ p)
    (h : ∀ ω, ω ∉ bad → ω ∈ good) : 1 - p ≤ μ.real good := by
  rw [sub_le_iff_le_add]
  have heq : good ∪ bad = Set.univ := Set.eq_univ_of_forall fun ω ↦
    or_iff_not_imp_right.mpr (h ω)
  calc
    1 = μ.real (good ∪ bad) := by rw [heq, probReal_univ]
    _ ≤ μ.real good + μ.real bad := measureReal_union_le _ _
    _ ≤ _ := by gcongr

/-- **Graph shattering lemma.** Let $c_1 \ge 1$ and $c_3$ be real numbers and let $c_2 \ge 1$ be
an integer. There is a constant $C > 0$ such that the following holds. Let $G$ be a finite simple
graph with $n$ vertices and maximum degree $\Delta \ge 2$, and write $d(u, v)$ for the distance in
$G$, with $d(u, v) = \infty$ when $u$ and $v$ lie in different components. Each vertex $v$ draws
its randomness $\omega_v$ from a probability space $(\Omega_v, \mu_v)$, independently of the other
vertices, and $B = B(\omega)$ is a random set of vertices such that, for every vertex $v$, the event
$v \in B$ is measurable, has probability at most $\Delta^{-c_1}$, and depends only on the
$\omega_u$ with $d(u, v) \le c_2$. Let $H$ be the graph on the vertices of $G$ in which $u$ and $v$
are adjacent if and only if $2c_2 + 1 \le d(u, v) \le 4c_2 + 2$. If
$c_3 < c_1 - 4c_2 - 3 - \log_\Delta 4$, then with probability at least $1 - n^{-c_3}$ both of the
following hold:

* (P1) there is no set $U \subseteq B$ of vertices that are pairwise at distance at least
  $2c_2 + 1$ such that the subgraph $H[U]$ of $H$ induced by $U$ is connected and
  $|U| \ge \log_\Delta n$;
* (P2) every connected component of the subgraph $G[B]$ of $G$ induced by $B$ has at most
  $C \log_\Delta n \cdot \Delta^{2c_2}$ vertices.

Here $\log_\Delta$ is the real logarithm to base $\Delta$, and $\Delta^{-c_1}$ and $n^{-c_3}$ are
real powers.

Source:
- M. Fischer, M. Ghaffari, "Sublogarithmic Distributed Algorithms for Lovász Local Lemma, and the
  Complexity Hierarchy", DISC 2017, arXiv:1705.04840v2, Lemma 2.3 (The Shattering Lemma) and its
  proof in Appendix A.2. The lemma states (P1) for every connected component of $H[B]$, and the
  range $c_3 < c_1 - 4c_2 - 2$; the union bound of its proof, over the trees of $H$ whose
  vertices are pairwise at distance at least $2c_2 + 1$, gives (P1) and the range of $c_3$ as
  stated here. The hypotheses $c_1 \ge 1$ and $c_2 \ge 1$ are the source's; neither that union
  bound nor the greedy argument that gives (P2) uses them.
- L. Barenboim, M. Elkin, S. Pettie, J. Schneider, "The Locality of Distributed Symmetry
  Breaking", Journal of the ACM 63(3) (2016); FOCS 2012; numbering of arXiv:1202.1983v3:
  Lemma 3.3 (p. 17), about the set that the paper's own algorithm leaves, not an arbitrary
  random set.
- M. Ghaffari, "An Improved Distributed Algorithm for Maximal Independent Set", SODA 2016,
  arXiv:1506.05093v2, Lemmas 4.1 (p. 8) and 4.2 (p. 9), both about the set of vertices that the
  paper's own algorithm leaves undecided, not an arbitrary random set. -/
public theorem graph_shattering (c₁ : ℝ) (_hc₁ : 1 ≤ c₁) (c₂ : ℕ) (_hc₂ : 1 ≤ c₂) (c₃ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        2 ≤ G.maxDegree →
        ∀ (Ω : V → Type*) [∀ v, MeasurableSpace (Ω v)] (μ : ∀ v, Measure (Ω v))
          [∀ v, IsProbabilityMeasure (μ v)] (B : (∀ v, Ω v) → Set V),
          (∀ v, MeasurableSet {ω | v ∈ B ω}) →
          (∀ v, (Measure.pi μ).real {ω | v ∈ B ω} ≤ (G.maxDegree : ℝ) ^ (-c₁)) →
          (∀ v, DependsOn (fun ω ↦ v ∈ B ω) {u | G.edist u v ≤ c₂}) →
          ∀ H : SimpleGraph V, (∀ u v, H.Adj u v ↔
            ((2 * c₂ + 1 : ℕ) : ℕ∞) ≤ G.edist u v ∧ G.edist u v ≤ ((4 * c₂ + 2 : ℕ) : ℕ∞)) →
          c₃ < c₁ - 4 * c₂ - 3 - Real.logb G.maxDegree 4 →
          1 - (Fintype.card V : ℝ) ^ (-c₃) ≤ (Measure.pi μ).real {ω |
            (¬ ∃ U ⊆ B ω, U.Pairwise (fun u w ↦ ((2 * c₂ + 1 : ℕ) : ℕ∞) ≤ G.edist u w) ∧
              (H.induce U).Connected ∧ Real.logb G.maxDegree (Fintype.card V) ≤ U.ncard) ∧
            ∀ S : (G.induce (B ω)).ConnectedComponent,
              (S.supp.ncard : ℝ) ≤
                C * (Real.logb G.maxDegree (Fintype.card V) * (G.maxDegree : ℝ) ^ (2 * c₂))} := by
  refine ⟨2, by norm_num, ?_⟩
  intro V _ G _ hΔ Ω _ μ _ B hm hp hd H hH hr
  have hne : Nonempty V := by
    cases isEmpty_or_nonempty V with
    | inl h => simp at hΔ
    | inr h => exact h
  have hcard := G.maxDegree_lt_card_verts
  have hn : 1 < (Fintype.card V : ℝ) := by exact_mod_cast (show 1 < Fintype.card V by omega)
  have hdg : 1 < (G.maxDegree : ℝ) := by exact_mod_cast (show 1 < G.maxDegree by omega)
  by_cases hc : 0 < c₃
  · let L := Real.logb G.maxDegree (Fintype.card V)
    have ht : 0 < ⌈L⌉₊ := Nat.ceil_pos.mpr (Real.logb_pos hdg hn)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    change ⌈L⌉₊ = k + 1 at hk
    let P (U : Set V) := U.Pairwise (fun u w ↦ ((2 * c₂ + 1 : ℕ) : ℕ∞) ≤ G.edist u w)
    let bad := {ω | ∃ U ⊆ B ω, P U ∧ (H.induce U).Connected ∧ k + 1 ≤ U.ncard}
    have hD (v : V) : (H.neighborSet v).ncard ≤ G.maxDegree ^ (4 * c₂ + 2) := by
      refine le_trans (Set.ncard_le_ncard ?_) (punctured_ball_bound hΔ v _)
      intro x hx
      have hvx : H.Adj v x := hx
      exact ⟨hvx.ne.symm, ((hH x v).mp hvx.symm).2⟩
    have hbad : (Measure.pi μ).real bad ≤ (Fintype.card V : ℝ) ^ (-c₃) := by
      have hnum := shattering_arithmetic hn hdg hc hr (k := k) (by rw [← hk]; exact Nat.le_ceil L)
      refine (coded_union_bound (Measure.pi μ) B P hD (fun h hpw ↦ Set.Pairwise.mono h hpw)
        (q := ((G.maxDegree : ℝ) ^ (-c₁)) ^ (k + 1)) (by positivity) ?_).trans ?_
      · intro s hs hps
        simpa only [hs] using separated_probability μ B hm hp hd hps
      · simpa only [Nat.cast_pow] using hnum
    refine success_probability hbad ?_
    intro ω hω
    have hgood : ¬ ∃ U ⊆ B ω, P U ∧ (H.induce U).Connected ∧ L ≤ U.ncard := by
      rintro ⟨U, hU, hP, hconn, hL⟩
      exact hω ⟨U, hU, hP, hconn, hk ▸ Nat.ceil_le.mpr hL⟩
    exact ⟨hgood, small_components hΔ hH hgood⟩
  · exact (sub_nonpos.mpr (Real.one_le_rpow hn.le (neg_nonneg.mpr (le_of_not_gt hc)))).trans
      measureReal_nonneg

end Cslib.Distributed.Shattering
