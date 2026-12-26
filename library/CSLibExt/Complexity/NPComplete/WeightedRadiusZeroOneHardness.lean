/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeightedRadiusZeroOneDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# SAT reduces to WEIGHTED RADIUS with lengths zero and one

This module proves `satDec_polyManyOneRed_weightedRadiusZeroOne`: SAT reduces to WEIGHTED
RADIUS with lengths `0` and `1` and bound `K = 1`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open WeightedDiameter (WeightedDiameterInstance edgeLength weightedLength)
open ConnectedDominatingSet (ConnectedDominatingSetInstance connectedDominatingSetDec)

/-! ### Radius one and connected dominating sets -/

-- SAT reduces to VERTEX COVER, and VERTEX COVER to CONNECTED DOMINATING SET, so it suffices to
-- reduce CONNECTED DOMINATING SET to WEIGHTED RADIUS. The graph is kept, `z` of the lengths are
-- `0` and the others `1`. Some vertex is joined to every vertex by a path of length at most `1`
-- exactly when there is a connected dominating set of at most `z + 1` vertices: zero lengths on
-- the edges of a spanning tree of the set give such paths, and conversely the next vertices of
-- least walks to the centre form such a set.

section Core

variable {V : Type*} {G : SimpleGraph V}

-- The weight of a walk when the dart from `a` to `b` weighs `w a b`.
private def wt (w : V → V → ℕ) {u v : V} (p : G.Walk u v) : ℕ :=
  (p.darts.map fun d => w d.fst d.snd).sum

private theorem wt_cons (w : V → V → ℕ) {u v x : V} (h : G.Adj u v) (p : G.Walk v x) :
    wt w (.cons h p) = w u v + wt w p := by
  rw [wt, SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
  rfl

private theorem wt_concat (w : V → V → ℕ) {u v x : V} (p : G.Walk u v) (h : G.Adj v x) :
    wt w (p.concat h) = wt w p + w v x := by
  simp [wt, SimpleGraph.Walk.darts_concat]

private theorem wt_reverse {w : V → V → ℕ} (hw : ∀ a b, w a b = w b a) {u v : V}
    (p : G.Walk u v) : wt w p.reverse = wt w p := by
  simp only [wt, SimpleGraph.Walk.darts_reverse, List.map_reverse, List.sum_reverse,
    List.map_map]
  congr 1
  exact List.map_congr_left fun d _ => hw d.snd d.fst

-- The key of a walk: one for each step and `N` for each unit of weight.
private def key (N : ℕ) (w : V → V → ℕ) {u v : V} (p : G.Walk u v) : ℕ :=
  N * wt w p + p.length

private theorem exists_step (N : ℕ) (w : V → V → ℕ) {v x : V} (q : G.Walk v x) (hvx : v ≠ x) :
    ∃ u, ∃ _ : G.Adj v u, ∃ q' : G.Walk u x, key N w q = key N w q' + (N * w v u + 1) := by
  cases q with
  | nil => exact absurd rfl hvx
  | cons h q' =>
    refine ⟨_, h, q', ?_⟩
    simp only [key, wt_cons, SimpleGraph.Walk.length_cons]
    ring

-- Let a centre `c` be joined to every vertex by a path of weight at most `1`, and let `N` be the
-- number of vertices. Give every other vertex a parent: the next vertex of a walk to `c` of least
-- key. The parents and `c` form a connected dominating set. Each of its members other than `c`
-- is charged to a dart of weight `0` towards a parent: its own dart when its least key is below
-- `N`, and otherwise the dart of one of its children, whose least key lies between `N` and
-- `2 * N`.
private theorem exists_cds [Finite V] (w : V → V → ℕ)
    (hw : ∀ a b, w a b = w b a) (c : V) (hc : ∀ v, ∃ p : G.Walk c v, p.IsPath ∧ wt w p ≤ 1) :
    ∃ D X : Finset V, ∃ par : V → V, D.card ≤ X.card + 1 ∧
      (∀ y ∈ X, G.Adj y (par y) ∧ w y (par y) = 0) ∧
      Set.InjOn (fun y => s(y, par y)) X ∧
      (∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj u v) ∧ (G.induce (D : Set V)).Connected := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N := ⟨_, rfl⟩
  have hex : ∀ v, ∃ m, ∃ q : G.Walk v c, key N w q = m := fun v =>
    let ⟨p, _⟩ := hc v
    ⟨_, p.reverse, rfl⟩
  obtain ⟨d, hd, hmin⟩ : ∃ d : V → ℕ, (∀ v, ∃ q : G.Walk v c, key N w q = d v) ∧
      ∀ v (q : G.Walk v c), d v ≤ key N w q :=
    ⟨fun v => Nat.find (hex v), fun v => Nat.find_spec (hex v),
      fun v q => Nat.find_min' (hex v) ⟨q, rfl⟩⟩
  have hlt : ∀ v, d v < 2 * N := by
    intro v
    obtain ⟨p, hp, hpw⟩ := hc v
    have h1 := hmin v p.reverse
    have h2 := hN ▸ hp.length_lt
    rw [key, wt_reverse hw, SimpleGraph.Walk.length_reverse] at h1
    nlinarith
  have hstep : ∀ v, v ≠ c → ∃ u, G.Adj v u ∧ d u + (N * w v u + 1) ≤ d v := by
    intro v hv
    obtain ⟨q, hq⟩ := hd v
    obtain ⟨u, h, q', hk⟩ := exists_step N w q hv
    have := hmin u q'
    exact ⟨u, h, by omega⟩
  choose! par hpar using hstep
  have hdec : ∀ v, v ≠ c → d (par v) < d v := fun v hv => by
    have := (hpar v hv).2
    omega
  have hz : ∀ a b, N * w a b < N → w a b = 0 := fun a b h => by
    rcases Nat.eq_zero_or_pos (w a b) with h0 | h0
    · exact h0
    · nlinarith
  set D : Finset V := insert c ((Finset.univ.erase c).image par)
  set X : Finset V := (Finset.univ.erase c).filter fun y => w y (par y) = 0 with hX
  have hcD : c ∈ D := Finset.mem_insert_self _ _
  have hparD : ∀ v, v ≠ c → par v ∈ D := fun v hv =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simpa using hv))
  have hpre : ∀ x ∈ D, x ≠ c → ∃ y, y ≠ c ∧ par y = x := by
    intro x hx hxc
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact absurd rfl hxc
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨y, (Finset.mem_erase.mp hy).1, rfl⟩
  choose! ch hch using hpre
  have hcard : (D.erase c).card ≤ X.card := by
    refine Finset.card_le_card_of_injOn (fun x => if d x < N then x else ch x) ?_ ?_
    · intro x hx
      obtain ⟨hxc, hxD⟩ := Finset.mem_erase.mp hx
      simp only [Finset.mem_coe, hX, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true]
      split_ifs with hx'
      · refine ⟨hxc, hz _ _ ?_⟩
        have := (hpar x hxc).2
        omega
      · obtain ⟨hyc, hyx⟩ := hch x hxD hxc
        refine ⟨hyc, hz _ _ ?_⟩
        have h1 := (hpar (ch x) hyc).2
        have h2 := hlt (ch x)
        rw [hyx] at h1 ⊢
        omega
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨hx₁c, hx₁D⟩ := Finset.mem_erase.mp hx₁
      obtain ⟨hx₂c, hx₂D⟩ := Finset.mem_erase.mp hx₂
      simp only at heq
      split_ifs at heq with h₁ h₂ h₂
      · exact heq
      · obtain ⟨hyc, hyx⟩ := hch x₂ hx₂D hx₂c
        have h := (hpar (ch x₂) hyc).2
        rw [hyx, ← heq] at h
        omega
      · obtain ⟨hyc, hyx⟩ := hch x₁ hx₁D hx₁c
        have h := (hpar (ch x₁) hyc).2
        rw [hyx, heq] at h
        omega
      · rw [← (hch x₁ hx₁D hx₁c).2, ← (hch x₂ hx₂D hx₂c).2, heq]
  refine ⟨D, X, par, ?_, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_erase_add_one hcD
    omega
  · intro y hy
    obtain ⟨hy, hw0⟩ := Finset.mem_filter.mp hy
    exact ⟨(hpar y (Finset.mem_erase.mp hy).1).1, hw0⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    have hy₁c := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₁).1).1
    have hy₂c := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₂).1).1
    rcases Sym2.eq_iff.mp heq with ⟨h, -⟩ | ⟨h₁, h₂⟩
    · exact h
    · have a := hdec y₁ hy₁c
      have b := hdec y₂ hy₂c
      rw [h₂] at a
      rw [← h₁] at b
      omega
  · intro v
    by_cases hv : v = c
    · exact Or.inl (hv ▸ hcD)
    · exact Or.inr ⟨par v, hparD v hv, (hpar v hv).1.symm⟩
  · have hreach : ∀ m x (hx : x ∈ D), d x = m →
        (G.induce (D : Set V)).Reachable ⟨c, hcD⟩ ⟨x, hx⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro x hx hdx
        by_cases hxc : x = c
        · subst hxc
          rfl
        · have hadj : (G.induce (D : Set V)).Adj ⟨par x, hparD x hxc⟩ ⟨x, hx⟩ :=
            (hpar x hxc).1.symm
          exact (ih _ (hdx ▸ hdec x hxc) (par x) (hparD x hxc) rfl).trans hadj.reachable
    have hall : ∀ u : (D : Set V), (G.induce (D : Set V)).Reachable ⟨c, hcD⟩ u :=
      fun u => hreach _ u.1 u.2 rfl
    have : Nonempty (D : Set V) := ⟨⟨c, hcD⟩⟩
    exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

-- The edges of a spanning tree of the graph induced on a connected set `S`, at most `|S| - 1`
-- of them, join some `c ∈ S` to every vertex of `S` by a path inside `S`.
private theorem exists_tree (S : Finset V) (hS : (G.induce (S : Set V)).Connected) :
    ∃ c ∈ S, ∃ F : Finset (Sym2 V), F.card + 1 ≤ S.card ∧ (∀ e ∈ F, e ∈ G.edgeSet) ∧
      ∀ v ∈ S, ∃ p : G.Walk c v, p.IsPath ∧ (∀ e ∈ p.edges, e ∈ F) ∧
        ∀ x ∈ p.support, x ∈ S := by
  classical
  obtain ⟨T, hT, htree⟩ := hS.exists_isTree_le
  obtain ⟨⟨c, hc⟩⟩ := hS.nonempty
  -- A walk in the tree is a walk in `G` inside `S` along the edges of the tree.
  have key : ∀ {a b : (S : Set V)} (r : T.Walk a b), ∃ p : G.Walk a.1 b.1,
      (∀ e ∈ p.edges, e ∈ T.edgeFinset.image (Sym2.map Subtype.val)) ∧
        ∀ x ∈ p.support, x ∈ S := by
    intro a b r
    induction r with
    | @nil u =>
      refine ⟨.nil, by simp, fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ u.2
    | @cons u u' w h r ih =>
      obtain ⟨p, hpF, hpS⟩ := ih
      have hG : G.Adj u.1 u'.1 := hT h
      refine ⟨.cons hG p, fun e he => ?_, fun x hx => ?_⟩
      · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact Finset.mem_image.mpr ⟨s(u, u'), SimpleGraph.mem_edgeFinset.mpr h, rfl⟩
        · exact hpF e he
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact u.2
        · exact hpS x hx
  refine ⟨c, hc, T.edgeFinset.image (Sym2.map Subtype.val), ?_, ?_, ?_⟩
  · have h := htree.card_edgeFinset
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at h
    have := Finset.card_image_le (s := T.edgeFinset) (f := Sym2.map Subtype.val)
    omega
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with
    | mk a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
      exact hT he'
  · intro v hv
    obtain ⟨q⟩ := htree.connected.preconnected ⟨c, hc⟩ ⟨v, hv⟩
    obtain ⟨p, hpF, hpS⟩ := key q
    exact ⟨p.bypass, p.bypass_isPath, fun e he => hpF e (p.edges_bypass_subset_edges he),
      fun x hx => hpS x (p.support_bypass_subset_support hx)⟩

end Core

/-! ### Lengths read off the edge list -/

-- `min (k - 1) |E|` lengths `0` and the others `1`.
private def lengths (k : ℕ) (E : List (ℕ × ℕ)) : List ℕ :=
  (List.range E.length).map fun j => if j + 1 < k then 0 else 1

private theorem length_lengths (k : ℕ) (E : List (ℕ × ℕ)) :
    (lengths k E).length = E.length := by
  rw [lengths, List.length_map, List.length_range]

private theorem mem_lengths {k : ℕ} {E : List (ℕ × ℕ)} {x : ℕ} (hx : x ∈ lengths k E) :
    x = 0 ∨ x = 1 := by
  simp only [lengths, List.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  split_ifs <;> simp

private theorem count_lengths (k : ℕ) (E : List (ℕ × ℕ)) :
    (lengths k E).count 0 = min (k - 1) E.length := by
  unfold lengths
  generalize E.length = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih]
    by_cases h : m + 1 < k <;> simp [h] <;> omega

-- Two lists of zeros and ones of the same length with the same number of zeros are
-- permutations of each other.
private theorem perm_of_count {L M : List ℕ} (hL : ∀ x ∈ L, x = 0 ∨ x = 1)
    (hM : ∀ x ∈ M, x = 0 ∨ x = 1) (hlen : L.length = M.length) (h0 : L.count 0 = M.count 0) :
    L.Perm M := by
  have key : ∀ N : List ℕ, (∀ x ∈ N, x = 0 ∨ x = 1) → N.count 1 + N.count 0 = N.length := by
    intro N hN
    induction N with
    | nil => simp
    | cons x N ih =>
      have := ih fun y hy => hN y (List.mem_cons_of_mem _ hy)
      rcases hN x List.mem_cons_self with rfl | rfl <;> simp <;> omega
  rw [List.perm_iff_count]
  intro a
  rcases Nat.lt_trichotomy a 1 with ha | rfl | ha
  · obtain rfl : a = 0 := by omega
    exact h0
  · have := key L hL
    have := key M hM
    omega
  · rw [List.count_eq_zero_of_not_mem, List.count_eq_zero_of_not_mem]
    · intro hm
      rcases hM a hm with rfl | rfl <;> omega
    · intro hm
      rcases hL a hm with rfl | rfl <;> omega

private theorem edgeLength_symm (i : WeightedDiameterInstance) (ℓ : List ℕ) (a b : ℕ) :
    edgeLength i ℓ a b = edgeLength i ℓ b a := by
  simp only [edgeLength, or_comm]

-- The length of an edge when the lengths of the listed edges are read off a set `Z` of
-- unordered pairs.
private theorem find_ind (Z : Finset (Sym2 ℕ)) {a b : ℕ} :
    ∀ {E : List (ℕ × ℕ)}, ((a, b) ∈ E ∨ (b, a) ∈ E) →
      (((E.zip (E.map fun e => if s(e.1, e.2) ∈ Z then 0 else 1)).find?
        fun p => decide (p.1 = (a, b) ∨ p.1 = (b, a))).map Prod.snd).getD 0 =
          if s(a, b) ∈ Z then 0 else 1
  | [], hab => by simp at hab
  | e :: E, hab => by
    by_cases he : e = (a, b) ∨ e = (b, a)
    · rcases he with rfl | rfl
      · simp
      · simp [Sym2.eq_swap]
    · have hab' : (a, b) ∈ E ∨ (b, a) ∈ E := by
        rcases hab with h | h
        · exact Or.inl ((List.mem_cons.mp h).resolve_left fun h' => he (Or.inl h'.symm))
        · exact Or.inr ((List.mem_cons.mp h).resolve_left fun h' => he (Or.inr h'.symm))
      simpa [List.find?_cons, he] using find_ind Z hab'

private theorem edgeLength_ind {n K : ℕ} {E : List (ℕ × ℕ)} {C : List ℕ} (Z : Finset (Sym2 ℕ))
    {a b : ℕ} (hab : (a, b) ∈ E ∨ (b, a) ∈ E) :
    edgeLength (n, E, C, K) (E.map fun e => if s(e.1, e.2) ∈ Z then 0 else 1) a b =
      if s(a, b) ∈ Z then 0 else 1 :=
  find_ind Z hab

-- The length of a listed edge is the length paired with one of its listings.
private theorem edgeLength_mem {i : WeightedDiameterInstance} {ℓ : List ℕ}
    (hlen : ℓ.length = i.2.1.length) {a b : ℕ} (hab : (a, b) ∈ i.2.1 ∨ (b, a) ∈ i.2.1) :
    ∃ q ∈ i.2.1.zip ℓ, (q.1 = (a, b) ∨ q.1 = (b, a)) ∧ edgeLength i ℓ a b = q.2 := by
  have hmem : ∀ e ∈ i.2.1, ∃ m, (e, m) ∈ i.2.1.zip ℓ := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    exact ⟨ℓ[j]'(hlen ▸ hj), List.mem_iff_getElem.mpr ⟨j, by simp [hj, hlen], by simp⟩⟩
  have hex : ∃ q ∈ i.2.1.zip ℓ, decide (q.1 = (a, b) ∨ q.1 = (b, a)) = true := by
    rcases hab with h | h
    · obtain ⟨m, hm⟩ := hmem _ h
      exact ⟨_, hm, by simp⟩
    · obtain ⟨m, hm⟩ := hmem _ h
      exact ⟨_, hm, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  refine ⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq, ?_⟩
  simp only [edgeLength, hq, Option.map_some, Option.getD_some]

private theorem length_filter_zip {E : List (ℕ × ℕ)} {ℓ : List ℕ} (h : ℓ.length = E.length) :
    ((E.zip ℓ).filter fun q => q.2 = 0).length = ℓ.count 0 := by
  have h2 : (E.zip ℓ).map Prod.snd = ℓ := List.map_snd_zip (by omega)
  calc ((E.zip ℓ).filter fun q => q.2 = 0).length
      = ((E.zip ℓ).map Prod.snd).countP (fun m => m = 0) := by
        rw [List.countP_map, List.countP_eq_length_filter]
        rfl
    _ = ℓ.count 0 := by
        rw [h2, List.count]
        exact List.countP_congr fun m _ => by simp

private theorem nodup_syms {n k : ℕ} {E : List (ℕ × ℕ)}
    (hwf : ConnectedDominatingSet.WellFormed (n, E, k)) :
    (E.map fun e => s(e.1, e.2)).Nodup := by
  refine hwf.1.map_on fun e he e' he' h => ?_
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · have : e = (e'.2, e'.1) := Prod.ext h1 h2
    exact absurd (this ▸ he) (hwf.2 e' he').2.2.2

private theorem count_ind (L : List (Sym2 ℕ)) (Z : Finset (Sym2 ℕ)) :
    (L.map fun e => if e ∈ Z then 0 else 1).count 0 = (L.filter (· ∈ Z)).length := by
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  congr 1
  exact List.filter_congr fun e _ => by by_cases he : e ∈ Z <;> simp [he]

/-! ### The two directions -/

-- A radius-`1` assignment gives a connected dominating set of at most `k` vertices.
private theorem cds_of_radius {n k : ℕ} {E : List (ℕ × ℕ)} (hk : 0 < k)
    (h : WeightedRadiusTrees.WeightedRadiusFeasible (n, E, lengths k E, 1)) :
    ConnectedDominatingSet.ConnectedDominatingSetFeasible (n, E, k) := by
  classical
  obtain ⟨ℓ, hperm, c, hc⟩ := h
  have hlen : ℓ.length = E.length := hperm.length_eq.trans (length_lengths k E)
  obtain ⟨D, X, par, hDX, hX, hinj, hdom, hconn⟩ :=
    exists_cds (G := WeightedDiameter.Graph (n, E, lengths k E, 1))
      (fun a b => edgeLength (n, E, lengths k E, 1) ℓ a b)
      (fun a b => edgeLength_symm _ ℓ a b) c hc
  have hq : ∀ x ∈ X, ∃ q ∈ E.zip ℓ, s(q.1.1, q.1.2) = s((x : ℕ), (par x : ℕ)) ∧ q.2 = 0 := by
    intro x hx
    obtain ⟨hadj, hw0⟩ := hX x hx
    have hab : ((x : ℕ), (par x : ℕ)) ∈ E ∨ ((par x : ℕ), (x : ℕ)) ∈ E :=
      ((SimpleGraph.fromRel_adj _ _ _).mp hadj).2
    obtain ⟨q, hqm, hqp, hql⟩ := edgeLength_mem (i := (n, E, lengths k E, 1)) hlen hab
    refine ⟨q, hqm, ?_, hql ▸ hw0⟩
    rcases hqp with h | h <;> rw [h]
    exact Sym2.eq_swap
  choose! fq hfq using hq
  have hXc : X.card ≤ ℓ.count 0 := by
    calc X.card ≤ ((E.zip ℓ).filter fun q => q.2 = 0).toFinset.card := by
          refine Finset.card_le_card_of_injOn fq (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)
          · obtain ⟨hm, -, h0⟩ := hfq x hx
            simp [List.mem_toFinset, hm, h0]
          · apply hinj hx₁ hx₂
            have h : s(((x₁ : ℕ)), ((par x₁ : ℕ))) = s(((x₂ : ℕ)), ((par x₂ : ℕ))) :=
              (hfq x₁ hx₁).2.1.symm.trans
                ((congrArg (fun q : (ℕ × ℕ) × ℕ => s(q.1.1, q.1.2)) heq).trans (hfq x₂ hx₂).2.1)
            apply Sym2.map.injective Fin.val_injective
            simpa using h
      _ ≤ ((E.zip ℓ).filter fun q => q.2 = 0).length := List.toFinset_card_le _
      _ = ℓ.count 0 := length_filter_zip hlen
  have h0 : ℓ.count 0 = min (k - 1) E.length := (hperm.count_eq 0).trans (count_lengths k E)
  exact ⟨D, show D.card ≤ k by omega, hdom, hconn⟩

-- A connected dominating set of at most `k` vertices gives a radius-`1` assignment.
private theorem radius_of_cds {n k : ℕ} {E : List (ℕ × ℕ)}
    (hwf : ConnectedDominatingSet.WellFormed (n, E, k))
    (h : ConnectedDominatingSet.ConnectedDominatingSetFeasible (n, E, k)) :
    WeightedRadiusTrees.WeightedRadiusFeasible (n, E, lengths k E, 1) := by
  classical
  obtain ⟨S, hSk, hdom, hconn⟩ := h
  have hSk : S.card ≤ k := hSk
  obtain ⟨c, hc, F, hF, hFG, hpath⟩ := exists_tree (G := edgeGraph n E) S hconn
  have hadj : ∀ {a b : Fin n}, (edgeGraph n E).Adj a b →
      ((a : ℕ), (b : ℕ)) ∈ E ∨ ((b : ℕ), (a : ℕ)) ∈ E :=
    fun h => ((SimpleGraph.fromRel_adj _ _ _).mp h).2
  set L := E.map fun e => s(e.1, e.2) with hL
  have hLnd : L.Nodup := nodup_syms hwf
  have hLcard : L.toFinset.card = E.length := by
    rw [List.toFinset_card_of_nodup hLnd, hL, List.length_map]
  have hF'L : F.image (Sym2.map Fin.val) ⊆ L.toFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with
    | mk a b =>
      rw [List.mem_toFinset, hL, List.mem_map]
      rcases hadj (hFG _ he') with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
  have hF'c : (F.image (Sym2.map Fin.val)).card ≤ min (k - 1) E.length := by
    have := Finset.card_image_le (s := F) (f := Sym2.map Fin.val)
    have := Finset.card_le_card hF'L
    omega
  obtain ⟨Z, hFZ, hZL, hZc⟩ :=
    Finset.exists_subsuperset_card_eq hF'L hF'c (hLcard ▸ min_le_right _ _)
  set ℓ := E.map fun e => if s(e.1, e.2) ∈ Z then 0 else 1 with hℓ
  have hlen0 : ∀ {u v : Fin n}, (edgeGraph n E).Adj u v →
      edgeLength (n, E, lengths k E, 1) ℓ u v = if s((u : ℕ), (v : ℕ)) ∈ Z then 0 else 1 :=
    fun h => edgeLength_ind Z (hadj h)
  have hzero : ∀ {u v : Fin n} (p : (edgeGraph n E).Walk u v), (∀ e ∈ p.edges, e ∈ F) →
      wt (fun a b : Fin n => edgeLength (n, E, lengths k E, 1) ℓ a b) p = 0 := by
    intro u v p hp
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have hmem : s((d.fst : ℕ), (d.snd : ℕ)) ∈ Z :=
      hFZ (Finset.mem_image.mpr ⟨d.edge, hp _ (List.mem_map_of_mem hd), rfl⟩)
    change edgeLength (n, E, lengths k E, 1) ℓ (d.fst : ℕ) (d.snd : ℕ) = 0
    rw [hlen0 d.adj]
    simp [hmem]
  change ∃ ℓ : List ℕ, ℓ.Perm (lengths k E) ∧ ∃ c : Fin n, ∀ v : Fin n,
      ∃ p : (edgeGraph n E).Walk c v, p.IsPath ∧
        wt (fun a b : Fin n => edgeLength (n, E, lengths k E, 1) ℓ a b) p ≤ 1
  refine ⟨ℓ, ?_, c, fun v => ?_⟩
  · refine perm_of_count (fun x hx => ?_) (fun x hx => mem_lengths hx) (by
      rw [hℓ, List.length_map, length_lengths]) ?_
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      split_ifs <;> simp
    · rw [count_lengths, ← hZc, hℓ, show (E.map fun e => if s(e.1, e.2) ∈ Z then 0 else 1) =
        L.map fun e => if e ∈ Z then 0 else 1 by simp [hL], count_ind,
        ← List.toFinset_card_of_nodup (hLnd.filter _), List.toFinset_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hZL h), h⟩⟩
  · by_cases hv : v ∈ S
    · obtain ⟨p, hp, hpF, -⟩ := hpath v hv
      exact ⟨p, hp, by rw [hzero p hpF]; omega⟩
    · obtain ⟨u, hu, huv⟩ := (hdom v).resolve_left hv
      have huv : (edgeGraph n E).Adj u v := huv
      obtain ⟨p, hp, hpF, hpS⟩ := hpath u hu
      refine ⟨p.concat huv, hp.concat (fun hvs => hv (hpS v hvs)) huv, ?_⟩
      rw [wt_concat, hzero p hpF, hlen0 huv]
      split_ifs <;> simp

/-! ### The reduction -/

-- The instance for a bound `k > 0`; the bound `0`, which no connected set meets, goes to a
-- malformed instance (its bound is not `1`).
private def bad : WeightedDiameterInstance := (0, [], [], 2)

private def radiusOf (i : ConnectedDominatingSetInstance) : WeightedDiameterInstance :=
  if i.2.2 = 0 then bad else (i.1, i.2.1, lengths i.2.2 i.2.1, 1)

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ConnectedDominatingSetInstance) x).elim bad radiusOf)

private theorem polyRadiusOf : PolyRaw radiusOf := by
  have hn : PolyRaw (fun i : ConnectedDominatingSetInstance => i.1) := PolyRaw.fst
  have hE : PolyRaw (fun i : ConnectedDominatingSetInstance => i.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hk : PolyRaw (fun i : ConnectedDominatingSetInstance => i.2.2) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hlen : PolyRaw (fun i : ConnectedDominatingSetInstance => lengths i.2.2 i.2.1) := by
    refine (PolyRaw.listMap (h := fun i : ConnectedDominatingSetInstance => List.range i.2.1.length)
      (f := fun i j => if decide (j + 1 < i.2.2) then 0 else 1)
      (PolyRaw.comp (g := fun l : List (ℕ × ℕ) => List.range l.length) hE PolyRaw.rangeLength)
      (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.succ)
        (PolyRaw.comp PolyRaw.fst hk)) PolyRaw.natLt) (PolyRaw.const 0)
          (PolyRaw.const 1))).congr fun i => ?_
    simp [lengths]
  refine (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hk (PolyRaw.const 0)) PolyRaw.natEq)
    (PolyRaw.const bad)
      (PolyRaw.pair hn (PolyRaw.pair hE (PolyRaw.pair hlen (PolyRaw.const 1))))).congr
    fun i => ?_
  simp [radiusOf]

private theorem polyReduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
      FrameLoop.polyDecodable_nat))
    polyRadiusOf bad).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem bad_rejected : weightedRadiusZeroOneDec (bitEncode bad) = false := by
  simp [weightedRadiusZeroOneDec, bitDecode_bitEncode, bad, WellFormed,
    WeightedDiameter.WellFormed]

private theorem wellFormed_iff {n k : ℕ} {E : List (ℕ × ℕ)} :
    WellFormed (n, E, lengths k E, 1) ↔ ConnectedDominatingSet.WellFormed (n, E, k) := by
  simp only [WellFormed, WeightedDiameter.WellFormed, ConnectedDominatingSet.WellFormed,
    length_lengths]
  constructor
  · rintro ⟨⟨h1, h2, -, -⟩, -, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2, trivial, Nat.one_pos⟩, fun x hx => mem_lengths hx, trivial⟩

private theorem reduce_correct (x : List Bool) :
    connectedDominatingSetDec x = weightedRadiusZeroOneDec (reduce x) := by
  rw [reduce]
  rcases hx : bitDecode (α := ConnectedDominatingSetInstance) x with _ | ⟨n, E, k⟩
  · rw [Option.elim_none, bad_rejected]
    simp [connectedDominatingSetDec, hx]
  · rw [Option.elim_some]
    by_cases hk : k = 0
    · subst hk
      rw [show radiusOf (n, E, 0) = bad by simp [radiusOf], bad_rejected]
      simp only [connectedDominatingSetDec, hx, decide_eq_false_iff_not, not_and]
      rintro - ⟨S, hS, -, hconn⟩
      obtain rfl := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
      obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
      simp at hv
    · rw [show radiusOf (n, E, k) = (n, E, lengths k E, 1) by simp [radiusOf, hk]]
      simp only [connectedDominatingSetDec, weightedRadiusZeroOneDec, hx, bitDecode_bitEncode]
      refine Bool.eq_iff_iff.mpr ?_
      simp only [decide_eq_true_eq, wellFormed_iff]
      exact and_congr_right fun hwf =>
        ⟨radius_of_cds hwf, cds_of_radius (Nat.pos_of_ne_zero hk)⟩

/-- **SAT reduces to WEIGHTED RADIUS with 0/1 lengths for `K = 1`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT65], comment (Perl and Zaks,
1978). -/
public theorem satDec_polyManyOneRed_weightedRadiusZeroOne :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec weightedRadiusZeroOneDec :=
  (vertexCoverDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    (ConnectedDominatingSet.vertexCoverDec_polyManyOneRed_connectedDominatingSet.trans
      ⟨reduce, polyReduce, reduce_correct⟩)

end MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne
