/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Number of cliques in graphs with no K_t minor (Open Problem Garden 37081)

Open Problem Garden, Number of Cliques in Minor-Closed Classes (D. R. Wood): is there a constant `c`
such that every `n`-vertex `K_t`-minor-free graph has at most `c ^ t * n` cliques?
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MathlibExt.Combinatorics.Graph.GraphMinor
import MathlibExt.Combinatorics.Graph.MinorBranchSets
import MathlibExt.Combinatorics.SimpleGraph.MaderCliqueMinor
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.GraphTheory.CliquesMinorFreeOpenGardenProblem37081Wanted

/-!
Source: Open Problem Garden, Number of Cliques in Minor-Closed Classes (node 37081; D. R. Wood),
http://www.openproblemgarden.org/op/number_of_cliques_in_minor_closed_classes. UnsolvedMath record
UM-00003107 (`OPG-37081`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A clique is a (not necessarily maximal) set of pairwise adjacent vertices, as the source says; the
empty set is not counted (Lee and Oum count it, which only weakens the bound by `1`). Graphs are
finite simple graphs; minors are MathlibExt's `MetaMathlibExt.IsMinor` (deletions and contractions
up to isomorphism) and `K_t` is `MetaMathlibExt.cliqueFinGraph t`, for positive integers `t` as in
Lee and Oum's Theorem 1.1. The constant `c` is a real number, uniform in `t` and `n`.

## Proof here

We prove the existence statement with `c = exp 4096`, not the sharper estimates described
in the original problem note. On any `s` vertices of minimum internal degree `d`, we grow
connected branches to show `d² ≤ 25 t² (s - d)`. Applying this after edge contractions gives
a vertex of degree at most `128 t²` in every nonempty induced subgraph. Thus it suffices to
bound the number of cliques on at most `128 t²` vertices. There we split on a minimum-degree
vertex and use the first inequality again to control the two terms of the recurrence.
-/

open MetaMathlibExt SimpleGraph Finset

section

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

private def nbr (s : Finset V) (x : V) := s.filter (G.Adj x)

private lemma nbr_sub (s : Finset V) (x : V) : nbr G s x ⊆ s := filter_subset _ _

private lemma nbr_lt {s : Finset V} {x : V} (hx : x ∈ s) : #(nbr G s x) < #s := by
  apply card_lt_card
  exact ⟨nbr_sub G s x, fun h ↦ (mem_filter.mp (h hx)).2.ne rfl⟩

-- Grow one connected branch, charging q newly covered vertices for each extension.
-- At the end every vertex on its boundary loses at most q neighbours outside the cover.
private lemma grow_branch (s : Finset V) (hs : s.Nonempty) (q : ℕ) (hq : 0 < q)
    (hm : ∀ x ∈ s, #s ≤ #(nbr G s x) + q * q) (hd : ∀ x ∈ s, 2 * q + 1 ≤ #(nbr G s x)) :
    ∃ (b r : Finset V), (G.induce (b : Set V)).Connected ∧ b ⊆ s ∧ r.Nonempty ∧ r ⊆ s ∧
      (∀ y ∈ r, y ∉ b ∧ ∃ z ∈ b, G.Adj z y) ∧
      (∀ y ∈ r, #(nbr G s y) ≤ #(nbr G r y) + (2 * q + 1)) := by
  classical
  let cover (b : Finset V) := s.filter fun y ↦ y ∈ b ∨ ∃ z ∈ b, G.Adj z y
  let good (b : Finset V) := (G.induce (b : Set V)).Connected ∧
    #s + q * #b ≤ #(cover b) + q * q + q
  obtain ⟨x, hx⟩ := hs
  have hstart : {x} ∈ s.powerset.filter good := by
    have hsub : nbr G s x ⊆ cover {x} := fun y hy ↦
      mem_filter.mpr ⟨(mem_filter.mp hy).1, .inr ⟨x, by simp, (mem_filter.mp hy).2⟩⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), ?_, ?_⟩
    · rw [coe_singleton]
      exact Connected.of_subsingleton
    · rw [card_singleton, mul_one]
      have := hm x hx
      have := card_le_card hsub
      omega
  obtain ⟨b, hb, hmax⟩ := exists_max_image _ card ⟨_, hstart⟩
  obtain ⟨hbs, hc, hsize⟩ := mem_filter.mp hb
  have hcs : cover b ⊆ s := filter_subset _ _
  have hbq : #b ≤ q + 1 := by
    apply (Nat.mul_le_mul_left_iff hq).mp
    rw [Nat.mul_add, mul_one]
    have := card_le_card hcs
    omega
  let r := cover b \ b
  have hr {y} (hy : y ∈ r) : y ∉ b ∧ ∃ z ∈ b, G.Adj z y := by
    obtain ⟨hyc, hyb⟩ := mem_sdiff.mp hy
    exact ⟨hyb, (mem_filter.mp hyc).2.resolve_left hyb⟩
  refine ⟨b, r, hc, mem_powerset.mp hbs, ?_, sdiff_subset.trans hcs, fun _ hy ↦ hr hy, ?_⟩
  · obtain ⟨z, hz⟩ := hc.nonempty
    have hz' : z ∈ s := mem_powerset.mp hbs hz
    by_contra hn
    have hsub : nbr G s z ⊆ b := by
      intro w hw
      by_contra hnw
      exact hn ⟨w, mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨(mem_filter.mp hw).1, .inr ⟨z, hz, (mem_filter.mp hw).2⟩⟩, hnw⟩⟩
    have := card_le_card hsub
    have := hd z hz'
    omega
  · intro y hy
    obtain ⟨hyb, z, hz, hzy⟩ := hr hy
    have hys := hcs (mem_sdiff.mp hy).1
    have hnew : #(nbr G s y \ cover b) < q := by
      by_contra! hmany
      have hcov : cover b ∪ nbr G s y ⊆ cover (insert y b) := by
        intro w hw
        rcases mem_union.mp hw with hw | hw
        · obtain ⟨hws, hw⟩ := mem_filter.mp hw
          refine mem_filter.mpr ⟨hws, ?_⟩
          rcases hw with hw | ⟨v, hv, hvw⟩
          · exact .inl (mem_insert_of_mem hw)
          · exact .inr ⟨v, mem_insert_of_mem hv, hvw⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp hw).1,
            .inr ⟨y, mem_insert_self .., (mem_filter.mp hw).2⟩⟩
      have hg : insert y b ∈ s.powerset.filter good := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hys (mem_powerset.mp hbs)), ?_, ?_⟩
        · rw [coe_insert, ← Set.union_singleton]
          exact connected_induce_union hc.preconnected
            (show (G.induce {y}).Connected from Connected.of_subsingleton).preconnected hz rfl hzy
        · have := card_le_card hcov
          have hu := card_union_add_card_inter (cover b) (nbr G s y)
          rw [inter_comm] at hu
          have := card_sdiff_add_card_inter (nbr G s y) (cover b)
          rw [card_insert_of_notMem hyb, Nat.mul_add, mul_one]
          omega
      have hle := hmax _ hg
      rw [card_insert_of_notMem hyb] at hle
      omega
    have hsub : nbr G s y ⊆ (nbr G s y \ cover b) ∪ b ∪ nbr G r y := by
      intro w hw
      by_cases hwc : w ∈ cover b
      · by_cases hwb : w ∈ b
        · exact mem_union_left _ (mem_union_right _ hwb)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwc, hwb⟩, (mem_filter.mp hw).2⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hw, hwc⟩))
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := card_union_le (nbr G s y \ cover b) b
    omega

-- Restriction to a subset never increases the number of missing neighbours.
private lemma missing_mono {r s : Finset V} (hrs : r ⊆ s) (y : V) :
    #r + #(nbr G s y) ≤ #s + #(nbr G r y) := by
  have h := card_le_card (filter_subset_filter (fun z ↦ ¬G.Adj y z) hrs)
  have h₁ := card_filter_add_card_filter_not (s := s) (G.Adj y)
  have h₂ := card_filter_add_card_filter_not (s := r) (G.Adj y)
  unfold nbr
  omega

variable [Finite V]

private lemma branches (q : ℕ) (hq : 0 < q) (t : ℕ) (s : Finset V) (hs : s.Nonempty)
    (hm : ∀ x ∈ s, #s ≤ #(nbr G s x) + q * q)
    (hd : ∀ x ∈ s, t * (2 * q + 1) ≤ #(nbr G s x)) :
    ∃ B : Fin t → Set V, (cliqueFinGraph t).IsBranchSetModel ⟨V, G⟩ B ∧
      ∀ i, B i ⊆ (s : Set V) := by
  induction t generalizing s with
  | zero =>
    exact ⟨fun i ↦ i.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩, fun i ↦ i.elim0⟩
  | succ t ih =>
    simp only [Nat.succ_mul t] at hd
    obtain ⟨b, r, hc, hbs, hr, hrs, hb, hloss⟩ := grow_branch G s hs q hq hm
      (fun x hx ↦ (Nat.le_add_left ..).trans (hd x hx))
    obtain ⟨B, hB, hBr⟩ := ih r hr (fun x hx ↦ by
      have := missing_mono G hrs x
      have := hm x (hrs hx)
      omega) (fun x hx ↦ by
        have := hloss x hx
        have := hd x (hrs hx)
        omega)
    have hdis (i : Fin t) : Disjoint (b : Set V) (B i) :=
      Set.disjoint_left.mpr fun _ hz hy ↦ (hb _ (hBr i hy)).1 hz
    have hedge (i : Fin t) : ∃ x ∈ b, ∃ y ∈ B i, G.Adj x y := by
      obtain ⟨y, hy⟩ := (hB.connected i).nonempty
      obtain ⟨x, hx, hxy⟩ := (hb y (hBr i hy)).2
      exact ⟨x, hx, y, hy, hxy⟩
    refine ⟨Fin.cases (b : Set V) B, ⟨Fin.cases hc hB.connected, ?_, ?_⟩,
      Fin.cases (show (b : Set V) ⊆ s from hbs) (fun i ↦ (hBr i).trans (by exact hrs))⟩
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact fun h ↦ (h rfl).elim
      · exact fun _ ↦ hdis _
      · exact fun _ ↦ (hdis _).symm
      · exact fun h ↦ hB.disjoint (fun he ↦ h (congrArg Fin.succ he))
    · intro i j e
      have hne := cliqueFinGraph_adj.mp e
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact (hne rfl).elim
      · exact hedge _
      · rename_i i
        obtain ⟨x, hx, y, hy, hxy⟩ := hedge i
        exact ⟨y, hy, x, hx, hxy.symm⟩
      · exact hB.edge (cliqueFinGraph_adj.mpr (fun he ↦ hne (congrArg Fin.succ he)))

-- If d is a lower degree bound on s, then d² ≤ 25 t² (|s| - d).
private lemma degree_sq {t : ℕ} (h : ¬IsMinor (cliqueFinGraph t) ⟨V, G⟩)
    (s : Finset V) (hs : s.Nonempty) (d : ℕ) (hd : ∀ x ∈ s, d ≤ #(nbr G s x)) :
    d ^ 2 ≤ 25 * t ^ 2 * (#s - d) := by
  let m := #s - d
  obtain ⟨x, hx⟩ := hs
  have hlt := (hd x hx).trans_lt (nbr_lt G hx)
  have hp : 0 < m.sqrt := Nat.sqrt_pos.mpr (Nat.sub_pos_of_lt hlt)
  have hsmall : d < t * (2 * (m.sqrt + 1) + 1) := by
    by_contra! hlarge
    have hm : #s - d < (m.sqrt + 1) * (m.sqrt + 1) := Nat.lt_succ_sqrt m
    obtain ⟨B, hB, _⟩ := branches G (m.sqrt + 1) (by omega) t s ⟨x, hx⟩
      (fun z hz ↦ by have := hd z hz; omega) (fun z hz ↦ hlarge.trans (hd z hz))
    exact h ((isMinor_iff_exists_branchSetModel _ _).mpr ⟨B, hB⟩)
  calc
    d ^ 2 ≤ (t * (5 * m.sqrt)) ^ 2 := by
      exact Nat.pow_le_pow_left (hsmall.le.trans (Nat.mul_le_mul_left _ (by omega))) _
    _ = 25 * t ^ 2 * (m.sqrt * m.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le m)

end

-- A minor-minimal graph of high edge density has many common neighbours on every
-- edge. Apply the preceding estimate inside the neighbourhood of a low-degree vertex.
section

attribute [local instance] FinGraph.fin

private lemma induce_minor {V : Type} [Finite V] (G : SimpleGraph V) (s : Set V) :
    IsMinor ⟨s, G.induce s⟩ ⟨V, G⟩ := by
  apply (isMinor_iff_exists_branchSetModel _ _).mpr
  refine ⟨fun i ↦ {(i : V)}, ⟨fun _ ↦ Connected.of_subsingleton, ?_, ?_⟩⟩
  · exact fun _ _ h ↦ Set.disjoint_singleton.mpr (fun e ↦ h (Subtype.ext e))
  · exact fun {i j} h ↦ ⟨i, rfl, j, rfl, h⟩

private lemma low_degree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Nat.card V) (k : ℕ) (he : Nat.card G.edgeSet ≤ k * Nat.card V) :
    ∃ x, G.degree x ≤ 2 * k := by
  rw [Nat.card_eq_fintype_card] at hn
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card] at he
  by_contra! hh
  have hl : ∑ _ : V, 2 * k < ∑ x, G.degree x :=
    sum_lt_sum_of_nonempty (card_pos.mp (by simpa using hn)) (fun x _ ↦ hh x)
  rw [sum_const, card_univ, smul_eq_mul, G.sum_degrees_eq_twice_card_edges] at hl
  nlinarith

private lemma edge_bound {t : ℕ} (ht : 0 < t) (A : FinGraph.{0})
    (h : ¬IsMinor (cliqueFinGraph t) A) :
    Nat.card A.G.edgeSet ≤ 64 * t ^ 2 * Nat.card A.V := by
  classical
  let _ := Fintype.ofFinite A.V
  by_contra! he
  have hp : 0 < Nat.card A.G.edgeSet := by omega
  obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.mp (show A.G ≠ ⊥ by
    intro ha
    simp [ha] at hp)
  have hn : 0 < Nat.card A.V := Nat.card_pos_iff.mpr ⟨⟨u⟩, inferInstance⟩
  let k := (Nat.card A.G.edgeSet - 1) / Nat.card A.V
  have hk : 64 * t ^ 2 ≤ k := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hlo : k * Nat.card A.V < Nat.card A.G.edgeSet := by
    have := (Nat.le_div_iff_mul_le hn).mp (le_refl k)
    omega
  have hhi : Nat.card A.G.edgeSet ≤ (k + 1) * Nat.card A.V := by
    rw [mul_comm]
    exact Nat.le_of_pred_lt (Nat.lt_mul_div_succ _ hn)
  obtain ⟨x, hx⟩ := low_degree A.G hn (k + 1) hhi
  by_cases hz : A.G.degree x = 0
  · let S := ({x} : Set A.V)ᶜ
    let J : FinGraph := ⟨S, A.G.induce S⟩
    have hlt : Nat.card J.V < Nat.card A.V := by
      change Nat.card S < Nat.card A.V
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (x := x) (by simp [S])
    have hi := edge_bound ht J (fun hh ↦ h (hh.trans (induce_minor A.G S)))
    have heq : Nat.card J.G.edgeSet = Nat.card A.G.edgeSet := by
      change Nat.card (A.G.induce ({x} : Set A.V)ᶜ).edgeSet = _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
        ← edgeFinset_card, card_edgeFinset_induce_compl_singleton,
        card_edgeFinset_deleteIncidenceSet, hz, Nat.sub_zero]
    exact he.not_ge (heq ▸ hi.trans (Nat.mul_le_mul_left _ hlt.le))
  have hall (y : A.V) (hy : A.G.Adj x y) : k ≤ Nat.card (A.G.commonNeighbors x y) := by
    by_contra! hsmall
    obtain ⟨J, hm, hcard, _, hl⟩ := exists_minor_contractEdge_card_bound A hy
    have hi := edge_bound ht J (fun hh ↦ h (hh.trans hm))
    have := hi.trans (Nat.mul_le_mul_right (Nat.card J.V) hk)
    rw [← hcard, Nat.mul_add, mul_one] at hlo
    omega
  have hne : (A.G.neighborFinset x).Nonempty := card_pos.mp (by
    rw [card_neighborFinset_eq_degree]; omega)
  have hs := degree_sq A.G h _ hne k (by
    intro y hy
    refine (hall y ((A.G.mem_neighborFinset x y).mp hy)).trans ?_
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    apply card_le_card
    intro z hz'
    obtain ⟨hxz, hyz⟩ := A.G.mem_commonNeighbors.mp (Set.mem_toFinset.mp hz')
    exact mem_filter.mpr ⟨(A.G.mem_neighborFinset _ _).mpr hxz, hyz⟩)
  rw [card_neighborFinset_eq_degree] at hs
  have hk2 : 2 ≤ k := by nlinarith
  have hle := hs.trans (Nat.mul_le_mul_left _ (show A.G.degree x - k ≤ 2 * k by omega))
  nlinarith [Nat.mul_le_mul_right k hk, Nat.mul_pos (show 0 < t ^ 2 by positivity)
    (show 0 < k by omega)]
termination_by Nat.card A.V
decreasing_by all_goals omega

private lemma sparse_vertex {V : Type} [Finite V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 0 < t) (h : ¬IsMinor (cliqueFinGraph t) ⟨V, G⟩)
    (s : Finset V) (hs : s.Nonempty) : ∃ x ∈ s, #(nbr G s x) ≤ 128 * t ^ 2 := by
  classical
  let S := (s : Set V)
  have hp : 0 < Nat.card S := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact card_pos.mpr hs
  have he := edge_bound ht ⟨S, G.induce S⟩ (fun hh ↦ h (hh.trans (induce_minor G S)))
  obtain ⟨x, hx⟩ := low_degree (G.induce S) hp (64 * t ^ 2) he
  have hle : #(nbr G s x) ≤ (G.induce S).degree x := by
    rw [← card_neighborFinset_eq_degree,
      ← card_map (Function.Embedding.subtype (fun y ↦ y ∈ S))]
    apply card_le_card
    intro y hy
    obtain ⟨hys, hxy⟩ := mem_filter.mp hy
    exact mem_map.mpr ⟨⟨y, hys⟩, (mem_neighborFinset _ _ _).mpr hxy, rfl⟩
  exact ⟨x, x.property, hle.trans (by omega)⟩

end

-- The search for cliques on at most 128 t² vertices has a bounded exponential
-- potential. At scale x = √(1 + n/t), a deletion saves at least 1/x³ in the exponent,
-- and restricting to the neighbours of a minimum-degree vertex saves at least 3x.
section

open Real

private noncomputable def scale (t n : ℝ) := √(1 + n / t)

private noncomputable def weight (t n : ℝ) := 4096 * t * (1 - 1 / scale t n)

private lemma scale_pos {t n : ℝ} (ht : 0 < t) (hn : 0 ≤ n) : 0 < scale t n := by
  unfold scale
  positivity

private lemma scale_sq {t n : ℝ} (ht : 0 < t) (hn : 0 ≤ n) :
    scale t n ^ 2 = 1 + n / t := Real.sq_sqrt (by positivity)

private lemma weight_diff {t n m : ℝ} (ht : 0 < t) (hm : 0 ≤ m) (hmn : m ≤ n) :
    2048 * (n - m) ≤ (weight t n - weight t m) * scale t n ^ 3 := by
  let x := scale t n
  let y := scale t m
  have hx : 0 < x := scale_pos ht (hm.trans hmn)
  have hy : 0 < y := scale_pos ht hm
  have hyx : y ≤ x := Real.sqrt_le_sqrt (by gcongr)
  have he : (weight t n - weight t m) * (x * y * (x + y)) = 4096 * (n - m) := by
    calc
      _ = 4096 * t * (x ^ 2 - y ^ 2) := by
        change (4096 * t * (1 - 1 / x) - 4096 * t * (1 - 1 / y)) * _ = _
        field_simp
        ring
      _ = _ := by
        rw [show x ^ 2 = _ from scale_sq ht (hm.trans hmn), show y ^ 2 = _ from scale_sq ht hm]
        field_simp
        ring
  have hpos : 0 ≤ weight t n - weight t m := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < x * y * (x + y) by positivity)
    rw [he]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hmn)
  have hle : x * y * (x + y) ≤ 2 * x ^ 3 := by
    calc
      _ ≤ x * x * (x + x) := by gcongr
      _ = _ := by ring
  change _ ≤ _ * x ^ 3
  linarith only [he, mul_le_mul_of_nonneg_left hle hpos]

private lemma scale_fourth {t n d : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (hgap : 1 ≤ n - d)
    (hn : n ≤ 128 * t ^ 2) (hs : d ^ 2 ≤ 25 * t ^ 2 * (n - d)) :
    scale t n ^ 4 ≤ 512 * (n - d) := by
  have hm : 0 ≤ n - d := by linarith
  have h₁ : t ^ 2 ≤ t ^ 2 * (n - d) := le_mul_of_one_le_right (sq_nonneg _) hgap
  have h₂ : (n - d) ^ 2 ≤ 128 * t ^ 2 * (n - d) := by
    rw [sq (n - d)]
    exact mul_le_mul_of_nonneg_right (by linarith) hm
  rw [show 4 = 2 * 2 from rfl, pow_mul, scale_sq ht (by linarith)]
  field_simp
  nlinarith only [h₁, h₂, hs, sq_nonneg (t - d), sq_nonneg (t - (n - d)),
    sq_nonneg (d - (n - d)), mul_nonneg (sq_nonneg t) hm]

private lemma weight_split {t n d : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (hgap : 1 ≤ n - d)
    (hn : n ≤ 128 * t ^ 2) (hs : d ^ 2 ≤ 25 * t ^ 2 * (n - d)) :
    exp (weight t (n - 1)) + exp (weight t d) ≤ exp (weight t n) := by
  let x := scale t n
  have hx : 0 < x := scale_pos ht (by linarith)
  have he : (1 + x ^ 3) * exp (weight t (n - 1)) ≤ x ^ 3 * exp (weight t n) := by
    have hl : 1 + x ^ 3 ≤ x ^ 3 * exp (weight t n - weight t (n - 1)) := by
      have hw := weight_diff ht (show 0 ≤ n - 1 by linarith) (show n - 1 ≤ n by linarith)
      change _ ≤ _ * x ^ 3 at hw
      linarith only [hw, mul_le_mul_of_nonneg_left (add_one_le_exp
        (weight t n - weight t (n - 1))) (pow_nonneg hx.le 3)]
    have := mul_le_mul_of_nonneg_right hl (exp_pos (weight t (n - 1))).le
    rwa [mul_assoc, ← Real.exp_add, sub_add_cancel] at this
  have he' : (1 + x ^ 3) * exp (weight t d) ≤ exp (weight t n) := by
    have hw := weight_diff ht hd (show d ≤ n by linarith)
    change _ ≤ _ * x ^ 3 at hw
    have hx4 : x ^ 4 ≤ 512 * (n - d) := scale_fourth ht hd hgap hn hs
    have h₃ : 3 * x ≤ weight t n - weight t d := by
      apply le_of_mul_le_mul_right _ (pow_pos hx 3)
      linarith only [hw, hx4, pow_pos hx 4]
    have hl : 1 + x ^ 3 ≤ exp (weight t n - weight t d) := by
      refine le_trans ?_ (Real.exp_le_exp.mpr h₃)
      rw [show (3 : ℝ) * x = (↑(3 : ℕ) : ℝ) * x by norm_num, exp_nat_mul]
      exact le_trans (by nlinarith [sq_nonneg x] : 1 + x ^ 3 ≤ (x + 1) ^ 3)
        (pow_le_pow_left₀ (by positivity) (add_one_le_exp x) _)
    have := mul_le_mul_of_nonneg_right hl (exp_pos (weight t d)).le
    rwa [← Real.exp_add, sub_add_cancel] at this
  apply le_of_mul_le_mul_left _ (show 0 < 1 + x ^ 3 by positivity)
  linarith only [he, he']

end

/-- The number of nonempty cliques (finite sets of pairwise adjacent vertices, not necessarily
maximal) of `G`, as a `Nat.card`: it is `0` when `G` has infinitely many nonempty cliques, which
happens on every infinite vertex type, since every singleton is a clique. -/
noncomputable def numCliques {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card {s : Finset V // s.Nonempty ∧ G.IsClique (s : Set V)}

/-- Wood's question, with a positive answer: there is a constant `c` such that, for every positive
integer `t`, every graph on `n` vertices with no `K_t` minor has at most `c ^ t * n` cliques. -/
def cliquesMinorFree : Prop :=
  ∃ c : ℝ, ∀ (t : ℕ), 0 < t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ IsMinor (cliqueFinGraph t) ⟨V, G⟩ → (numCliques G : ℝ) ≤ c ^ t * Fintype.card V

section

open Real

variable {V : Type} (G : SimpleGraph V)

-- Include the empty clique while branching: a singleton then needs no special case.
private noncomputable def family (s : Finset V) : Finset (Finset V) := by
  classical
  exact s.powerset.filter fun a ↦ G.IsClique (a : Set V)

private lemma mem_family {s a : Finset V} :
    a ∈ family G s ↔ a ⊆ s ∧ G.IsClique (a : Set V) := by
  classical
  simp [family]

private lemma family_empty : family G ∅ = {∅} := by
  ext a
  simp only [mem_family, subset_empty, mem_singleton]
  exact ⟨And.left, fun ha ↦ ⟨ha, by rw [ha, coe_empty]; exact isClique_empty⟩⟩

private lemma count_univ [Fintype V] : numCliques G + 1 = #(family G univ) := by
  classical
  have he : ∅ ∈ family G univ := (mem_family G).mpr ⟨empty_subset _, by
    rw [coe_empty]; exact isClique_empty⟩
  have heq : numCliques G = #((family G univ).erase ∅) := by
    unfold numCliques
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext a
    simp [mem_family, nonempty_iff_ne_empty]
  rw [heq, card_erase_add_one he]

private lemma split_family [DecidableRel G.Adj] [DecidableEq V] (s : Finset V) (x : V) :
    (#(family G s) : ℝ) ≤ #(family G (s.erase x)) + (#(family G (nbr G s x)) : ℝ) := by
  have ha : #{a ∈ family G s | x ∈ a} ≤ #(family G (nbr G s x)) := by
    apply card_le_card_of_injOn (fun a ↦ a.erase x)
    · intro a ha
      obtain ⟨ha, hx⟩ := mem_filter.mp ha
      obtain ⟨has, hc⟩ := (mem_family G).mp ha
      refine (mem_family G).mpr ⟨?_, hc.subset (by exact erase_subset x a)⟩
      intro y hy
      obtain ⟨hyx, hya⟩ := mem_erase.mp hy
      exact mem_filter.mpr ⟨has hya, (G.isClique_iff.mp hc) hx hya hyx.symm⟩
    · intro a ha b hb hab
      exact (insert_erase (mem_filter.mp ha).2).symm.trans
        ((congrArg (insert x) hab).trans (insert_erase (mem_filter.mp hb).2))
  have hb : #{a ∈ family G s | x ∉ a} ≤ #(family G (s.erase x)) := by
    apply card_le_card
    intro a ha
    obtain ⟨ha, hx⟩ := mem_filter.mp ha
    obtain ⟨has, hc⟩ := (mem_family G).mp ha
    exact (mem_family G).mpr ⟨fun y hy ↦ mem_erase.mpr ⟨fun e ↦ hx (e ▸ hy), has hy⟩, hc⟩
  have he := card_filter_add_card_filter_not (s := family G s) (fun a ↦ x ∈ a)
  exact_mod_cast (show #(family G s) ≤ #(family G (s.erase x)) + #(family G (nbr G s x)) by
    omega)

variable [Finite V] {t : ℕ}

private lemma small_family (ht : 0 < t) (h : ¬IsMinor (cliqueFinGraph t) ⟨V, G⟩)
    (s : Finset V) (hs : #s ≤ 128 * t ^ 2) :
    (#(family G s) : ℝ) ≤ exp (weight t #s) := by
  classical
  by_cases hn : s.Nonempty
  · obtain ⟨x, hx, hmin⟩ := exists_min_image s (fun x ↦ #(nbr G s x)) hn
    have hlt := nbr_lt G hx
    have hd := degree_sq G h s hn _ hmin
    have hgap : 1 ≤ (#s : ℝ) - #(nbr G s x) := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 1 + #(nbr G s x) ≤ #s by omega)
    have hd' : (#(nbr G s x) : ℝ) ^ 2 ≤ 25 * (t : ℝ) ^ 2 * ((#s : ℝ) - #(nbr G s x)) := by
      rw [← Nat.cast_sub hlt.le]
      exact_mod_cast hd
    have he := small_family ht h (s.erase x) (le_trans (card_le_card (erase_subset _ _)) hs)
    rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr hn), Nat.cast_one] at he
    exact (split_family G s x).trans ((add_le_add he
      (small_family ht h (nbr G s x) (hlt.le.trans hs))).trans
        (weight_split (by exact_mod_cast ht) (by positivity) hgap (by exact_mod_cast hs) hd'))
  · rw [not_nonempty_iff_eq_empty.mp hn, family_empty]
    simp [weight, scale]
termination_by #s
decreasing_by
  · classical exact card_erase_lt_of_mem hx
  · exact hlt

-- Peel one vertex at a time. Its neighbourhood is small enough for the exponential
-- bound above, independently of the size of the ambient graph.
private lemma all_family (ht : 0 < t) (h : ¬IsMinor (cliqueFinGraph t) ⟨V, G⟩)
    (s : Finset V) : (#(family G s) : ℝ) ≤ exp 4096 ^ t * #s + 1 := by
  classical
  by_cases hn : s.Nonempty
  · obtain ⟨x, hx, hs⟩ := sparse_vertex G ht h s hn
    have he := all_family ht h (s.erase x)
    have hl : exp (weight t #(nbr G s x)) ≤ exp 4096 ^ t := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      unfold weight
      have hp := scale_pos (show (0 : ℝ) < t by exact_mod_cast ht)
        (show (0 : ℝ) ≤ #(nbr G s x) by positivity)
      have : 0 ≤ 4096 * (t : ℝ) * (1 / scale t #(nbr G s x)) := by positivity
      linarith only [this]
    refine (split_family G s x).trans
      ((add_le_add he ((small_family G ht h _ hs).trans hl)).trans ?_)
    rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr hn), Nat.cast_one]
    exact le_of_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp hn, family_empty]
    simp
termination_by #s
decreasing_by classical exact card_erase_lt_of_mem hx

end

/--
Resolved true: Lee and Oum proved that every `n`-vertex graph with no `K_t`-subdivision, in
particular every graph with no `K_t` minor, has at most `2 ^ (50 t) * n` cliques, answering Wood's
question; Fox and Wei later found the optimal base, `3 ^ (2t/3 + o(t)) * n` for `K_t`-minor-free
graphs. Source: Open Problem Garden, Number of Cliques in Minor-Closed Classes (node 37081; D. R.
Wood), http://www.openproblemgarden.org/op/number_of_cliques_in_minor_closed_classes; resolution: C.
Lee and S. Oum, Number of cliques in graphs with a forbidden subdivision, SIAM J. Discrete Math. 29
(2015), 1999-2005, doi:10.1137/140979988; arXiv:1407.7707, Theorem 1.1: for all positive integers t,
every n-vertex graph with no K_t-subdivision has at most 2^{50t} n cliques; abstract: 'This strongly
answers a question of D. Wood asking if the number of cliques in n-vertex graphs with no K_t-minor
is at most 2^{ct} n'; the source page's 2014 update records the affirmative answer; J. Fox and F.
Wei, J. Combin. Theory Ser. B 126 (2017), 175-197, prove the bound 3^{2t/3+o(t)} n for
K_t-minor-free graphs, https://doi.org/10.1137/140979988.
-/
public theorem cliquesMinorFree_holds : cliquesMinorFree := by
  classical
  refine ⟨Real.exp 4096, ?_⟩
  intro t ht V _ G h
  have hb := all_family G ht h univ
  rw [← count_univ, Nat.cast_add, Nat.cast_one, card_univ] at hb
  exact le_of_add_le_add_right hb

end MathlibExt.GraphTheory.CliquesMinorFreeOpenGardenProblem37081Wanted
