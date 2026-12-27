/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EptGraphRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# EPT GRAPH RECOGNITION belongs to NP

This module proves `eptGraphRecognition_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EptGraphRecognition

open SimpleGraph

/-! ### Certificates -/

-- A chain of the certificate's tree: nodes with their positions below the top, which sits at
-- position `0`; equal nodes have equal positions, and each node below the top hangs, in the tree
-- `Tr` of `(child, parent)` pairs, under the node one position up.
private def ChainOk (Tr : List (ℕ × ℕ)) (L : List (ℕ × ℕ)) : Prop :=
  (∃ x ∈ L, x.2 = 0) ∧ L.Nodup ∧ (∀ x ∈ L, ∀ y ∈ L, (x.1 = y.1 ↔ x.2 = y.2)) ∧
    ∀ x ∈ L, x.2 ≠ 0 → ∃ y ∈ L, (x.1, y.1) ∈ Tr ∧ x.2 = y.2 + 1

-- A certificate: the host tree as `(child, parent)` pairs, and for some vertices a row with the
-- two chains of its path, which meet only at their common top.
private abbrev Cert := List (ℕ × ℕ) × List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))

-- The certificate `q` represents the graph of `i`: two vertices with rows are adjacent exactly
-- when some node lies below the top on both of their paths, and vertices without rows are
-- isolated.
private def Valid (i : EptGraphRecognitionInstance) (q : Cert) : Prop :=
  i.2.Nodup ∧ (∀ e ∈ i.2, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) ∧
    (∀ e ∈ i.2, (∃ r ∈ q.2, r.1 = e.1) ∧ ∃ r ∈ q.2, r.1 = e.2) ∧
    (∀ t ∈ q.1, t.2 < t.1) ∧ (∀ t ∈ q.1, ∀ t' ∈ q.1, t.1 = t'.1 → t.2 = t'.2) ∧
    (∀ r ∈ q.2, r.1 < i.1 ∧ ChainOk q.1 r.2.1 ∧ ChainOk q.1 r.2.2 ∧
      ∀ x ∈ r.2.1, ∀ y ∈ r.2.2, (x.1 = y.1 ↔ x.2 = 0 ∧ y.2 = 0)) ∧
    ∀ r ∈ q.2, ∀ s ∈ q.2, r.1 ≠ s.1 →
      ((r.1, s.1) ∈ i.2 ∨ (s.1, r.1) ∈ i.2 ↔
        ∃ x ∈ r.2.1 ++ r.2.2, ∃ y ∈ s.2.1 ++ s.2.2, x.2 ≠ 0 ∧ y.2 ≠ 0 ∧ x.1 = y.1)

/-! ### Soundness: the tree of a certificate -/

-- The parent of node `j`: the parent listed for it, or `0`.
private def up (Tr : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  ((Tr.find? fun t => t.1 == j).map Prod.snd).getD 0

private theorem up_eq {Tr : List (ℕ × ℕ)} (hfun : ∀ t ∈ Tr, ∀ t' ∈ Tr, t.1 = t'.1 → t.2 = t'.2)
    {j p : ℕ} (h : (j, p) ∈ Tr) : up Tr j = p := by
  unfold up
  cases hf : Tr.find? (fun t => t.1 == j) with
  | none => exact absurd (List.find?_eq_none.mp hf _ h) (by simp)
  | some t =>
    have h₁ := List.find?_some hf
    simp only [beq_iff_eq] at h₁
    exact hfun t (List.mem_of_find?_eq_some hf) (j, p) h h₁

private theorem up_lt {Tr : List (ℕ × ℕ)} (hlt : ∀ t ∈ Tr, t.2 < t.1) (j : ℕ) :
    up Tr j ≤ j ∧ (j ≠ 0 → up Tr j < j) := by
  unfold up
  cases hf : Tr.find? (fun t => t.1 == j) with
  | none => exact ⟨Nat.zero_le _, Nat.pos_of_ne_zero⟩
  | some t =>
    have h₁ := List.find?_some hf
    simp only [beq_iff_eq] at h₁
    have h₂ := hlt t (List.mem_of_find?_eq_some hf)
    simp only [Option.map_some, Option.getD_some]
    exact ⟨by omega, fun _ => by omega⟩

-- The parent of a node `j ≤ M`, again at most `M`.
private def upFin (Tr : List (ℕ × ℕ)) (hlt : ∀ t ∈ Tr, t.2 < t.1) (M : ℕ) (j : Fin (M + 1)) :
    Fin (M + 1) :=
  ⟨up Tr j, lt_of_le_of_lt (up_lt hlt j).1 j.isLt⟩

-- The certificate's tree on the nodes `0, …, M`, rooted at `0`, deeper nodes numbered higher.
@[reducible] private def hostOf (Tr : List (ℕ × ℕ)) (hlt : ∀ t ∈ Tr, t.2 < t.1) (M : ℕ) :
    TreewidthDuality.ParentTree.{0} where
  depth := Fin.val
  down j hj := (up_lt hlt j).2 fun h => hj (Fin.ext h)
  Node := Fin (M + 1)
  parent := upFin Tr hlt M
  root := 0
  fixed := Fin.ext (Nat.le_zero.mp (up_lt hlt 0).1)

-- The node `x` of the tree on `0, …, M`, read modulo `M + 1`.
private def pt (M x : ℕ) : Fin (M + 1) := ⟨x % (M + 1), Nat.mod_lt _ (Nat.succ_pos M)⟩

private theorem val_cast {M x : ℕ} (h : x ≤ M) : (pt M x : ℕ) = x :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

-- Climbing from a node of a chain to its top through parents is a path, whose vertices are the
-- chain's nodes up to that position and whose edges join those below the top to their parents.
private theorem climb_spec {Tr : List (ℕ × ℕ)} (hlt : ∀ t ∈ Tr, t.2 < t.1)
    (hfun : ∀ t ∈ Tr, ∀ t' ∈ Tr, t.1 = t'.1 → t.2 = t'.2) {M : ℕ} {L : List (ℕ × ℕ)}
    (hL : ChainOk Tr L) (hM : ∀ x ∈ L, x.1 ≤ M) (k x : ℕ) (hx : (x, k) ∈ L) :
    ∃ t, (t, 0) ∈ L ∧ ∃ w : (hostOf Tr hlt M).graph.Walk (pt M x) (pt M t),
      w.IsPath ∧ (∀ z, z ∈ w.support ↔ ∃ q ∈ L, q.2 ≤ k ∧ z = (pt M q.1)) ∧
      ∀ e, e ∈ w.edges ↔ ∃ q ∈ L, q.2 ≠ 0 ∧ q.2 ≤ k ∧
        e = s((pt M q.1), (hostOf Tr hlt M).parent (pt M q.1)) := by
  obtain ⟨-, -, hsame, hpred⟩ := hL
  induction k generalizing x with
  | zero =>
    refine ⟨x, hx, .nil, .nil, fun z => ?_, fun e => ?_⟩
    · simp only [Walk.support_nil, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨(x, 0), hx, le_rfl, rfl⟩
      · rintro ⟨q, hq, hq0, rfl⟩
        rw [(hsame q hq _ hx).mpr (by simp only; omega)]
    · simp only [Walk.edges_nil, List.not_mem_nil, false_iff, not_exists, not_and]
      intro q _ h₁ h₂
      omega
  | succ k ih =>
    obtain ⟨y, hy, hxy, hk⟩ := hpred _ hx (Nat.succ_ne_zero k)
    have hyk : y.2 = k := by simp only at hk; omega
    obtain ⟨t, ht, w, hwp, hws, hwe⟩ := ih y.1 (by rw [← hyk]; exact hy)
    have hxM := hM _ hx
    have hyM := hM _ hy
    have hyx := hlt _ hxy
    have hpar : (hostOf Tr hlt M).parent (pt M x) = (pt M y.1) :=
      Fin.ext (by
        change up Tr ((pt M x) : ℕ) = _
        rw [val_cast hxM, val_cast hyM, up_eq hfun hxy])
    have hx0 : pt M x ≠ (hostOf Tr hlt M).root := fun h => by
      have h₁ : (pt M x : ℕ) = 0 := congrArg Fin.val h
      rw [val_cast hxM] at h₁
      simp only at hyx
      omega
    have hadj := (hostOf Tr hlt M).adj_parent hx0
    rw [hpar] at hadj
    have hnot : (pt M x) ∉ w.support := fun hz => by
      obtain ⟨q, hq, hqk, hqx⟩ := (hws _).mp hz
      have h₁ := congrArg Fin.val hqx
      rw [val_cast hxM, val_cast (hM _ hq)] at h₁
      have h₂ := (hsame _ hx q hq).mp h₁
      simp only at h₂
      omega
    refine ⟨t, ht, .cons hadj w, hwp.cons hnot, fun z => ?_, fun e => ?_⟩
    · rw [Walk.support_cons, List.mem_cons, hws]
      constructor
      · rintro (rfl | ⟨q, hq, hqk, rfl⟩)
        · exact ⟨(x, k + 1), hx, le_rfl, rfl⟩
        · exact ⟨q, hq, by omega, rfl⟩
      · rintro ⟨q, hq, hqk, rfl⟩
        rcases Nat.lt_or_ge q.2 (k + 1) with h | h
        · exact Or.inr ⟨q, hq, by omega, rfl⟩
        · left
          rw [(hsame q hq _ hx).mpr (by simp only; omega)]
    · rw [Walk.edges_cons, List.mem_cons, hwe]
      constructor
      · rintro (rfl | ⟨q, hq, hq0, hqk, rfl⟩)
        · exact ⟨(x, k + 1), hx, Nat.succ_ne_zero k, le_rfl, by rw [hpar]⟩
        · exact ⟨q, hq, hq0, by omega, rfl⟩
      · rintro ⟨q, hq, hq0, hqk, rfl⟩
        rcases Nat.lt_or_ge q.2 (k + 1) with h | h
        · exact Or.inr ⟨q, hq, hq0, by omega, rfl⟩
        · left
          rw [(hsame q hq _ hx).mpr (by simp only; omega), hpar]

-- The two chains of a row, climbed from their deepest nodes and joined at their common top, form
-- a path whose edges join the nodes below the top to their parents.
private theorem row_path {Tr : List (ℕ × ℕ)} (hlt : ∀ t ∈ Tr, t.2 < t.1)
    (hfun : ∀ t ∈ Tr, ∀ t' ∈ Tr, t.1 = t'.1 → t.2 = t'.2) {M : ℕ} {A B : List (ℕ × ℕ)}
    (hA : ChainOk Tr A) (hB : ChainOk Tr B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, (x.1 = y.1 ↔ x.2 = 0 ∧ y.2 = 0)) (hM : ∀ x ∈ A ++ B, x.1 ≤ M) :
    ∃ (a b : (hostOf Tr hlt M).Node) (p : (hostOf Tr hlt M).graph.Walk a b), p.IsPath ∧
      ∀ e, e ∈ p.edges ↔ ∃ x ∈ A ++ B, x.2 ≠ 0 ∧
        e = s(pt M x.1, (hostOf Tr hlt M).parent (pt M x.1)) := by
  classical
  have hMA : ∀ x ∈ A, x.1 ≤ M := fun x hx => hM x (List.mem_append_left _ hx)
  have hMB : ∀ x ∈ B, x.1 ≤ M := fun x hx => hM x (List.mem_append_right _ hx)
  obtain ⟨a₀, ha₀, -⟩ := hA.1
  obtain ⟨b₀, hb₀, -⟩ := hB.1
  have hsB := hB.2.2.1
  obtain ⟨xa, hxa, hxamax⟩ := A.toFinset.exists_max_image Prod.snd ⟨a₀, List.mem_toFinset.mpr ha₀⟩
  obtain ⟨xb, hxb, hxbmax⟩ := B.toFinset.exists_max_image Prod.snd ⟨b₀, List.mem_toFinset.mpr hb₀⟩
  rw [List.mem_toFinset] at hxa hxb
  obtain ⟨t, ht, wa, hwap, hwas, hwae⟩ := climb_spec hlt hfun hA hMA xa.2 xa.1 hxa
  obtain ⟨t', ht', wb, hwbp, hwbs, hwbe⟩ := climb_spec hlt hfun hB hMB xb.2 xb.1 hxb
  obtain rfl : t = t' := (hAB _ ht _ ht').mpr ⟨rfl, rfl⟩
  refine ⟨_, _, wa.append wb.reverse, ?_, fun e => ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, Walk.support_reverse, List.nodup_append]
    have hnb := List.nodup_reverse.mpr hwbp.support_nodup
    refine ⟨hwap.support_nodup, hnb.sublist (List.tail_sublist _), fun z hza z' hzb hzz => ?_⟩
    subst hzz
    have hrev : wb.support.reverse = pt M t :: wb.support.reverse.tail := by
      rw [← Walk.support_reverse]
      exact (Walk.cons_tail_support _).symm
    have hzt : z ≠ pt M t := fun h => by
      rw [hrev] at hnb
      exact (List.nodup_cons.mp hnb).1 (h ▸ hzb)
    obtain ⟨qa, hqa, -, rfl⟩ := (hwas z).mp hza
    obtain ⟨qb, hqb, -, hqbz⟩ := (hwbs _).mp
      (List.mem_reverse.mp (List.mem_of_mem_tail hzb))
    have h₁ := congrArg Fin.val hqbz
    rw [val_cast (hMA _ hqa), val_cast (hMB _ hqb)] at h₁
    obtain ⟨-, hqb0⟩ := (hAB _ hqa _ hqb).mp h₁
    have h₂ := (hsB _ hqb _ ht').mpr hqb0
    exact hzt (by rw [h₁, h₂])
  · rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse, hwae, hwbe]
    constructor
    · rintro (⟨x, hx, h₀, -, rfl⟩ | ⟨x, hx, h₀, -, rfl⟩)
      · exact ⟨x, List.mem_append_left _ hx, h₀, rfl⟩
      · exact ⟨x, List.mem_append_right _ hx, h₀, rfl⟩
    · rintro ⟨x, hx, h₀, rfl⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl ⟨x, hx, h₀, hxamax x (List.mem_toFinset.mpr hx), rfl⟩
      · exact Or.inr ⟨x, hx, h₀, hxbmax x (List.mem_toFinset.mpr hx), rfl⟩

-- In a tree given by parents, an edge to a parent determines its lower end.
private theorem eq_of_parent_edge {F : TreewidthDuality.ParentTree.{0}} {z z' : F.Node}
    (hz : z ≠ F.root) (hz' : z' ≠ F.root) (h : s(z, F.parent z) = s(z', F.parent z')) : z = z' := by
  rcases Sym2.eq_iff.mp h with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
  · exact h₁
  · have h₃ := F.down z hz
    have h₄ := F.down z' hz'
    rw [h₂] at h₃
    rw [← h₁] at h₄
    omega

-- Each row's two chains give its vertex a path; a vertex without a row takes the one-node path at
-- the root. Paths share an edge exactly when the rows share a node below their tops.
private theorem sound_of_valid {i : EptGraphRecognitionInstance} {q : Cert} (h : Valid i q) :
    WellFormed i ∧ EptGraphRecognitionFeasible i := by
  classical
  obtain ⟨n, es⟩ := i
  obtain ⟨Tr, rows⟩ := q
  dsimp only [Valid] at h
  obtain ⟨hnd, hes, hend, hlt, hfun, hrow, hpair⟩ := h
  have hvert (e : ℕ × ℕ) (he : e ∈ es) : e.1 < n ∧ e.2 < n := by
    obtain ⟨⟨r, hr, h₁⟩, t, ht, h₂⟩ := hend e he
    exact ⟨h₁ ▸ (hrow r hr).1, h₂ ▸ (hrow t ht).1⟩
  refine ⟨⟨hnd, fun e he => ⟨(hvert e he).1, (hvert e he).2, (hes e he).1, (hes e he).2⟩⟩, ?_⟩
  let M : ℕ := (rows.map fun r => ((r.2.1 ++ r.2.2).map Prod.fst).sum).sum
  have hM (r : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) (hr : r ∈ rows) (x : ℕ × ℕ)
      (hx : x ∈ r.2.1 ++ r.2.2) : x.1 ≤ M :=
    (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans (List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun r : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) =>
        ((r.2.1 ++ r.2.2).map Prod.fst).sum) hr))
  let F := hostOf Tr hlt M
  let pick : Fin n → Option (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := fun v =>
    if hv : ∃ r ∈ rows, r.1 = v.val then some (Classical.choose hv) else none
  have hpick (v : Fin n) (r : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) (h : pick v = some r) :
      r ∈ rows ∧ r.1 = v.val := by
    simp only [pick] at h
    split_ifs at h with hv
    obtain rfl := Option.some.inj h
    exact Classical.choose_spec hv
  have hnone (v : Fin n) (h : pick v = none) (e : ℕ × ℕ) (he : e ∈ es) :
      e.1 ≠ v.val ∧ e.2 ≠ v.val := by
    have hv : ¬∃ r ∈ rows, r.1 = v.val := fun hv => by
      have h' : pick v = some (Classical.choose hv) := by simp only [pick, hv, ↓reduceDIte]
      rw [h'] at h
      simp at h
    obtain ⟨⟨r, hr, h₁⟩, t, ht, h₂⟩ := hend e he
    exact ⟨fun h' => hv ⟨r, hr, h₁.trans h'⟩, fun h' => hv ⟨t, ht, h₂.trans h'⟩⟩
  have hP (v : Fin n) : ∃ (a b : F.Node) (p : F.graph.Walk a b), p.IsPath ∧
      ∀ e, e ∈ p.edges ↔ ∃ r, pick v = some r ∧ ∃ x ∈ r.2.1 ++ r.2.2, x.2 ≠ 0 ∧
        e = s(pt M x.1, F.parent (pt M x.1)) := by
    cases hv : pick v with
    | none => exact ⟨F.root, F.root, .nil, .nil, by simp⟩
    | some r =>
      obtain ⟨hr, -⟩ := hpick v r hv
      obtain ⟨-, hA, hB, hAB⟩ := hrow r hr
      obtain ⟨a, b, p, hp, he⟩ := row_path hlt hfun hA hB hAB (hM r hr)
      refine ⟨a, b, p, hp, fun e => ?_⟩
      rw [he]
      constructor
      · exact fun h' => ⟨r, rfl, h'⟩
      · rintro ⟨r', hr', h'⟩
        obtain rfl := Option.some.inj hr'
        exact h'
  choose a b P hpath hedge using hP
  -- A node below a top is not the root.
  have hnr (r : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) (hr : r ∈ rows) (x : ℕ × ℕ)
      (hx : x ∈ r.2.1 ++ r.2.2) (h₀ : x.2 ≠ 0) : pt M x.1 ≠ F.root := fun h' => by
    obtain ⟨-, hA, hB, -⟩ := hrow r hr
    have h₁ : (pt M x.1 : ℕ) = 0 := congrArg Fin.val h'
    rw [val_cast (hM r hr x hx)] at h₁
    rcases List.mem_append.mp hx with hx' | hx'
    · obtain ⟨y, -, hxy, -⟩ := hA.2.2.2 x hx' h₀
      have := hlt _ hxy
      simp only at this
      omega
    · obtain ⟨y, -, hxy, -⟩ := hB.2.2.2 x hx' h₀
      have := hlt _ hxy
      simp only at this
      omega
  refine ⟨M + 1, F.graph, a, b, P, F.isTree, hpath, fun u v huv => ?_⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, ne_eq, huv, not_false_eq_true,
    true_and]
  cases hu : pick u with
  | none =>
    refine iff_of_false (fun h' => ?_) fun ⟨e, he, _⟩ => ?_
    · rcases h' with h' | h'
      · exact (hnone u hu _ h').1 rfl
      · exact (hnone u hu _ h').2 rfl
    · obtain ⟨r, hr, -⟩ := (hedge u e).mp he
      rw [hu] at hr
      simp at hr
  | some ru =>
    cases hv : pick v with
    | none =>
      refine iff_of_false (fun h' => ?_) fun ⟨e, _, he⟩ => ?_
      · rcases h' with h' | h'
        · exact (hnone v hv _ h').2 rfl
        · exact (hnone v hv _ h').1 rfl
      · obtain ⟨r, hr, -⟩ := (hedge v e).mp he
        rw [hv] at hr
        simp at hr
    | some rv =>
      obtain ⟨hru, hru'⟩ := hpick u ru hu
      obtain ⟨hrv, hrv'⟩ := hpick v rv hv
      have h₁ := hpair ru hru rv hrv (by rw [hru', hrv']; exact fun h' => huv (Fin.ext h'))
      rw [hru', hrv'] at h₁
      rw [h₁]
      constructor
      · rintro ⟨x, hx, y, hy, hx₀, hy₀, hxy⟩
        refine ⟨s(pt M x.1, F.parent (pt M x.1)), (hedge u _).mpr ⟨ru, hu, x, hx, hx₀, rfl⟩,
          (hedge v _).mpr ⟨rv, hv, y, hy, hy₀, by rw [hxy]⟩⟩
      · rintro ⟨e, heu, hev⟩
        obtain ⟨r, hr, x, hx, hx₀, rfl⟩ := (hedge u _).mp heu
        obtain ⟨r', hr', y, hy, hy₀, hxy⟩ := (hedge v _).mp hev
        have e₁ : r = ru := Option.some.inj (hr.symm.trans hu)
        have e₂ : r' = rv := Option.some.inj (hr'.symm.trans hv)
        rw [e₁] at hx
        rw [e₂] at hy
        have h₂ : pt M x.1 = pt M y.1 :=
          eq_of_parent_edge (F := F) (hnr ru hru x hx hx₀) (hnr rv hrv y hy hy₀) hxy
        have h₃ := congrArg Fin.val h₂
        rw [val_cast (hM ru hru x hx), val_cast (hM rv hrv y hy)] at h₃
        exact ⟨x, hx, y, hy, hx₀, hy₀, h₃⟩

/-! ### Completeness: paths of a tree -/

section Geo

variable {V : Type*} {T : SimpleGraph V}

-- A path of a tree is a shortest walk between its ends.
private theorem length_of_path (hT : T.IsTree) {a b : V} (p : T.Walk a b) (hp : p.IsPath) :
    p.length = T.dist a b := by
  obtain ⟨g, hg, hgl⟩ := hT.connected.exists_path_of_dist a b
  rw [← hgl]
  exact congrArg (fun q : T.Path a b => q.1.length)
    ((hT.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨g, hg⟩)

-- The vertices of a path of a tree are those splitting the distance between its ends.
private theorem mem_path_iff (hT : T.IsTree) {a b z : V} (p : T.Walk a b) (hp : p.IsPath) :
    z ∈ p.support ↔ T.dist a z + T.dist z b = T.dist a b := by
  classical
  refine ⟨fun hz => ?_, fun h => ?_⟩
  · have h₁ := congrArg Walk.length (p.take_spec hz)
    rw [Walk.length_append, length_of_path hT p hp] at h₁
    have h₂ : T.dist a b ≤ T.dist a z + T.dist z b := hT.connected.dist_triangle
    have h₃ := dist_le (p.takeUntil z hz)
    have h₄ := dist_le (p.dropUntil z hz)
    omega
  · obtain ⟨g, -, hg⟩ := hT.connected.exists_path_of_dist a z
    obtain ⟨g', -, hg'⟩ := hT.connected.exists_path_of_dist z b
    have hq : (g.append g').IsPath :=
      (g.append g').isPath_of_length_eq_dist (by rw [Walk.length_append, hg, hg', h])
    have he : p = g.append g' :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨_, hq⟩)
    rw [he]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inl g.end_mem_support)

-- `x` lies on a path from the root `r` to `y`: an ancestor of `y`.
private def IsAnc (T : SimpleGraph V) (r x y : V) : Prop :=
  ∃ p : T.Walk r y, p.IsPath ∧ x ∈ p.support

private theorem isAnc_iff (hT : T.IsTree) {r x y : V} :
    IsAnc T r x y ↔ T.dist r x + T.dist x y = T.dist r y := by
  refine ⟨fun ⟨p, hp, hx⟩ => (mem_path_iff hT p hp).mp hx, fun h => ?_⟩
  obtain ⟨g, hg, -⟩ := hT.connected.exists_path_of_dist r y
  exact ⟨g, hg, (mem_path_iff hT g hg).mpr h⟩

-- An ancestor of an ancestor lies on the root path's first part, up to the middle vertex.
private theorem isAnc_trans (hT : T.IsTree) {r x y z : V} (h₁ : IsAnc T r x y)
    (h₂ : IsAnc T r y z) : IsAnc T r x z := by
  classical
  obtain ⟨g, hg, hy⟩ := h₂
  obtain ⟨p, hp, hx⟩ := h₁
  exact ⟨g, hg, Walk.support_takeUntil_subset_support g hy
    ((mem_path_iff hT _ (hg.takeUntil hy)).mpr ((mem_path_iff hT p hp).mp hx))⟩

private theorem dist_lt_of_isAnc (hT : T.IsTree) {r x y : V} (h : IsAnc T r x y) (hne : x ≠ y) :
    T.dist r x < T.dist r y :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (hT.connected.pos_dist_of_ne hne))
    ((isAnc_iff hT).mp h).le

private theorem isAnc_antisymm (hT : T.IsTree) {r x y : V} (h₁ : IsAnc T r x y)
    (h₂ : IsAnc T r y x) : x = y :=
  by_contra fun hne =>
    (dist_lt_of_isAnc hT h₁ hne).not_gt (dist_lt_of_isAnc hT h₂ (Ne.symm hne))

-- Two ancestors of a vertex are comparable: the one nearer the root is an ancestor of the other.
private theorem isAnc_of_le (hT : T.IsTree) {r x x' y : V} (h₁ : IsAnc T r x y)
    (h₂ : IsAnc T r x' y) (hle : T.dist r x ≤ T.dist r x') : IsAnc T r x x' := by
  classical
  obtain ⟨g, hg, hx'⟩ := h₂
  have hx : x ∈ g.support := (mem_path_iff hT g hg).mpr ((isAnc_iff hT).mp h₁)
  rw [← g.take_spec hx', Walk.mem_support_append_iff] at hx
  rcases hx with hx | hx
  · exact ⟨_, hg.takeUntil hx', hx⟩
  · have h₃ := (mem_path_iff hT _ (hg.dropUntil hx')).mp hx
    have h₄ := (isAnc_iff hT).mp h₁
    have h₅ := (isAnc_iff hT).mp ⟨g, hg, hx'⟩
    obtain rfl : x = x' := (hT.connected.dist_eq_zero_iff).mp (by rw [dist_comm]; omega)
    exact ⟨_, hg.takeUntil hx', Walk.end_mem_support _⟩

-- In a tree, a path through two adjacent vertices uses the edge between them.
private theorem mem_edges_of_adj (hT : T.IsTree) {a b x y : V} (p : T.Walk a b) (hp : p.IsPath)
    (hx : x ∈ p.support) (hy : y ∈ p.support) (hxy : T.Adj x y) : s(x, y) ∈ p.edges := by
  classical
  have hsplit := p.take_spec hx
  have hy' := hy
  rw [← hsplit, Walk.mem_support_append_iff] at hy'
  rcases hy' with hy' | hy'
  · have hq := (hp.takeUntil hx).dropUntil hy'
    have he : (p.takeUntil x hx).dropUntil y hy' = .cons hxy.symm .nil :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path y x).elim ⟨_, hq⟩
        ⟨.cons hxy.symm .nil, by simp [hxy.ne.symm]⟩)
    have h₁ : s(y, x) ∈ ((p.takeUntil x hx).dropUntil y hy').edges := by rw [he]; simp
    rw [Sym2.eq_swap]
    exact Walk.edges_takeUntil_subset_edges _ _ (Walk.edges_dropUntil_subset_edges _ _ h₁)
  · have hq := (hp.dropUntil hx).takeUntil hy'
    have he : (p.dropUntil x hx).takeUntil y hy' = .cons hxy .nil :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x y).elim ⟨_, hq⟩
        ⟨.cons hxy .nil, by simp [hxy.ne]⟩)
    have h₁ : s(x, y) ∈ ((p.dropUntil x hx).takeUntil y hy').edges := by rw [he]; simp
    exact Walk.edges_dropUntil_subset_edges _ _ (Walk.edges_takeUntil_subset_edges _ _ h₁)

private theorem isAnc_root (hT : T.IsTree) (r y : V) : IsAnc T r r y := by
  rw [isAnc_iff hT, dist_self, zero_add]

private theorem isAnc_self (hT : T.IsTree) (r y : V) : IsAnc T r y y := by
  rw [isAnc_iff hT, dist_self, add_zero]

-- A vertex between `a` and its ancestor `c` lies between them on the way to the root.
private theorem isAnc_of_between (hT : T.IsTree) {r a c z : V} (hc : IsAnc T r c a)
    (h : T.dist a z + T.dist z c = T.dist a c) : IsAnc T r c z ∧ IsAnc T r z a := by
  rw [isAnc_iff hT] at hc ⊢
  rw [isAnc_iff hT]
  have h₁ : T.dist r a ≤ T.dist r z + T.dist z a := hT.connected.dist_triangle
  have h₂ : T.dist r z ≤ T.dist r c + T.dist c z := hT.connected.dist_triangle
  have h₃ : T.dist z a = T.dist a z := dist_comm
  have h₄ : T.dist c z = T.dist z c := dist_comm
  have h₅ : T.dist c a = T.dist a c := dist_comm
  omega

private theorem between_of_isAnc (hT : T.IsTree) {r a c z : V} (h₁ : IsAnc T r c z)
    (h₂ : IsAnc T r z a) : T.dist a z + T.dist z c = T.dist a c := by
  rw [isAnc_iff hT] at h₁ h₂
  have h₃ : T.dist r a ≤ T.dist r c + T.dist c a := hT.connected.dist_triangle
  have h₄ : T.dist c a ≤ T.dist c z + T.dist z a := hT.connected.dist_triangle
  have h₅ : T.dist z a = T.dist a z := dist_comm
  have h₆ : T.dist c z = T.dist z c := dist_comm
  have h₇ : T.dist c a = T.dist a c := dist_comm
  omega

-- The neighbour of a vertex on the way to the root: every proper ancestor lies above it.
private theorem exists_parent (hT : T.IsTree) {r w : V} (hw : w ≠ r) :
    ∃ y, T.Adj w y ∧ IsAnc T r y w ∧ ∀ c, IsAnc T r c w → c ≠ w → IsAnc T r c y := by
  obtain ⟨g, hg, hgl⟩ := hT.connected.exists_path_of_dist r w
  have hn : ¬ g.Nil := fun h => hw h.eq.symm
  have hadj := Walk.adj_penultimate hn
  have hy : IsAnc T r g.penultimate w := ⟨g, hg, g.getVert_mem_support _⟩
  refine ⟨_, hadj.symm, hy, fun c hc hcw => ?_⟩
  have h₁ := dist_lt_of_isAnc hT hc hcw
  have h₂ := (isAnc_iff hT).mp hy
  rw [dist_eq_one_iff_adj.mpr hadj] at h₂
  exact isAnc_of_le hT hc hy (by omega)

end Geo

section Lca

variable {V : Type*} {T : SimpleGraph V}

-- Two vertices have a common ancestor below every other one.
private theorem exists_lca [Finite V] (hT : T.IsTree) (r a b : V) : ∃ c, IsAnc T r c a ∧
    IsAnc T r c b ∧ ∀ z, IsAnc T r z a → IsAnc T r z b → IsAnc T r z c := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun z => IsAnc T r z a ∧ IsAnc T r z b) (T.dist r)
    ⟨r, by simp [isAnc_root hT]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hmax
  exact ⟨c, hc.1, hc.2, fun z hza hzb => isAnc_of_le hT hza hc.1 (hmax z ⟨hza, hzb⟩)⟩

-- The vertices of a path of a tree: those between the common ancestor of its ends and one end.
private theorem mem_path_iff_lca (hT : T.IsTree) {r a b c z : V} (hca : IsAnc T r c a)
    (hcb : IsAnc T r c b) (hmax : ∀ z, IsAnc T r z a → IsAnc T r z b → IsAnc T r z c)
    (p : T.Walk a b) (hp : p.IsPath) :
    z ∈ p.support ↔ IsAnc T r c z ∧ (IsAnc T r z a ∨ IsAnc T r z b) := by
  classical
  obtain ⟨g, hg, hgl⟩ := hT.connected.exists_path_of_dist a c
  obtain ⟨g', hg', hgl'⟩ := hT.connected.exists_path_of_dist c b
  have hcb' : IsAnc T r c b := hcb
  have hW : (g.append g').IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hg.support_nodup, hg'.support_nodup.sublist (List.tail_sublist _),
      fun z hz z' hz' hzz => ?_⟩
    subst hzz
    have hc : z ≠ c := fun h => by
      have := hg'.support_nodup
      rw [← Walk.cons_tail_support g'] at this
      exact (List.nodup_cons.mp this).1 (h ▸ hz')
    have h₁ := isAnc_of_between hT hca ((mem_path_iff hT g hg).mp hz)
    have h₂ := (mem_path_iff hT g' hg').mp (List.mem_of_mem_tail hz')
    have h₃ := isAnc_of_between (z := z) hT hcb' (by
      have e₁ : T.dist b z = T.dist z b := dist_comm
      have e₂ : T.dist z c = T.dist c z := dist_comm
      have e₃ : T.dist b c = T.dist c b := dist_comm
      omega)
    exact hc (isAnc_antisymm hT (hmax z h₁.2 h₃.2) h₁.1)
  have he : p = g.append g' :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨_, hW⟩)
  rw [he, Walk.mem_support_append_iff, mem_path_iff hT g hg, mem_path_iff hT g' hg']
  constructor
  · rintro (h | h)
    · exact (isAnc_of_between hT hca h).imp_right Or.inl
    · have h' := isAnc_of_between (z := z) hT hcb' (by
        have e₁ : T.dist b z = T.dist z b := dist_comm
        have e₂ : T.dist z c = T.dist c z := dist_comm
        have e₃ : T.dist b c = T.dist c b := dist_comm
        omega)
      exact h'.imp_right Or.inr
  · rintro ⟨h₁, h | h⟩
    · exact Or.inl (between_of_isAnc hT h₁ h)
    · right
      have := between_of_isAnc hT h₁ h
      have e₁ : T.dist b z = T.dist z b := dist_comm
      have e₂ : T.dist z c = T.dist c z := dist_comm
      have e₃ : T.dist b c = T.dist c b := dist_comm
      omega

end Lca

/-! ### Completeness: compressing a representation -/

-- The place of `z` when the vertices of `X` are ordered by `d`, ties broken by index.
private def numIn {m : ℕ} (d : Fin m → ℕ) (X : Finset (Fin m)) (z : Fin m) : ℕ :=
  (X.filter fun w => d w < d z ∨ (d w = d z ∧ w < z)).card

private theorem numIn_lt {m : ℕ} {d : Fin m → ℕ} {X : Finset (Fin m)} {w z : Fin m} (hw : w ∈ X)
    (h : d w < d z ∨ (d w = d z ∧ w < z)) : numIn d X w < numIn d X z := by
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rcases hx.2 with h₁ | ⟨h₁, h₂⟩ <;> rcases h with h₃ | ⟨h₃, h₄⟩
    · exact Or.inl (h₁.trans h₃)
    · exact Or.inl (h₃ ▸ h₁)
    · exact Or.inl (h₁ ▸ h₃)
    · exact Or.inr ⟨h₁.trans h₃, h₂.trans h₄⟩
  · have := hsub (Finset.mem_filter.mpr ⟨hw, h⟩)
    simp only [Finset.mem_filter, lt_irrefl, and_false, or_false] at this

private theorem numIn_inj {m : ℕ} {d : Fin m → ℕ} {X : Finset (Fin m)} {w z : Fin m} (hw : w ∈ X)
    (hz : z ∈ X) (h : numIn d X w = numIn d X z) : w = z := by
  by_contra hne
  rcases lt_trichotomy (d w) (d z) with h₁ | h₁ | h₁
  · exact absurd h (numIn_lt hw (Or.inl h₁)).ne
  · rcases lt_or_gt_of_ne hne with h₂ | h₂
    · exact absurd h (numIn_lt hw (Or.inr ⟨h₁, h₂⟩)).ne
    · exact absurd h (numIn_lt hz (Or.inr ⟨h₁.symm, h₂⟩)).ne'
  · exact absurd h (numIn_lt hz (Or.inl h₁)).ne'

private theorem numIn_lt_card {m : ℕ} {d : Fin m → ℕ} {X : Finset (Fin m)} {z : Fin m}
    (hz : z ∈ X) : numIn d X z < X.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => by
    have := hsub hz
    simp only [Finset.mem_filter, lt_irrefl, and_false, or_false] at this⟩

-- The kept nodes between a top `t` and an end `e` form a chain: the top is the one of rank `0`,
-- ranks by distance from the root are distinct, and each other node hangs under the kept node of
-- rank one less, its nearest kept proper ancestor.
private theorem chain_facts {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree) {r t e : Fin m}
    {X C : Finset (Fin m)} (htX : t ∈ X) (hte : IsAnc T r t e)
    (hC : ∀ z, z ∈ C ↔ z ∈ X ∧ IsAnc T r t z ∧ IsAnc T r z e) (cp : Fin m → Fin m)
    (hcp : ∀ y, y ≠ r → (cp y ∈ X ∧ IsAnc T r (cp y) y ∧ cp y ≠ y) ∧
      ∀ z ∈ X, IsAnc T r z y → z ≠ y → T.dist r z ≤ T.dist r (cp y)) :
    t ∈ C ∧
      (∀ z ∈ C, (C.filter fun w => T.dist r w < T.dist r z).card = 0 ↔ z = t) ∧
      (∀ z ∈ C, ∀ z' ∈ C, (C.filter fun w => T.dist r w < T.dist r z).card =
        (C.filter fun w => T.dist r w < T.dist r z').card → z = z') ∧
      ∀ z ∈ C, (C.filter fun w => T.dist r w < T.dist r z).card ≠ 0 → z ≠ r ∧ cp z ∈ C ∧
        (C.filter fun w => T.dist r w < T.dist r (cp z)).card + 1 =
          (C.filter fun w => T.dist r w < T.dist r z).card := by
  classical
  have htC : t ∈ C := (hC t).mpr ⟨htX, isAnc_self hT r t, hte⟩
  have hlt (z z' : Fin m) (hz : z ∈ C) (h : T.dist r z < T.dist r z') :
      (C.filter fun w => T.dist r w < T.dist r z).card <
        (C.filter fun w => T.dist r w < T.dist r z').card :=
    Finset.card_lt_card ⟨fun w hw => by
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans h⟩, fun hsub => by
      have := hsub (Finset.mem_filter.mpr ⟨hz, h⟩)
      simp only [Finset.mem_filter, lt_irrefl, and_false] at this⟩
  have heq (z z' : Fin m) (hz : z ∈ C) (hz' : z' ∈ C) (h : T.dist r z = T.dist r z') :
      z = z' :=
    isAnc_antisymm hT (isAnc_of_le hT ((hC z).mp hz).2.2 ((hC z').mp hz').2.2 h.le)
      (isAnc_of_le hT ((hC z').mp hz').2.2 ((hC z).mp hz).2.2 h.ge)
  have hzero (z : Fin m) (hz : z ∈ C) :
      (C.filter fun w => T.dist r w < T.dist r z).card = 0 ↔ z = t := by
    constructor
    · intro h0
      by_contra hne
      have h₁ := dist_lt_of_isAnc hT ((hC z).mp hz).2.1 (Ne.symm hne)
      have := hlt t z htC h₁
      omega
    · rintro rfl
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun w hw => not_lt.mpr (by
        have := (isAnc_iff hT).mp ((hC w).mp hw).2.1
        omega)
  refine ⟨htC, hzero, fun z hz z' hz' h => ?_, fun z hz h0 => ?_⟩
  · rcases lt_trichotomy (T.dist r z) (T.dist r z') with h₁ | h₁ | h₁
    · exact absurd h (hlt z z' hz h₁).ne
    · exact heq z z' hz hz' h₁
    · exact absurd h (hlt z' z hz' h₁).ne'
  · have hzt : z ≠ t := fun h => h0 ((hzero z hz).mpr h)
    obtain ⟨hzX, htz, hze⟩ := (hC z).mp hz
    have hzr : z ≠ r := fun h => by
      subst h
      exact hzt (isAnc_antisymm hT (isAnc_root hT z t) htz)
    obtain ⟨⟨hcX, hcz, hcne⟩, hmax⟩ := hcp z hzr
    have htc : IsAnc T r t (cp z) :=
      isAnc_of_le hT htz hcz (hmax t htX htz (Ne.symm hzt))
    have hcC : cp z ∈ C := (hC _).mpr ⟨hcX, htc, isAnc_trans hT hcz hze⟩
    refine ⟨hzr, hcC, ?_⟩
    have hset : (C.filter fun w => T.dist r w < T.dist r z) =
        insert (cp z) (C.filter fun w => T.dist r w < T.dist r (cp z)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hw, hwl⟩
        have hwz : IsAnc T r w z := isAnc_of_le hT ((hC w).mp hw).2.2 hze hwl.le
        have hle := hmax w ((hC w).mp hw).1 hwz (fun h => by rw [h] at hwl; exact lt_irrefl _ hwl)
        rcases hle.lt_or_eq with h₁ | h₁
        · exact Or.inr ⟨hw, h₁⟩
        · exact Or.inl (heq w (cp z) hw hcC h₁)
      · rintro (rfl | ⟨hw, hwl⟩)
        · exact ⟨hcC, dist_lt_of_isAnc hT hcz hcne⟩
        · exact ⟨hw, hwl.trans (dist_lt_of_isAnc hT hcz hcne)⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)]

-- Size bounds on a certificate, for the length of its encoding.
private def Small (i : EptGraphRecognitionInstance) (q : Cert) : Prop :=
  q.1.length ≤ 21 * (i.2.length + 1) ^ 2 ∧
    (∀ t ∈ q.1, t.1 < 21 * (i.2.length + 1) ^ 2 ∧ t.2 < 21 * (i.2.length + 1) ^ 2) ∧
    q.2.length ≤ 2 * i.2.length ∧
    ∀ r ∈ q.2, r.2.1.length ≤ 21 * (i.2.length + 1) ^ 2 ∧
      r.2.2.length ≤ 21 * (i.2.length + 1) ^ 2 ∧
      ∀ x ∈ r.2.1 ++ r.2.2, x.1 < 21 * (i.2.length + 1) ^ 2 ∧ x.2 < 21 * (i.2.length + 1) ^ 2

-- Keep the root, the ends of the paths of the vertices that edges touch, and the common ancestors
-- of pairs of such ends; each kept node hangs under its nearest kept proper ancestor. A path
-- keeps its top, and two paths share an edge exactly when they share a kept node below both
-- tops: a shared edge has an end below both tops, and above it lies the common ancestor of an
-- end of each path, which is kept.
private theorem valid_of_feasible {i : EptGraphRecognitionInstance} (hw : WellFormed i)
    (hf : EptGraphRecognitionFeasible i) : ∃ q, Valid i q ∧ Small i q := by
  classical
  obtain ⟨n, es⟩ := i
  obtain ⟨hnd, hes⟩ := hw
  obtain ⟨m, T, a, b, P, hT, hpath, hadj⟩ := hf
  obtain ⟨r⟩ := hT.connected.nonempty
  have hadj' (u v : Fin n) (huv : u ≠ v) :
      ((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es ↔
        ∃ e, e ∈ (P u).edges ∧ e ∈ (P v).edges := by
    rw [← hadj u v huv]
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, ne_eq, huv,
      not_false_eq_true, true_and]
  choose lca hlca using exists_lca hT r
  let V' : Finset (Fin n) := Finset.univ.filter fun v => ∃ e ∈ es, e.1 = v ∨ e.2 = v
  have hV' (v : Fin n) : v ∈ V' ↔ ∃ e ∈ es, e.1 = v ∨ e.2 = v := by simp [V']
  have hV'card : V'.card ≤ 2 * es.length := by
    have hsub : V'.image Fin.val ⊆ (es.map Prod.fst ++ es.map Prod.snd).toFinset := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e, he, h | h⟩ := (hV' v).mp hv
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, h⟩))
      · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩))
    have h₁ := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at h₁
    have h₂ := List.toFinset_card_le (es.map Prod.fst ++ es.map Prod.snd)
    simp only [List.length_append, List.length_map] at h₂
    omega
  let S : Finset (Fin m) := V'.image a ∪ V'.image b
  have haS (v : Fin n) (hv : v ∈ V') : a v ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
  have hbS (v : Fin n) (hv : v ∈ V') : b v ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
  have hScard : S.card ≤ 4 * es.length := by
    have h₁ : S.card ≤ (V'.image a).card + (V'.image b).card := Finset.card_union_le _ _
    have h₂ : (V'.image a).card ≤ V'.card := Finset.card_image_le
    have h₃ : (V'.image b).card ≤ V'.card := Finset.card_image_le
    omega
  let X : Finset (Fin m) := insert r (S ∪ S.biUnion fun s => S.image (lca s))
  have hrX : r ∈ X := Finset.mem_insert_self _ _
  have hlX (s s' : Fin m) (hs : s ∈ S) (hs' : s' ∈ S) : lca s s' ∈ X :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image_of_mem _ hs'⟩))
  have hXcard : X.card ≤ 21 * (es.length + 1) ^ 2 := by
    have h₁ : X.card ≤ (S ∪ S.biUnion fun s => S.image (lca s)).card + 1 :=
      Finset.card_insert_le _ _
    have h₂ : (S ∪ S.biUnion fun s => S.image (lca s)).card ≤
        S.card + (S.biUnion fun s => S.image (lca s)).card := Finset.card_union_le _ _
    have h₃ : (S.biUnion fun s => S.image (lca s)).card ≤ S.card * S.card :=
      Finset.card_biUnion_le.trans (by
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun s _ => Finset.card_image_le)
    have h₄ : S.card * S.card ≤ (4 * es.length) * (4 * es.length) := Nat.mul_le_mul hScard hScard
    nlinarith
  let c : Fin n → Fin m := fun v => lca (a v) (b v)
  have hcX (v : Fin n) (hv : v ∈ V') : c v ∈ X := hlX _ _ (haS v hv) (hbS v hv)
  have hsupp (v : Fin n) (z : Fin m) : z ∈ (P v).support ↔
      IsAnc T r (c v) z ∧ (IsAnc T r z (a v) ∨ IsAnc T r z (b v)) :=
    mem_path_iff_lca hT (hlca _ _).1 (hlca _ _).2.1 (hlca _ _).2.2 (P v) (hpath v)
  -- Compressed parents.
  have hcpex (y : Fin m) (hy : y ≠ r) : ∃ p, (p ∈ X ∧ IsAnc T r p y ∧ p ≠ y) ∧
      ∀ z ∈ X, IsAnc T r z y → z ≠ y → T.dist r z ≤ T.dist r p := by
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (X.filter fun z => IsAnc T r z y ∧ z ≠ y)
      (T.dist r) ⟨r, Finset.mem_filter.mpr ⟨hrX, isAnc_root hT r y, Ne.symm hy⟩⟩
    simp only [Finset.mem_filter] at hp hmax
    exact ⟨p, hp, fun z hz hzy hne' => hmax z ⟨hz, hzy, hne'⟩⟩
  choose! cp hcp using hcpex
  let num := numIn (T.dist r) X
  let chA : Fin n → Finset (Fin m) := fun v =>
    X.filter fun z => IsAnc T r (c v) z ∧ IsAnc T r z (a v)
  let chB : Fin n → Finset (Fin m) := fun v =>
    X.filter fun z => IsAnc T r (c v) z ∧ IsAnc T r z (b v)
  let rk : Finset (Fin m) → Fin m → ℕ := fun C z => (C.filter fun w => T.dist r w < T.dist r z).card
  have hfA (v : Fin n) (hv : v ∈ V') := chain_facts hT (C := chA v) (hcX v hv) (hlca _ _).1
    (fun z => by simp only [chA, Finset.mem_filter]) cp hcp
  have hfB (v : Fin n) (hv : v ∈ V') := chain_facts hT (C := chB v) (hcX v hv) (hlca _ _).2.1
    (fun z => by simp only [chB, Finset.mem_filter]) cp hcp
  have hrk_lt (C : Finset (Fin m)) (z : Fin m) (hz : z ∈ C) : rk C z < C.card :=
    Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => by
      have := hsub hz
      simp only [Finset.mem_filter, lt_irrefl, and_false] at this⟩
  -- The certificate.
  let enc : Finset (Fin m) → List (ℕ × ℕ) := fun C => C.toList.map fun z => (num z, rk C z)
  let Tr : List (ℕ × ℕ) := (X.erase r).toList.map fun y => (num y, num (cp y))
  let rowOf : Fin n → ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) := fun v => (v.val, enc (chA v), enc (chB v))
  let rows := V'.toList.map rowOf
  have hrows (q : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) : q ∈ rows ↔ ∃ v ∈ V', rowOf v = q := by
    simp [rows]
  have henc (C : Finset (Fin m)) (x : ℕ × ℕ) : x ∈ enc C ↔ ∃ z ∈ C, (num z, rk C z) = x := by
    simp [enc]
  have hTr (y : Fin m) (hy : y ∈ X) (hyr : y ≠ r) : (num y, num (cp y)) ∈ Tr :=
    List.mem_map.mpr ⟨y, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hyr, hy⟩), rfl⟩
  -- Each chain's list meets the conditions on a chain.
  have hchain (C : Finset (Fin m)) (hCX : C ⊆ X) (t : Fin m)
      (hf : t ∈ C ∧ (∀ z ∈ C, rk C z = 0 ↔ z = t) ∧ (∀ z ∈ C, ∀ z' ∈ C, rk C z = rk C z' → z = z') ∧
        ∀ z ∈ C, rk C z ≠ 0 → z ≠ r ∧ cp z ∈ C ∧ rk C (cp z) + 1 = rk C z) :
      ChainOk Tr (enc C) := by
    obtain ⟨htC, hzero, hinj, hpred⟩ := hf
    refine ⟨⟨(num t, rk C t), (henc C _).mpr ⟨t, htC, rfl⟩, (hzero t htC).mpr rfl⟩, ?_,
      fun x hx y hy => ?_, fun x hx hx0 => ?_⟩
    · exact (Finset.nodup_toList C).map_on fun z hz z' hz' h =>
        numIn_inj (hCX (Finset.mem_toList.mp hz)) (hCX (Finset.mem_toList.mp hz'))
          (congrArg Prod.fst h)
    · obtain ⟨z, hz, rfl⟩ := (henc C x).mp hx
      obtain ⟨z', hz', rfl⟩ := (henc C y).mp hy
      constructor
      · intro h
        rw [numIn_inj (hCX hz) (hCX hz') h]
      · intro h
        rw [hinj z hz z' hz' h]
    · obtain ⟨z, hz, rfl⟩ := (henc C x).mp hx
      obtain ⟨hzr, hcC, hrk⟩ := hpred z hz hx0
      exact ⟨(num (cp z), rk C (cp z)), (henc C _).mpr ⟨cp z, hcC, rfl⟩,
        hTr z (hCX hz) hzr, hrk.symm⟩
  have hAX (v : Fin n) : chA v ⊆ X := Finset.filter_subset _ _
  have hBX (v : Fin n) : chB v ⊆ X := Finset.filter_subset _ _
  -- The kept nodes of a path below its top.
  have hkept (v : Fin n) (hv : v ∈ V') (w : Fin m) :
      ((∃ x ∈ enc (chA v) ++ enc (chB v), x.2 ≠ 0 ∧ x.1 = num w) ∧ w ∈ X) ↔
        (w ∈ X ∧ w ∈ (P v).support ∧ w ≠ c v) := by
    obtain ⟨-, hzA, -, -⟩ := hfA v hv
    obtain ⟨-, hzB, -, -⟩ := hfB v hv
    constructor
    · rintro ⟨⟨x, hx, hx0, hxw⟩, hwX⟩
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨z, hz, rfl⟩ := (henc _ x).mp hx
        obtain rfl := numIn_inj (hAX v hz) hwX hxw
        obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.mp hz
        exact ⟨hwX, (hsupp v z).mpr ⟨h₁, Or.inl h₂⟩, fun h => hx0 ((hzA z hz).mpr h)⟩
      · obtain ⟨z, hz, rfl⟩ := (henc _ x).mp hx
        obtain rfl := numIn_inj (hBX v hz) hwX hxw
        obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.mp hz
        exact ⟨hwX, (hsupp v z).mpr ⟨h₁, Or.inr h₂⟩, fun h => hx0 ((hzB z hz).mpr h)⟩
    · rintro ⟨hwX, hws, hwc⟩
      obtain ⟨h₁, h₂ | h₂⟩ := (hsupp v w).mp hws
      · have hwA : w ∈ chA v := Finset.mem_filter.mpr ⟨hwX, h₁, h₂⟩
        exact ⟨⟨(num w, rk (chA v) w), List.mem_append_left _ ((henc _ _).mpr ⟨w, hwA, rfl⟩),
          fun h => hwc ((hzA w hwA).mp h), rfl⟩, hwX⟩
      · have hwB : w ∈ chB v := Finset.mem_filter.mpr ⟨hwX, h₁, h₂⟩
        exact ⟨⟨(num w, rk (chB v) w), List.mem_append_right _ ((henc _ _).mpr ⟨w, hwB, rfl⟩),
          fun h => hwc ((hzB w hwB).mp h), rfl⟩, hwX⟩
  -- Two paths share an edge exactly when they share a kept node below both tops.
  have hshare (u v : Fin n) (hu : u ∈ V') (hv : v ∈ V') :
      (∃ e, e ∈ (P u).edges ∧ e ∈ (P v).edges) ↔
        ∃ w ∈ X, (w ∈ (P u).support ∧ w ≠ c u) ∧ (w ∈ (P v).support ∧ w ≠ c v) := by
    have hend (x : Fin n) (hx : x ∈ V') (z : Fin m) (hz : z ∈ (P x).support) :
        ∃ e ∈ S, IsAnc T r z e ∧ ∀ w, IsAnc T r (c x) w → IsAnc T r w e → w ∈ (P x).support := by
      rcases ((hsupp x z).mp hz).2 with h | h
      · exact ⟨a x, haS x hx, h, fun w h₁ h₂ => (hsupp x w).mpr ⟨h₁, Or.inl h₂⟩⟩
      · exact ⟨b x, hbS x hx, h, fun w h₁ h₂ => (hsupp x w).mpr ⟨h₁, Or.inr h₂⟩⟩
    constructor
    · rintro ⟨e, heu, hev⟩
      induction e using Sym2.ind with
      | _ x y =>
      have hxy := Walk.adj_of_mem_edges _ heu
      have hxu := Walk.fst_mem_support_of_mem_edges _ heu
      have hyu := Walk.snd_mem_support_of_mem_edges _ heu
      have hxv := Walk.fst_mem_support_of_mem_edges _ hev
      have hyv := Walk.snd_mem_support_of_mem_edges _ hev
      obtain ⟨z, hzu, hzv, hzcu, hzcv⟩ : ∃ z, z ∈ (P u).support ∧ z ∈ (P v).support ∧
          z ≠ c u ∧ z ≠ c v := by
        by_cases h₁ : x ≠ c u ∧ x ≠ c v
        · exact ⟨x, hxu, hxv, h₁⟩
        by_cases h₂ : y ≠ c u ∧ y ≠ c v
        · exact ⟨y, hyu, hyv, h₂⟩
        exfalso
        have hcu := fun z hz => ((hsupp u z).mp hz).1
        have hcv := fun z hz => ((hsupp v z).mp hz).1
        rw [not_and_or, not_not, not_not] at h₁ h₂
        rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
        · exact hxy.ne (h₁.trans h₂.symm)
        · exact hxy.ne (isAnc_antisymm hT (h₁ ▸ hcu y hyu) (h₂ ▸ hcv x hxv))
        · exact hxy.ne (isAnc_antisymm hT (h₂ ▸ hcu x hxu) (h₁ ▸ hcv y hyv)).symm
        · exact hxy.ne (h₁.trans h₂.symm)
      obtain ⟨eu, heuS, hzeu, hinu⟩ := hend u hu z hzu
      obtain ⟨ev, hevS, hzev, hinv⟩ := hend v hv z hzv
      obtain ⟨hw₁, hw₂, hwmax⟩ := hlca eu ev
      have hzw := hwmax z hzeu hzev
      have hcuz := ((hsupp u z).mp hzu).1
      have hcvz := ((hsupp v z).mp hzv).1
      refine ⟨lca eu ev, hlX eu ev heuS hevS, ⟨hinu _ (isAnc_trans hT hcuz hzw) hw₁, fun h => ?_⟩,
        hinv _ (isAnc_trans hT hcvz hzw) hw₂, fun h => ?_⟩
      · exact hzcu (isAnc_antisymm hT (h ▸ hzw) hcuz)
      · exact hzcv (isAnc_antisymm hT (h ▸ hzw) hcvz)
    · rintro ⟨w, -, ⟨hwu, hwcu⟩, hwv, hwcv⟩
      have hcuw := ((hsupp u w).mp hwu).1
      have hwr : w ≠ r := fun h =>
        hwcu (h.trans (isAnc_antisymm hT (h ▸ hcuw) (isAnc_root hT r _)).symm)
      obtain ⟨y, hwy, hyw, hyabove⟩ := exists_parent hT hwr
      have hyin (x : Fin n) (hws : w ∈ (P x).support) (hwc : w ≠ c x) : y ∈ (P x).support := by
        obtain ⟨h₁, h₂⟩ := (hsupp x w).mp hws
        exact (hsupp x y).mpr ⟨hyabove _ h₁ (Ne.symm hwc),
          h₂.imp (isAnc_trans hT hyw) (isAnc_trans hT hyw)⟩
      exact ⟨s(w, y), mem_edges_of_adj hT _ (hpath u) hwu (hyin u hwu hwcu) hwy,
        mem_edges_of_adj hT _ (hpath v) hwv (hyin v hwv hwcv) hwy⟩
  refine ⟨(Tr, rows), ⟨hnd, fun e he => ⟨(hes e he).2.2.1, (hes e he).2.2.2⟩, fun e he => ?_,
    fun t ht => ?_, fun t ht t' ht' htt => ?_, fun q hq => ?_, fun q hq q' hq' hne => ?_⟩, ?_⟩
  · have h₁ : (⟨e.1, (hes e he).1⟩ : Fin n) ∈ V' := (hV' _).mpr ⟨e, he, Or.inl rfl⟩
    have h₂ : (⟨e.2, (hes e he).2.1⟩ : Fin n) ∈ V' := (hV' _).mpr ⟨e, he, Or.inr rfl⟩
    exact ⟨⟨_, (hrows _).mpr ⟨_, h₁, rfl⟩, rfl⟩, _, (hrows _).mpr ⟨_, h₂, rfl⟩, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hyr, -⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hy)
    obtain ⟨⟨hcX', hcy, hcne⟩, -⟩ := hcp y hyr
    exact numIn_lt hcX' (Or.inl (dist_lt_of_isAnc hT hcy hcne))
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp ht'
    obtain rfl := numIn_inj (Finset.mem_of_mem_erase (Finset.mem_toList.mp hy))
      (Finset.mem_of_mem_erase (Finset.mem_toList.mp hy')) htt
    rfl
  · obtain ⟨v, hv, rfl⟩ := (hrows q).mp hq
    refine ⟨v.isLt, hchain _ (hAX v) _ (hfA v hv), hchain _ (hBX v) _ (hfB v hv),
      fun x hx y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := (henc _ x).mp hx
    obtain ⟨z', hz', rfl⟩ := (henc _ y).mp hy
    obtain ⟨-, hzA, -, -⟩ := hfA v hv
    obtain ⟨-, hzB, -, -⟩ := hfB v hv
    constructor
    · intro h
      obtain rfl := numIn_inj (hAX v hz) (hBX v hz') h
      obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.mp hz
      obtain ⟨-, -, h₃⟩ := Finset.mem_filter.mp hz'
      have hzc : z = c v := isAnc_antisymm hT ((hlca _ _).2.2 z h₂ h₃) h₁
      exact ⟨(hzA z hz).mpr hzc, (hzB z hz').mpr hzc⟩
    · rintro ⟨h₁, h₂⟩
      change num z = num z'
      rw [(hzA z hz).mp h₁, (hzB z' hz').mp h₂]
  · obtain ⟨u, hu, rfl⟩ := (hrows q).mp hq
    obtain ⟨v, hv, rfl⟩ := (hrows q').mp hq'
    have huv : u ≠ v := fun h => hne (congrArg Fin.val h)
    change ((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es ↔
      ∃ x ∈ enc (chA u) ++ enc (chB u), ∃ y ∈ enc (chA v) ++ enc (chB v),
        x.2 ≠ 0 ∧ y.2 ≠ 0 ∧ x.1 = y.1
    rw [hadj' u v huv, hshare u v hu hv]
    constructor
    · rintro ⟨w, hwX, hwu, hwv⟩
      obtain ⟨⟨x, hx, hx0, hxw⟩, -⟩ := (hkept u hu w).mpr ⟨hwX, hwu⟩
      obtain ⟨⟨y, hy, hy0, hyw⟩, -⟩ := (hkept v hv w).mpr ⟨hwX, hwv⟩
      exact ⟨x, hx, y, hy, hx0, hy0, hxw.trans hyw.symm⟩
    · rintro ⟨x, hx, y, hy, hx0, hy0, hxy⟩
      obtain ⟨z, hzX, hxz⟩ : ∃ z ∈ X, x.1 = num z := by
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨z, hz, rfl⟩ := (henc _ x).mp hx
          exact ⟨z, hAX u hz, rfl⟩
        · obtain ⟨z, hz, rfl⟩ := (henc _ x).mp hx
          exact ⟨z, hBX u hz, rfl⟩
      obtain ⟨-, hzu⟩ := (hkept u hu z).mp ⟨⟨x, hx, hx0, hxz⟩, hzX⟩
      obtain ⟨-, hzv⟩ := (hkept v hv z).mp ⟨⟨y, hy, hy0, hxy.symm.trans hxz⟩, hzX⟩
      exact ⟨z, hzX, hzu, hzv⟩
  · refine ⟨?_, fun t ht => ?_, ?_, fun q hq => ?_⟩
    · simp only [Tr, List.length_map, Finset.length_toList]
      exact (Finset.card_erase_le).trans hXcard
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
      obtain ⟨hyr, hyX⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hy)
      exact ⟨(numIn_lt_card hyX).trans_le hXcard,
        (numIn_lt_card (hcp y hyr).1.1).trans_le hXcard⟩
    · simp only [rows, List.length_map, Finset.length_toList]
      exact hV'card
    · obtain ⟨v, hv, rfl⟩ := (hrows q).mp hq
      refine ⟨?_, ?_, fun x hx => ?_⟩
      · simp only [rowOf, enc, List.length_map, Finset.length_toList]
        exact (Finset.card_le_card (hAX v)).trans hXcard
      · simp only [rowOf, enc, List.length_map, Finset.length_toList]
        exact (Finset.card_le_card (hBX v)).trans hXcard
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨z, hz, rfl⟩ := (henc _ x).mp hx
          exact ⟨(numIn_lt_card (hAX v hz)).trans_le hXcard,
            ((hrk_lt _ z hz).trans_le (Finset.card_le_card (hAX v))).trans_le hXcard⟩
        · obtain ⟨z, hz, rfl⟩ := (henc _ x).mp hx
          exact ⟨(numIn_lt_card (hBX v hz)).trans_le hXcard,
            ((hrk_lt _ z hz).trans_le (Finset.card_le_card (hBX v))).trans_le hXcard⟩

/-! ### The check on raw bit strings -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open BanksWinner (natEqRaw arcEqRaw arcRaw arcRaw_eq nodupRaw nodupRaw_nat nodupRaw_pair
  polyNodupRaw)

-- Raw entries are `δ(node) position`, raw rows `δ(v) δ(A) B`; numbers are compared by value.

-- In the context `T`, the raw chain `L` meets the conditions of `ChainOk`; the last scan looks,
-- in the context `δ(q) T`, for an entry one position above `q` whose node `T` lists as the
-- parent of the node of `q`.
private def chainRaw (Tr L : List Bool) : Bool :=
  allF (fun c q => (afterFrame q).isEmpty ||
      anyF (fun d y => arcRaw (afterFrame d) (firstFrame (firstFrame d)) (firstFrame y) &&
        decide (decodeNat (afterFrame (firstFrame d)) = decodeNat (afterFrame y) + 1))
        (delimit q ++ firstFrame c) (afterFrame c)) (delimit Tr ++ L) L &&
    allF (fun L q => allF (fun q y => natEqRaw (firstFrame q) (firstFrame y) ==
      natEqRaw (afterFrame q) (afterFrame y)) q L) L L &&
    nodupRaw false L && anyF (fun _ q => (afterFrame q).isEmpty) [] L

-- In the context `δ(n) T`, the raw row `r`: its vertex is below `n`, its two chains meet the
-- conditions of `ChainOk`, and they share exactly their tops.
private def rowRaw (c r : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) < decodeNat (firstFrame c)) &&
    chainRaw (afterFrame c) (firstFrame (afterFrame r)) &&
    chainRaw (afterFrame c) (afterFrame (afterFrame r)) &&
    allF (fun B x => allF (fun x y => natEqRaw (firstFrame x) (firstFrame y) ==
      ((afterFrame x).isEmpty && (afterFrame y).isEmpty)) x B)
      (afterFrame (afterFrame r)) (firstFrame (afterFrame r))

-- The raw entry `y` is below its top and has the node of the raw entry `x`.
private def belowRaw (x y : List Bool) : Bool :=
  !(afterFrame y).isEmpty && natEqRaw (firstFrame x) (firstFrame y)

-- In the context `δ(A) B` of a raw row, the raw entry `x` is below its top and its node is below
-- the top of `A` or of `B`.
private def hitRaw (c x : List Bool) : Bool :=
  !(afterFrame x).isEmpty && (anyF belowRaw x (firstFrame c) || anyF belowRaw x (afterFrame c))

-- In the context `δ(E) r`, the raw rows `r` and `t` have the same vertex, or an edge of `E` joins
-- their vertices exactly when some node is below the top in both rows.
private def pairRaw (c t : List Bool) : Bool :=
  natEqRaw (firstFrame (afterFrame c)) (firstFrame t) ||
    ((arcRaw (firstFrame c) (firstFrame (afterFrame c)) (firstFrame t) ||
        arcRaw (firstFrame c) (firstFrame t) (firstFrame (afterFrame c))) ==
      (anyF hitRaw (afterFrame t) (firstFrame (afterFrame (afterFrame c))) ||
        anyF hitRaw (afterFrame t) (afterFrame (afterFrame (afterFrame c)))))

-- The raw instance `x = δ(n) E` against the raw certificate `w = δ(T) R`.
private def checkRaw (x w : List Bool) : Bool :=
  nodupRaw false (afterFrame x) &&
    allF (fun E e => !natEqRaw (firstFrame e) (afterFrame e) &&
      !arcRaw E (afterFrame e) (firstFrame e)) (afterFrame x) (afterFrame x) &&
    allF (fun R e => anyF (fun e r => natEqRaw (firstFrame e) (firstFrame r)) e R &&
      anyF (fun e r => natEqRaw (afterFrame e) (firstFrame r)) e R) (afterFrame w)
      (afterFrame x) &&
    allF (fun _ t => decide (decodeNat (afterFrame t) < decodeNat (firstFrame t))) []
      (firstFrame w) &&
    allF (fun T t => allF (fun t t' => !natEqRaw (firstFrame t) (firstFrame t') ||
      natEqRaw (afterFrame t) (afterFrame t')) t T) (firstFrame w) (firstFrame w) &&
    allF rowRaw (delimit (firstFrame x) ++ firstFrame w) (afterFrame w) &&
    allF (fun c r => allF pairRaw (delimit (firstFrame c) ++ r) (afterFrame c))
      (delimit (afterFrame x) ++ afterFrame w) (afterFrame w)

private theorem checkRaw_eq {x w : List Bool} {i : EptGraphRecognitionInstance} {q : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some q) : checkRaw x w = true ↔ Valid i q := by
  classical
  obtain ⟨n, es⟩ := i
  obtain ⟨Tr, rows⟩ := q
  have dn {p : List Bool} {k : ℕ} (h : bitDecode p = some k) : decodeNat p = k :=
    Option.some.inj h
  have d1 {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
      decodeNat (firstFrame p) = a.1 := dn (decode_pair_fields h).1
  have d2 {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
      decodeNat (afterFrame p) = a.2 := dn (decode_pair_fields h).2
  have de {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
      (afterFrame p).isEmpty = decide (a.2 = 0) := by
    rw [← d2 h, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]
  obtain ⟨hn, hE⟩ := decode_pair_fields hx
  obtain ⟨hT, hR⟩ := decode_pair_fields hw
  have hchain {Lr : List Bool} {L : List (ℕ × ℕ)} (hL : bitDecode Lr = some L) :
      chainRaw (firstFrame w) Lr = decide (ChainOk Tr L) := by
    have h₁ : anyF (fun _ q => (afterFrame q).isEmpty) [] Lr = L.any fun x => decide (x.2 = 0) :=
      anyF_decode hL fun t z ht => de ht
    have h₂ : allF (fun L q => allF (fun q y => natEqRaw (firstFrame q) (firstFrame y) ==
        natEqRaw (afterFrame q) (afterFrame y)) q L) Lr Lr =
        L.all fun x => L.all fun y => decide (x.1 = y.1 ↔ x.2 = y.2) := by
      refine allF_decode hL fun t z ht => allF_decode hL fun t' y ht' => ?_
      rw [natEqRaw, natEqRaw, d1 ht, d2 ht, d1 ht', d2 ht', Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_decide, decide_eq_true_eq]
      rw [@eq_comm _ y.1 z.1, @eq_comm _ y.2 z.2]
    have h₃ : allF (fun c q => (afterFrame q).isEmpty ||
        anyF (fun d y => arcRaw (afterFrame d) (firstFrame (firstFrame d)) (firstFrame y) &&
          decide (decodeNat (afterFrame (firstFrame d)) = decodeNat (afterFrame y) + 1))
          (delimit q ++ firstFrame c) (afterFrame c)) (delimit (firstFrame w) ++ Lr)
        Lr = L.all fun z => decide (z.2 ≠ 0 → ∃ y ∈ L, (z.1, y.1) ∈ Tr ∧ z.2 = y.2 + 1) := by
      refine allF_decode hL fun t z ht => ?_
      simp only [firstFrame_delimit, afterFrame_delimit]
      rw [anyF_decode hL (Q := fun y => decide ((z.1, y.1) ∈ Tr ∧ z.2 = y.2 + 1))
        fun t' y ht' => by
          simp only [firstFrame_delimit, afterFrame_delimit, arcRaw_eq hT, d1 ht,
            d2 ht, d1 ht', d2 ht', List.contains_eq_mem, Bool.decide_and],
        de ht, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
      exact ⟨fun h h' => h.resolve_left h', fun h => (em (z.2 = 0)).imp id h⟩
    simp only [chainRaw, h₁, nodupRaw_pair hL, h₂, h₃]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [ChainOk, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true]
    exact ⟨fun ⟨⟨⟨hp, hi⟩, hn⟩, ht⟩ => ⟨ht, hn, hi, hp⟩,
      fun ⟨ht, hn, hi, hp⟩ => ⟨⟨⟨hp, hi⟩, hn⟩, ht⟩⟩
  have hedge : allF (fun E e => !natEqRaw (firstFrame e) (afterFrame e) &&
      !arcRaw E (afterFrame e) (firstFrame e)) (afterFrame x) (afterFrame x) =
      es.all fun e => decide (e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) := by
    refine allF_decode hE fun b e hb => ?_
    rw [natEqRaw, arcRaw_eq hE, d1 hb, d2 hb, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.contains_eq_mem, decide_eq_true_eq]
    exact ⟨fun h => ⟨fun h' => h.1 h'.symm, h.2⟩, fun h => ⟨fun h' => h.1 h'.symm, h.2⟩⟩
  have hends : allF (fun R e => anyF (fun e r => natEqRaw (firstFrame e) (firstFrame r)) e R &&
      anyF (fun e r => natEqRaw (afterFrame e) (firstFrame r)) e R) (afterFrame w) (afterFrame x) =
      es.all fun e => decide ((∃ r ∈ rows, r.1 = e.1) ∧ ∃ r ∈ rows, r.1 = e.2) := by
    refine allF_decode hE fun b e hb => ?_
    rw [anyF_decode hR (Q := fun r => decide (r.1 = e.1)) fun t r ht => by
        rw [natEqRaw, dn (decode_pair_fields ht).1, d1 hb],
      anyF_decode hR (Q := fun r => decide (r.1 = e.2)) fun t r ht => by
        rw [natEqRaw, dn (decode_pair_fields ht).1, d2 hb], Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  have hpar : allF (fun _ t => decide (decodeNat (afterFrame t) < decodeNat (firstFrame t))) []
      (firstFrame w) = Tr.all fun t => decide (t.2 < t.1) :=
    allF_decode hT fun b t hb => by rw [d1 hb, d2 hb]
  have hfun : allF (fun T t => allF (fun t t' => !natEqRaw (firstFrame t) (firstFrame t') ||
      natEqRaw (afterFrame t) (afterFrame t')) t T) (firstFrame w) (firstFrame w) =
      Tr.all fun t => Tr.all fun t' => decide (t.1 = t'.1 → t.2 = t'.2) := by
    refine allF_decode hT fun b t hb => allF_decode hT fun b' t' hb' => ?_
    rw [natEqRaw, natEqRaw, d1 hb, d2 hb, d1 hb', d2 hb', Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    exact ⟨fun h h' => (h.resolve_left (not_not.mpr h'.symm)).symm,
      fun h => (em (t'.1 = t.1)).elim (fun h' => Or.inr (h h'.symm).symm) Or.inl⟩
  have hrow : allF rowRaw (delimit (firstFrame x) ++ firstFrame w) (afterFrame w) =
      rows.all fun r => decide (r.1 < n ∧ ChainOk Tr r.2.1 ∧ ChainOk Tr r.2.2 ∧
        ∀ x ∈ r.2.1, ∀ y ∈ r.2.2, (x.1 = y.1 ↔ x.2 = 0 ∧ y.2 = 0)) := by
    refine allF_decode hR fun b r hb => ?_
    obtain ⟨hv, hb₁⟩ := decode_pair_fields hb
    obtain ⟨hA, hB⟩ := decode_pair_fields hb₁
    have hAB : allF (fun B x => allF (fun x y => natEqRaw (firstFrame x) (firstFrame y) ==
        ((afterFrame x).isEmpty && (afterFrame y).isEmpty)) x B) (afterFrame (afterFrame b))
        (firstFrame (afterFrame b)) =
        r.2.1.all fun x => r.2.2.all fun y => decide (x.1 = y.1 ↔ x.2 = 0 ∧ y.2 = 0) := by
      refine allF_decode hA fun t z ht => allF_decode hB fun t' y ht' => ?_
      rw [natEqRaw, d1 ht, d1 ht', de ht, de ht', Bool.eq_iff_iff]
      simp only [beq_iff_eq, ← Bool.decide_and, decide_eq_decide, decide_eq_true_eq]
      rw [@eq_comm _ y.1 z.1]
    simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, dn hv, dn hn, hchain hA,
      hchain hB, hAB]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  have hpair : allF (fun c r => allF pairRaw (delimit (firstFrame c) ++ r) (afterFrame c))
      (delimit (afterFrame x) ++ afterFrame w) (afterFrame w) =
      rows.all fun r => rows.all fun s => decide (r.1 ≠ s.1 →
        ((r.1, s.1) ∈ es ∨ (s.1, r.1) ∈ es ↔
          ∃ x ∈ r.2.1 ++ r.2.2, ∃ y ∈ s.2.1 ++ s.2.2, x.2 ≠ 0 ∧ y.2 ≠ 0 ∧ x.1 = y.1)) := by
    refine allF_decode hR fun b r hb => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hR fun b' s' hb' => ?_
    obtain ⟨hv, hb₁⟩ := decode_pair_fields hb
    obtain ⟨hA, hB⟩ := decode_pair_fields hb₁
    obtain ⟨hv', hb₁'⟩ := decode_pair_fields hb'
    obtain ⟨hA', hB'⟩ := decode_pair_fields hb₁'
    have hbelow {Mr : List Bool} {M : List (ℕ × ℕ)} (hM : bitDecode Mr = some M) (t : List Bool)
        (z : ℕ × ℕ) (ht : bitDecode t = some z) :
        anyF belowRaw t Mr = M.any fun y => decide (y.2 ≠ 0 ∧ z.1 = y.1) := by
      refine anyF_decode hM fun t' y ht' => ?_
      rw [belowRaw, natEqRaw, de ht', d1 ht, d1 ht', Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
    have hhit {Lr : List Bool} {L : List (ℕ × ℕ)} (hL : bitDecode Lr = some L) :
        anyF hitRaw (afterFrame b') Lr = L.any fun z =>
          decide (z.2 ≠ 0 ∧ ∃ y ∈ s'.2.1 ++ s'.2.2, y.2 ≠ 0 ∧ z.1 = y.1) := by
      refine anyF_decode hL fun t z ht => ?_
      rw [hitRaw, hbelow hA' t z ht, hbelow hB' t z ht, de ht, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
        List.any_eq_true, decide_eq_true_eq, List.mem_append]
      constructor
      · rintro ⟨h₀, ⟨y, hy, hy'⟩ | ⟨y, hy, hy'⟩⟩
        · exact ⟨h₀, y, Or.inl hy, hy'⟩
        · exact ⟨h₀, y, Or.inr hy, hy'⟩
      · rintro ⟨h₀, y, hy | hy, hy'⟩
        · exact ⟨h₀, Or.inl ⟨y, hy, hy'⟩⟩
        · exact ⟨h₀, Or.inr ⟨y, hy, hy'⟩⟩
    have hQ : ((∃ z ∈ r.2.1, z.2 ≠ 0 ∧ ∃ y ∈ s'.2.1 ++ s'.2.2, y.2 ≠ 0 ∧ z.1 = y.1) ∨
        ∃ z ∈ r.2.2, z.2 ≠ 0 ∧ ∃ y ∈ s'.2.1 ++ s'.2.2, y.2 ≠ 0 ∧ z.1 = y.1) ↔
        ∃ z ∈ r.2.1 ++ r.2.2, ∃ y ∈ s'.2.1 ++ s'.2.2, z.2 ≠ 0 ∧ y.2 ≠ 0 ∧ z.1 = y.1 := by
      simp only [List.mem_append]
      constructor
      · rintro (⟨z, hz, h₀, y, hy, h₁, h₂⟩ | ⟨z, hz, h₀, y, hy, h₁, h₂⟩)
        · exact ⟨z, Or.inl hz, y, hy, h₀, h₁, h₂⟩
        · exact ⟨z, Or.inr hz, y, hy, h₀, h₁, h₂⟩
      · rintro ⟨z, hz | hz, y, hy, h₀, h₁, h₂⟩
        · exact Or.inl ⟨z, hz, h₀, y, hy, h₁, h₂⟩
        · exact Or.inr ⟨z, hz, h₀, y, hy, h₁, h₂⟩
    simp only [pairRaw, firstFrame_delimit, afterFrame_delimit]
    have hb : (anyF hitRaw (afterFrame b') (firstFrame (afterFrame b)) ||
        anyF hitRaw (afterFrame b') (afterFrame (afterFrame b))) =
        decide (∃ z ∈ r.2.1 ++ r.2.2, ∃ y ∈ s'.2.1 ++ s'.2.2, z.2 ≠ 0 ∧ y.2 ≠ 0 ∧ z.1 = y.1) := by
      rw [hhit hA, hhit hB, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
      exact hQ
    rw [hb]
    simp only [natEqRaw, arcRaw_eq hE, dn hv, dn hv', List.contains_eq_mem]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← Bool.decide_or, decide_eq_decide]
    exact ⟨fun h hne => h.resolve_left (fun h' => hne h'.symm),
      fun h => (em (s'.1 = r.1)).elim Or.inl fun h' => Or.inr (h (Ne.symm h'))⟩
  simp only [checkRaw]
  rw [nodupRaw_pair hE, hedge, hends, hpar, hfun, hrow, hpair]
  simp only [Valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-! ### The raw check takes polynomial time -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyCheckRaw : IsPolyTime fun s => checkRaw (firstFrame s) (afterFrame s) := by
  have pF {a : List Bool → List Bool} (ha : IsPolyTime a) : IsPolyTime fun s => firstFrame (a s) :=
    ha.comp polyFirstFrame
  have pA {a : List Bool → List Bool} (ha : IsPolyTime a) : IsPolyTime fun s => afterFrame (a s) :=
    ha.comp polyAfterFrame
  have f1 : IsPolyTime fun s => firstFrame s := polyFirstFrame
  have a1 : IsPolyTime fun s => afterFrame s := polyAfterFrame
  have pE {a : List Bool → List Bool} (ha : IsPolyTime a) : IsPolyTime fun s => (a s).isEmpty :=
    ha.comp polyIsEmpty
  have pEq {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => natEqRaw (a s) (b s) :=
    polyNatEq hb ha
  have pArc {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
      (hc : IsPolyTime c) : IsPolyTime fun s => arcRaw (a s) (b s) (c s) :=
    polyAnyF (P := arcEqRaw)
      (combine Bool.and (polyNatEq (pF a1) (pF f1)) (polyNatEq (pA a1) (pA f1)))
      (polyPack hb hc) ha
  have pStep : IsPolyTime fun s =>
      arcRaw (afterFrame (firstFrame s)) (firstFrame (firstFrame (firstFrame s)))
          (firstFrame (afterFrame s)) &&
        decide (decodeNat (afterFrame (firstFrame (firstFrame s))) =
          decodeNat (afterFrame (afterFrame s)) + 1) := by
    have h₁ : IsPolyTime fun s => decide (decodeNat (afterFrame (firstFrame (firstFrame s))) =
        decodeNat (afterFrame (afterFrame s)) + 1) := by
      convert polyNatEq (pA (pF f1)) (polyEncodeAdd (pA a1) (polyConst (encodeNat 1)))
        using 2 with s
      simp
    exact combine Bool.and (pArc (pA f1) (pF (pF f1)) (pF a1)) h₁
  have pChain {Ta La : List Bool → List Bool} (hTa : IsPolyTime Ta) (hLa : IsPolyTime La) :
      IsPolyTime fun s => chainRaw (Ta s) (La s) := by
    have hz : IsPolyTime fun s => (afterFrame (afterFrame s)).isEmpty := pE (pA a1)
    have hin : IsPolyTime fun s => allF (fun q y => natEqRaw (firstFrame q) (firstFrame y) ==
        natEqRaw (afterFrame q) (afterFrame y)) (afterFrame s) (firstFrame s) :=
      polyAllF (P := fun q y => natEqRaw (firstFrame q) (firstFrame y) ==
        natEqRaw (afterFrame q) (afterFrame y))
        (combine (· == ·) (pEq (pF f1) (pF a1)) (pEq (pA f1) (pA a1))) a1 f1
    have hpred : IsPolyTime fun s => (afterFrame (afterFrame s)).isEmpty ||
        anyF (fun d y => arcRaw (afterFrame d) (firstFrame (firstFrame d)) (firstFrame y) &&
          decide (decodeNat (afterFrame (firstFrame d)) = decodeNat (afterFrame y) + 1))
          (delimit (afterFrame s) ++ firstFrame (firstFrame s)) (afterFrame (firstFrame s)) :=
      combine Bool.or hz (polyAnyF (P := fun d y =>
        arcRaw (afterFrame d) (firstFrame (firstFrame d)) (firstFrame y) &&
          decide (decodeNat (afterFrame (firstFrame d)) = decodeNat (afterFrame y) + 1))
        pStep (polyPack a1 (pF f1)) (pA f1))
    exact combine Bool.and (combine Bool.and (combine Bool.and
      (polyAllF (P := fun c q => (afterFrame q).isEmpty ||
        anyF (fun d y => arcRaw (afterFrame d) (firstFrame (firstFrame d)) (firstFrame y) &&
          decide (decodeNat (afterFrame (firstFrame d)) = decodeNat (afterFrame y) + 1))
          (delimit q ++ firstFrame c) (afterFrame c)) hpred (polyPack hTa hLa) hLa)
      (polyAllF (P := fun L q => allF (fun q y => natEqRaw (firstFrame q) (firstFrame y) ==
        natEqRaw (afterFrame q) (afterFrame y)) q L) hin hLa hLa))
      (polyNodupRaw false hLa))
      (polyAnyF (P := fun _ q => (afterFrame q).isEmpty) hz (polyConst []) hLa)
  have pRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
    have hAB : IsPolyTime fun s => allF (fun x y => natEqRaw (firstFrame x) (firstFrame y) ==
        ((afterFrame x).isEmpty && (afterFrame y).isEmpty)) (afterFrame s) (firstFrame s) :=
      polyAllF (P := fun x y => natEqRaw (firstFrame x) (firstFrame y) ==
        ((afterFrame x).isEmpty && (afterFrame y).isEmpty))
        (combine (· == ·) (pEq (pF f1) (pF a1)) (combine Bool.and (pE (pA f1)) (pE (pA a1))))
        a1 f1
    exact combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (pF a1) (pF f1)) (pChain (pA f1) (pF (pA a1))))
      (pChain (pA f1) (pA (pA a1))))
      (polyAllF (P := fun B x => allF (fun x y => natEqRaw (firstFrame x) (firstFrame y) ==
        ((afterFrame x).isEmpty && (afterFrame y).isEmpty)) x B) hAB (pA (pA a1))
        (pF (pA a1)))
  have pBelow : IsPolyTime fun s => belowRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (pE (pA a1))) (pEq (pF f1) (pF a1))
  have pHit : IsPolyTime fun s => hitRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (pE (pA a1)))
      (combine Bool.or (polyAnyF (P := belowRaw) pBelow a1 (pF f1))
        (polyAnyF (P := belowRaw) pBelow a1 (pA f1)))
  have pPair : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := by
    have hr := pA f1
    exact combine Bool.or (pEq (pF hr) (pF a1)) (combine (· == ·)
      (combine Bool.or (pArc (pF f1) (pF hr) (pF a1)) (pArc (pF f1) (pF a1) (pF hr)))
      (combine Bool.or (polyAnyF (P := hitRaw) pHit (pA a1) (pF (pA hr)))
        (polyAnyF (P := hitRaw) pHit (pA a1) (pA (pA hr)))))
  have hE := pA f1
  have hT := pF a1
  have hR := pA a1
  simp only [checkRaw]
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and
    (polyNodupRaw false hE)
    (polyAllF (P := fun E e => !natEqRaw (firstFrame e) (afterFrame e) &&
      !arcRaw E (afterFrame e) (firstFrame e))
      (combine Bool.and (polyNotB (pEq (pF a1) (pA a1))) (polyNotB (pArc f1 (pA a1) (pF a1))))
      hE hE))
    (polyAllF (P := fun R e => anyF (fun e r => natEqRaw (firstFrame e) (firstFrame r)) e R &&
      anyF (fun e r => natEqRaw (afterFrame e) (firstFrame r)) e R)
      (combine Bool.and
        (polyAnyF (P := fun e r => natEqRaw (firstFrame e) (firstFrame r))
          (pEq (pF f1) (pF a1)) a1 f1)
        (polyAnyF (P := fun e r => natEqRaw (afterFrame e) (firstFrame r))
          (pEq (pA f1) (pF a1)) a1 f1)) hR hE))
    (polyAllF (P := fun _ t => decide (decodeNat (afterFrame t) < decodeNat (firstFrame t)))
      (polyNatLt (pA a1) (pF a1)) (polyConst []) hT))
    (polyAllF (P := fun T t => allF (fun t t' => !natEqRaw (firstFrame t) (firstFrame t') ||
      natEqRaw (afterFrame t) (afterFrame t')) t T)
      (polyAllF (P := fun t t' => !natEqRaw (firstFrame t) (firstFrame t') ||
        natEqRaw (afterFrame t) (afterFrame t'))
        (combine Bool.or (polyNotB (pEq (pF f1) (pF a1))) (pEq (pA f1) (pA a1))) a1 f1) hT hT))
    (polyAllF (P := rowRaw) pRow (polyPack (pF f1) hT) hR))
    (polyAllF (P := fun c r => allF pairRaw (delimit (firstFrame c) ++ r) (afterFrame c))
      (polyAllF (P := pairRaw) pPair (polyPack (pF f1) a1) (pA f1)) (polyPack hE hR) hR)

/-! ### Membership -/

-- A certificate within the bounds of `Small` has an encoding polynomial in the length of the
-- encoded instance: its numbers are below `21 (|E| + 1)²`, except the row vertices, below `n`.
private theorem length_cert_le {x : List Bool} {i : EptGraphRecognitionInstance} {q : Cert}
    (hx : bitDecode x = some i) (hv : Valid i q) (hq : Small i q) :
    (bitEncode q).length ≤ 50000 * (x.length + 1) ^ 5 := by
  obtain ⟨n, es⟩ := i
  obtain ⟨Tr, rows⟩ := q
  dsimp only [Valid] at hv
  dsimp only [Small] at hq
  obtain ⟨-, -, -, -, -, hrow, -⟩ := hv
  obtain ⟨hTl, hTb, hRl, hRb⟩ := hq
  have hE : es.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    have h₁ : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
    have h₂ := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
    have h₃ := length_frames x
    rw [h₁] at h₂
    omega
  generalize x.length = m at hE hn ⊢
  generalize hK : 21 * (es.length + 1) ^ 2 = K at hTl hTb hRb
  have hKm : K ≤ 21 * (m + 1) ^ 2 := by
    rw [← hK]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have hK1 : 21 ≤ K := by rw [← hK]; nlinarith
  have hsz (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  have hpt (p : ℕ × ℕ) (h₁ : p.1 < K) (h₂ : p.2 < K) : (bitEncode p).length ≤ 3 * K := by
    have := hsz p.1
    have := hsz p.2
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hlist (L : List (ℕ × ℕ)) (hl : L.length ≤ K) (hb : ∀ p ∈ L, p.1 < K ∧ p.2 < K) :
      (bitEncode L).length ≤ K * (6 * K + 1) :=
    (MinimumEquivalentDigraph.length_encode_list_le L (3 * K)
      fun p hp => hpt p (hb p hp).1 (hb p hp).2).trans (Nat.mul_le_mul hl (by omega))
  have hT := hlist Tr hTl hTb
  have hrowB (r : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) (hr : r ∈ rows) :
      (bitEncode r).length ≤ 2 * m + 5 + 3 * (K * (6 * K + 1)) := by
    obtain ⟨hA, hB, hb⟩ := hRb r hr
    have h₁ := hlist r.2.1 hA fun p hp => hb p (List.mem_append_left _ hp)
    have h₂ := hlist r.2.2 hB fun p hp => hb p (List.mem_append_right _ hp)
    have h₃ : (bitEncode r.1).length ≤ m + 1 := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (hrow r hr).1.le).trans hn
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
    simp only [List.length_append, length_delimit]
    omega
  have hR := MinimumEquivalentDigraph.length_encode_list_le rows _ hrowB
  change (delimit (bitEncode Tr) ++ bitEncode rows).length ≤ _
  simp only [List.length_append, length_delimit]
  have hQ : K * (6 * K + 1) ≤ 3087 * (m + 1) ^ 4 := by
    have h₁ : K * (6 * K + 1) ≤ 7 * (K * K) := by nlinarith
    have h₂ : K * K ≤ (21 * (m + 1) ^ 2) * (21 * (m + 1) ^ 2) := Nat.mul_le_mul hKm hKm
    nlinarith
  have hrl : rows.length ≤ 2 * (m + 1) := by omega
  have hp : (m + 1) ≤ (m + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hinner : 2 * (2 * m + 5 + 3 * (K * (6 * K + 1))) + 1 ≤ 18533 * (m + 1) ^ 4 := by omega
  have hrows : rows.length * (2 * (2 * m + 5 + 3 * (K * (6 * K + 1))) + 1) ≤
      2 * (m + 1) * (18533 * (m + 1) ^ 4) := Nat.mul_le_mul hrl hinner
  have h5 : (m + 1) * (m + 1) ^ 4 = (m + 1) ^ 5 := by ring
  have h45 : (m + 1) ^ 4 ≤ (m + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

/-- **EPT GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem eptGraphRecognition_mem_NP :
    eptGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  -- The check: the instance and the certificate decode, and the raw check passes.
  let check : List Bool × List Bool → Bool := fun q =>
    (bitDecode (α := EptGraphRecognitionInstance) q.1).isSome &&
      (bitDecode (α := Cert) q.2).isSome && checkRaw q.1 q.2
  have hcheck : IsPolyTime check := by
    have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    have hI : PolyDecodable EptGraphRecognitionInstance :=
      polyDecodable_prod polyDecodable_nat (polyDecodable_list hp)
    have hQ : PolyDecodable Cert :=
      polyDecodable_prod (polyDecodable_list hp) (polyDecodable_list (polyDecodable_prod
        polyDecodable_nat (polyDecodable_prod (polyDecodable_list hp) (polyDecodable_list hp))))
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hc : IsPolyTime fun s =>
        checkRaw (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (firstFrame s))
          (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (afterFrame s)) := by
      simpa [Function.comp_def] using (polyPack hx hw).comp polyCheckRaw
    refine polyFromRaw (combine Bool.and (combine Bool.and (hI _ hx) (hQ _ hw)) hc) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, check]
  refine ⟨Polynomial.C 50000 * (Polynomial.X + 1) ^ 5, check, hcheck, fun x => ?_⟩
  cases hx : bitDecode (α := EptGraphRecognitionInstance) x with
  | none => simp [eptGraphRecognitionDec, hx, check]
  | some i =>
    simp only [eptGraphRecognitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨q, hv, hs⟩ := valid_of_feasible hw hf
      refine ⟨bitEncode q, by simpa using length_cert_le hx hv hs, ?_⟩
      simp only [check, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (checkRaw_eq hx (bitDecode_bitEncode q)).mpr hv
    · rintro ⟨w, -, hv⟩
      cases hq : bitDecode (α := Cert) w with
      | none => simp [check, hq] at hv
      | some q =>
        simp only [check, hx, hq, Option.isSome_some, Bool.true_and] at hv
        exact sound_of_valid ((checkRaw_eq hx hq).mp hv)

end MetaMathlibExt.Complexity.NPComplete.EptGraphRecognition
