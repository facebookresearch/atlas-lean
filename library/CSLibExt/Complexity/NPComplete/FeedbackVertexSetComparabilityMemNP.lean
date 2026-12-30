/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetComparabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# FEEDBACK VERTEX SET on comparability graphs belongs to NP

This module proves `feedbackVertexSetComparability_mem_NP`, establishing that
`feedbackVertexSetComparabilityDec` belongs to `Cslib.Complexity.NP`. The verifier and proof are
derived here.

## References

- [Garey and Johnson, *Computers and Intractability* (problem GT7)][garey1979computers]
  (not read; unverified): cited for problem `[GT7]` FEEDBACK VERTEX SET.
- [A. Brandstädt, S. Brito, S. Klein, L. T. Nogueira and F. Protti, *Cycle transversals in perfect
  graphs and cographs*][brandstadt2013cycle] (not read; unverified): cited for NP-hardness of
  cycle transversals on bipartite graphs of maximum degree four, which are comparability graphs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetComparability

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
open MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphSandwich (IsComparabilityGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- A certificate `(dir, del, peel)` for an instance `(n, es, K)` lists a transitive orientation
-- `dir` of the edges, the deleted vertices `del`, and rows `(v, t, p)` of `peel` that give the
-- vertex `v` the rank `t` and the parent `p`. The first row of a vertex counts.
private abbrev Cert := List (ℕ × ℕ) × List ℕ × List (ℕ × ℕ × ℕ)

/-! ### The verifier -/

/-- The rank and the parent in the first row of `peel` for `v`, and `(0, 0)` if there is none. -/
private def row (peel : List (ℕ × ℕ × ℕ)) (v : ℕ) : ℕ × ℕ :=
  ((peel.filter fun r => decide (r.1 = v)).headD (0, 0, 0)).2

/-- The test of a certificate `(dir, del, peel)` for the instance `(n, es, K)`: the edge list `es`
is simple on `Fin n`, `dir` contains each edge in at least one direction, each entry of `dir` is
an edge in one of the two directions, `dir` is transitive, `del` has at most `K` entries, and each
edge has an end in `del` or an end whose parent by `peel` is the other end, of larger rank. -/
private def check (q : FeedbackVertexSetInstance × Cert) : Bool :=
  decide (q.1.2.1.dedup = q.1.2.1) &&
  (q.1.2.1.all fun e => decide (e.1 < q.1.1) && decide (e.2 < q.1.1) && !decide (e.1 = e.2) &&
    !decide ((e.2, e.1) ∈ q.1.2.1)) &&
  (q.1.2.1.all fun e => decide (e ∈ q.2.1) || decide ((e.2, e.1) ∈ q.2.1)) &&
  (q.2.1.all fun a => decide (a ∈ q.1.2.1) || decide ((a.2, a.1) ∈ q.1.2.1)) &&
  (q.2.1.all fun a => q.2.1.all fun b => !decide (a.2 = b.1) || decide ((a.1, b.2) ∈ q.2.1)) &&
  !decide (q.1.2.2 < q.2.2.1.length) &&
  (q.1.2.1.all fun e => decide (e.1 ∈ q.2.2.1) || decide (e.2 ∈ q.2.2.1) ||
    (decide ((row q.2.2.2 e.1).2 = e.2) &&
      decide ((row q.2.2.2 e.1).1 < (row q.2.2.2 e.2).1)) ||
    (decide ((row q.2.2.2 e.2).2 = e.1) &&
      decide ((row q.2.2.2 e.2).1 < (row q.2.2.2 e.1).1)))

private theorem polyRaw_check : PolyRaw check := by
  unfold check row
  fun_prop

private theorem check_iff {n K : ℕ} {es dir : List (ℕ × ℕ)} {del : List ℕ}
    {peel : List (ℕ × ℕ × ℕ)} :
    check ((n, es, K), (dir, del, peel)) = true ↔
      es.Nodup ∧ (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) ∧
      (∀ e ∈ es, e ∈ dir ∨ (e.2, e.1) ∈ dir) ∧ (∀ a ∈ dir, a ∈ es ∨ (a.2, a.1) ∈ es) ∧
      (∀ a ∈ dir, ∀ b ∈ dir, a.2 = b.1 → (a.1, b.2) ∈ dir) ∧ del.length ≤ K ∧
      ∀ e ∈ es, e.1 ∈ del ∨ e.2 ∈ del ∨
        ((row peel e.1).2 = e.2 ∧ (row peel e.1).1 < (row peel e.2).1) ∨
        ((row peel e.2).2 = e.1 ∧ (row peel e.2).1 < (row peel e.1).1) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self, not_lt, and_assoc, or_assoc,
    ← imp_iff_not_or, ne_eq]

private theorem row_map {f : ℕ → ℕ × ℕ} {l : List ℕ} {v : ℕ} (hv : v ∈ l) :
    row (l.map fun u => (u, f u)) v = f v := by
  induction l with
  | nil => simp at hv
  | cons u l ih =>
    by_cases h : u = v
    · simp [row, h]
    · simpa [row, h] using ih ((List.mem_cons.mp hv).resolve_left (Ne.symm h))

/-! ### Ranks and parents in acyclic graphs -/

-- A vertex of least rank on a cycle would have two distinct parents.
private theorem isAcyclic_of_rank {V α : Type} {H : SimpleGraph V} {f p : V → α} {t : V → ℕ}
    (hf : f.Injective)
    (h : ∀ u v, H.Adj u v → (p u = f v ∧ t u < t v) ∨ (p v = f u ∧ t v < t u)) :
    H.IsAcyclic := by
  classical
  intro x c hc
  obtain ⟨u, hu, hmin⟩ := c.support.toFinset.exists_min_image t ⟨x, by simp⟩
  have hu := List.mem_toFinset.mp hu
  have hc' := hc.rotate hu
  have key : ∀ w ∈ (c.rotate u hu).support, H.Adj u w → p u = f w := fun w hw huw =>
    (h u w huw).elim And.left fun h' => absurd h'.2 <| not_lt.mpr <| hmin w <|
      List.mem_toFinset.mpr ((SimpleGraph.Walk.mem_support_rotate_iff c u hu).mp hw)
  exact hc'.snd_ne_penultimate <| hf <|
    (key _ (SimpleGraph.Walk.getVert_mem_support _ _)
      (SimpleGraph.Walk.adj_snd hc'.not_nil)).symm.trans
    (key _ (SimpleGraph.Walk.getVert_mem_support _ _)
      (SimpleGraph.Walk.adj_penultimate hc'.not_nil).symm)

-- Root each component. The parent of a vertex is the one before it on the path from its root,
-- and the rank falls with the distance from the root.
private theorem exists_rank_of_isAcyclic {V : Type} [Fintype V] {H : SimpleGraph V}
    (hH : H.IsAcyclic) :
    ∃ (t : V → ℕ) (p : V → V), (∀ v, t v ≤ Fintype.card V) ∧
      ∀ u v, H.Adj u v → (p u = v ∧ t u < t v) ∨ (p v = u ∧ t v < t u) := by
  obtain ⟨root, hroot, hreach⟩ : ∃ root : V → V,
      (∀ u v, H.Adj u v → root u = root v) ∧ ∀ v, H.Reachable (root v) v :=
    ⟨fun v => (H.connectedComponentMk v).out,
      fun u v h => congrArg Quot.out (SimpleGraph.ConnectedComponent.sound h.reachable),
      fun v => SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)⟩
  choose P hP hPd using fun v => (hreach v).exists_path_of_dist
  have hlt : ∀ v, H.dist (root v) v < Fintype.card V := fun v => hPd v ▸ (hP v).length_lt
  have key : ∀ u v, H.Adj u v → H.dist (root v) v = H.dist (root u) u + 1 →
      (P v).penultimate = u := by
    intro u v huv hd
    obtain ⟨q, hq, hqd⟩ : ∃ q : H.Walk (root v) u, q.IsPath ∧ q.length = H.dist (root u) u :=
      hroot u v huv ▸ ⟨P u, hP u, hPd u⟩
    refine (hH.eq_penultimate_of_adj_end (hP v) huv.symm ?_).symm
    refine hH.mem_support_of_ne_mem_support_of_adj_of_isPath (hP v) hq huv.symm fun hv => ?_
    have := congrArg SimpleGraph.Walk.length (hH.path_concat (hP v) hq huv.symm hv)
    rw [SimpleGraph.Walk.length_concat, hqd, hPd] at this
    omega
  refine ⟨fun v => Fintype.card V - H.dist (root v) v, fun v => (P v).penultimate,
    fun v => Nat.sub_le _ _, fun u v huv => ?_⟩
  have hu := hlt u
  have hv := hlt v
  have hr : H.dist (root u) v = H.dist (root v) v := by rw [hroot u v huv]
  rcases hH.dist_eq_dist_add_one_of_adj_of_reachable (root u) huv (hreach u) with h | h <;>
    rw [hr] at h
  · exact Or.inl ⟨key v u huv.symm h, by dsimp only; omega⟩
  · exact Or.inr ⟨key u v huv h, by dsimp only; omega⟩

/-! ### Soundness and completeness -/

private theorem sound (i : FeedbackVertexSetInstance) (c : Cert) (h : check (i, c) = true) :
    WellFormed i ∧ FeedbackVertexSetFeasible i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨dir, del, peel⟩ := c
  obtain ⟨hnd, hes, hcov, hdir, htr, hdel, hpeel⟩ := check_iff.mp h
  have hirr : ∀ a, (a, a) ∉ dir := fun a ha =>
    (hdir _ ha).elim (fun h => (hes _ h).2.2.1 rfl) fun h => (hes _ h).2.2.1 rfl
  refine ⟨⟨⟨hnd, hes⟩, fun u v => (u.val, v.val) ∈ dir,
    { irrefl := fun u => hirr u, trans := fun u v w huv hvw => htr _ huv _ hvw rfl },
    fun u v => ⟨?_, fun h => ?_⟩⟩, Finset.univ.filter fun u => u.val ∈ del, ?_, ?_⟩
  · rintro ⟨-, h | h⟩
    · exact hcov _ h
    · exact (hcov _ h).symm
  · refine ⟨fun huv => hirr u (by simpa [← huv] using h), ?_⟩
    exact h.elim (hdir _) fun h => (hdir _ h).symm
  · refine le_trans ?_ ((List.toFinset_card_le del).trans hdel)
    exact Finset.card_le_card_of_injOn Fin.val (fun u hu => by simpa using hu)
      Fin.val_injective.injOn
  · refine isAcyclic_of_rank (f := fun u => u.1.val) (p := fun u => (row peel u.1.val).2)
      (t := fun u => (row peel u.1.val).1) (Fin.val_injective.comp Subtype.val_injective)
      fun u v huv => ?_
    have hu : u.1.val ∉ del := by simpa using u.2
    have hv : v.1.val ∉ del := by simpa using v.2
    rcases huv.2 with h | h
    · exact ((hpeel _ h).resolve_left hu).resolve_left hv
    · exact (((hpeel _ h).resolve_left hv).resolve_left hu).symm

private theorem complete (i : FeedbackVertexSetInstance)
    (hi : WellFormed i ∧ FeedbackVertexSetFeasible i) :
    ∃ c : Cert, check (i, c) = true ∧
      (bitEncode c).length ≤ 100 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨⟨⟨hnd, hes⟩, r, hr, hadj⟩, S, hS, hac⟩ := hi
  obtain ⟨t, p, ht, htp⟩ := exists_rank_of_isAcyclic hac
  -- The deleted ends of edges and the rows of all ends of edges.
  let ends : List ℕ := es.map Prod.fst ++ es.map Prod.snd
  have hends : ∀ e ∈ es, e.1 ∈ ends ∧ e.2 ∈ ends := fun e he =>
    ⟨List.mem_append_left _ (List.mem_map_of_mem he),
      List.mem_append_right _ (List.mem_map_of_mem he)⟩
  have hlt : ∀ v ∈ ends, v < n := fun v hv => by
    rcases List.mem_append.mp hv with hv | hv <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    exacts [(hes e he).1, (hes e he).2.1]
  let val : (↑Sᶜ : Set (Fin n)) → ℕ := fun u => u.1.val
  have hval : val.Injective := Fin.val_injective.comp Subtype.val_injective
  let f : ℕ → ℕ × ℕ := Function.extend val (fun u => (t u, val (p u))) 0
  have hf : ∀ u, f (val u) = (t u, val (p u)) := hval.extend_apply _ _
  have hfn : ∀ v, (f v).1 ≤ n ∧ (f v).2 ≤ n := fun v => by
    by_cases h : ∃ u, val u = v
    · obtain ⟨u, rfl⟩ := h
      rw [hf]
      exact ⟨(ht u).trans ((Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq
        (Fintype.card_fin n)), (p u).1.isLt.le⟩
    · simp [f, Function.extend_apply' _ _ _ h]
  let R : ℕ × ℕ → Prop := fun a => ∃ (h₁ : a.1 < n) (h₂ : a.2 < n), r ⟨a.1, h₁⟩ ⟨a.2, h₂⟩
  let dir := (es ++ es.map Prod.swap).filter fun a => decide (R a)
  let del := (ends.toFinset ∩ S.image Fin.val).toList
  have hdel : ∀ v ∈ ends, ∀ hv : v < n, v ∈ del ∨ (⟨v, hv⟩ : Fin n) ∉ S := fun v hv hn => by
    by_cases h : (⟨v, hn⟩ : Fin n) ∈ S
    · exact Or.inl (by simpa [del, hv] using ⟨_, h, rfl⟩)
    · exact Or.inr h
  have hmem : ∀ a, a ∈ dir ↔ R a := fun a => by
    simp only [dir, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    rintro ⟨h₁, h₂, h⟩
    exact List.mem_append.mpr <| ((hadj _ _).mpr (Or.inl h)).2.imp id fun h' =>
      List.mem_map.mpr ⟨_, h', rfl⟩
  refine ⟨(dir, del, ends.map fun v => (v, f v)), check_iff.mpr
    ⟨hnd, hes, fun e he => ?_, fun a ha => ?_, fun a ha b hb hab => ?_, ?_, fun e he => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, hne, -⟩ := hes e he
    exact ((hadj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩).mp ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩).imp
      (fun h => (hmem _).mpr ⟨h₁, h₂, h⟩) fun h => (hmem _).mpr ⟨h₂, h₁, h⟩
  · obtain ⟨h₁, h₂, h⟩ := (hmem a).mp ha
    exact ((hadj _ _).mpr (Or.inl h)).2
  · obtain ⟨a, x⟩ := a
    obtain ⟨y, b⟩ := b
    obtain rfl : x = y := hab
    obtain ⟨h₁, h₂, h⟩ := (hmem _).mp ha
    obtain ⟨_, h₃, h'⟩ := (hmem _).mp hb
    exact (hmem _).mpr ⟨h₁, h₃, hr.trans _ _ _ h h'⟩
  · rw [Finset.length_toList]
    exact (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_image_le.trans hS)
  · obtain ⟨h₁, h₂, hne, -⟩ := hes e he
    rw [row_map (hends e he).1, row_map (hends e he).2]
    refine (hdel _ (hends e he).1 h₁).imp_right fun hu => ?_
    refine (hdel _ (hends e he).2 h₂).imp_right fun hv => ?_
    let u : (↑Sᶜ : Set (Fin n)) := ⟨⟨e.1, h₁⟩, by simpa using hu⟩
    let v : (↑Sᶜ : Set (Fin n)) := ⟨⟨e.2, h₂⟩, by simpa using hv⟩
    rw [show f e.1 = _ from hf u, show f e.2 = _ from hf v]
    exact (htp u v ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩).imp
      (.imp_left (congrArg val)) (.imp_left (congrArg val))
  · -- Each list has at most two entries per edge, and every number in them is at most `n`.
    set L := (bitEncode (n, es, K)).length with hL
    simp only [PolyRaw.length_encode_prod] at hL
    have hes' : es.length ≤ L := by have := PolyRaw.length_le_encode_list es; omega
    have hsz : ∀ v ≤ n, (bitEncode v).length ≤ L := fun v hv => by
      have := PolyRaw.length_encode_nat_mono hv; omega
    have hel : ends.length = 2 * es.length := by simp [ends]; omega
    have h₁ := PolyRaw.length_encode_list_le dir (3 * L + 1) fun a ha => by
      obtain ⟨h₁, h₂, -⟩ := (hmem a).mp ha
      have := hsz _ h₁.le
      have := hsz _ h₂.le
      rw [PolyRaw.length_encode_prod]; omega
    have h₂ := PolyRaw.length_encode_list_le del L fun v hv =>
      hsz v (hlt v (List.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_toList.mp hv)).1)).le
    have h₃ := PolyRaw.length_encode_list_le (ends.map fun v => (v, f v)) (5 * L + 2)
      fun a ha => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
        have := hsz _ (hlt v hv).le
        have := hsz _ (hfn v).1
        have := hsz _ (hfn v).2
        simp only [PolyRaw.length_encode_prod]; omega
    have l₁ : dir.length ≤ 2 * L := (List.length_filter_le _ _).trans (by simp; omega)
    have l₂ : del.length ≤ 2 * L := by
      rw [Finset.length_toList]
      exact (Finset.card_le_card Finset.inter_subset_left).trans
        ((List.toFinset_card_le ends).trans (by omega))
    have l₃ : (ends.map fun v => (v, f v)).length ≤ 2 * L := by rw [List.length_map]; omega
    have h₁ := h₁.trans (Nat.mul_le_mul_right _ l₁)
    have h₂ := h₂.trans (Nat.mul_le_mul_right _ l₂)
    have h₃ := h₃.trans (Nat.mul_le_mul_right _ l₃)
    simp only [PolyRaw.length_encode_prod]
    nlinarith

/-- **FEEDBACK VERTEX SET on comparability graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetComparability_mem_NP :
    feedbackVertexSetComparabilityDec ∈ Cslib.Complexity.NP := by
  classical
  have cn : PolyCanonical ℕ := polyCanonical_nat
  have dn : PolyDecodable ℕ := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod ce cn))
    (polyDecodable_prod dn (polyDecodable_prod de dn))
    (polyCanonical_prod ce (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))))
    (polyDecodable_prod de (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))))
    (P := fun i => WellFormed i ∧ FeedbackVertexSetFeasible i) (fun x => ?_) polyRaw_check sound
    (Polynomial.C 100 * (Polynomial.X + Polynomial.C 1) ^ 2)
    fun i hi => by simpa using complete i hi
  unfold feedbackVertexSetComparabilityDec
  cases bitDecode (α := FeedbackVertexSetInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetComparability
