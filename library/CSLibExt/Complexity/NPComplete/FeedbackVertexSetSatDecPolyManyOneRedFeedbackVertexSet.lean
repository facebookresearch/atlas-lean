/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Data.List.Lookup
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Linarith
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs

/-!
# SAT reduces to FEEDBACK VERTEX SET

The reduction replaces each edge of a vertex-cover instance by a triangle with a fresh vertex.
Deleting a cover leaves a disjoint union of stars. Conversely, charge each deleted fresh vertex
to an endpoint of its original edge to obtain a cover of no greater size.

The binary encoding and polynomial-time composition implement
`MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet.satDec_polyManyOneRed_feedbackVertexSet`.

Reference: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979),
FEEDBACK VERTEX SET.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet


open Classical in
/-- **FEEDBACK VERTEX SET as a decision problem.** The decision problem FEEDBACK VERTEX SET
accepts a bitstring $x$ exactly when $x$ decodes, under the canonical bitstring encoding of
instances, to an instance of FEEDBACK VERTEX SET that is well formed and feasible. Bitstrings
that do not decode to an instance are rejected. -/
noncomputable def feedbackVertexSetDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := FeedbackVertexSetInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackVertexSetFeasible i)
  | none => false

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

private def fresh (e : ℕ × ℕ) : ℕ := 2 * (e.2 * e.2 + e.1) + 1

private def triangle (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  [(2 * e.1, 2 * e.2), (2 * e.1, fresh e), (2 * e.2, fresh e)]

private def target (n k : ℕ) (es : List (ℕ × ℕ)) : FeedbackVertexSetInstance :=
  (2 * (n * n + n) + 1, es.flatMap triangle, k)

private theorem fresh_injective {e f : ℕ × ℕ} (he : e.1 < e.2) (hf : f.1 < f.2)
    (h : fresh e = fresh f) : e = f := by
  have hv : e.2 = f.2 := by
    unfold fresh at h
    rcases lt_trichotomy e.2 f.2 with hlt | hEq | hgt
    · have : e.2 + 1 ≤ f.2 := hlt
      have hs := Nat.mul_self_le_mul_self this
      nlinarith
    · exact hEq
    · have : f.2 + 1 ≤ e.2 := hgt
      have hs := Nat.mul_self_le_mul_self this
      nlinarith
  apply Prod.ext
  · unfold fresh at h
    rw [hv] at h
    omega
  · exact hv

private theorem triangle_bounds {n : ℕ} {e : ℕ × ℕ}
    (he : e.1 < e.2 ∧ e.2 < n) :
    2 * e.1 < 2 * e.2 ∧ 2 * e.2 < fresh e ∧ fresh e < 2 * (n * n + n) + 1 := by
  unfold fresh
  have : e.2 * e.2 < n * n := Nat.mul_self_lt_mul_self he.2
  have : e.2 ≤ e.2 * e.2 := by nlinarith
  omega

private theorem triangle_mem {e p : ℕ × ℕ} :
    p ∈ triangle e ↔
      p = (2 * e.1, 2 * e.2) ∨ p = (2 * e.1, fresh e) ∨ p = (2 * e.2, fresh e) := by
  simp [triangle]

private theorem target_wellFormed {n k : ℕ} {es : List (ℕ × ℕ)}
    (hd : es.Nodup) (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    WellFormed (target n k es) := by
  have bounds (p : ℕ × ℕ) (hp : p ∈ es.flatMap triangle) :
      p.1 < p.2 ∧ p.2 < 2 * (n * n + n) + 1 := by
    obtain ⟨e, hm, hp⟩ := List.mem_flatMap.mp hp
    have hb := triangle_bounds (he e hm)
    rcases triangle_mem.mp hp with rfl | rfl | rfl <;> dsimp <;> omega
  refine ⟨?_, fun p hp => ?_⟩
  · change (es.flatMap triangle).Nodup
    rw [List.nodup_flatMap]
    constructor
    · intro e hm
      have hb := triangle_bounds (he e hm)
      simp [triangle, Prod.ext_iff]
      omega
    · apply List.Pairwise.imp_of_mem _ hd
      intro e f hem hfm hef
      change (triangle e).Disjoint (triangle f)
      rw [List.disjoint_left]
      intro p hp hq
      have he' := (he e hem).1
      have hf' := (he f hfm).1
      rcases triangle_mem.mp hp with rfl | rfl | rfl <;>
        rcases triangle_mem.mp hq with hq | hq | hq <;>
        simp only [Prod.mk.injEq] at hq
      all_goals first
        | exact hef (Prod.ext (by omega) (by omega))
        | exact hef (fresh_injective he' hf' hq.2)
        | unfold fresh at hq; omega
  · have hb := bounds p hp
    refine ⟨hb.1.trans hb.2, hb.2, hb.1.ne, ?_⟩
    intro hr
    have := (bounds (p.2, p.1) hr).1
    omega

private theorem acyclic_of_leaf_edges {V : Type*} (G : SimpleGraph V)
    (h : ∀ ⦃u v⦄, G.Adj u v →
      (∀ a b, G.Adj u a → G.Adj u b → a = b) ∨
      (∀ a b, G.Adj v a → G.Adj v b → a = b)) : G.IsAcyclic := by
  classical
  intro u p hp
  have impossible {v : V} (q : G.Walk v v) (hq : q.IsCycle)
      (hv : ∀ a b, G.Adj v a → G.Adj v b → a = b) : False :=
    hq.snd_ne_penultimate (hv _ _ (q.adj_snd hq.not_nil)
      (q.adj_penultimate hq.not_nil).symm)
  rcases h (p.adj_snd hp.not_nil) with hu | hv
  · exact impossible p hp hu
  · exact impossible (p.rotate p.snd (p.getVert_mem_support 1))
      (hp.rotate (p.getVert_mem_support 1)) hv

private theorem adjacency_witness {n k : ℕ} {es : List (ℕ × ℕ)}
    {a b : Fin (target n k es).1} (h : (Graph (target n k es)).Adj a b) :
    ∃ e ∈ es, (a.val, b.val) ∈ triangle e ∨ (b.val, a.val) ∈ triangle e := by
  rcases h.2 with h | h
  · obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp h
    exact ⟨e, he, Or.inl hm⟩
  · obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp h
    exact ⟨e, he, Or.inr hm⟩

private theorem fresh_neighbors {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2) {e : ℕ × ℕ} (hem : e ∈ es) {b : ℕ}
    (h : ∃ f ∈ es, (fresh e, b) ∈ triangle f ∨ (b, fresh e) ∈ triangle f) :
    b = 2 * e.1 ∨ b = 2 * e.2 := by
  obtain ⟨f, hfm, hf⟩ := h
  rcases hf with hf | hf
  · rcases triangle_mem.mp hf with hh | hh | hh <;>
      have hh' := congrArg Prod.fst hh <;> dsimp at hh' <;> unfold fresh at hh' <;> omega
  · rcases triangle_mem.mp hf with hh | hh | hh
    · have hh' := congrArg Prod.snd hh
      dsimp at hh'
      unfold fresh at hh'
      omega
    · have heq := fresh_injective (he e hem) (he f hfm) (congrArg Prod.snd hh)
      rw [heq]
      exact Or.inl (congrArg Prod.fst hh)
    · have heq := fresh_injective (he e hem) (he f hfm) (congrArg Prod.snd hh)
      rw [heq]
      exact Or.inr (congrArg Prod.fst hh)

private theorem cover_gives_forest {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (S : Finset ℕ) (hs : S.card ≤ k)
    (hc : ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S) : FeedbackVertexSetFeasible (target n k es) := by
  classical
  let T := (S.image (2 * ·)).preimage (Fin.val : Fin (target n k es).1 → ℕ)
    Fin.val_injective.injOn
  refine ⟨T, ?_, ?_⟩
  · change T.card ≤ k
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hs)
  · let V := {v : Fin (target n k es).1 // v ∈ (↑Tᶜ : Set (Fin (target n k es).1))}
    have outside (v : V) {t : ℕ} (ht : v.val.val = 2 * t) : t ∉ S := by
      intro hm
      have hv : v.val ∉ T := Finset.mem_compl.mp v.property
      apply hv
      exact Finset.mem_preimage.mpr (Finset.mem_image.mpr ⟨t, hm, ht.symm⟩)
    have leaf (v : V) (e : ℕ × ℕ) (hem : e ∈ es) (hv : v.val.val = fresh e) :
        ∀ a b : V, ((Graph (target n k es)).induce (↑Tᶜ : Set _)).Adj v a →
          ((Graph (target n k es)).induce (↑Tᶜ : Set _)).Adj v b → a = b := by
      intro a b ha hb
      have neighbors (w : V) (hw : (Graph (target n k es)).Adj v.val w.val) :
          w.val.val = 2 * e.1 ∨ w.val.val = 2 * e.2 := by
        have hh := adjacency_witness hw
        rw [hv] at hh
        exact fresh_neighbors (fun e he' => (he e he').1) hem hh
      have ha' := neighbors a ha
      have hb' := neighbors b hb
      apply Subtype.ext
      apply Fin.ext
      rcases hc e hem with h1 | h2
      · have := ha'.resolve_left (fun h => outside a h h1)
        have := hb'.resolve_left (fun h => outside b h h1)
        omega
      · have := ha'.resolve_right (fun h => outside a h h2)
        have := hb'.resolve_right (fun h => outside b h h2)
        omega
    apply acyclic_of_leaf_edges
    intro a b hab
    obtain ⟨e, hem, hm⟩ := adjacency_witness hab
    have hcov := hc e hem
    rcases hm with hm | hm
    · rcases triangle_mem.mp hm with hh | hh | hh
      · rcases hcov with h1 | h2
        · exact False.elim (outside a (congrArg Prod.fst hh) h1)
        · exact False.elim (outside b (congrArg Prod.snd hh) h2)
      · exact Or.inr (leaf b e hem (congrArg Prod.snd hh))
      · exact Or.inr (leaf b e hem (congrArg Prod.snd hh))
    · rcases triangle_mem.mp hm with hh | hh | hh
      · rcases hcov with h1 | h2
        · exact False.elim (outside b (congrArg Prod.fst hh) h1)
        · exact False.elim (outside a (congrArg Prod.snd hh) h2)
      · exact Or.inl (leaf a e hem (congrArg Prod.snd hh))
      · exact Or.inl (leaf a e hem (congrArg Prod.snd hh))

open Classical in
private noncomputable def charge (es : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if h : ∃ e, e ∈ es ∧ fresh e = v then h.choose.1 else v / 2

private theorem charge_original (es : List (ℕ × ℕ)) (v : ℕ) :
    charge es (2 * v) = v := by
  have h : ¬ ∃ e, e ∈ es ∧ fresh e = 2 * v := by
    rintro ⟨e, _, hh⟩
    unfold fresh at hh
    omega
  simp [charge, h]

private theorem charge_fresh {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2) {e : ℕ × ℕ} (hem : e ∈ es) :
    charge es (fresh e) = e.1 := by
  classical
  have h : ∃ f, f ∈ es ∧ fresh f = fresh e := ⟨e, hem, rfl⟩
  rw [charge, dite_eq_left h]
  exact congrArg Prod.fst (fresh_injective (he _ h.choose_spec.1) (he e hem) h.choose_spec.2)

private theorem forest_gives_cover {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hf : FeedbackVertexSetFeasible (target n k es)) :
    ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S := by
  classical
  obtain ⟨T, hT, hforest⟩ := hf
  let S := T.image (fun v => charge es v.val)
  refine ⟨S, Finset.card_image_le.trans hT, ?_⟩
  intro e hem
  by_contra! hnone
  have hb := triangle_bounds (he e hem)
  let a : Fin (target n k es).1 := ⟨2 * e.1, hb.1.trans (hb.2.1.trans hb.2.2)⟩
  let b : Fin (target n k es).1 := ⟨2 * e.2, hb.2.1.trans hb.2.2⟩
  let c : Fin (target n k es).1 := ⟨fresh e, hb.2.2⟩
  have ha : a ∉ T := by
    intro hm
    apply hnone.1
    exact Finset.mem_image.mpr ⟨a, hm, charge_original es e.1⟩
  have hb' : b ∉ T := by
    intro hm
    apply hnone.2
    exact Finset.mem_image.mpr ⟨b, hm, charge_original es e.2⟩
  have hc : c ∉ T := by
    intro hm
    apply hnone.1
    exact Finset.mem_image.mpr ⟨c, hm,
      charge_fresh (fun e h => (he e h).1) hem⟩
  let a' : (↑Tᶜ : Set (Fin (target n k es).1)) := ⟨a, Finset.mem_compl.mpr ha⟩
  let b' : (↑Tᶜ : Set (Fin (target n k es).1)) := ⟨b, Finset.mem_compl.mpr hb'⟩
  let c' : (↑Tᶜ : Set (Fin (target n k es).1)) := ⟨c, Finset.mem_compl.mpr hc⟩
  have adj {u v : Fin (target n k es).1} (hne : u.val ≠ v.val)
      (hm : (u.val, v.val) ∈ triangle e) : (Graph (target n k es)).Adj u v :=
    ⟨fun h => hne (congrArg Fin.val h), Or.inl (List.mem_flatMap.mpr ⟨e, hem, hm⟩)⟩
  refine hforest.cliqueFree_three {a', b', c'} (SimpleGraph.is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩)
  · exact adj hb.1.ne (by simp [a', b', a, b, triangle])
  · exact adj (hb.1.trans hb.2.1).ne (by simp [a', c', a, c, triangle])
  · exact adj hb.2.1.ne (by simp [b', c', b, c, triangle])

-- Select the edges in the same order as the pair bits in the vertex-cover instance.
private def selectedPairs (n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  (((pairs n).zip bits).filter Prod.snd).map Prod.fst

private theorem selected_cover {n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) {s : Finset (Fin n)} {S : Finset ℕ}
    (hs : ∀ i : Fin n, i ∈ s ↔ i.val ∈ S) :
    (toGraph n bits).IsVertexCover (s : Set (Fin n)) ↔
      ∀ e ∈ selectedPairs n bits, e.1 ∈ S ∨ e.2 ∈ S := by
  have keys : (((pairs n).zip bits).map Prod.fst).Nodup := by
    rw [List.map_fst_zip hb.ge]
    exact pairs_nodup n
  have edge {i j : Fin n} (hij : i < j) :
      (toGraph n bits).Adj i j ↔ ((i.val, j.val), true) ∈ (pairs n).zip bits := by
    change i ≠ j ∧ (((pairs n).zip bits).lookup (min i.val j.val, max i.val j.val)).getD false =
      true ↔ _
    have hle : i.val ≤ j.val := hij.le
    simp only [and_iff_right hij.ne, min_eq_left hle, max_eq_right hle, Option.getD_eq_iff,
      Bool.false_eq_true, and_false, or_false]
    refine ⟨fun h => ?_, List.lookup_eq_some_of_mem_of_nodup keys⟩
    obtain ⟨l, r, hl, _⟩ := List.lookup_eq_some_iff.mp h
    exact List.mem_iff_append.mpr ⟨l, r, hl⟩
  rw [selectedPairs, List.forall_mem_map, List.forall_mem_filter]
  constructor
  · rintro h ⟨⟨i, j⟩, b⟩ hm (ht : b = true)
    subst b
    obtain ⟨hij, hjn⟩ := mem_pairs.mp (List.of_mem_zip hm).1
    have hadj : (toGraph n bits).Adj ⟨i, hij.trans hjn⟩ ⟨j, hjn⟩ := (edge hij).mpr hm
    exact (h hadj).imp (hs _).mp (hs _).mp
  · intro h i j hadj
    rcases lt_or_gt_of_ne hadj.1 with hij | hji
    · exact (h _ ((edge hij).mp hadj) rfl).imp (hs i).mpr (hs j).mpr
    · exact (h _ ((edge hji).mp hadj.symm) rfl).symm.imp (hs i).mpr (hs j).mpr

private theorem target_acceptance {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    feedbackVertexSetDec (bitEncode (target n k (selectedPairs n bits))) =
      vertexCoverDec (encodeKG k n bits) := by
  classical
  have sub : (selectedPairs n bits).Sublist (pairs n) := by
    have zip : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip hb.ge
    conv_rhs => rw [← zip]
    exact List.filter_sublist.map _
  have ordered (e : ℕ × ℕ) (hm : e ∈ selectedPairs n bits) : e.1 < e.2 ∧ e.2 < n :=
    mem_pairs.mp (sub.subset hm)
  have wf := target_wellFormed (k := k) ((pairs_nodup n).sublist sub) ordered
  apply Bool.eq_iff_iff.mpr
  simp only [feedbackVertexSetDec, bitDecode_bitEncode, decide_eq_true_eq, and_iff_right wf,
    vertexCoverDec, kgDec_encodeKG_eq_true, hb, true_and]
  constructor
  · intro h
    obtain ⟨S, hsize, hcover⟩ := forest_gives_cover ordered h
    let s := S.preimage (Fin.val : Fin n → ℕ) Fin.val_injective.injOn
    have small : s.card ≤ k := by
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hsize
    obtain ⟨t, hst, _, htk⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ s) small (by simpa using hk)
    refine ⟨t, htk, ?_⟩
    have hsc : (toGraph n bits).IsVertexCover (s : Set (Fin n)) :=
      (selected_cover hb (fun _ => Finset.mem_preimage)).mpr hcover
    intro a b hab
    exact (hsc hab).imp (@hst _) (@hst _)
  · rintro ⟨s, hsize, hcover⟩
    apply cover_gives_forest ordered (s.image Fin.val)
    · exact Finset.card_image_le.trans hsize.le
    · apply (selected_cover hb (fun i => by simp [Fin.val_inj])).mp hcover

-- Keep the vertex count in unary so the list of pairs is polynomial in the input length.
private def project (p : ℕ × List Bool × List Bool) : List Bool :=
  let k := p.1
  let n := p.2.1.length
  let bits := p.2.2
  if bits.length = (pairs n).length then
    if n < k then [] else bitEncode (target n k (selectedPairs n bits))
  else []

open Cslib.Complexity.PolynomialEncoding.StreamScan in
private theorem poly_project : PolyRaw project := by
  have enc : PolyRaw (fun i : FeedbackVertexSetInstance => bitEncode i) := by
    refine ⟨bitEncode, ?_, fun _ => rfl⟩
    convert polyScan (fun _ b => ((), delimit [b])) (fun _ => []) () using 1
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => rw [PolyRaw.encode_cons, PolyRaw.encode_bool, scan, ih]
  have hp : PolyRaw (fun p : ℕ × List Bool × List Bool => pairs p.2.1.length) := by
    have rev (n : ℕ) : (List.range n).reverse = (List.range n).map (fun i => n - 1 - i) := by
      rw [List.range_eq_range', List.reverse_range', Nat.zero_add, ← List.range_eq_range']
    unfold pairs
    simp_rw [rev]
    fun_prop
  have hz : PolyRaw (fun p : ℕ × List Bool × List Bool => (pairs p.2.1.length).zip p.2.2) :=
    PolyRaw.comp (PolyRaw.pair hp PolyRaw.snd_snd) PolyRaw.zip
  unfold project target selectedPairs triangle fresh
  dsimp only
  fun_prop

-- The preceding reduction always supplies both unary headers, even for a no-instance.
private def reduce (x : List Bool) : List Bool :=
  let k := x.idxOf false
  let r := x.drop (k + 1)
  let n := r.idxOf false
  project (k, r.take n, r.drop (n + 1))

private theorem poly_reduce : IsPolyTime reduce := by
  apply PolyRaw.isPolyTime
  have := poly_project
  unfold reduce
  fun_prop

private theorem reduce_encoded (k n : ℕ) (bits : List Bool) :
    vertexCoverDec (encodeKG k n bits) = feedbackVertexSetDec (reduce (encodeKG k n bits)) := by
  have h : reduce (encodeKG k n bits) = project (k, List.replicate n true, bits) := by
    simp [reduce, encodeKG, List.idxOf_append_of_notMem, List.mem_replicate, List.drop_append]
  simp only [h, project, List.length_replicate]
  by_cases hb : bits.length = (pairs n).length
  · rw [ite_eq_left hb]
    by_cases hk : n < k
    · rw [ite_eq_left hk]
      change vertexCoverDec (encodeKG k n bits) = false
      rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      rintro ⟨_, s, hs, _⟩
      have := Finset.card_le_univ s
      simp only [Fintype.card_fin, hs] at this
      omega
    · rw [ite_eq_right hk]
      exact (target_acceptance hb (by omega)).symm
  · rw [ite_eq_right hb]
    change vertexCoverDec (encodeKG k n bits) = false
    rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
    exact fun h => hb h.1

/-- **SAT reduces to FEEDBACK VERTEX SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), FEEDBACK VERTEX SET. -/
public theorem satDec_polyManyOneRed_feedbackVertexSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetDec
    := by
  refine ⟨reduce ∘ isToVc ∘ flipKG ∘ reduceClique,
    isPolyTime_reduceClique.comp (isPolyTime_flipKG.comp (isPolyTime_isToVc.comp poly_reduce)),
    fun x => ?_⟩
  simp only [Function.comp_apply, satDec_eq_cliqueDec_reduceClique,
    cliqueDec_eq_indSetDec_flipKG, indSetDec_eq_vertexCoverDec_isToVc]
  unfold isToVc
  split
  · split <;> exact reduce_encoded _ _ _
  · exact reduce_encoded 1 0 []

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
