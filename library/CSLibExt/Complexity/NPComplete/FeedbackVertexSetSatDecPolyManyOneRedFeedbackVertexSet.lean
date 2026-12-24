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
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.PairEncodingConverter
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Linarith
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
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

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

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

private theorem no_triangle {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  let p : G.Walk a c := .cons hab (.cons hbc .nil)
  let q : G.Walk a c := .cons hca.symm .nil
  have hp : p.IsPath := by simp [p, SimpleGraph.Walk.isPath_def, hab.ne, hbc.ne, hca.ne']
  have hq : q.IsPath := by simp [q, SimpleGraph.Walk.isPath_def, hca.ne']
  have he := congrArg (fun r : G.Path a c => r.val.length)
    ((h.subsingleton_path a c).elim ⟨p, hp⟩ ⟨q, hq⟩)
  simp [p, q] at he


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
  apply no_triangle hforest (a := a') (b := b') (c := c')
  · exact adj hb.1.ne (by simp [a', b', a, b, triangle])
  · exact adj hb.2.1.ne (by simp [b', c', b, c, triangle])
  · exact (adj (hb.1.trans hb.2.1).ne (by simp [a', c', a, c, triangle])).symm


private def emitTriangle (p : List Bool) : List Bool :=
  let a := decodeNat (firstFrame p)
  let b := decodeNat (afterFrame p)
  bitEncode (triangle (a, b))

private theorem poly_emitTriangle : IsPolyTime emitTriangle := by
  have double {f : List Bool → List Bool} (hf : IsPolyTime f) :=
    polyEncodeMul (polyConst (encodeNat 2)) hf
  have ha := double polyFirstFrame
  have hb := double polyAfterFrame
  have hf := polyEncodeAdd
    (double (polyEncodeAdd (polyEncodeMul polyAfterFrame polyAfterFrame) polyFirstFrame))
    (polyConst (encodeNat 1))
  have edge {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :=
    (polyPack hf hg).comp polyDelimit
  convert polyAppend (edge ha hb) (polyAppend (edge ha hf) (edge hb hf)) using 2 with p
  have pair (a b : ℕ) : bitEncode (a, b) = delimit (encodeNat a) ++ encodeNat b := rfl
  have nil : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
  simp [emitTriangle, triangle, fresh, bitEncode_cons, pair, nil]

private theorem emitTriangle_length (p : List Bool) :
    (emitTriangle p).length ≤ 14 * p.length + 90 := by
  let a := decodeNat (firstFrame p)
  let b := decodeNat (afterFrame p)
  have ha : a.size ≤ (firstFrame p).length + 1 := by
    simpa [a, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] using
      Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame p)
  have hb : b.size ≤ (afterFrame p).length + 1 := by
    simpa [b, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] using
      Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame p)
  have h₂ : (2 : ℕ).size = 2 := rfl
  have h₁ : (1 : ℕ).size = 1 := rfl
  have mulSize (u v : ℕ) : (u * v).size ≤ u.size + v.size := by
    apply Nat.size_le.mpr
    rw [pow_add]
    nlinarith [Nat.lt_size_self u, Nat.lt_size_self v]
  have addSize (u v : ℕ) : (u + v).size ≤ u.size + v.size := by
    apply Nat.size_le.mpr
    rw [pow_add]
    nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt (Nat.lt_size_self u))
      (Nat.succ_le_of_lt (Nat.lt_size_self v))]
  have hda := mulSize 2 a
  have hdb := mulSize 2 b
  have hbb := mulSize b b
  have hs := addSize (b * b) a
  have hd := mulSize 2 (b * b + a)
  have hf := addSize (2 * (b * b + a)) 1
  have hl := length_frames p
  have code (e : ℕ × ℕ) : (bitEncode e).length = 2 * e.1.size + e.2.size + 1 :=
    BinaryNatEncoding.bitEncode_pair_nat_length e
  change (bitEncode (triangle (a, b))).length ≤ _
  simp only [triangle, bitEncode_cons, List.length_append,
    length_delimit, code]
  change _ + (_ + (_ + 0)) ≤ _
  dsimp only [fresh] at *
  omega

-- Three nested frames pay for the linear expansion of each edge payload.
private def loopState (remaining output : List Bool) : List Bool :=
  delimit (delimit (delimit remaining)) ++ output

private def triangleStep (s : List Bool) : List Bool :=
  let r := firstFrame (firstFrame (firstFrame s))
  loopState (afterFrame r)
    (afterFrame s ++ if r.isEmpty then [] else emitTriangle (firstFrame r))

private theorem poly_triangleStep : IsPolyTime triangleStep := by
  have hr := (polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame
  exact polyPack (((hr.comp polyAfterFrame).comp polyDelimit).comp polyDelimit)
    (polyAppend polyAfterFrame (polyIte (hr.comp polyIsEmpty) (polyConst [])
      ((hr.comp polyFirstFrame).comp poly_emitTriangle)))

private theorem triangleStep_length (s : List Bool) :
    (triangleStep s).length ≤ s.length + 100 := by
  have hs := length_frames s
  have h₁ := length_frames (firstFrame s)
  have h₂ := length_frames (firstFrame (firstFrame s))
  have h₃ := length_frames (firstFrame (firstFrame (firstFrame s)))
  have he := emitTriangle_length (firstFrame (firstFrame (firstFrame (firstFrame s))))
  unfold triangleStep loopState
  dsimp only
  split <;> simp only [List.length_append, length_delimit, List.length_nil] <;> omega

private def triangleMap (x : List Bool) : List Bool :=
  let s := loopState x []
  afterFrame (triangleStep^[(bitEncode s).length + 1] s)

private theorem poly_triangleMap : IsPolyTime triangleMap := by
  have init : IsPolyTime (fun x => loopState x []) :=
    polyPack (polyDelimit.comp polyDelimit) (polyConst [])
  have iter := poly_triangleStep.iterate 300 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := triangleStep_length s
    omega)
  exact (init.comp iter).comp polyAfterFrame

private theorem triangleMap_correct (es : List (ℕ × ℕ)) :
    triangleMap (bitEncode es) = bitEncode (es.flatMap triangle) := by
  have nil : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
  have inner (r : List Bool) : firstFrame (delimit r) = r := by
    simpa using firstFrame_delimit r []
  have step (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (out : List Bool) :
      triangleStep (loopState (bitEncode (e :: es)) out) =
        loopState (bitEncode es) (out ++ bitEncode (triangle e)) := by
    rcases e with ⟨a, b⟩
    have enc : bitEncode (a, b) = delimit (encodeNat a) ++ encodeNat b := rfl
    simp [triangleStep, loopState, inner, bitEncode_cons,
      emitTriangle, enc, List.isEmpty_iff, SSVerify.delimit_ne_nil]
  have run : ∀ t (ps : List (ℕ × ℕ)) (out : List Bool), ps.length ≤ t →
      triangleStep^[t] (loopState (bitEncode ps) out) =
        loopState [] (out ++ bitEncode (ps.flatMap triangle)) := by
    intro t
    induction t with
    | zero =>
      intro ps out hp
      obtain rfl : ps = [] := List.length_eq_zero_iff.mp (by omega)
      simp [loopState, nil]
    | succ t ih =>
      intro ps out hp
      cases ps with
      | nil =>
        have fix : triangleStep (loopState [] out) = loopState [] out := by
          simp [triangleStep, loopState, inner]
        simpa only [List.flatMap_nil, nil, List.append_nil] using
          Function.iterate_fixed fix (t + 1)
      | cons e ps =>
        rw [Function.iterate_succ_apply, step, ih ps _ (by simp at hp; omega)]
        congr 1
        rw [List.flatMap_cons, List.append_assoc]
        congr 1
        simp [triangle, bitEncode_cons, List.append_assoc, nil]
  have hl : es.length ≤ (bitEncode es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [bitEncode_cons, List.length_cons, List.length_append,
        length_delimit]
      omega
  unfold triangleMap
  dsimp only
  rw [run _ es _ (by
    simp only [loopState, length_bitEncode_bits, List.length_append, length_delimit]
    omega)]
  simp [loopState]


-- The selected-pair representation also exposes the cover characterization.
private theorem selected_pairs (n : ℕ) (bits : List Bool) :
    edgesOfBits n bits = (((pairs n).zip bits).filter Prod.snd).map Prod.fst := by
  rw [edgesOfBits, Cslib.Complexity.DensestKSubgraph.Internal.markedEdges,
    ← List.filterMap_eq_filter, List.map_filterMap]
  congr 1
  funext p
  rcases p with ⟨p, _ | _⟩ <;> rfl

private theorem selected_cover {n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) {s : Finset (Fin n)} {S : Finset ℕ}
    (hs : ∀ i : Fin n, i ∈ s ↔ i.val ∈ S) :
    (toGraph n bits).IsVertexCover (s : Set (Fin n)) ↔
      ∀ e ∈ edgesOfBits n bits, e.1 ∈ S ∨ e.2 ∈ S := by
  rw [isVertexCover_toGraph_iff hb hs, selected_pairs, List.forall_mem_map,
    List.forall_mem_filter, List.forall_mem_iff_getElem]
  simp only [List.length_zip, hb, min_self, List.getElem_zip]
  exact forall_congr' fun q => forall_congr' fun hq => by
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show q < bits.length by omega), Option.getD_some]

private theorem target_acceptance {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    feedbackVertexSetDec (bitEncode (target n k (edgesOfBits n bits))) =
      vertexCoverDec (encodeKG k n bits) := by
  classical
  have sub : (edgesOfBits n bits).Sublist (pairs n) := by
    rw [selected_pairs]
    have zip : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip hb.ge
    conv_rhs => rw [← zip]
    exact List.filter_sublist.map _
  have ordered (e : ℕ × ℕ) (hm : e ∈ edgesOfBits n bits) : e.1 < e.2 ∧ e.2 < n :=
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

private def project (s : List Bool) : List Bool :=
  let n := decodeNat (firstFrame s)
  let es := firstFrame (afterFrame s)
  let k := firstFrame (afterFrame (afterFrame s))
  if s.isEmpty then [] else if decide (n < decodeNat k) then [] else
    delimit (encodeNat (2 * (n * n + n) + 1)) ++ (delimit (triangleMap es) ++ k)

private theorem poly_project : IsPolyTime project := by
  have hn := polyFirstFrame
  have hk := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hN := polyEncodeAdd
    (polyEncodeMul (polyConst (encodeNat 2)) (polyEncodeAdd (polyEncodeMul hn hn) hn))
    (polyConst (encodeNat 1))
  have hp := polyPack hN
    (polyPack ((polyAfterFrame.comp polyFirstFrame).comp poly_triangleMap) hk)
  convert polyIte polyIsEmpty (polyConst [])
    (polyIte (polyNatLt hn hk) (polyConst []) hp) using 2 with s
  simp [project]

private def reduce : List Bool → List Bool := project ∘ cliqueToDensest

private theorem reduce_encoded (k n : ℕ) (bits : List Bool) :
    vertexCoverDec (encodeKG k n bits) = feedbackVertexSetDec (reduce (encodeKG k n bits)) := by
  unfold reduce cliqueToDensest
  simp only [Function.comp_apply, decodeKG_encodeKG]
  by_cases hb : bits.length = (pairs n).length
  · rw [ite_eq_left hb]
    have code : bitEncode (n, edgesOfBits n bits, k, k.choose 2) =
        delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
          (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := rfl
    rw [code]
    have nonempty : (delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
        (delimit (encodeNat k) ++ encodeNat (k.choose 2)))).isEmpty = false := by
      simp [List.isEmpty_iff, SSVerify.delimit_ne_nil]
    simp only [project, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
      nonempty, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    by_cases hk : n < k
    · rw [ite_eq_left hk]
      change vertexCoverDec (encodeKG k n bits) = false
      rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      rintro ⟨_, s, hs, _⟩
      have := Finset.card_le_univ s
      simp only [Fintype.card_fin, hs] at this
      omega
    · rw [ite_eq_right hk, triangleMap_correct]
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
    isPolyTime_reduceClique.comp (isPolyTime_flipKG.comp (isPolyTime_isToVc.comp
      (Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp
        poly_project))),
    fun x => ?_⟩
  simp only [Function.comp_apply, satDec_eq_cliqueDec_reduceClique,
    cliqueDec_eq_indSetDec_flipKG, indSetDec_eq_vertexCoverDec_isToVc]
  unfold isToVc
  split
  · split <;> exact reduce_encoded _ _ _
  · exact reduce_encoded 1 0 []

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
