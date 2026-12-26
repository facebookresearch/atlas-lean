/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Clique

import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
public import CSLibExt.Complexity.NPComplete.IndependentSetDefs

/-!
# Reduction to triangle-free independent set

`indSetDec_polyManyOneRed_triangleFreeIndependentSet` gives a polynomial-time reduction from
INDEPENDENT SET to its triangle-free restriction. Replacing each edge by a three-edge path
increases the independent-set threshold by the number of original edges. The proof establishes
well-formedness, both cardinality bounds, and correctness on every input bitstring, including
malformed encodings and thresholds outside the permitted range.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range) that contains no
triangle, and `0 < K ≤ |V|`. -/
def WellFormed (i : TriangleFreeIndependentSetInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    (Graph i).CliqueFree 3 ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- INDEPENDENT SET on triangle-free graphs as a decision problem over bitstrings. -/
noncomputable def triangleFreeIndependentSetDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TriangleFreeIndependentSetInstance) x with
  | some i => decide (WellFormed i ∧ TriangleFreeIndependentSetFeasible i)
  | none => false

private def paths : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | a, (u, v) :: es => (u, a) :: (a, a + 1) :: (v, a + 1) :: paths (a + 2) es

private def independent (es : List (ℕ × ℕ)) (s : Finset ℕ) : Prop :=
  ∀ e ∈ es, ¬ (e.1 ∈ s ∧ e.2 ∈ s)

private theorem independent_mono {es : List (ℕ × ℕ)} {s t : Finset ℕ}
    (h : independent es s) (ht : t ⊆ s) : independent es t := by
  intro e he hmem
  exact h e he ⟨ht hmem.1, ht hmem.2⟩

private theorem contract (es : List (ℕ × ℕ)) (a : ℕ)
    (hb : ∀ e ∈ es, e.1 < a ∧ e.2 < a)
    (s : Finset ℕ) (hs : ∀ v ∈ s, v < a + 2 * es.length)
    (hi : independent (paths a es) s) :
    ∃ t : Finset ℕ, t ⊆ s ∧ (∀ v ∈ t, v < a) ∧ independent es t ∧
      s.card ≤ t.card + es.length := by
  induction es generalizing a s with
  | nil => exact ⟨s, Finset.Subset.refl _, by simpa using hs,
      by simp [independent], by simp⟩
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have huv := hb (u, v) (by simp)
    obtain ⟨t, hts, ht, hit, hc⟩ := ih (a + 2)
      (fun e he => by have := hb e (by simp [he]); omega) s
      (fun w hw => by have := hs w hw; simp only [List.length_cons] at this; omega)
      (fun e he => hi e (by simp [paths, he]))
    have hlocal : independent [(u, a), (a, a + 1), (v, a + 1)] t := by
      intro e he
      exact fun h => hi e (by simpa [paths] using List.mem_append_left (paths (a + 2) es) he)
        ⟨hts h.1, hts h.2⟩
    have hua : ¬ (u ∈ t ∧ a ∈ t) := hlocal (u, a) (by simp)
    have hab : ¬ (a ∈ t ∧ a + 1 ∈ t) := hlocal (a, a + 1) (by simp)
    have hvb : ¬ (v ∈ t ∧ a + 1 ∈ t) := hlocal (v, a + 1) (by simp)
    have finish (r : Finset ℕ) (hrt : r ⊆ t) (ha : a ∉ r) (hb : a + 1 ∉ r)
        (he : ¬ (u ∈ r ∧ v ∈ r)) (hcard : t.card ≤ r.card + 1) :
        ∃ r : Finset ℕ, r ⊆ s ∧ (∀ w ∈ r, w < a) ∧
          independent ((u, v) :: es) r ∧ s.card ≤ r.card + ((u, v) :: es).length := by
      refine ⟨r, hrt.trans hts, ?_, ?_, ?_⟩
      · intro w hw
        have := ht w (hrt hw)
        have hwa : w ≠ a := fun h => ha (h ▸ hw)
        have hwb : w ≠ a + 1 := fun h => hb (h ▸ hw)
        omega
      · intro e he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact he
        · exact independent_mono hit hrt e he'
      · simp only [List.length_cons]; omega
    by_cases ha : a ∈ t
    · apply finish (t.erase a) (Finset.erase_subset _ _) (by simp)
        (fun h => hab ⟨ha, (Finset.mem_erase.mp h).2⟩)
      · rintro ⟨hu, _⟩
        exact hua ⟨(Finset.mem_erase.mp hu).2, ha⟩
      · have := Finset.card_erase_add_one ha; omega
    by_cases hb : a + 1 ∈ t
    · apply finish (t.erase (a + 1)) (Finset.erase_subset _ _)
        (fun h => ha (Finset.mem_erase.mp h).2) (by simp)
      · rintro ⟨_, hv⟩
        exact hvb ⟨(Finset.mem_erase.mp hv).2, hb⟩
      · have := Finset.card_erase_add_one hb; omega
    by_cases huv' : u ∈ t ∧ v ∈ t
    · apply finish (t.erase u) (Finset.erase_subset _ _)
        (fun h => ha (Finset.mem_erase.mp h).2)
        (fun h => hb (Finset.mem_erase.mp h).2)
      · simp
      · have := Finset.card_erase_add_one huv'.1; omega
    · exact finish t (Finset.Subset.refl _) ha hb huv' (by omega)

private theorem expand (es : List (ℕ × ℕ)) (a : ℕ)
    (hb : ∀ e ∈ es, e.1 < a ∧ e.2 < a)
    (s : Finset ℕ) (hs : ∀ v ∈ s, v < a) (hi : independent es s) :
    ∃ t : Finset ℕ, (∀ v ∈ t, v < a + 2 * es.length) ∧
      (∀ v < a, v ∈ t ↔ v ∈ s) ∧ independent (paths a es) t ∧
      t.card = s.card + es.length := by
  induction es generalizing a s with
  | nil => exact ⟨s, by simpa using hs, by simp, by simp [independent, paths], by simp⟩
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have he := hb (u, v) (by simp)
    have hn : ¬ (u ∈ s ∧ v ∈ s) := hi (u, v) (by simp)
    let w := if u ∈ s then a + 1 else a
    have hw : a ≤ w ∧ w ≤ a + 1 := by dsimp [w]; split <;> omega
    have hws : w ∉ s := fun h => by have := hs w h; omega
    have hbound : ∀ z ∈ insert w s, z < a + 2 := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · omega
      · have := hs z hz; omega
    have hold : ∀ z < a, z ∈ insert w s ↔ z ∈ s := by
      intro z hz
      simp only [Finset.mem_insert]
      have : z ≠ w := by omega
      simp [this]
    have hkeep : independent es (insert w s) := by
      intro e he' ⟨h₁, h₂⟩
      have he'' := hb e (by simp [he'])
      exact hi e (by simp [he']) ⟨(hold e.1 he''.1).mp h₁, (hold e.2 he''.2).mp h₂⟩
    obtain ⟨t, ht, ho, hit, hc⟩ := ih (a + 2)
      (fun e he' => by have := hb e (by simp [he']); omega)
      (insert w s) hbound hkeep
    have hlocal : independent [(u, a), (a, a + 1), (v, a + 1)] t := by
      have hs₁ : a ∉ s := fun h => (hs a h).false
      have hs₂ : a + 1 ∉ s := fun h => by have := hs (a + 1) h; omega
      have hu := ho u (by omega)
      have hv := ho v (by omega)
      have ha := ho a (by omega)
      have hb' := ho (a + 1) (by omega)
      simp only [Finset.mem_insert] at hu hv ha hb'
      intro e he'
      rcases List.mem_cons.mp he' with rfl | he'
      · dsimp only
        rw [hu, ha]
        dsimp [w]
        split <;> simp_all; omega
      rcases List.mem_cons.mp he' with rfl | he'
      · dsimp only
        rw [ha, hb']
        dsimp [w]
        split <;> simp_all
      · have heq : e = (v, a + 1) := by simpa using he'
        subst e
        dsimp only
        rw [hv, hb']
        dsimp [w]
        split <;> simp_all; omega
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · intro z hz
      have := ht z hz
      simp only [List.length_cons]; omega
    · intro z hz
      exact (ho z (by omega)).trans (hold z hz)
    · intro e he'
      have hsplit : e ∈ [(u, a), (a, a + 1), (v, a + 1)] ∨ e ∈ paths (a + 2) es := by
        simpa [paths, or_assoc] using he'
      exact hsplit.elim (hlocal e) (hit e)
    · rw [hc, Finset.card_insert_of_notMem hws, List.length_cons]
      omega

private theorem paths_bounds {n a : ℕ} (hna : n ≤ a) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {x y : ℕ} (h : (x, y) ∈ paths a es) :
    (x < n ∨ a ≤ x) ∧ a ≤ y ∧ x < y ∧ y < a + 2 * es.length := by
  induction es generalizing a with
  | nil => simp [paths] at h
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have he := hb (u, v) (by simp)
    simp only [paths, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · have := ih (by omega : n ≤ a + 2) (fun e he => hb e (by simp [he])) h
      simp only [List.length_cons]; omega

private theorem paths_nodup {n a : ℕ} (hna : n ≤ a) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : (paths a es).Nodup := by
  induction es generalizing a with
  | nil => simp [paths]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have he := hb (u, v) (by simp)
    have ht : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => hb e (by simp [he])
    have hn (x y : ℕ) (hy : y < a + 2) : (x, y) ∉ paths (a + 2) es := by
      intro h
      have := paths_bounds (by omega : n ≤ a + 2) es ht h
      omega
    simp [paths, hn u a (by omega), hn a (a + 1) (by omega),
      hn v (a + 1) (by omega), ih (by omega : n ≤ a + 2) ht, show a ≠ v by omega]

private theorem paths_no_triangle {n a : ℕ} (hna : n ≤ a) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (x y z : ℕ) (hxy : (x, y) ∈ paths a es) (hxz : (x, z) ∈ paths a es)
    (hyz : (y, z) ∈ paths a es) : False := by
  induction es generalizing a with
  | nil => simp [paths] at hxy
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have he := hb (u, v) (by simp)
    have ht : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 :=
      fun e he => hb e (by simp [he])
    have bb {i j : ℕ} (h : (i, j) ∈ paths (a + 2) es) :
        (i < n ∨ a + 2 ≤ i) ∧ a + 2 ≤ j ∧ i < j := by
      have := paths_bounds (by omega : n ≤ a + 2) es
        (fun e he => ⟨(ht e he).1, (ht e he).2.1⟩) h
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    have xy := paths_bounds hna ((u, v) :: es)
      (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩) hxy
    have xz := paths_bounds hna ((u, v) :: es)
      (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩) hxz
    have yz := paths_bounds hna ((u, v) :: es)
      (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩) hyz
    simp only [paths, List.mem_cons, Prod.mk.injEq] at hxy hxz hyz
    rcases hxy with hxy | hxy | hxy | hxy <;>
      rcases hxz with hxz | hxz | hxz | hxz <;>
      rcases hyz with hyz | hyz | hyz | hyz
    all_goals first
      | omega
      | exact ih (by omega : n ≤ a + 2) ht hxy hxz hyz
      | have := bb hxy; omega
      | have := bb hxz; omega
      | have := bb hyz; omega

private theorem feasible_nat (i : TriangleFreeIndependentSetInstance)
    (hne : ∀ e ∈ i.2.1, e.1 ≠ e.2) :
    TriangleFreeIndependentSetFeasible i ↔
      ∃ s : Finset ℕ, (∀ v ∈ s, v < i.1) ∧ i.2.2 ≤ s.card ∧ independent i.2.1 s := by
  classical
  constructor
  · rintro ⟨s, hc, hi⟩
    refine ⟨s.image Fin.val, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
      exact w.isLt
    · rwa [Finset.card_image_of_injective _ Fin.val_injective]
    · intro e he ⟨hu, hv⟩
      obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hu
      obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp hv
      have huv : u ≠ v := fun h => hne e he (heu.symm.trans ((congrArg Fin.val h).trans hev))
      rw [SimpleGraph.isIndepSet_iff] at hi
      apply hi hu hv huv
      exact ⟨huv, Or.inl (by simpa [heu, hev] using he)⟩
  · rintro ⟨s, hs, hc, hi⟩
    let f : {v // v ∈ s} ↪ Fin i.1 :=
      ⟨fun v => ⟨v.val, hs v.val v.property⟩,
        fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩
    refine ⟨s.attach.map f, by simpa using hc, ?_⟩
    rw [SimpleGraph.isIndepSet_iff]
    intro u hu v hv huv hadj
    obtain ⟨u', _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', _, rfl⟩ := Finset.mem_map.mp hv
    rcases hadj.2 with h | h
    · exact hi (u'.val, v'.val) h ⟨u'.property, v'.property⟩
    · exact hi (v'.val, u'.val) h ⟨v'.property, u'.property⟩

private theorem paths_cliqueFree {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (k : ℕ) :
    (Graph (n + 2 * es.length, paths n es, k)).CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  have bound {x y : ℕ} (h : (x, y) ∈ paths n es) : x < y :=
    (paths_bounds (le_refl n) es (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩) h).2.2.1
  have symm_edge {u v : Fin (n + 2 * es.length)}
      (h : (Graph (n + 2 * es.length, paths n es, k)).Adj u v) :
      (u.val, v.val) ∈ paths n es ∨ (v.val, u.val) ∈ paths n es := h.2
  rcases symm_edge huv with huv | huv <;>
    rcases symm_edge huw with huw | huw <;>
    rcases symm_edge hvw with hvw | hvw
  · exact paths_no_triangle le_rfl es hb _ _ _ huv huw hvw
  · exact paths_no_triangle le_rfl es hb _ _ _ huw huv hvw
  · have := bound huv; have := bound huw; have := bound hvw; omega
  · exact paths_no_triangle le_rfl es hb _ _ _ huw hvw huv
  · exact paths_no_triangle le_rfl es hb _ _ _ huv hvw huw
  · have := bound huv; have := bound huw; have := bound hvw; omega
  · exact paths_no_triangle le_rfl es hb _ _ _ hvw huv huw
  · exact paths_no_triangle le_rfl es hb _ _ _ hvw huw huv

private theorem paths_wellFormed {n k : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hk : 0 < k) (hkn : k ≤ n) :
    WellFormed (n + 2 * es.length, paths n es, k + es.length) := by
  have hh : ∀ e ∈ es, e.1 < n ∧ e.2 < n :=
    fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  refine ⟨⟨paths_nodup le_rfl es hh, ?_⟩, paths_cliqueFree hb _, by dsimp; omega, by dsimp; omega⟩
  intro e he
  obtain ⟨x, y⟩ := e
  have h := paths_bounds le_rfl es hh he
  refine ⟨h.2.2.1.trans h.2.2.2, h.2.2.2, h.2.2.1.ne, ?_⟩
  intro hr
  have hr := paths_bounds le_rfl es hh hr
  omega

private theorem paths_feasible {n k : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    TriangleFreeIndependentSetFeasible (n, es, k) ↔
      TriangleFreeIndependentSetFeasible (n + 2 * es.length, paths n es, k + es.length) := by
  rw [feasible_nat _ (fun e he => (hb e he).2.2), feasible_nat _]
  · constructor
    · rintro ⟨s, hs, hc, hi⟩
      obtain ⟨t, ht, _, hit, hct⟩ := expand es n
        (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩) s hs hi
      exact ⟨t, ht, by dsimp at hc ⊢; omega, hit⟩
    · rintro ⟨s, hs, hc, hi⟩
      obtain ⟨t, _, ht, hit, hct⟩ := contract es n
        (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩) s hs hi
      exact ⟨t, ht, by dsimp at hc ⊢; omega, hit⟩
  · rintro ⟨x, y⟩ he
    exact (paths_bounds le_rfl es
      (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩) he).2.2.1.ne

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open Computability (encodeNat decodeNat)

private theorem polyIdentity : IsPolyTime (id : List Bool → List Bool) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyDiscard {p q : List Bool → List Bool} (hp : IsPolyTime p)
    (hq : IsPolyTime q) : IsPolyTime (fun x => (q x).drop (p x).length) := by
  let consume (s : List Bool) : List Bool :=
    if (firstFrame s).isEmpty then s
    else delimit (firstFrame s).tail ++ (afterFrame s).tail
  have consume_run (p q : List Bool) (t : ℕ) (ht : p.length ≤ t) :
      afterFrame (consume^[t] (delimit p ++ q)) = q.drop p.length := by
    induction p generalizing q t with
    | nil =>
      have h : consume (delimit [] ++ q) = delimit [] ++ q := by simp [consume]
      rw [Function.iterate_fixed h]
      simp
    | cons b p ih =>
      cases t with
      | zero => simp at ht
      | succ t =>
        rw [Function.iterate_succ_apply]
        have h : consume (delimit (b :: p) ++ q) = delimit p ++ q.tail := by simp [consume]
        rw [h, ih _ _ (by simpa using ht), List.drop_tail, List.length_cons]
  have polyConsume : IsPolyTime consume :=
    polyIte (polyFirstFrame.comp polyIsEmpty) polyIdentity
      (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have it := polyConsume.iterate 3 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    dsimp [consume]
    split
    · omega
    · simp only [List.length_append, length_delimit, List.length_tail]; omega
  have h := ((polyPack hp hq).comp it).comp polyAfterFrame
  convert h using 1
  funext x
  exact (consume_run (p x) (q x) _ (by
    simp only [length_bitEncode_bits, List.length_append, length_delimit]; omega)).symm

private def bump (p : List Bool) : List Bool := encodeNat (decodeNat p + 1)

private theorem polyBump : IsPolyTime bump := by
  change IsPolyTime (fun s => encodeNat (decodeNat s + 1))
  have h := polyEncodeAdd polyIdentity (polyConst (encodeNat 1))
  simpa only [id_eq, Computability.decode_encodeNat] using h

private theorem size_next (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  apply Nat.size_le.mpr
  have hn := Nat.size_le.mp (le_refl n.size)
  have hp : 0 < 2 ^ n.size := pow_pos (by decide) _
  rw [pow_succ]
  omega

private theorem bump_bound (p : List Bool) : (bump p).length ≤ p.length + 2 := by
  have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat] at h
  rw [bump, BinaryNatEncoding.length_encodeNat]
  exact (size_next _).trans (Nat.succ_le_succ h)

private def edgeFrame (u v : List Bool) : List Bool := delimit (delimit u ++ v)

private def gadgetBits (p a : List Bool) : List Bool :=
  edgeFrame (firstFrame p) a ++
    (edgeFrame a (bump a) ++ edgeFrame (afterFrame p) (bump a))

private theorem gadgetBits_bound (p a : List Bool) :
    (gadgetBits p a).length ≤ 8 * p.length + 12 * a.length + 20 := by
  have := length_frames p
  have := bump_bound a
  simp only [gadgetBits, edgeFrame, List.length_append, length_delimit]
  omega

private theorem polyGadget {p a : List Bool → List Bool} (hp : IsPolyTime p)
    (ha : IsPolyTime a) : IsPolyTime (fun s => gadgetBits (p s) (a s)) := by
  exact polyAppend ((polyPack (hp.comp polyFirstFrame) ha).comp polyDelimit)
    (polyAppend ((polyPack ha (ha.comp polyBump)).comp polyDelimit)
      ((polyPack (hp.comp polyAfterFrame) (ha.comp polyBump)).comp polyDelimit))

private def registers (es a k reserve out : List Bool) : List Bool :=
  delimit es ++ (delimit a ++ (delimit k ++ (delimit reserve ++ out)))

private theorem polyRegisters {es a k reserve out : List Bool → List Bool}
    (hes : IsPolyTime es) (ha : IsPolyTime a) (hk : IsPolyTime k)
    (hr : IsPolyTime reserve) (ho : IsPolyTime out) :
    IsPolyTime (fun s => registers (es s) (a s) (k s) (reserve s) (out s)) :=
  polyPack hes (polyPack ha (polyPack hk (polyPack hr ho)))

private def advance (s : List Bool) : List Bool :=
  let es := firstFrame s
  let a := firstFrame (afterFrame s)
  let k := firstFrame (afterFrame (afterFrame s))
  let reserve := firstFrame (afterFrame (afterFrame (afterFrame s)))
  let out := afterFrame (afterFrame (afterFrame (afterFrame s)))
  let chunk := gadgetBits (firstFrame es) a
  if es.isEmpty then s else if decide (chunk.length ≤ reserve.length) then
    registers (afterFrame es) (bump (bump a)) (bump k)
      (reserve.drop chunk.length) (out ++ chunk)
  else s

private theorem advance_bound (s : List Bool) : (advance s).length ≤ s.length + 16 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  have := length_frames (afterFrame (afterFrame (afterFrame s)))
  have := length_afterFrame_le (firstFrame s)
  have := bump_bound (firstFrame (afterFrame s))
  have := bump_bound (bump (firstFrame (afterFrame s)))
  have := bump_bound (firstFrame (afterFrame (afterFrame s)))
  simp only [advance, decide_eq_true_eq]
  split
  · omega
  split
  · simp only [registers, List.length_append, length_delimit, List.length_drop]; omega
  · omega

private def finish (s : List Bool) : List Bool :=
  let counters := afterFrame s
  let threshold := afterFrame counters
  delimit (firstFrame counters) ++
    (delimit (afterFrame (afterFrame threshold)) ++ firstFrame threshold)

private theorem polyFinish : IsPolyTime finish :=
  polyPack (polyAfterFrame.comp polyFirstFrame)
    (polyPack (((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame))

private def transform (x : List Bool) : List Bool :=
  let start := registers (firstFrame (afterFrame x)) (firstFrame x)
    (firstFrame (afterFrame (afterFrame x)))
    (List.replicate (256 * (x.length + 1) ^ 2) false) []
  finish (advance^[(bitEncode start).length + 1] start)

private theorem bump_encode (n : ℕ) : bump (encodeNat n) = encodeNat (n + 1) := by
  simp [bump]

private theorem bump_canonical_bound (n : ℕ) :
    (bump (encodeNat n)).length ≤ (encodeNat n).length + 1 := by
  rw [bump_encode, BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat]
  exact size_next n

private def emitted : List (List Bool) → ℕ → List Bool
  | [], _ => []
  | p :: ps, a => gadgetBits p (encodeNat a) ++ emitted ps (a + 2)

private theorem advance_run (ps : List (List Bool)) (a k : ℕ) (r o : List Bool)
    (t M : ℕ) (ht : ps.length ≤ t) (hr : ps.length * (32 * (M + 1)) ≤ r.length)
    (hm : 4 * (ps.map delimit).flatten.length + (encodeNat a).length +
      (encodeNat k).length ≤ M) :
    finish (advance^[t] (registers (ps.map delimit).flatten (encodeNat a) (encodeNat k) r o)) =
      delimit (encodeNat (a + 2 * ps.length)) ++
        (delimit (o ++ emitted ps a) ++ encodeNat (k + ps.length)) := by
  induction ps generalizing a k r o t with
  | nil =>
    have fixed : advance (registers [] (encodeNat a) (encodeNat k) r o) =
        registers [] (encodeNat a) (encodeNat k) r o := by simp [advance, registers]
    simp only [List.map_nil, List.flatten_nil, Function.iterate_fixed fixed]
    simp [finish, registers, emitted]
  | cons p ps ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      let c := gadgetBits p (encodeNat a)
      have hc : c.length ≤ 32 * (M + 1) := by
        dsimp [c]
        have := gadgetBits_bound p (encodeNat a)
        simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit] at hm
        omega
      have hstep : advance (registers (delimit p ++ (ps.map delimit).flatten)
          (encodeNat a) (encodeNat k) r o) =
          registers (ps.map delimit).flatten (encodeNat (a + 2)) (encodeNat (k + 1))
            (r.drop c.length) (o ++ c) := by
        have hne : (delimit p ++ (ps.map delimit).flatten).isEmpty = false := by
          cases p <;> rfl
        have hle : c.length ≤ r.length := by
          rw [List.length_cons, Nat.succ_mul] at hr
          omega
        simp only [advance, registers, firstFrame_delimit, afterFrame_delimit,
          hne, Bool.false_eq_true, ite_false, bump_encode,
          show a + 1 + 1 = a + 2 by omega, decide_eq_true hle, ite_true, c]
      have ha₁ := bump_canonical_bound a
      have ha₂ := bump_canonical_bound (a + 1)
      have hk := bump_canonical_bound k
      rw [bump_encode] at ha₁ ha₂ hk
      have hm' : 4 * (ps.map delimit).flatten.length + (encodeNat (a + 2)).length +
          (encodeNat (k + 1)).length ≤ M := by
        simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit] at hm
        rw [show a + 1 + 1 = a + 2 by omega] at ha₂
        omega
      have hr' : ps.length * (32 * (M + 1)) ≤ (r.drop c.length).length := by
        simp only [List.length_drop]
        rw [List.length_cons, Nat.succ_mul] at hr
        omega
      rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons, hstep,
        ih (a + 2) (k + 1) _ _ t (by simpa using ht) hr' hm']
      simp only [List.length_cons, emitted, List.append_assoc, c]
      congr 2 <;> congr 1 <;> omega

private theorem emitted_edges (es : List (ℕ × ℕ)) (a : ℕ) :
    emitted (es.map bitEncode) a = bitEncode (paths a es) := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    rw [List.map_cons, emitted, ih]
    change gadgetBits (delimit (encodeNat u) ++ encodeNat v) (encodeNat a) ++
      bitEncode (paths (a + 2) es) = _
    simp only [gadgetBits, firstFrame_delimit, afterFrame_delimit, bump_encode,
      edgeFrame, paths, List.append_assoc]
    rfl

private theorem transform_encoded (n k j : ℕ) (es : List (ℕ × ℕ)) :
    transform (bitEncode (n, es, k, j)) =
      bitEncode (n + 2 * es.length, paths n es, k + es.length) := by
  let x := bitEncode (n, es, k, j)
  let start := registers (firstFrame (afterFrame x)) (firstFrame x)
    (firstFrame (afterFrame (afterFrame x)))
    (List.replicate (256 * (x.length + 1) ^ 2) false) []
  have hstate : start = registers (bitEncode es) (encodeNat n) (encodeNat k)
      (List.replicate (256 * (x.length + 1) ^ 2) false) [] := by
    change registers (firstFrame (afterFrame x)) (firstFrame x)
      (firstFrame (afterFrame (afterFrame x))) _ [] = _
    have hx : x = delimit (encodeNat n) ++
        (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat j)) := rfl
    simp only [hx, firstFrame_delimit, afterFrame_delimit]
  have hlen : (bitEncode es).length ≤ x.length := by
    change (bitEncode es).length ≤ (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat j))).length
    simp only [List.length_append, length_delimit]; omega
  have hcount : es.length ≤ (bitEncode es).length := by
    change es.length ≤ ((es.map bitEncode).map delimit).flatten.length
    have h := length_le_length_flatten_delimit (es.map bitEncode)
    simpa only [List.length_map] using h
  have hm : 4 * (bitEncode es).length + (encodeNat n).length + (encodeNat k).length ≤
      4 * x.length := by
    change _ ≤ 4 * (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat j))).length
    simp only [List.length_append, length_delimit]; omega
  have run := advance_run (es.map bitEncode) n k
    (List.replicate (256 * (x.length + 1) ^ 2) false) []
    ((bitEncode start).length + 1) (4 * x.length)
    (by rw [hstate]; simp only [length_bitEncode_bits, registers, List.length_append,
      length_delimit, List.length_map]; omega)
    (by simp only [List.length_map, List.length_replicate]
        nlinarith [Nat.mul_le_mul_right (32 * (4 * x.length + 1)) (hcount.trans hlen)])
    (by exact hm)
  have henc : ((es.map bitEncode).map delimit).flatten = bitEncode es := rfl
  rw [henc, ← hstate, emitted_edges, List.length_map, List.nil_append] at run
  exact run

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

private theorem edges_bounds (n : ℕ) (bits : List Bool) :
    ∀ e ∈ edgesOfBits n bits, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  intro e he
  obtain ⟨⟨p, b⟩, hp, he⟩ := List.mem_filterMap.mp he
  cases b with
  | false => contradiction
  | true =>
    have h : p = e := Option.some.inj he
    subst p
    have hlt := mem_pairs.mp (List.of_mem_zip hp).1
    exact ⟨hlt.1.trans hlt.2, hlt.2, hlt.1.ne⟩

private theorem selected_pair {n : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) (u v : ℕ) :
    (u, v) ∈ edgesOfBits n bits ↔ u < v ∧ v < n ∧ adjBits n bits u v = true := by
  have keys : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip hl.symm.le
  have lookup (p : ℕ × ℕ) (b : Bool) (h : (p, b) ∈ (pairs n).zip bits) :
      adjBits n bits p.1 p.2 = b := by
    have hp := mem_pairs.mp (List.of_mem_zip h).1
    simp only [adjBits, min_eq_left hp.1.le, max_eq_right hp.1.le,
      KGVerify.lookup_of_mem (by rw [keys]; exact pairs_nodup n) h, Option.getD_some]
  constructor
  · intro h
    obtain ⟨⟨p, b⟩, hp, he⟩ := List.mem_filterMap.mp h
    cases b with
    | false => contradiction
    | true =>
      have he : p = (u, v) := Option.some.inj he
      subst p
      have hlt := mem_pairs.mp (List.of_mem_zip hp).1
      exact ⟨hlt.1, hlt.2, lookup _ _ hp⟩
  · rintro ⟨huv, hv, ht⟩
    have hm : (u, v) ∈ ((pairs n).zip bits).map Prod.fst := by
      rw [keys]
      exact mem_pairs.mpr ⟨huv, hv⟩
    obtain ⟨⟨p, b⟩, hp, he⟩ := List.mem_map.mp hm
    dsimp only at he
    subst p
    have hb : b = true := (lookup _ _ hp).symm.trans ht
    exact List.mem_filterMap.mpr ⟨((u, v), b), hp, by simp [hb]⟩

private theorem decoded_graph {n : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) (k : ℕ) :
    Graph (n, edgesOfBits n bits, k) = toGraph n bits := by
  ext u v
  change (u ≠ v ∧ ((u.val, v.val) ∈ edgesOfBits n bits ∨
    (v.val, u.val) ∈ edgesOfBits n bits)) ↔ u ≠ v ∧ adjBits n bits u v = true
  rw [selected_pair hl, selected_pair hl]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h.2.2⟩
    · exact ⟨hne, by rw [adjBits_comm]; exact h.2.2⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hlt
    · exact Or.inl ⟨hlt, v.isLt, h⟩
    · exact Or.inr ⟨hlt, u.isLt, by rwa [adjBits_comm]⟩

private theorem source_feasible {n k : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔
      TriangleFreeIndependentSetFeasible (n, edgesOfBits n bits, k) := by
  classical
  unfold TriangleFreeIndependentSetFeasible
  rw [decoded_graph hl]
  constructor
  · rintro ⟨s, hi, hc⟩
    exact ⟨s, hc.ge, hi⟩
  · rintro ⟨s, hc, hi⟩
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hc
    refine ⟨t, ⟨?_, ht⟩⟩
    rw [SimpleGraph.isIndepSet_iff] at hi ⊢
    exact hi.mono (by exact_mod_cast hts)

private theorem yes_instance : triangleFreeIndependentSetDec (bitEncode (1, ([] :
    List (ℕ × ℕ)), 1)) = true := by
  classical
  rw [triangleFreeIndependentSetDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · refine ⟨⟨by simp, by simp⟩, ?_, by decide, by decide⟩
    intro s hs
    obtain ⟨u, v, _, huv, _, _, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    simp [Graph, edgeGraph, SimpleGraph.fromRel_adj] at huv
  · refine ⟨{0}, by simp, ?_⟩
    rw [SimpleGraph.isIndepSet_iff]
    simp

private def reduction (x : List Bool) : List Bool :=
  let d := cliqueToDensest x
  if d.isEmpty then [] else
    if (firstFrame (afterFrame (afterFrame d))).isEmpty then
      bitEncode (1, ([] : List (ℕ × ℕ)), 1)
    else if decide (decodeNat (firstFrame d) <
      decodeNat (firstFrame (afterFrame (afterFrame d)))) then [] else transform d

private theorem polyReduction : IsPolyTime reduction := by
  have polyAdvance : IsPolyTime advance := by
    have vertex := polyAfterFrame.comp polyFirstFrame
    have threshold := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
    have reserve := ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
    have output := ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
    have chunk := polyGadget (polyFirstFrame.comp polyFirstFrame) vertex
    refine polyIte (polyFirstFrame.comp polyIsEmpty) polyIdentity
      (polyIte ((polyPair reserve chunk).comp polyLengthLe) ?_ polyIdentity)
    exact polyRegisters (polyFirstFrame.comp polyAfterFrame)
      ((vertex.comp polyBump).comp polyBump) (threshold.comp polyBump)
      (polyDiscard chunk reserve) (polyAppend output chunk)
  have polyTransform : IsPolyTime transform := by
    have reserve : IsPolyTime (fun x : List Bool =>
        List.replicate (256 * (x.length + 1) ^ 2) false) := by
      convert polySize (Polynomial.C 256 * (Polynomial.X + 1) ^ 2) using 1
      simp
    have start := polyRegisters (polyAfterFrame.comp polyFirstFrame) polyFirstFrame
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame) reserve (polyConst [])
    refine (start.comp (polyAdvance.iterate 48 ?_)).comp polyFinish
    intro s
    simp only [length_bitEncode_bits]
    have := advance_bound s
    omega
  have hd := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have hk := ((hd.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  exact polyIte (hd.comp polyIsEmpty) (polyConst [])
    (polyIte (hk.comp polyIsEmpty) (polyConst _)
      (polyIte (polyNatLt (hd.comp polyFirstFrame) hk) (polyConst [])
        (hd.comp polyTransform)))

private theorem reduction_valid (n k : ℕ) (bits : List Bool)
    (hl : bits.length = (pairs n).length) :
    reduction (encodeKG k n bits) = if k = 0 then bitEncode (1, ([] : List (ℕ × ℕ)), 1)
      else if n < k then [] else
        bitEncode (n + 2 * (edgesOfBits n bits).length,
          paths n (edgesOfBits n bits), k + (edgesOfBits n bits).length) := by
  have hne : (bitEncode (n, edgesOfBits n bits, k, k.choose 2)).isEmpty = false := by
    change (delimit (encodeNat n) ++ bitEncode (edgesOfBits n bits, k, k.choose 2)).isEmpty = false
    cases encodeNat n <;> rfl
  have fields : firstFrame (bitEncode (n, edgesOfBits n bits, k, k.choose 2)) = encodeNat n ∧
      firstFrame (afterFrame (afterFrame (bitEncode (n, edgesOfBits n bits, k, k.choose 2)))) =
        encodeNat k := by
    change firstFrame (delimit (encodeNat n) ++ _) = _ ∧
      firstFrame (afterFrame (afterFrame (delimit (encodeNat n) ++
        (delimit (bitEncode (edgesOfBits n bits)) ++
          (delimit (encodeNat k) ++ encodeNat (k.choose 2)))))) = _
    simp
  simp only [reduction, cliqueToDensest, decodeKG_encodeKG, hl, ite_true, hne,
    Bool.false_eq_true, ite_false, fields.1, fields.2, Computability.decode_encodeNat,
    decide_eq_true_eq, transform_encoded]
  have hz : (encodeNat k).isEmpty = true ↔ k = 0 := by
    rw [List.isEmpty_iff, ← decodeNat_eq_zero_iff, Computability.decode_encodeNat]
  simp only [hz]

private theorem reduction_correct (x : List Bool) :
    indSetDec x = triangleFreeIndependentSetDec (reduction x) := by
  have reject (h : cliqueToDensest x = []) :
      triangleFreeIndependentSetDec (reduction x) = false := by
    simp only [reduction, h, List.isEmpty_nil, ↓reduceIte]
    rfl
  cases hx : decodeKG x with
  | none => rw [reject (by simp [cliqueToDensest, hx]), indSetDec,
      kgDec_of_decodeKG_eq_none hx]
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    by_cases hl : bits.length = (pairs n).length
    · have he := decodeKG_eq_some_iff.mp hx
      subst x
      rw [reduction_valid n k bits hl]
      apply Bool.eq_iff_iff.mpr
      rw [indSetDec, kgDec_encodeKG_eq_true, and_iff_right hl]
      split
      · rename_i hk
        subst k
        rw [yes_instance]
        constructor
        · intro _; rfl
        · intro _
          refine ⟨∅, ?_, rfl⟩
          rw [SimpleGraph.isIndepSet_iff]
          simp
      · rename_i hk
        split
        · rename_i hkn
          change (∃ s, (toGraph n bits).IsNIndepSet k s) ↔ false = true
          simp only [Bool.false_eq_true, iff_false]
          rintro ⟨s, _, hs⟩
          have h := Finset.card_le_univ s
          simp only [Fintype.card_fin] at h
          omega
        · rename_i hkn
          simp only [triangleFreeIndependentSetDec, bitDecode_bitEncode, decide_eq_true_eq]
          rw [and_iff_right (paths_wellFormed (edges_bounds n bits)
            (Nat.pos_of_ne_zero hk) (by omega)), ← paths_feasible (edges_bounds n bits)]
          exact source_feasible hl
    · rw [reject (by simp only [cliqueToDensest, hx, hl, ite_false])]
      have he := decodeKG_eq_some_iff.mp hx
      subst x
      rw [indSetDec, Bool.eq_false_iff, ne_eq, kgDec_encodeKG_eq_true]
      exact fun h => hl h.1

/-- **INDEPENDENT SET reduces to INDEPENDENT SET on triangle-free graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT20]; Poljak (1974). -/
public theorem indSetDec_polyManyOneRed_triangleFreeIndependentSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.indSetDec triangleFreeIndependentSetDec :=
  ⟨reduction, polyReduction, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet
