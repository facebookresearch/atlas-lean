/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphGrundyNumberingDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.KernelSatDecPolyManyOneRedKernel
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to GRAPH GRUNDY NUMBERING

This module proves a polynomial-time many-one reduction on the bitstring encodings, including
malformed inputs.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT56] GRAPH GRUNDY NUMBERING;
J. van Leeuwen, "Having a Grundy-numbering is NP-complete", Report No. 207, Computer Science
Department, Pennsylvania State University (1976);
A. S. Fraenkel, "Planar kernel and Grundy with d ≤ 3, d_out ≤ 2, d_in ≤ 2 are NP-complete",
Discrete Applied Mathematics 3 (1981), 257-262, doi:10.1016/0166-218X(81)90003-2.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyPair polyScan)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

private abbrev Arc := ℕ × ℕ
private abbrev Bits := List Bool

-- Labels 0 and 1 are followed by the two blocks of proxy vertices and then the old vertices.

private def offset (m : ℕ) : ℕ := 2 + m + m

private def arcBlock (m j : ℕ) (e : Arc) : List Arc :=
  [(offset m + e.1, 2 + m + j), (2 + m + j, 2 + j), (2 + m + j, 1),
    (2 + j, offset m + e.2)]

private def arcs (es : List Arc) : List Arc :=
  (1, 0) :: (List.finRange es.length).flatMap fun (j : Fin es.length) =>
    arcBlock es.length j.val es[j.val]

private def target (i : Kernel.KernelInstance) : GraphGrundyNumberingInstance :=
  (offset i.2.length + i.1, arcs i.2)

private theorem mem_arcs {es : List Arc} {x y : ℕ} :
    (x, y) ∈ arcs es ↔ (x = 1 ∧ y = 0) ∨
      (∃ j : Fin es.length, x = offset es.length + es[j.val].1 ∧ y = 2 + es.length + j.val) ∨
      (∃ j : Fin es.length, x = 2 + es.length + j.val ∧ (y = 2 + j.val ∨ y = 1)) ∨
      (∃ j : Fin es.length, x = 2 + j.val ∧ y = offset es.length + es[j.val].2) := by
  simp only [arcs, List.mem_cons, Prod.mk.injEq, List.mem_flatMap, List.mem_finRange,
    true_and, arcBlock, List.not_mem_nil, or_false]
  grind

private theorem target_wellFormed {i : Kernel.KernelInstance} (h : Kernel.WellFormed i) :
    WellFormed (target i) := by
  constructor
  · simp only [target, arcs, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, arcBlock, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro ⟨j, hj⟩
      simp only [offset] at hj
      omega
    · rw [List.Nodup, List.pairwise_flatMap]
      refine ⟨?_, ?_⟩
      · intro j _
        have := j.isLt
        simp [arcBlock, offset]
        omega
      · apply (List.nodup_finRange _).imp
        intro j k hjk a ha b hb hab
        subst b
        have hj := j.isLt
        have hk := k.isLt
        have hne : j.val ≠ k.val := fun he => hjk (Fin.ext he)
        obtain ⟨x, y⟩ := a
        simp only [arcBlock, offset, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at ha hb
        rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> omega
  · rintro ⟨x, y⟩ hm
    change (x, y) ∈ arcs i.2 at hm
    change x < offset i.2.length + i.1 ∧ y < offset i.2.length + i.1 ∧ x ≠ y
    rcases mem_arcs.mp hm with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ |
      ⟨j, rfl, rfl | rfl⟩ | ⟨j, rfl, rfl⟩ <;> simp only [offset]
    · omega
    all_goals have hj := j.isLt
    all_goals have he := h.2 _ (List.getElem_mem (l := i.2) hj)
    all_goals omega

private theorem out_sink (es : List Arc) (y : ℕ) : (0, y) ∉ arcs es := by
  rw [mem_arcs]
  rintro (⟨h, _⟩ | ⟨j, h, _⟩ | ⟨j, h, _⟩ | ⟨j, h, _⟩) <;>
    (try unfold offset at h) <;> omega

private theorem out_one {es : List Arc} {y : ℕ} : (1, y) ∈ arcs es ↔ y = 0 := by
  rw [mem_arcs]
  constructor
  · rintro (⟨-, h⟩ | ⟨j, h, _⟩ | ⟨j, h, _⟩ | ⟨j, h, _⟩) <;>
      (try unfold offset at h) <;> omega
  · exact fun h => .inl ⟨rfl, h⟩

private theorem out_left {es : List Arc} (j : Fin es.length) {y : ℕ} :
    (2 + j.val, y) ∈ arcs es ↔ y = offset es.length + es[j.val].2 := by
  rw [mem_arcs]
  have hj := j.isLt
  constructor
  · rintro (⟨h, _⟩ | ⟨k, h, _⟩ | ⟨k, h, _⟩ | ⟨k, h, rfl⟩) <;> try unfold offset at h
    · omega
    · omega
    · omega
    · cases Fin.ext (show j.val = k.val by omega)
      rfl
  · exact fun h => .inr (.inr (.inr ⟨j, rfl, h⟩))

private theorem out_right {es : List Arc} (j : Fin es.length) {y : ℕ} :
    (2 + es.length + j.val, y) ∈ arcs es ↔ y = 2 + j.val ∨ y = 1 := by
  rw [mem_arcs]
  have hj := j.isLt
  constructor
  · rintro (⟨h, _⟩ | ⟨k, h, _⟩ | ⟨k, h, hy⟩ | ⟨k, h, _⟩) <;> try unfold offset at h
    · omega
    · omega
    · rwa [show k.val = j.val by omega] at hy
    · have := k.isLt
      omega
  · exact fun h => .inr (.inr (.inl ⟨j, rfl, h⟩))

private theorem out_old {es : List Arc} {x y : ℕ} :
    (offset es.length + x, y) ∈ arcs es ↔
      ∃ j : Fin es.length, es[j.val].1 = x ∧ y = 2 + es.length + j := by
  rw [mem_arcs]
  constructor
  · rintro (⟨h, _⟩ | ⟨j, h, rfl⟩ | ⟨j, h, _⟩ | ⟨j, h, _⟩) <;> unfold offset at h
    · omega
    · exact ⟨j, by omega, rfl⟩
    · have := j.isLt
      omega
    · have := j.isLt
      omega
  · rintro ⟨j, hj, rfl⟩
    exact .inr (.inl ⟨j, by rw [hj], rfl⟩)

private def Out (es : List Arc) (f : ℕ → ℕ) (x : ℕ) : Set ℕ :=
  {c | ∃ y, (x, y) ∈ es ∧ f y = c}

private def Mex (s : Set ℕ) (m : ℕ) : Prop := m ∉ s ∧ ∀ c < m, c ∈ s

private theorem mex_iff_least {s : Set ℕ} {m : ℕ} : Mex s m ↔ IsLeast sᶜ m := by
  classical
  change (m ∉ s ∧ _) ↔ (m ∉ s ∧ ∀ c, c ∉ s → m ≤ c)
  refine and_congr_right fun _ => ?_
  constructor
  · intro h c hc
    exact Nat.le_of_not_gt (fun hlt => hc (h c hlt))
  · intro h c hc
    by_contra hn
    exact (Nat.not_le_of_gt hc) (h c hn)

private theorem mex_zero {s : Set ℕ} {m : ℕ} (h : Mex s m) : m = 0 ↔ 0 ∉ s := by
  refine ⟨fun he => he ▸ h.1, fun hz => Nat.eq_zero_of_not_pos fun hp => hz (h.2 0 hp)⟩

open Classical in
private theorem mex_bool {s : Set ℕ} (h : 1 ∉ s) :
    Mex s (if 0 ∈ s then 1 else 0) := by
  classical
  split_ifs with hz
  · exact ⟨h, fun c hc => (show c = 0 by omega).symm ▸ hz⟩
  · exact ⟨hz, fun _ hc => (Nat.not_lt_zero _ hc).elim⟩

private theorem feasible_iff_mex {i : GraphGrundyNumberingInstance} (h : WellFormed i) :
    GraphGrundyNumberingFeasible i ↔ ∃ f : ℕ → ℕ, ∀ x, Mex (Out i.2 f x) (f x) := by
  classical
  have agree (f : ℕ → ℕ) (x : Fin i.1) :
      Out i.2 f x.val = (fun y : Fin i.1 => f y.val) '' {y | (Graph i).Adj x y} := by
    ext c
    constructor
    · rintro ⟨y, hy, hc⟩
      exact ⟨⟨y, (h.2 _ hy).2.1⟩, hy, hc⟩
    · rintro ⟨y, hy, hc⟩
      exact ⟨y.val, hy, hc⟩
  constructor
  · rintro ⟨f, hf⟩
    let g (x : ℕ) := if hx : x < i.1 then f ⟨x, hx⟩ else 0
    refine ⟨g, fun x => ?_⟩
    by_cases hx : x < i.1
    · have he : (fun y : Fin i.1 => g y.val) = f := by
        funext y
        simp [g, y.isLt]
      rw [agree g ⟨x, hx⟩, he]
      simpa only [g, dite_eq_left hx] using mex_iff_least.mpr (hf ⟨x, hx⟩)
    · rw [show g x = 0 by simp [g, hx]]
      exact ⟨fun ⟨_, hy, _⟩ => hx (h.2 _ hy).1,
        fun _ hc => (Nat.not_lt_zero _ hc).elim⟩
  · rintro ⟨f, hf⟩
    exact ⟨fun x => f x.val, fun x => mex_iff_least.mp (agree f x ▸ hf x.val)⟩

private def KernelEq (es : List Arc) (S : ℕ → Prop) : Prop :=
  ∀ x, S x ↔ ¬ ∃ y, (x, y) ∈ es ∧ S y

private theorem kernel_iff_eq {i : Kernel.KernelInstance} (h : Kernel.WellFormed i) :
    Kernel.KernelFeasible i ↔ ∃ S : ℕ → Prop, KernelEq i.2 S := by
  classical
  constructor
  · rintro ⟨K, hind, habs⟩
    let S (x : ℕ) := ∀ hx : x < i.1, (⟨x, hx⟩ : Fin i.1) ∈ K
    refine ⟨S, fun x => ⟨?_, ?_⟩⟩
    · rintro hx ⟨y, ha, hy⟩
      exact hind _ (hx (h.2 _ ha).1) _ (hy (h.2 _ ha).2.1) ha
    · intro hx hxlt
      by_contra hnot
      obtain ⟨y, hy, ha⟩ := habs _ hnot
      exact hx ⟨y.val, ha, fun _ => hy⟩
  · rintro ⟨S, hS⟩
    refine ⟨Finset.univ.filter (fun x : Fin i.1 => S x.val), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun x hx y hy ha => (hS x.val).mp hx ⟨y.val, ha, hy⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      obtain ⟨y, ha, hy⟩ : ∃ y, (x.val, y) ∈ i.2 ∧ S y := by
        by_contra hn
        exact hx ((hS x.val).mpr hn)
      exact ⟨⟨y, (h.2 _ ha).2.1⟩, hy, ha⟩

private theorem out_old_zero {es : List Arc} {f : ℕ → ℕ} {S : ℕ → Prop}
    (h : ∀ j : Fin es.length, f (2 + es.length + j.val) = 0 ↔ S es[j.val].2) (x : ℕ) :
    0 ∈ Out (arcs es) f (offset es.length + x) ↔ ∃ y, (x, y) ∈ es ∧ S y := by
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨j, hj, rfl⟩ := out_old.mp hy
    exact ⟨_, hj ▸ List.getElem_mem j.isLt, (h j).mp hz⟩
  · rintro ⟨y, hy, hs⟩
    obtain ⟨j, hj, hxy⟩ := List.mem_iff_getElem.mp hy
    refine ⟨2 + es.length + j, out_old.mpr ⟨⟨j, hj⟩, congrArg Prod.fst hxy, rfl⟩, ?_⟩
    exact (h ⟨j, hj⟩).mpr (congrArg Prod.snd hxy ▸ hs)

private theorem numbering_to_kernel {es : List Arc} {f : ℕ → ℕ}
    (hf : ∀ x, Mex (Out (arcs es) f x) (f x)) :
    KernelEq es (fun x => f (offset es.length + x) = 0) := by
  have hz (x) := mex_zero (hf x)
  have hsink : f 0 = 0 := (hz 0).mpr fun ⟨y, hy, _⟩ => out_sink es y hy
  have hone : f 1 ≠ 0 := fun he => (hz 1).mp he ⟨0, out_one.mpr rfl, hsink⟩
  have hleft (j : Fin es.length) :
      f (2 + j.val) = 0 ↔ f (offset es.length + es[j.val].2) ≠ 0 := by
    rw [hz]
    simp [Out, out_left j, eq_comm]
  have hright (j : Fin es.length) :
      f (2 + es.length + j.val) = 0 ↔ f (offset es.length + es[j.val].2) = 0 := by
    rw [hz]
    simp only [Out, Set.mem_ofPred_eq, out_right j]
    rw [show (∃ y, (y = 2 + j.val ∨ y = 1) ∧ f y = 0) ↔ f (2 + j.val) = 0 by
      simp [or_and_right, exists_or, hone]]
    simp [hleft j]
  intro x
  change f (offset es.length + x) = 0 ↔ ¬ ∃ y, (x, y) ∈ es ∧ f (offset es.length + y) = 0
  rw [hz (offset es.length + x),
    out_old_zero (S := fun y => f (offset es.length + y) = 0) hright]

private noncomputable def numbering (es : List Arc) (S : ℕ → Prop) (x : ℕ) : ℕ :=
  open Classical in
  if x < 2 then x
  else if x < 2 + es.length then
    if S (es[x - 2]?.getD (0, 0)).2 then 1 else 0
  else if x < offset es.length then
    if S (es[x - (2 + es.length)]?.getD (0, 0)).2 then 0 else 2
  else if S (x - offset es.length) then 0 else 1

private theorem kernel_to_numbering {es : List Arc} {S : ℕ → Prop} (hS : KernelEq es S) :
    ∀ x, Mex (Out (arcs es) (numbering es S) x) (numbering es S x) := by
  classical
  let f := numbering es S
  change ∀ x, Mex (Out (arcs es) f x) (f x)
  have hzero : f 0 = 0 := by simp [f, numbering]
  have hone : f 1 = 1 := by simp [f, numbering]
  have hleft (j : Fin es.length) : f (2 + j.val) = if S es[j.val].2 then 1 else 0 := by
    have := j.isLt
    simp [f, numbering, show ¬2 + j.val < 2 by omega, show 2 + j.val < 2 + es.length by omega,
      j.isLt]
  have hright (j : Fin es.length) :
      f (2 + es.length + j.val) = if S es[j.val].2 then 0 else 2 := by
    have := j.isLt
    simp [f, numbering, offset, show ¬2 + es.length + j.val < 2 by omega,
      show ¬2 + es.length + j.val < 2 + es.length by omega,
      show 2 + es.length + j.val < 2 + es.length + es.length by omega,
      j.isLt]
  have hold (x : ℕ) : f (offset es.length + x) = if S x then 0 else 1 := by
    simp [f, numbering, offset, show ¬2 + es.length + es.length + x < 2 by omega,
      show ¬2 + es.length + es.length + x < 2 + es.length by omega]
  intro x
  rcases show x = 0 ∨ x = 1 ∨ (∃ j : Fin es.length, x = 2 + j.val) ∨
      (∃ j : Fin es.length, x = 2 + es.length + j.val) ∨ ∃ v, x = offset es.length + v by
    by_cases h₀ : x < 2
    · omega
    by_cases h₁ : x < 2 + es.length
    · exact .inr (.inr (.inl ⟨⟨x - 2, by omega⟩, by dsimp; omega⟩))
    by_cases h₂ : x < offset es.length
    · exact .inr (.inr (.inr (.inl ⟨⟨x - (2 + es.length), by unfold offset at h₂; omega⟩,
        by dsimp; omega⟩)))
    · exact .inr (.inr (.inr (.inr ⟨x - offset es.length, by omega⟩))) with
    rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨v, rfl⟩
  · simp [hzero, Mex, Out, out_sink]
  · simp only [hone, Mex, Out, Set.mem_ofPred_eq, out_one, exists_eq_left, hzero]
    exact ⟨by decide, fun c hc => by omega⟩
  · simp only [hleft, Mex, Out, Set.mem_ofPred_eq, out_left j, exists_eq_left, hold]
    by_cases hs : S es[j.val].2 <;> simp [hs]
  · simp only [hright, Mex, Out, Set.mem_ofPred_eq, out_right j, or_and_right, exists_or,
      exists_eq_left, hleft, hone]
    by_cases hs : S es[j.val].2
    · simp [hs]
    · simp [hs]
      omega
  · have hno : 1 ∉ Out (arcs es) f (offset es.length + v) := by
      rintro ⟨y, hy, hc⟩
      obtain ⟨j, _, rfl⟩ := out_old.mp hy
      rw [hright] at hc
      split at hc <;> omega
    have hz := (out_old_zero (f := f) (S := S) (fun j => by
      rw [hright j]
      by_cases hs : S es[j.val].2 <;> simp [hs]) v).not
    rw [hold, hS v, ← hz]
    by_cases hz' : 0 ∈ Out (arcs es) f (offset es.length + v) <;>
      simpa [hz'] using mex_bool hno

private theorem target_feasible {i : Kernel.KernelInstance} (h : Kernel.WellFormed i) :
    GraphGrundyNumberingFeasible (target i) ↔ Kernel.KernelFeasible i := by
  rw [feasible_iff_mex (target_wellFormed h), kernel_iff_eq h]
  exact ⟨fun ⟨f, hf⟩ => ⟨_, numbering_to_kernel hf⟩,
    fun ⟨S, hS⟩ => ⟨_, kernel_to_numbering hS⟩⟩

/-! ### Reduction on the bitstring encoding -/

private def nEdges (s : Bits) : ℕ := (FrameMap.frameMarks s).length

private theorem polyEdgesCount : PolyCount nEdges :=
  PolyCount.length (show IsPolyTime FrameMap.frameMarks from polyScan _ _ _)

private theorem nEdges_decode {s : Bits} {es : List Arc} (h : bitDecode s = some es) :
    nEdges s = es.length := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = _ at h
  obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb, nEdges, FrameMap.frameMarks_frames, List.length_replicate,
    length_eq_of_mapM_eq_some bitDecode he]

private def readArc (s : Bits) : Arc := (decodeNat (firstFrame s), decodeNat (afterFrame s))

private theorem readArc_decode {s : Bits} {e : Arc} (h : bitDecode s = some e) : readArc s = e := by
  obtain ⟨u, v⟩ := e
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hu) (Option.some.inj hv)

private def mapEdges (emit : ℕ → ℕ → Arc → Bits) (s : Bits) : Bits :=
  (List.range (nEdges s)).flatMap fun j => emit (nEdges s) j (readArc (frameAt (encodeNat j) s))

private theorem mapEdges_decode {s : Bits} {es : List Arc} (h : bitDecode s = some es)
    (emit : ℕ → ℕ → Arc → Bits) :
    mapEdges emit s = (List.finRange es.length).flatMap fun (j : Fin es.length) =>
      emit es.length j.val es[j.val] := by
  rw [mapEdges, nEdges_decode h, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  have hj : decodeNat (encodeNat j.val) < es.length := by simp
  simp only [readArc_decode (frameAt_decode h hj), decode_encodeNat]

private theorem polyMapEdges {emit : ℕ → ℕ → Arc → Bits}
    (he : IsPolyTime fun s => emit (decodeNat (firstFrame s))
      (decodeNat (firstFrame (afterFrame s))) (readArc (afterFrame (afterFrame s)))) :
    IsPolyTime (mapEdges emit) := by
  apply polyFlatMapRange polyEdgesCount
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hj := (PolyCount.length hf).binary
  have hm : PolyCount (fun s => nEdges (afterFrame s)) := ha.comp polyEdgesCount
  have h := (polyPack hm.binary (polyPack hj (polyFrameAt hj ha))).comp he
  simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit,
    BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using h

private theorem polyEncodeArc {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => bitEncode ([(decodeNat (u s), decodeNat (v s))] : List Arc) := by
  have norm {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime fun s => encodeNat (decodeNat (f s)) := by
    simpa only [Function.comp_def, normalizeNat_eq_encode_decode] using
      hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  simp only [bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact (polyPack (norm hu) (norm hv)).comp StreamScan.polyDelimit

private theorem polyArcBlock {m j u v : Bits → Bits} (hm : IsPolyTime m) (hj : IsPolyTime j)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => bitEncode (arcBlock (decodeNat (m s)) (decodeNat (j s))
      (decodeNat (u s), decodeNat (v s))) := by
  have hc := polyEncodeAdd (polyConst (encodeNat 2)) hm
  have ho := polyEncodeAdd hc hm
  have hl := polyEncodeAdd (polyConst (encodeNat 2)) hj
  have hr := polyEncodeAdd hc hj
  have h := polyAppend (polyEncodeArc (polyEncodeAdd ho hu) hr)
    (polyAppend (polyEncodeArc hr hl) (polyAppend (polyEncodeArc hr (polyConst (encodeNat 1)))
      (polyEncodeArc hl (polyEncodeAdd ho hv))))
  simpa only [arcBlock, offset, decode_encodeNat, bitEncode_eq_flatMap, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] using h

private def normalizedArcs : Bits → Bits := mapEdges (fun _ _ e => bitEncode [e])

private theorem polyNormalizedArcs : IsPolyTime normalizedArcs :=
  polyMapEdges (polyEncodeArc ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame))

private theorem normalizedArcs_decode {s : Bits} {es : List Arc} (h : bitDecode s = some es) :
    normalizedArcs s = bitEncode es := by
  have he : (List.finRange es.length).map (fun j => es[j.val]) = es :=
    List.ext_getElem (by simp) (by simp)
  rw [normalizedArcs, mapEdges_decode h]
  conv_rhs => rw [bitEncode_eq_flatMap, ← he]
  simp only [List.flatMap_map, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

private theorem distinct_encode (es : List Arc) :
    FrameCount.countCheck false (bitEncode es) [true, true] = decide es.Nodup := by
  classical
  have hi : Function.Injective (bitEncode : Arc → Bits) := fun a b he =>
    Option.some.inj (by rw [← bitDecode_bitEncode a, ← bitDecode_bitEncode b, he])
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← List.nodup_map_iff hi, List.nodup_iff_count_le_one]
  simp only [FrameCount.countCheck, show bitEncode es = ((es.map bitEncode).map delimit).flatten
    from rfl, undelimitBlocks_flatten_delimit, List.all_eq_true, beq_iff_eq,
    decide_eq_false_iff_not, not_le, List.length_cons, List.length_nil]
  constructor
  · intro h b
    by_cases hb : b ∈ es.map bitEncode
    · have := h b hb
      omega
    · rw [List.count_eq_zero_of_not_mem hb]
      decide
  · intro h b _
    have := h b
    omega

private def arcOk (n p : Bits) : Bool :=
  let e := readArc p
  decide (e.1 < decodeNat n) && decide (e.2 < decodeNat n) && !decide (e.1 = e.2)

private def guard (s : Bits) : Bool :=
  (bitDecode (α := Kernel.KernelInstance) s).isSome &&
    allF arcOk (firstFrame s) (afterFrame s) &&
    FrameCount.countCheck false (normalizedArcs (afterFrame s)) [true, true]

private theorem polyGuard : IsPolyTime guard := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hdecode : PolyDecodable Kernel.KernelInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hArc : IsPolyTime fun s => arcOk (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (polyNatLt (A.comp F) F) (polyNatLt (A.comp A) F))
      (polyNotB (polyNatEq (A.comp F) (A.comp A)))
  have hDistinct := (polyPair (A.comp polyNormalizedArcs) (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (hdecode _ (polyDecode polyEncode)) (polyAllF hArc F A)) hDistinct

private theorem guard_decode {s : Bits} {i : Kernel.KernelInstance} (h : bitDecode s = some i) :
    guard s = true ↔ Kernel.WellFormed i := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, he⟩ := decode_pair_fields h
  rw [guard, h, normalizedArcs_decode he, distinct_encode,
    allF_decode he (fun b e hb => by rw [arcOk, readArc_decode hb, Option.some.inj hn])]
  simp [Kernel.WellFormed, List.all_eq_true, and_comm, and_left_comm]

private def reduce (s : Bits) : Bits :=
  if guard s then
    let es := afterFrame s
    delimit (encodeNat (offset (nEdges es) + decodeNat (firstFrame s))) ++
      (bitEncode ([(1, 0)] : List Arc) ++ mapEdges (fun m j e => bitEncode (arcBlock m j e)) es)
  else []

private theorem polyReduce : IsPolyTime reduce := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hn : PolyCount (fun s => nEdges (afterFrame s)) := A.comp polyEdgesCount
  have hm := (PolyCount.const 2).add (hn.add hn)
  have hheader : IsPolyTime fun s => encodeNat (offset (nEdges (afterFrame s)) +
      decodeNat (firstFrame s)) := by
    simpa only [offset, Nat.add_assoc, BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using
      polyEncodeAdd hm.binary F
  have he := polyMapEdges (emit := fun m j e => bitEncode (arcBlock m j e))
    (polyArcBlock F (A.comp F) ((A.comp A).comp F) ((A.comp A).comp A))
  exact polyIte polyGuard
    (polyPack hheader (polyAppend (polyConst (bitEncode ([(1, 0)] : List Arc))) (A.comp he)))
    (polyConst [])

private theorem reduce_decode {s : Bits} {i : Kernel.KernelInstance} (h : bitDecode s = some i)
    (hw : Kernel.WellFormed i) : reduce s = bitEncode (target i) := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, he⟩ := decode_pair_fields h
  rw [reduce, ite_eq_left ((guard_decode h).2 hw)]
  dsimp only
  rw [nEdges_decode he, Option.some.inj hn, mapEdges_decode he]
  simp only [target, arcs]
  change delimit (encodeNat (offset es.length + n)) ++
    (bitEncode ([(1, 0)] : List Arc) ++ _) = delimit (encodeNat (offset es.length + n)) ++ _
  simp only [bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_assoc]

private theorem kernel_polyManyOneRed_graphGrundyNumbering :
    Cslib.Complexity.PolyManyOneRed Kernel.kernelDec graphGrundyNumberingDec := by
  classical
  refine ⟨reduce, polyReduce, fun s => ?_⟩
  have hnone : graphGrundyNumberingDec [] = false := rfl
  cases hd : bitDecode (α := Kernel.KernelInstance) s with
  | none => simpa [Kernel.kernelDec, hd, reduce, guard] using hnone.symm
  | some i =>
    by_cases hw : Kernel.WellFormed i
    · rw [reduce_decode hd hw]
      simp [Kernel.kernelDec, hd, hw, graphGrundyNumberingDec, bitDecode_bitEncode,
        target_wellFormed hw, target_feasible hw]
    · have hg : guard s = false := Bool.eq_false_iff.mpr (fun hg => hw ((guard_decode hd).1 hg))
      simp [Kernel.kernelDec, hd, hw, reduce, hg, hnone]

/-- **SAT reduces to GRAPH GRUNDY NUMBERING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT56]; van Leeuwen (1976);
Fraenkel (1981). -/
public theorem satDec_polyManyOneRed_graphGrundyNumbering :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphGrundyNumberingDec :=
  Cslib.Complexity.PolyManyOneRed.trans Kernel.satDec_polyManyOneRed_kernel
    kernel_polyManyOneRed_graphGrundyNumbering

end MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering
