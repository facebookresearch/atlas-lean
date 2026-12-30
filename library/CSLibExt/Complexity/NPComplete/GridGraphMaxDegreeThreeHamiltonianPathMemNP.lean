/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPathDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameDistinct
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.CookLevin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Perm.Subperm

/-!
# HAMILTONIAN PATH IN GRID GRAPHS OF MAXIMUM DEGREE 3 belongs to NP

Given a nonempty input list of `ℤ²` points encoded as self-delimiting frames `p₀, …, pₙ₋₁`, the
certificate rearranges those exact raw frames into the Hamiltonian-path order `q₀, …, qₙ₋₁`, placed
with the last frame first as `qₙ₋₁, q₀, …, qₙ₋₂`. Because the certificate is a permutation of the
input frames, its bit length equals the input bit length even on noncanonical binary payloads.

The verifier checks:
1. the input decodes as a nonempty list of `ℤ²` points (`(ℕ × ℕ) × (ℕ × ℕ)`),
2. all input frames are distinct and no two distinct frames decode to the same site of `ℤ²`,
3. no input site has all four cardinal neighbours (`(±1, 0)` and `(0, ±1)`) present in the input,
   which under distinctness of sites is equivalent to every vertex having degree at most `3`,
4. the certificate has distinct frames and contains the exact same set of frames as the input, and
5. rotating the first frame of the certificate to the end yields a list whose consecutive entries
   are adjacent in `StatMech.Lattice.hypercubicLattice 2`.

All coordinate comparisons use cross-addition on decoded natural numbers via
`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyEncodeAdd` and `polyNatEq`, so noncanonical
binary encodings and non-unique signed representations `(a, b)` for `a - b` are handled directly.
Distinctness of raw frames and raw frame equality are imported from
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameDistinct`. Derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPath

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
  (GridGraphHamiltonianCircuitInstance site gridEdges)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedFeasible)

private abbrev toHamiltonianInstance (i : GridGraphHamiltonianCircuitInstance) :
    HamiltonianPathUndirected.HamiltonianPathUndirectedInstance :=
  (i.length, gridEdges i)
open StatMech.Lattice (Site hypercubicLattice hypercubicLattice_adj)

/-! ### Grid graph structure and degree bound -/

private theorem mem_gridEdges_iff (i : GridGraphHamiltonianCircuitInstance) (u v : ℕ) :
    (u, v) ∈ gridEdges i ↔
      u < i.length ∧ v < i.length ∧ u < v ∧
        (hypercubicLattice 2).Adj
          (site (i.getD u ((0, 0), (0, 0)))) (site (i.getD v ((0, 0), (0, 0)))) := by
  simp only [gridEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
    exact ⟨ha, hb, hab, hadj⟩
  · rintro ⟨hu, hv, huv, hadj⟩
    exact ⟨u, hu, v, ⟨hv, huv, hadj⟩, rfl, rfl⟩

private theorem gridEdges_nodup (i : GridGraphHamiltonianCircuitInstance) :
    (gridEdges i).Nodup := by
  unfold gridEdges
  refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2
  · refine List.nodup_range.imp_of_mem fun {u₁ u₂} _ _ hne e he₁ he₂ => ?_
    obtain ⟨v₁, -, rfl⟩ := List.mem_map.mp he₁
    obtain ⟨v₂, -, heq⟩ := List.mem_map.mp he₂
    exact hne (Prod.mk.inj heq).1.symm

private theorem hamiltonianPath_wellFormed_iff (i : GridGraphHamiltonianCircuitInstance) :
    HamiltonianPathUndirected.WellFormed (toHamiltonianInstance i) ↔ 0 < i.length := by
  constructor
  · intro h
    exact h.1
  · intro hpos
    refine ⟨hpos, gridEdges_nodup i, fun ⟨u, v⟩ he => ?_⟩
    obtain ⟨hu, hv, huv, -⟩ := (mem_gridEdges_iff i u v).mp he
    refine ⟨hu, hv, Nat.ne_of_lt huv, fun hrev => ?_⟩
    obtain ⟨-, -, hvu, -⟩ := (mem_gridEdges_iff i v u).mp hrev
    omega

private theorem gridGraph_adj_iff (i : GridGraphHamiltonianCircuitInstance) (u v : Fin i.length) :
    (HamiltonianPathUndirected.Graph (toHamiltonianInstance i)).Adj u v ↔
      (hypercubicLattice 2).Adj (site i[u.val]) (site i[v.val]) := by
  change u ≠ v ∧ ((u.val, v.val) ∈ gridEdges i ∨ (v.val, u.val) ∈ gridEdges i) ↔ _
  simp only [mem_gridEdges_iff, u.isLt, v.isLt, true_and, List.getD_eq_getElem]
  constructor
  · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    have hne : u ≠ v := by
      rintro rfl
      exact (hypercubicLattice 2).loopless.irrefl _ h
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Or.inl ⟨hlt, h⟩
    · exact Or.inr ⟨hgt, h.symm⟩

private def cE (s : Site 2) : Site 2 := ![s 0 + 1, s 1]
private def cW (s : Site 2) : Site 2 := ![s 0 - 1, s 1]
private def cN (s : Site 2) : Site 2 := ![s 0, s 1 + 1]
private def cS (s : Site 2) : Site 2 := ![s 0, s 1 - 1]

private theorem hypercubic_adj_iff_cardinal (s t : Site 2) :
    (hypercubicLattice 2).Adj s t ↔ t = cE s ∨ t = cW s ∨ t = cN s ∨ t = cS s := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two]
  constructor
  · intro h
    have hcases : ((s 0 - t 0).natAbs = 1 ∧ (s 1 - t 1).natAbs = 0) ∨
        ((s 0 - t 0).natAbs = 0 ∧ (s 1 - t 1).natAbs = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rcases Int.natAbs_eq_iff.mp h0 with h0' | h0'
      · right; left; funext k; fin_cases k <;> simp [cW] <;> omega
      · left; funext k; fin_cases k <;> simp [cE] <;> omega
    · rcases Int.natAbs_eq_iff.mp h1 with h1' | h1'
      · right; right; right; funext k; fin_cases k <;> simp [cS] <;> omega
      · right; right; left; funext k; fin_cases k <;> simp [cN] <;> omega
  · rintro (rfl | rfl | rfl | rfl) <;> simp [cE, cW, cN, cS]

private theorem cardinal_card (s : Site 2) :
    ({cE s, cW s, cN s, cS s} : Finset (Site 2)).card = 4 := by
  have hEW : cE s ≠ cW s := fun h => by have := congr_fun h 0; simp [cE, cW] at this; omega
  have hEN : cE s ≠ cN s := fun h => by have := congr_fun h 0; simp [cE, cN] at this
  have hES : cE s ≠ cS s := fun h => by have := congr_fun h 0; simp [cE, cS] at this
  have hWN : cW s ≠ cN s := fun h => by have := congr_fun h 0; simp [cW, cN] at this
  have hWS : cW s ≠ cS s := fun h => by have := congr_fun h 0; simp [cW, cS] at this
  have hNS : cN s ≠ cS s := fun h => by have := congr_fun h 1; simp [cN, cS] at this; omega
  simp [Finset.card_insert_of_notMem, hEW, hEN, hES, hWN, hWS, hNS]

open Classical in
private theorem degree_le_three_iff {i : GridGraphHamiltonianCircuitInstance}
    (hnd : (i.map site).Nodup) (v : Fin i.length) :
    (HamiltonianPathUndirected.Graph (toHamiltonianInstance i)).degree v ≤ 3 ↔
      ¬ (cE (site i[v.val]) ∈ i.map site ∧ cW (site i[v.val]) ∈ i.map site ∧
         cN (site i[v.val]) ∈ i.map site ∧ cS (site i[v.val]) ∈ i.map site) := by
  let G : SimpleGraph (Fin i.length) :=
    HamiltonianPathUndirected.Graph (toHamiltonianInstance i)
  let f : Fin i.length → Site 2 := fun u => site i[u.val]
  let s := site i[v.val]
  let N4 : Finset (Site 2) := {cE s, cW s, cN s, cS s}
  let S : Finset (Site 2) := (G.neighborFinset v).image f
  have hinj : Function.Injective f := by
    intro a b hab
    have hmap := List.nodup_iff_injective_getElem.mp hnd
    have hlt : a.val < (i.map site).length := by simp
    have hlt' : b.val < (i.map site).length := by simp
    have heq : (i.map site)[a.val]'hlt = (i.map site)[b.val]'hlt' := by simpa [f] using hab
    exact Fin.ext (congrArg (Fin.val (n := (i.map site).length))
      (hmap (a₁ := ⟨a.val, hlt⟩) (a₂ := ⟨b.val, hlt'⟩) heq))
  have hsub : S ⊆ N4 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    have hadj := (gridGraph_adj_iff i v u).mp ((G.mem_neighborFinset v u).mp hu)
    simpa [N4, f, s] using (hypercubic_adj_iff_cardinal s (f u)).mp hadj
  have hmemN4 (t : Site 2) (ht : t ∈ N4) : t ∈ S ↔ t ∈ i.map site := by
    constructor
    · intro hS
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hS
      exact List.mem_map.mpr ⟨i[u.val], List.getElem_mem u.isLt, rfl⟩
    · intro hM
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hM
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      let u : Fin i.length := ⟨k, hk⟩
      have hadj : (hypercubicLattice 2).Adj s (site i[u.val]) :=
        (hypercubic_adj_iff_cardinal s (site i[u.val])).mpr (by simpa [N4] using ht)
      exact Finset.mem_image.mpr
        ⟨u, (G.mem_neighborFinset v u).mpr ((gridGraph_adj_iff i v u).mpr hadj), rfl⟩
  have hcard : S.card = G.degree v := by
    rw [show S = (G.neighborFinset v).image f from rfl,
      Finset.card_image_of_injective _ hinj, SimpleGraph.card_neighborFinset_eq_degree]
  have hN4card : N4.card = 4 := cardinal_card s
  have hlt_iff : S.card < N4.card ↔ ¬ N4 ⊆ S := by
    constructor
    · intro hlt hns
      exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt (Finset.card_le_card hns))
    · intro hns
      exact Finset.card_lt_card ⟨hsub, hns⟩
  have hN4sub : N4 ⊆ S ↔
      cE s ∈ i.map site ∧ cW s ∈ i.map site ∧ cN s ∈ i.map site ∧ cS s ∈ i.map site := by
    simp only [N4, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      hmemN4 (cE s) (by simp [N4]), hmemN4 (cW s) (by simp [N4]),
      hmemN4 (cN s) (by simp [N4]), hmemN4 (cS s) (by simp [N4])]
  change G.degree v ≤ 3 ↔ ¬ (cE s ∈ i.map site ∧ cW s ∈ i.map site ∧
    cN s ∈ i.map site ∧ cS s ∈ i.map site)
  rw [← hN4sub, ← hlt_iff, hcard, hN4card]
  omega

/-! ### Decoding raw point frames and coordinate predicates -/

private def rawInt (w : Bits) : ℤ :=
  (decodeNat (firstFrame w) : ℤ) - decodeNat (afterFrame w)

private def rawSite (w : Bits) : Site 2 :=
  ![rawInt (firstFrame w), rawInt (afterFrame w)]

private theorem rawInt_decode {w : Bits} {p : ℕ × ℕ} (h : bitDecode w = some p) :
    rawInt w = (p.1 : ℤ) - p.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  change some (decodeNat (firstFrame w)) = some p.1 at h₁
  change some (decodeNat (afterFrame w)) = some p.2 at h₂
  rw [rawInt, Option.some.inj h₁, Option.some.inj h₂]

private theorem rawSite_decode {w : Bits} {p : (ℕ × ℕ) × (ℕ × ℕ)} (h : bitDecode w = some p) :
    rawSite w = site p := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  rw [rawSite, site, rawInt_decode h₁, rawInt_decode h₂]

private def intEq (u v : Bits) : Bool := decide (rawInt u = rawInt v)

private def intSucc (u v : Bits) : Bool := decide (rawInt v = rawInt u + 1)

private def sameSite (a b : Bits) : Bool :=
  intEq (firstFrame a) (firstFrame b) && intEq (afterFrame a) (afterFrame b)

private def isEast (a b : Bits) : Bool :=
  intSucc (firstFrame a) (firstFrame b) && intEq (afterFrame a) (afterFrame b)

private def isWest (a b : Bits) : Bool :=
  intSucc (firstFrame b) (firstFrame a) && intEq (afterFrame a) (afterFrame b)

private def isNorth (a b : Bits) : Bool :=
  intEq (firstFrame a) (firstFrame b) && intSucc (afterFrame a) (afterFrame b)

private def isSouth (a b : Bits) : Bool :=
  intEq (firstFrame a) (firstFrame b) && intSucc (afterFrame b) (afterFrame a)

private def gridAdj (a b : Bits) : Bool :=
  isEast a b || isWest a b || isNorth a b || isSouth a b

private theorem sameSite_iff (a b : Bits) : sameSite a b = true ↔ rawSite a = rawSite b := by
  simp only [sameSite, intEq, Bool.and_eq_true, decide_eq_true_eq, rawSite, funext_iff,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private theorem isEast_iff (a b : Bits) : isEast a b = true ↔ rawSite b = cE (rawSite a) := by
  simp only [isEast, intSucc, intEq, Bool.and_eq_true, decide_eq_true_eq, rawSite, cE, funext_iff,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact and_congr_right fun _ => eq_comm

private theorem isWest_iff (a b : Bits) : isWest a b = true ↔ rawSite b = cW (rawSite a) := by
  simp only [isWest, intSucc, intEq, Bool.and_eq_true, decide_eq_true_eq, rawSite, cW, funext_iff,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2.symm⟩

private theorem isNorth_iff (a b : Bits) : isNorth a b = true ↔ rawSite b = cN (rawSite a) := by
  simp only [isNorth, intSucc, intEq, Bool.and_eq_true, decide_eq_true_eq, rawSite, cN, funext_iff,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact and_congr_left fun _ => eq_comm

private theorem isSouth_iff (a b : Bits) : isSouth a b = true ↔ rawSite b = cS (rawSite a) := by
  simp only [isSouth, intSucc, intEq, Bool.and_eq_true, decide_eq_true_eq, rawSite, cS, funext_iff,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, by omega⟩

private theorem gridAdj_iff (a b : Bits) :
    gridAdj a b = true ↔ (hypercubicLattice 2).Adj (rawSite a) (rawSite b) := by
  rw [hypercubic_adj_iff_cardinal]
  simp only [gridAdj, Bool.or_eq_true, isEast_iff, isWest_iff, isNorth_iff, isSouth_iff, or_assoc]

/-! ### Verifier checks -/

private def degreeOk (xs p : Bits) : Bool :=
  !(anyF isEast p xs && anyF isWest p xs && anyF isNorth p xs && anyF isSouth p xs)

private def checkRaw (x w : Bits) : Bool :=
  !x.isEmpty &&
  distinctFrames x &&
  allF (fun xs p => allF (fun a b => !sameSite a b || sameFrame a b) p xs) x x &&
  allF degreeOk x x &&
  (undelimit w).isSome &&
  distinctFrames w &&
  allF (fun xs q => anyF sameFrame q xs) x w &&
  allF (fun ws p => anyF sameFrame p ws) w x &&
  all2 (fun _ a b => gridAdj a b) [] (afterFrame w)
    (afterFrame (afterFrame w ++ delimit (firstFrame w)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := GridGraphHamiltonianCircuitInstance) q.1).isSome && checkRaw q.1 q.2

/-! ### Polynomial-time computability of the verifier -/

private theorem polyIntEq {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => intEq (f s) (g s) := by
  have h := polyNatEq (polyEncodeAdd (hf.comp polyFirstFrame) (hg.comp polyAfterFrame))
    (polyEncodeAdd (hg.comp polyFirstFrame) (hf.comp polyAfterFrame))
  convert h using 2 with s
  rw [Bool.eq_iff_iff, intEq, decide_eq_true_eq, decide_eq_true_eq,
    decode_encodeNat, decode_encodeNat]
  simp only [rawInt, Function.comp_apply]
  omega

private theorem polyIntSucc {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => intSucc (f s) (g s) := by
  have h := polyNatEq (polyEncodeAdd (hg.comp polyFirstFrame) (hf.comp polyAfterFrame))
    (polyEncodeAdd (polyEncodeAdd (hf.comp polyFirstFrame) (hg.comp polyAfterFrame))
      (polyConst (encodeNat 1)))
  convert h using 2 with s
  rw [Bool.eq_iff_iff, intSucc, decide_eq_true_eq, decide_eq_true_eq,
    decode_encodeNat, decode_encodeNat, decode_encodeNat, decode_encodeNat]
  simp only [rawInt, Function.comp_apply]
  omega

private theorem polySameSite {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => sameSite (f s) (g s) :=
  combine Bool.and (polyIntEq (hf.comp polyFirstFrame) (hg.comp polyFirstFrame))
    (polyIntEq (hf.comp polyAfterFrame) (hg.comp polyAfterFrame))

private theorem polyIsEast {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => isEast (f s) (g s) :=
  combine Bool.and (polyIntSucc (hf.comp polyFirstFrame) (hg.comp polyFirstFrame))
    (polyIntEq (hf.comp polyAfterFrame) (hg.comp polyAfterFrame))

private theorem polyIsWest {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => isWest (f s) (g s) :=
  combine Bool.and (polyIntSucc (hg.comp polyFirstFrame) (hf.comp polyFirstFrame))
    (polyIntEq (hf.comp polyAfterFrame) (hg.comp polyAfterFrame))

private theorem polyIsNorth {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => isNorth (f s) (g s) :=
  combine Bool.and (polyIntEq (hf.comp polyFirstFrame) (hg.comp polyFirstFrame))
    (polyIntSucc (hf.comp polyAfterFrame) (hg.comp polyAfterFrame))

private theorem polyIsSouth {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => isSouth (f s) (g s) :=
  combine Bool.and (polyIntEq (hf.comp polyFirstFrame) (hg.comp polyFirstFrame))
    (polyIntSucc (hg.comp polyAfterFrame) (hf.comp polyAfterFrame))

private theorem polyGridAdj {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => gridAdj (f s) (g s) :=
  combine Bool.or
    (combine Bool.or (combine Bool.or (polyIsEast hf hg) (polyIsWest hf hg)) (polyIsNorth hf hg))
    (polyIsSouth hf hg)

private theorem polyCheckRaw {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hUnique : IsPolyTime fun s =>
      allF (fun xs p => allF (fun a b => !sameSite a b || sameFrame a b) p xs) (X s) (X s) := by
    refine polyAllF ?_ hx hx
    refine polyAllF ?_ hA hF
    exact combine Bool.or (polyNotB (polySameSite hF hA)) polySameFrame
  have hDeg : IsPolyTime fun s => allF degreeOk (X s) (X s) :=
    polyAllF
      (polyNotB (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (polyAnyF (polyIsEast hF hA) hA hF)
            (polyAnyF (polyIsWest hF hA) hA hF))
          (polyAnyF (polyIsNorth hF hA) hA hF))
        (polyAnyF (polyIsSouth hF hA) hA hF)))
      hx hx
  have hSubW : IsPolyTime fun s => allF (fun xs q => anyF sameFrame q xs) (X s) (W s) := by
    refine polyAllF ?_ hx hw
    exact polyAnyF polySameFrame hA hF
  have hSubX : IsPolyTime fun s => allF (fun ws p => anyF sameFrame p ws) (W s) (X s) := by
    refine polyAllF ?_ hw hx
    exact polyAnyF polySameFrame hA hF
  have hChain : IsPolyTime fun s =>
      all2 (fun _ a b => gridAdj a b) [] (afterFrame (W s))
        (afterFrame (afterFrame (W s) ++ delimit (firstFrame (W s)))) :=
    polyAll2 (polyGridAdj (hA.comp hF) (hA.comp hA)) (polyConst []) (hw.comp hA)
      ((polyAppend (hw.comp hA) ((hw.comp hF).comp polyDelimit)).comp hA)
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and
                (combine Bool.and (polyNotB (hx.comp polyIsEmpty)) (polyDistinctFrames hx))
                hUnique)
              hDeg)
            (hw.comp polyUndelimitIsSome))
          (polyDistinctFrames hw))
        hSubW)
      hSubX)
    hChain

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hPair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hInst : PolyDecodable GridGraphHamiltonianCircuitInstance :=
    polyDecodable_list (polyDecodable_prod hPair hPair)
  refine polyFromRaw (combine Bool.and (hInst _ hx) (polyCheckRaw hx hw)) ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Relating decoded instances to raw frames -/

private theorem input_frames {x : Bits} {i : GridGraphHamiltonianCircuitInstance}
    (h : bitDecode x = some i) :
    ∃ ps : List Bits, undelimitBlocks x = some ps ∧
      x = (ps.map delimit).flatten ∧ ps.length = i.length ∧ ps.map rawSite = i.map site := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some i at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  refine ⟨ps, hp, blocks_decode_sound hp, hf.length_eq, ?_⟩
  clear h hp hm
  induction hf with
  | nil => rfl
  | cons hq _ ih => exact congrArg₂ List.cons (rawSite_decode hq) ih

private theorem afterFrame_flatten_delimit (qs : List Bits) :
    afterFrame ((qs.map delimit).flatten) = (qs.tail.map delimit).flatten := by
  cases qs with
  | nil => rfl
  | cons q qs => simp [List.map_cons, List.flatten_cons, afterFrame_delimit]

/-! ### Soundness and completeness -/

private theorem sound {x w : Bits} {i : GridGraphHamiltonianCircuitInstance}
    (hx : bitDecode x = some i) (hv : verify (x, w) = true) :
    WellFormed i ∧ HamiltonianPathUndirectedFeasible (toHamiltonianInstance i) := by
  classical
  obtain ⟨ps, hps, hxflat, hlen, hsitemap⟩ := input_frames hx
  simp only [verify, hx, Option.isSome_some, Bool.true_and, checkRaw, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hne, hndX⟩, huniq⟩, hdeg⟩, huw⟩, hndW⟩, hsubW⟩, hsubX⟩, hchain⟩ := hv
  -- Extract witness blocks `last :: init` from `w`.
  obtain ⟨⟨last, rest⟩, hu⟩ := Option.isSome_iff_exists.mp huw
  have hw_eq : w = delimit last ++ rest := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
  cases hwr : undelimitBlocks rest with
  | none =>
    have hnone : undelimitBlocks w = none := by rw [hw_eq, blocks_delimit, hwr]; rfl
    simp [distinctFrames, FrameCount.countCheck, hnone] at hndW
  | some init =>
    have hwb : undelimitBlocks w = some (last :: init) := by
      rw [hw_eq, blocks_delimit, hwr]; rfl
    have hrest_eq : rest = (init.map delimit).flatten := blocks_decode_sound hwr
    -- Distinct input frames and sites.
    have hps_nodup : ps.Nodup := (distinctFrames_iff hps).mp hndX
    have hps_inj : ∀ a ∈ ps, ∀ b ∈ ps, rawSite a = rawSite b → a = b := by
      simp only [allF, hps, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        sameFrame_iff] at huniq
      intro a ha b hb heq
      rcases huniq a ha b hb with h | h
      · exact absurd ((sameSite_iff a b).mpr heq) (by simp [h])
      · exact h
    have hsite_nodup : (i.map site).Nodup := by
      rw [← hsitemap]
      exact hps_nodup.map_on hps_inj
    -- Nonempty input.
    have hpos : 0 < i.length := by
      rw [← hlen]
      cases ps with
      | nil => simp [hxflat] at hne
      | cons _ _ => exact Nat.zero_lt_succ _
    -- Degree at most 3 at every vertex.
    have hdeg_all : ∀ v : Fin i.length,
        (HamiltonianPathUndirected.Graph (toHamiltonianInstance i)).degree v ≤ 3 := by
      simp only [allF, hps, List.all_eq_true, degreeOk, Bool.not_eq_true', Bool.and_eq_false_iff,
        anyF] at hdeg
      intro v
      rw [degree_le_three_iff hsite_nodup v]
      rintro ⟨hE, hW, hN, hS⟩
      have hv_lt : v.val < ps.length := hlen.symm ▸ v.isLt
      let p := ps[v.val]'hv_lt
      have hp_mem : p ∈ ps := List.getElem_mem hv_lt
      have hp_site : rawSite p = site i[v.val] := by
        have h1 : (ps.map rawSite)[v.val]'(by simpa using hv_lt) =
            (i.map site)[v.val]'(by simp) := by simp [hsitemap]
        simpa [p] using h1
      have mem_of_site (t : Site 2) (ht : t ∈ i.map site) : ∃ q ∈ ps, rawSite q = t := by
        rw [← hsitemap, List.mem_map] at ht
        exact ht
      obtain ⟨qE, hqE, heE⟩ := mem_of_site _ hE
      obtain ⟨qW, hqW, heW⟩ := mem_of_site _ hW
      obtain ⟨qN, hqN, heN⟩ := mem_of_site _ hN
      obtain ⟨qS, hqS, heS⟩ := mem_of_site _ hS
      have hbad := hdeg p hp_mem
      have h1 : (ps.any (isEast p)) = true :=
        List.any_eq_true.mpr ⟨qE, hqE, (isEast_iff p qE).mpr (heE.trans (congrArg cE hp_site.symm))⟩
      have h2 : (ps.any (isWest p)) = true :=
        List.any_eq_true.mpr ⟨qW, hqW, (isWest_iff p qW).mpr (heW.trans (congrArg cW hp_site.symm))⟩
      have h3 : (ps.any (isNorth p)) = true :=
        List.any_eq_true.mpr
          ⟨qN, hqN, (isNorth_iff p qN).mpr (heN.trans (congrArg cN hp_site.symm))⟩
      have h4 : (ps.any (isSouth p)) = true :=
        List.any_eq_true.mpr
          ⟨qS, hqS, (isSouth_iff p qS).mpr (heS.trans (congrArg cS hp_site.symm))⟩
      simp [h1, h2, h3, h4] at hbad
    -- Well-formedness established.
    refine ⟨⟨hsite_nodup, (hamiltonianPath_wellFormed_iff i).mpr hpos, hdeg_all⟩, ?_⟩
    -- Build the Hamiltonian path from `qs = init ++ [last]`.
    let qs := init ++ [last]
    have hbs_nodup : (last :: init).Nodup := (distinctFrames_iff hwb).mp hndW
    have hWsub : ∀ q ∈ last :: init, q ∈ ps := by
      simp only [allF, hwb, List.all_eq_true, anyF, hps, List.any_eq_true, sameFrame_iff] at hsubW
      intro q hq
      obtain ⟨p, hp, rfl⟩ := hsubW q hq
      exact hp
    have hXsub : ∀ p ∈ ps, p ∈ last :: init := by
      simp only [allF, hps, List.all_eq_true, anyF, hwb, List.any_eq_true, sameFrame_iff] at hsubX
      intro p hp
      obtain ⟨q, hq, rfl⟩ := hsubX p hp
      exact hq
    have hbs_perm : (last :: init).Perm ps :=
      (List.perm_ext_iff_of_nodup hbs_nodup hps_nodup).mpr fun a => ⟨hWsub a, hXsub a⟩
    have hqs_perm : qs.Perm ps := (List.perm_append_singleton last init).trans hbs_perm
    have hqs_nodup : qs.Nodup := hqs_perm.nodup_iff.mpr hps_nodup
    have hqs_len : qs.length = i.length := hqs_perm.length_eq.trans hlen
    have hqs_sub : ∀ q ∈ qs, q ∈ ps := fun q hq => hqs_perm.subset hq
    -- Map each frame in `qs` to its unique vertex index in `Fin i.length`.
    let idx : {q // q ∈ qs} → Fin i.length := fun q =>
      ⟨ps.idxOf q.1, hlen ▸ List.idxOf_lt_length_of_mem (hqs_sub q.1 q.2)⟩
    let path : List (Fin i.length) := qs.attach.map idx
    have hpath_len : path.length = i.length := by simp [path, hqs_len]
    have hpath_get (k : ℕ) (hk : k < path.length) :
        ps[(path[k]'hk).val]'(hlen.symm ▸ (path[k]'hk).isLt) =
          qs[k]'(by simpa [path] using hk) := by
      simp [path, idx, List.getElem_idxOf]
    have hpath_nodup : path.Nodup := by
      refine List.nodup_iff_injective_getElem.mpr fun a b hab => ?_
      have ha : a.val < path.length := a.isLt
      have hb : b.val < path.length := b.isLt
      have heq : qs[a.val]'(by simpa [path] using ha) = qs[b.val]'(by simpa [path] using hb) := by
        rw [← hpath_get a.val ha, ← hpath_get b.val hb]
        simp [hab]
      exact Fin.ext (congrArg (Fin.val (n := qs.length))
        (List.nodup_iff_injective_getElem.mp hqs_nodup
          (a₁ := ⟨a.val, by simpa [path] using ha⟩)
          (a₂ := ⟨b.val, by simpa [path] using hb⟩) heq))
    have hpath_all : ∀ v : Fin i.length, v ∈ path := by
      intro v
      have hv_lt : v.val < ps.length := hlen.symm ▸ v.isLt
      have hmem : ps[v.val]'hv_lt ∈ qs := hqs_perm.mem_iff.mpr (List.getElem_mem hv_lt)
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem
      have hk' : k < path.length := by simpa [path] using hk
      have hps_eq : ps[(path[k]'hk').val]'(hlen.symm ▸ (path[k]'hk').isLt) = ps[v.val]'hv_lt := by
        rw [hpath_get k hk', heq]
      have hval_eq : (path[k]'hk').val = v.val :=
        congrArg (Fin.val (n := ps.length))
          (List.nodup_iff_injective_getElem.mp hps_nodup
            (a₁ := ⟨(path[k]'hk').val, hlen.symm ▸ (path[k]'hk').isLt⟩)
            (a₂ := ⟨v.val, hv_lt⟩) hps_eq)
      have hv_eq : path[k]'hk' = v := Fin.ext hval_eq
      exact hv_eq ▸ List.getElem_mem hk'
    -- Check consecutive adjacency from `hchain`.
    have hfull : afterFrame w ++ delimit (firstFrame w) = (qs.map delimit).flatten := by
      rw [hw_eq, firstFrame_delimit, afterFrame_delimit, hrest_eq]
      simp [qs, List.map_append, List.flatten_append]
    rw [hfull, hw_eq, afterFrame_delimit, hrest_eq, afterFrame_flatten_delimit, all2_frames,
      Bool.and_eq_true, List.all_eq_true] at hchain
    refine ⟨path, hpath_nodup, hpath_len, hpath_all, fun j hj => ?_⟩
    have hj_qs : j + 1 < qs.length := by rw [hqs_len, ← hpath_len]; exact hj
    have hj_init : j < init.length := by
      have : qs.length = init.length + 1 := by simp [qs]
      omega
    have hj_tail : j < qs.tail.length := by simp [List.length_tail]; omega
    have hzip_mem : (init[j]'hj_init, qs.tail[j]'hj_tail) ∈ init.zip qs.tail := by
      have hidx : j < (init.zip qs.tail).length := by
        rw [List.length_zip]
        exact Nat.lt_min.mpr ⟨hj_init, hj_tail⟩
      have hget : (init.zip qs.tail)[j]'hidx = (init[j]'hj_init, qs.tail[j]'hj_tail) :=
        List.getElem_zip
      exact hget ▸ List.getElem_mem hidx
    have hadj_raw : gridAdj (init[j]'hj_init) (qs.tail[j]'hj_tail) = true := by
      simpa using hchain.2 (init[j]'hj_init, qs.tail[j]'hj_tail) hzip_mem
    have hinit_eq : init[j]'hj_init = qs[j]'(Nat.lt_of_succ_lt hj_qs) := by
      simp [qs, List.getElem_append_left hj_init]
    have htail_eq : qs.tail[j]'hj_tail = qs[j + 1]'hj_qs := List.getElem_tail hj_tail
    rw [hinit_eq, htail_eq, gridAdj_iff] at hadj_raw
    have hraw_eq (k : ℕ) (hk : k < path.length) :
        rawSite (qs[k]'(by simpa [path] using hk)) = site i[(path[k]'hk).val] := by
      rw [← hpath_get k hk]
      have hlt' : (path[k]'hk).val < ps.length := hlen.symm ▸ (path[k]'hk).isLt
      have h1 : (ps.map rawSite)[(path[k]'hk).val]'(by simpa using hlt') =
          (i.map site)[(path[k]'hk).val]'(by simp) := by simp [hsitemap]
      simpa using h1
    rw [hraw_eq j (Nat.lt_of_succ_lt hj), hraw_eq (j + 1) hj] at hadj_raw
    exact (gridGraph_adj_iff i (path[j]'(Nat.lt_of_succ_lt hj)) (path[j + 1]'hj)).mpr hadj_raw

private theorem complete {x : Bits} {i : GridGraphHamiltonianCircuitInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : HamiltonianPathUndirectedFeasible (toHamiltonianInstance i)) :
    ∃ w : Bits, w.length ≤ x.length ∧ verify (x, w) = true := by
  classical
  obtain ⟨ps, hps, hxflat, hlen, hsitemap⟩ := input_frames hx
  obtain ⟨hsite_nodup, hhp_wf, hdeg_all⟩ := hw
  have hpos : 0 < i.length := hhp_wf.1
  change ∃ path : List (Fin i.length), path.Nodup ∧ path.length = i.length ∧ (∀ v, v ∈ path) ∧
    ∀ j (h : j + 1 < path.length),
      (HamiltonianPathUndirected.Graph (toHamiltonianInstance i)).Adj
        (path[j]'(Nat.lt_of_succ_lt h)) (path[j + 1]'h) at hf
  obtain ⟨path, hpath_nodup, hpath_len, hpath_all, hpath_adj⟩ := hf
  -- Permute the input frames into Hamiltonian-path order `qs`.
  let f : Fin i.length → Bits := fun v => ps[v.val]'(hlen.symm ▸ v.isLt)
  let qs : List Bits := path.map f
  have hqs_ne : qs ≠ [] := by
    intro hnil
    have hzero : qs.length = 0 := by simp [hnil]
    have hql : qs.length = i.length := by
      change (path.map f).length = i.length
      rw [List.length_map]
      exact hpath_len
    omega
  let init := qs.dropLast
  let last := qs.getLast hqs_ne
  have hqs_eq : init ++ [last] = qs := List.dropLast_append_getLast hqs_ne
  let bs := last :: init
  let w := (bs.map delimit).flatten
  have hpath_perm : path.Perm (List.finRange i.length) :=
    (List.perm_ext_iff_of_nodup hpath_nodup (List.nodup_finRange i.length)).mpr
      fun v => ⟨fun _ => List.mem_finRange v, fun _ => hpath_all v⟩
  have hmap_finRange : (List.finRange i.length).map f = ps := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk₁ hk₂
      simp [f]
  have hqs_perm : qs.Perm ps := hmap_finRange ▸ hpath_perm.map f
  have hbs_perm : bs.Perm ps := (List.perm_append_singleton last init).symm.trans
    (hqs_eq.symm ▸ hqs_perm)
  have hps_nodup : ps.Nodup := List.Nodup.of_map rawSite (hsitemap.symm ▸ hsite_nodup)
  have hbs_nodup : bs.Nodup := hbs_perm.nodup_iff.mpr hps_nodup
  have hwb : undelimitBlocks w = some bs := undelimitBlocks_flatten_delimit bs
  have hw_eq : w = delimit last ++ (init.map delimit).flatten := rfl
  refine ⟨w, ?_, ?_⟩
  · rw [hxflat]
    have hlen_eq : w.length = ((ps.map delimit).flatten).length := by
      simp only [w, List.length_flatten, List.map_map]
      exact (hbs_perm.map _).sum_eq
    exact hlen_eq.le
  · simp only [verify, hx, Option.isSome_some, Bool.true_and, checkRaw, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- `!x.isEmpty`
      cases ps with
      | nil => simp at hlen; omega
      | cons p ps' =>
        simp only [hxflat, List.map_cons, List.flatten_cons]
        cases p <;> rfl
    · -- `distinctFrames x`
      exact (distinctFrames_iff hps).mpr hps_nodup
    · -- `sameSite` implies `sameFrame` on `ps`
      simp only [allF, hps, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', sameFrame_iff]
      intro a ha b hb
      by_cases hsame : sameSite a b = true
      · exact Or.inr (List.inj_on_of_nodup_map (hsitemap.symm ▸ hsite_nodup) ha hb
          ((sameSite_iff a b).mp hsame))
      · exact Or.inl (Bool.eq_false_iff.mpr hsame)
    · -- `degreeOk` on every frame of `ps`
      simp only [allF, hps, List.all_eq_true, degreeOk, Bool.not_eq_true', Bool.and_eq_false_iff,
        anyF]
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      let v : Fin i.length := ⟨k, hlen ▸ hk⟩
      have hdeg_v := (degree_le_three_iff hsite_nodup v).mp (hdeg_all v)
      have hp_site : rawSite (ps[k]'hk) = site i[v.val] := by
        have h1 : (ps.map rawSite)[k]'(by simpa using hk) =
            (i.map site)[k]'(by simp [hlen ▸ hk]) := by simp [hsitemap]
        simpa [v] using h1
      by_contra hnot
      simp only [not_or, Bool.not_eq_false] at hnot
      obtain ⟨⟨⟨hE, hW⟩, hN⟩, hS⟩ := hnot
      have site_mem (t : Site 2) (h : ∃ q ∈ ps, rawSite q = t) : t ∈ i.map site := by
        rw [← hsitemap, List.mem_map]; exact h
      apply hdeg_v
      refine ⟨site_mem _ ?_, site_mem _ ?_, site_mem _ ?_, site_mem _ ?_⟩
      · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp hE
        exact ⟨q, hq, ((isEast_iff _ q).mp h).trans (congrArg cE hp_site)⟩
      · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp hW
        exact ⟨q, hq, ((isWest_iff _ q).mp h).trans (congrArg cW hp_site)⟩
      · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp hN
        exact ⟨q, hq, ((isNorth_iff _ q).mp h).trans (congrArg cN hp_site)⟩
      · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp hS
        exact ⟨q, hq, ((isSouth_iff _ q).mp h).trans (congrArg cS hp_site)⟩
    · -- `(undelimit w).isSome`
      rw [hw_eq, undelimit_delimit]; rfl
    · -- `distinctFrames w`
      exact (distinctFrames_iff hwb).mpr hbs_nodup
    · -- Every frame of `w` is in `x`.
      simp only [allF, hwb, List.all_eq_true, anyF, hps, List.any_eq_true, sameFrame_iff]
      intro q hq
      exact ⟨q, hbs_perm.subset hq, rfl⟩
    · -- Every frame of `x` is in `w`.
      simp only [allF, hps, List.all_eq_true, anyF, hwb, List.any_eq_true, sameFrame_iff]
      intro p hp
      exact ⟨p, hbs_perm.symm.subset hp, rfl⟩
    · -- Consecutive frames in `qs` are grid-adjacent.
      have hfull : afterFrame w ++ delimit (firstFrame w) = (qs.map delimit).flatten := by
        rw [hw_eq, firstFrame_delimit, afterFrame_delimit, ← hqs_eq]
        simp [List.map_append, List.flatten_append]
      rw [hfull, hw_eq, afterFrame_delimit, afterFrame_flatten_delimit, all2_frames,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨by simp [init, List.length_dropLast, List.length_tail], fun pair hpair => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpair
      rw [List.getElem_zip]
      dsimp only
      have hj_both : j < init.length ∧ j < qs.tail.length := by
        rw [List.length_zip] at hj
        exact Nat.lt_min.mp hj
      have hj_init : j < init.length := hj_both.1
      have hj_tail : j < qs.tail.length := hj_both.2
      have hj_qs : j + 1 < qs.length := by rw [List.length_tail] at hj_tail; omega
      have h1 : init[j]'hj_init = qs[j]'(Nat.lt_of_succ_lt hj_qs) := by
        simp [init, List.getElem_dropLast]
      have h2 : qs.tail[j]'hj_tail = qs[j + 1]'hj_qs := List.getElem_tail hj_tail
      rw [h1, h2, gridAdj_iff]
      have hj_path : j + 1 < path.length := by
        have hql : qs.length = path.length := List.length_map _
        omega
      have hadj := (gridGraph_adj_iff i (path[j]'(Nat.lt_of_succ_lt hj_path))
        (path[j + 1]'hj_path)).mp (hpath_adj j hj_path)
      have hraw (v : Fin i.length) : rawSite (f v) = site i[v.val] := by
        have hlt : v.val < ps.length := hlen.symm ▸ v.isLt
        have hmap_eq : (ps.map rawSite)[v.val]'(by simpa using hlt) =
            (i.map site)[v.val]'(by simp) := by simp [hsitemap]
        simpa [f] using hmap_eq
      have hq1 : qs[j]'(Nat.lt_of_succ_lt hj_qs) = f (path[j]'(Nat.lt_of_succ_lt hj_path)) :=
        List.getElem_map _
      have hq2 : qs[j + 1]'hj_qs = f (path[j + 1]'hj_path) := List.getElem_map _
      rw [hq1, hq2, hraw, hraw]
      exact hadj

/-- **HAMILTONIAN PATH IN GRID GRAPHS OF MAXIMUM DEGREE 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem gridGraphMaxDegreeThreeHamiltonianPath_mem_NP :
    gridGraphMaxDegreeThreeHamiltonianPathDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GridGraphHamiltonianCircuitInstance) x with
  | none => simp [gridGraphMaxDegreeThreeHamiltonianPathDec, hx, verify]
  | some i =>
    simp only [gridGraphMaxDegreeThreeHamiltonianPathDec, hx, decide_eq_true_eq, Polynomial.eval_X]
    constructor
    · rintro ⟨hw, hf⟩
      exact complete hx hw hf
    · rintro ⟨w, -, hv⟩
      exact sound hx hv

end MetaMathlibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPath
