/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTreesDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import MathlibExt.Data.List.SublistSum
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to capacitated vehicle routing on trees

Binary PARTITION reduces to routing on a star. Each leaf carries twice its item's weight, each
vehicle can carry the original total weight, and the budget allows two vehicles. A bounded
iteration over the encoded items writes the star's edges and vertex count.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTrees

open BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.Karp SimpleGraph Finset

private def starEdges (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range' 1 n).map fun j => (0, j, 0)

private abbrev routing (xs : List ℕ) (q : ℕ) : CapacitatedVehicleRoutingTreesInstance :=
  (xs.length + 1, starEdges xs.length, 0 :: xs, q, 1, 0, 2)

private lemma endpoints_routing (xs : List ℕ) (q : ℕ) :
    endpoints (routing xs q) = (List.range' 1 xs.length).map fun j => (0, j) := by
  simp [endpoints, starEdges, List.map_map, Function.comp_def]

private lemma mem_starEndpoints (xs : List ℕ) (q u v : ℕ) :
    (u, v) ∈ endpoints (routing xs q) ↔ u = 0 ∧ 1 ≤ v ∧ v < 1 + xs.length := by
  simp [endpoints_routing, List.mem_range'_1, eq_comm, and_comm]

private lemma graph_routing (xs : List ℕ) (q : ℕ) :
    Graph (routing xs q) = starGraph (0 : Fin (xs.length + 1)) := by
  ext u v
  rw [Graph, edgeGraph, fromRel_adj, starGraph_adj, mem_starEndpoints, mem_starEndpoints]
  have hu : u.val < 1 + xs.length := by have h : u.val < xs.length + 1 := u.isLt; omega
  have hv : v.val < 1 + xs.length := by have h : v.val < xs.length + 1 := v.isLt; omega
  have hz (a : Fin (xs.length + 1)) : a = 0 ↔ a.val = 0 := Fin.val_inj.symm
  rw [hz u, hz v, ne_eq, ← Fin.val_inj]
  omega

private lemma routing_wellFormed (xs : List ℕ) (q : ℕ) : WellFormed (routing xs q) := by
  refine ⟨⟨?_, ?_⟩, by simp, ?_⟩
  · rw [endpoints_routing]
    exact List.Nodup.map (by intro a b h; exact (Prod.mk.inj h).2) List.nodup_range'
  · intro e he
    change e ∈ (List.range' 1 xs.length).map (fun j => (0, j, 0)) at he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    rw [List.mem_range'_1] at hj
    simp only [mem_starEndpoints]
    omega
  · rw [graph_routing]
    exact isTree_starGraph _

private lemma covering_walk (xs : List ℕ) (q : ℕ) :
    ∃ w : (Graph (routing xs q)).Walk 0 0, ∀ v, v ∈ w.support := by
  let G := Graph (routing xs q)
  have visits (vs : List (Fin (xs.length + 1))) :
      ∃ w : G.Walk 0 0, ∀ v ∈ vs, v ∈ w.support := by
    induction vs with
    | nil => exact ⟨.nil, by simp⟩
    | cons u vs ih =>
      obtain ⟨w, hw⟩ := ih
      by_cases hu : u = 0
      · subst u
        exact ⟨w, fun v hv => (List.mem_cons.mp hv).elim
          (fun h => h ▸ w.start_mem_support) (hw v)⟩
      · have ha : G.Adj 0 u := by
          change (Graph (routing xs q)).Adj 0 u
          rw [graph_routing]
          exact starGraph_adj.mpr ⟨Ne.symm hu, .inl rfl⟩
        let trip : G.Walk 0 0 := .cons ha (.cons ha.symm .nil)
        refine ⟨trip.append w, fun v hv => (Walk.mem_support_append_iff _ _).mpr ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inl (by simp [trip])
        · exact Or.inr (hw v hv)
  obtain ⟨w, hw⟩ := visits (List.finRange _)
  exact ⟨w, fun v => hw v (List.mem_finRange v)⟩

private abbrev Demand (i : CapacitatedVehicleRoutingTreesInstance) :=
  {v : Fin i.1 // 0 < weight i v}

private lemma sum_demands (i : CapacitatedVehicleRoutingTreesInstance) (P : Fin i.1 → Prop)
    [DecidablePred P] :
    (∑ v ∈ univ.filter (fun v : Demand i => P v.val), weight i v.val) =
      ∑ v ∈ univ.filter P, weight i v := by
  classical
  let f (v : Fin i.1) := if P v then weight i v else 0
  calc
    _ = ∑ v : Demand i, f v.val := Finset.sum_filter _ _
    _ = ∑ v ∈ univ.filter (fun v => 0 < weight i v), f v :=
      (Finset.sum_subtype _ (by simp) f).symm
    _ = ∑ v, f v := by
      apply Finset.sum_subset (filter_subset _ _)
      intro v _ hv
      have hn : ¬ 0 < weight i v := by simpa using hv
      have hz : weight i v = 0 := by omega
      simp [f, hz]
    _ = _ := (Finset.sum_filter P (weight i)).symm

private lemma routing_feasible (xs : List ℕ) (q : ℕ) :
    CapacitatedVehicleRoutingTreesFeasible (routing xs q) ↔
      ∃ A : Finset (Fin (xs.length + 1)),
        (∑ v ∈ A, weight (routing xs q) v) ≤ q ∧
        (∑ v ∈ Aᶜ, weight (routing xs q) v) ≤ q := by
  classical
  let i := routing xs q
  constructor
  · rintro ⟨_, _, m, _, s, _, hc, hb⟩
    have hm : m ≤ 2 := by simpa using hb
    let P (v : Fin i.1) := ∃ hv : 0 < weight i v, (s ⟨v, hv⟩).val = 0
    have hP (v : Demand i) : P v.val ↔ (s v).val = 0 :=
      ⟨fun ⟨_, h₀⟩ => h₀, fun h₀ => ⟨v.property, h₀⟩⟩
    let A := univ.filter P
    have hA : Aᶜ = univ.filter (fun v => ¬ P v) := by ext v; simp [A]
    refine ⟨A, ?_, ?_⟩
    · change (∑ v ∈ A, weight i v) ≤ q
      change (∑ v ∈ univ.filter P, weight i v) ≤ q
      rw [← sum_demands i P]
      by_cases h : 0 < m
      · simpa [hP, Fin.ext_iff] using hc ⟨0, h⟩
      · let instIsEmptyDemand : IsEmpty (Demand i) := ⟨fun v => h (Nat.zero_lt_of_lt (s v).isLt)⟩
        simp
    · change (∑ v ∈ Aᶜ, weight i v) ≤ q
      rw [hA, ← sum_demands i (fun v => ¬ P v)]
      by_cases h : 1 < m
      · have eqFilter : univ.filter (fun v : Demand i => ¬ P v.val) =
            univ.filter (fun v : Demand i => s v = ⟨1, h⟩) := by
          ext v
          have hv := (s v).isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP, Fin.ext_iff]
          omega
        rw [eqFilter]
        exact hc ⟨1, h⟩
      · have he : univ.filter (fun v : Demand i => ¬ P v.val) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro v hv
          have hv' := (s v).isLt
          exact (Finset.mem_filter.mp hv).2 ⟨v.property, by omega⟩
        simp [he]
  · rintro ⟨A, h₀, h₁⟩
    obtain ⟨w, hw⟩ := covering_walk xs q
    let s (v : Demand i) : Fin 2 := if v.val ∈ A then 0 else 1
    refine ⟨0, rfl, 2, fun _ => w, s, fun v => hw v.val, ?_, by simp⟩
    intro k
    fin_cases k
    · change (∑ v ∈ univ.filter (fun v : Demand i => s v = 0), weight i v.val) ≤ q
      have he : univ.filter (fun v : Demand i => s v = (0 : Fin 2)) =
          univ.filter (fun v : Demand i => v.val ∈ A) := by
        ext v
        by_cases h : v.val ∈ A <;> simp [s, h]
      rw [he, sum_demands i (fun v => v ∈ A), Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact h₀
    · change (∑ v ∈ univ.filter (fun v : Demand i => s v = 1), weight i v.val) ≤ q
      have he : univ.filter (fun v : Demand i => s v = (1 : Fin 2)) =
          univ.filter (fun v : Demand i => v.val ∈ Aᶜ) := by
        ext v
        by_cases h : v.val ∈ A <;> simp [s, h]
      rw [he, sum_demands i (fun v => v ∈ Aᶜ), Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact h₁

private lemma routing_partition (as : List ℕ) :
    CapacitatedVehicleRoutingTreesFeasible (routing (as.map (· * 2)) as.sum) ↔
      Partition.PartitionFeasible as := by
  let xs := as.map (· * 2)
  let i := routing xs as.sum
  let w := weight i
  have hweights : (List.finRange (xs.length + 1)).map w = 0 :: xs := by
    have hw : w = (0 :: xs).get := by
      funext v
      exact List.getD_eq_getElem (0 :: xs) 0 v.isLt
    rw [← List.ofFn_eq_map, hw, List.ofFn_get]
  have htot : ∑ v, w v = as.sum * 2 := by
    rw [← Fin.sum_ofFn, List.ofFn_eq_map, hweights, List.sum_cons, zero_add]
    simpa [xs] using List.sum_map_mul_right as id 2
  have hsub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _) w as.sum
  rw [hweights] at hsub
  simp only [List.mem_finRange, implies_true, true_and] at hsub
  rw [routing_feasible, Partition.feasible_iff_doubled_sublist]
  constructor
  · rintro ⟨A, h₀, h₁⟩
    have htotal := (Finset.sum_add_sum_compl A w).trans htot
    change (∑ v ∈ A, w v) ≤ as.sum at h₀
    change (∑ v ∈ Aᶜ, w v) ≤ as.sum at h₁
    have hsumA : (∑ v ∈ A, w v) = as.sum := by omega
    obtain ⟨s, hs, hsum⟩ := hsub.mpr ⟨A, hsumA⟩
    rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
    · exact ⟨s, hs, hsum⟩
    · exact ⟨r, hr, by simpa using hsum⟩
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨A, ha⟩ := hsub.mp ⟨s, hs.cons 0, hsum⟩
    have htotal := (Finset.sum_add_sum_compl A w).trans htot
    exact ⟨A, ha.le, by change (∑ v ∈ Aᶜ, w v) ≤ as.sum; omega⟩

/-! ## Computing the encoded star -/

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

private def edgeFrame (p : Bits) : Bits := delimit (false :: delimit p)

private lemma edgeFrame_encode (j : ℕ) :
    edgeFrame (encodeNat j) = delimit (bitEncode ((0, j, 0) : ℕ × ℕ × ℕ)) := by
  change delimit (false :: delimit (encodeNat j)) =
    delimit (false :: (delimit (encodeNat j) ++ []))
  rw [List.append_nil]

-- The two frames hold the next vertex number and the remaining weights. The suffix accumulates
-- the encoded edges. When all weight frames have been consumed, the state is fixed.
private def emitStep (s : Bits) : Bits :=
  let r := afterFrame s
  let todo := firstFrame r
  let j := firstFrame s
  if todo.isEmpty then s else
    delimit (encodeNat (decodeNat j + 1)) ++
      (delimit (afterFrame todo) ++ (afterFrame r ++ edgeFrame j))

private lemma poly_emitStep : IsPolyTime emitStep := by
  have hj := polyFirstFrame
  have hr := polyAfterFrame
  have ht := hr.comp hj
  have he : IsPolyTime edgeFrame := by
    exact (polyAppend (polyConst [false]) polyDelimit).comp polyDelimit
  exact FrameLoop.polyIte (ht.comp polyIsEmpty) isPolyTime_id
    (polyPack (polyEncodeAdd hj (polyConst [true])) (polyPack (ht.comp hr)
      (polyAppend (hr.comp hr) (hj.comp he))))

private lemma emitStep_bounds (s : Bits) :
    (firstFrame (emitStep s)).length ≤ (firstFrame s).length + 2 ∧
    (emitStep s).length ≤ s.length + 4 * (firstFrame s).length + 11 := by
  have hsucc : (encodeNat (decodeNat (firstFrame s) + 1)).length ≤ (firstFrame s).length + 2 := by
    have h := FramedCNF.length_normalizeNat_le (firstFrame s)
    rw [FramedCNF.normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at h
    have hv := Nat.size_le.mp h
    rw [BinaryNatEncoding.length_encodeNat, Nat.size_le, pow_succ]
    omega
  have hs := length_frames s
  have hr := length_frames (afterFrame s)
  have ht := length_afterFrame_le (firstFrame (afterFrame s))
  dsimp only [emitStep]
  split
  · omega
  · simp only [firstFrame_delimit, List.length_append, length_delimit, edgeFrame, List.length_cons]
    omega

private lemma emitIter_bound (s : Bits) (k : ℕ) (hk : k ≤ (bitEncode s).length + 1) :
    (bitEncode (emitStep^[k] s)).length ≤ 100 * ((bitEncode s).length + 1) ^ 2 := by
  let N := (bitEncode s).length + 1
  have hs : s.length ≤ N := by simp [N, length_bitEncode_bits]; omega
  have hi : ∀ j, (firstFrame (emitStep^[j] s)).length ≤ s.length + 2 * j := by
    intro j
    induction j with
    | zero =>
      have := length_frames s
      simpa using (show (firstFrame s).length ≤ s.length by omega)
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := (emitStep_bounds (emitStep^[j] s)).1
      omega
  have hb : ∀ j ≤ N, (emitStep^[j] s).length ≤ s.length + j * (23 * N) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', Nat.succ_mul]
      have h₁ := ih (Nat.le_of_succ_le hj)
      have h₂ := hi j
      have h₃ := (emitStep_bounds (emitStep^[j] s)).2
      have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
      omega
  have hmul := Nat.mul_le_mul_right (23 * N) (show k ≤ N from hk)
  have hlim := hb k hk
  rw [length_bitEncode_bits]
  change 3 * (emitStep^[k] s).length ≤ 100 * N ^ 2
  have hN : N ≤ N * N := by
    simpa using Nat.mul_le_mul_left N (show 1 ≤ N by exact Nat.succ_le_succ (Nat.zero_le _))
  calc
    _ ≤ 3 * (N + N * (23 * N)) := by omega
    _ ≤ 100 * N ^ 2 := by nlinarith only [hN]

-- The loop reuses the iteration machine. Its running-time polynomial uses the quadratic
-- bound on intermediate strings, since each emitted edge contains a binary vertex number.
open Turing TM2Iteration TM2Composition Function Polynomial in
private lemma poly_emitIter :
    IsPolyTime (fun s : Bits => emitStep^[(bitEncode s).length + 1] s) := by
  obtain ⟨h⟩ : Nonempty (TM2ComputableInPolyTime
      (bitEncode (α := Bits)) (bitEncode (α := Bits)) emitStep) := poly_emitStep
  let B : Polynomial ℕ := C 100 * (Polynomial.X + 1) ^ 2
  refine ⟨{
    tm := iterTM h.tm (glue h h)
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := C 4 * Polynomial.X + C 2 + (Polynomial.X + 1) * (h.time.comp B + C 4 * B + C 3)
    outputsFun := fun s => Classical.choice ?_
  }⟩
  let xs := inp h s
  let n := (bitEncode s).length
  have hn : xs.length = n := by simp [xs, inp, n]
  have hlen : ∀ k ≤ n + 1, (bitEncode (emitStep^[k] s)).length ≤ B.eval n := by
    intro k hk
    simpa [B, n] using emitIter_bound s k hk
  obtain ⟨t, ht, hrun⟩ := run_loop h (B.eval n) n s xs.reverse (by simp [hn]) hlen
  have hcount := cnt_loop (glue h h) xs h.tm.initialState none (initList h.tm xs).stk
    [] [] (initList_stk_self xs)
  have hreset := rst_loop (glue h h) xs.reverse h.tm.initialState none (fun _ => [])
    xs.reverse
  rw [List.append_nil, update_initList_stk] at hcount
  rw [List.reverse_reverse, List.append_nil, update_nil_eq_initList] at hreset
  refine ⟨⟨⟨t + ((2 * xs.reverse.length + 1) + (2 * xs.length + 1)), ?_⟩, ?_⟩⟩
  · change (flip bind (iterTM h.tm (glue h h)).step)^[_]
        (some (initList (iterTM h.tm (glue h h)) xs)) =
        some (haltList (iterTM h.tm (glue h h)) (out h (emitStep^[n + 1] s)))
    erw [initList_iterTM, haltList_iterTM]
    let F := flip bind (TM2.step (prog h.tm (glue h h)))
    change F^[_] _ = _
    erw [Function.iterate_add_apply F t,
      Function.iterate_add_apply F (2 * xs.reverse.length + 1), hcount, hreset]
    exact hrun
  · change _ ≤ (C 4 * Polynomial.X + C 2 +
      (Polynomial.X + 1) * (h.time.comp B + C 4 * B + C 3)).eval n
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_comp, List.length_reverse, hn]
    omega

private lemma emitIter_frames (ps : List Bits) (j : ℕ) (acc : Bits) (k : ℕ)
    (hk : ps.length ≤ k) :
    emitStep^[k] (delimit (encodeNat j) ++ (delimit (ps.flatMap delimit) ++ acc)) =
      delimit (encodeNat (j + ps.length)) ++
        (delimit [] ++ (acc ++ bitEncode ((List.range' j ps.length).map
          fun a => ((0, a, 0) : ℕ × ℕ × ℕ)))) := by
  induction ps generalizing j acc k with
  | nil =>
    have hfix : emitStep (delimit (encodeNat j) ++ (delimit [] ++ acc)) =
        delimit (encodeNat j) ++ (delimit [] ++ acc) := by simp [emitStep]
    have hnil : bitEncode ([] : List (ℕ × ℕ × ℕ)) = [] := rfl
    simpa [hnil] using Function.iterate_fixed hfix k
  | cons p ps ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hstep : emitStep (delimit (encodeNat j) ++
          (delimit ((p :: ps).flatMap delimit) ++ acc)) =
          delimit (encodeNat (j + 1)) ++
            (delimit (ps.flatMap delimit) ++ (acc ++ edgeFrame (encodeNat j))) := by
        have he : (delimit p ++ ps.flatMap delimit).isEmpty = false := by
          cases p <;> rfl
        simp [emitStep, he, decode_encodeNat]
      simp only [List.length_cons] at hk ⊢
      rw [Function.iterate_succ_apply, hstep, ih _ _ _ (Nat.le_of_succ_le_succ hk),
        List.range'_succ, List.map_cons, DenseSAT.Converter.bitEncode_cons, edgeFrame_encode]
      simp only [List.append_assoc]
      rw [show j + 1 + ps.length = j + (ps.length + 1) by omega]

private def seed (raw : Bits) : Bits := delimit (encodeNat 1) ++ delimit raw

private abbrev emitted : Bits → Bits :=
  (fun s => emitStep^[(bitEncode s).length + 1] s) ∘ seed

private lemma poly_emitted : IsPolyTime emitted := by
  have hinit : IsPolyTime seed := polyPack (polyConst (encodeNat 1)) polyDelimit
  exact hinit.comp poly_emitIter

private def objective : Bits := bitEncode ((1, 0, 2) : ℕ × ℕ × ℕ)

private def reframe (x : Bits) : Bits :=
  let raw := afterFrame x
  let edges := emitted raw
  delimit (firstFrame edges) ++
    (delimit (afterFrame (afterFrame edges)) ++
      (delimit (false :: raw) ++ (delimit (firstFrame x) ++ objective)))

private lemma poly_reframe : IsPolyTime reframe := by
  have he := polyAfterFrame.comp poly_emitted
  exact polyPack (he.comp polyFirstFrame) (polyPack ((he.comp polyAfterFrame).comp polyAfterFrame)
    (polyPack (polyAppend (polyConst [false]) polyAfterFrame)
      (polyPack polyFirstFrame (polyConst objective))))

private lemma reframe_encodeSS (xs : List ℕ) (q : ℕ) :
    reframe (encodeSS xs q) = bitEncode (routing xs q) := by
  let ps := xs.map encodeNat
  let raw := ps.flatMap delimit
  let s := delimit (encodeNat 1) ++ delimit raw
  have hraw : xs.flatMap (fun a => delimit (encodeNat a)) = raw := by
    simp [raw, ps, List.flatMap_map]
  have hs : ps.length ≤ (bitEncode s).length + 1 := by
    have hl := SSVerify.length_le_flatMap xs
    rw [hraw] at hl
    simp only [s, length_bitEncode_bits, List.length_append, length_delimit, ps, List.length_map]
    omega
  have he := emitIter_frames ps 1 [] _ hs
  have hem : emitted raw = delimit (encodeNat (xs.length + 1)) ++
      (delimit [] ++ bitEncode (starEdges xs.length)) := by
    change emitStep^[(bitEncode s).length + 1] s = _
    simpa [s, ps, starEdges, Nat.add_comm 1 xs.length] using he
  have hbits : raw = bitEncode xs := by
    change (xs.map encodeNat).flatMap delimit = ((xs.map bitEncode).map delimit).flatten
    simp [List.flatMap_def, Function.comp_def, BinaryNatEncoding.bitEncode_nat]
  have hweights : false :: raw = bitEncode (0 :: xs) := by
    rw [hbits, DenseSAT.Converter.bitEncode_cons]
    rfl
  simp only [reframe, encodeSS, hraw, afterFrame_delimit, firstFrame_delimit, hem, hweights]
  rfl

private def reduce (x : Bits) : Bits :=
  if (undelimitBlocks x).isSome then reframe (Partition.reduceToSubsetSum x) else []

private lemma poly_reduce : IsPolyTime reduce :=
  FrameLoop.polyIte polyUndelimitBlocksIsSome
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp poly_reframe) (polyConst [])

private lemma reduce_correct (x : Bits) :
    Partition.partitionDec x = capacitatedVehicleRoutingTreesDec (reduce x) := by
  classical
  have hguard : (undelimitBlocks x).isSome = (bitDecode (α := List ℕ) x).isSome := by
    simp [decode_list_nat]
  rw [reduce, hguard, Partition.partitionDec]
  cases hd : bitDecode (α := List ℕ) x with
  | none => rfl
  | some as =>
    simp only [Option.isSome_some, ↓reduceIte, Partition.reduceToSubsetSum, hd, reframe_encodeSS,
      capacitatedVehicleRoutingTreesDec, bitDecode_bitEncode,
      routing_wellFormed, true_and, routing_partition]

/-- **SAT reduces to CAPACITATED VEHICLE ROUTING ON TREES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Labbé, Laporte and Mercure (1991). -/
public theorem satDec_polyManyOneRed_capacitatedVehicleRoutingTrees :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec capacitatedVehicleRoutingTreesDec :=
  (Partition.partition_npComplete.2 _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, poly_reduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTrees
