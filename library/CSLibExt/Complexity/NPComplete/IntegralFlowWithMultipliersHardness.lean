/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntegralFlowWithMultipliersDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.GetD

/-!
# SAT reduces to INTEGRAL FLOW WITH MULTIPLIERS

We use the reduction from VERTEX COVER to SUBSET-SUM in `Karp.SubsetSumComplete`. As in
`Karp.CardinalitySubsetSum`, we only need correctness of the next map on canonical SUBSET-SUM
encodings: `reduceSS` emits one on every bit string, even a malformed one.

The following construction is derived here. Discard zero weights. For a positive target `t`,
give each remaining weight `a` its own vertex with multiplier `a`. A unit-capacity arc from
the source selects the weight; the only outgoing arc leads to a collector with multiplier one.
Its single arc to the sink has capacity `t`, also the required flow. Thus the collector receives
exactly `t` units. For target zero we use a fixed yes-instance.

A loop over the framed weights emits the two lists of arcs, numbering the vertices with a
binary counter. A quadratic workspace bound makes the loop an instance of `IsPolyTime.iterate`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowWithMultipliers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.Karp

/-! ### The network: source 0, sink 1, collector 2 and item vertices starting at 3 -/

private abbrev Arc := ℕ × ℕ × ℕ

private def entries (w : List ℕ) : List Arc := w.mapIdx fun j _ => (0, j + 3, 1)

private def exits (w : List ℕ) : List Arc := w.mapIdx fun j a => (j + 3, 2, a)

private def arcs (w : List ℕ) (t : ℕ) : List Arc :=
  (entries w ++ exits w) ++ [(2, 1, t)]

private def network (w : List ℕ) (t : ℕ) : IntegralFlowWithMultipliersInstance :=
  (w.length + 3, 0, 1, arcs w t, 1 :: 1 :: 1 :: w, t)

private theorem network_wellFormed {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {t : ℕ} (ht : 0 < t) :
    WellFormed (network w t) := by
  simp only [network, WellFormed, arcs, entries, exits, List.length_cons]
  refine ⟨by omega, by omega, by decide, ?_, ?_, trivial, ?_, ht⟩
  · intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | ha) | rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      rw [List.getElem_mapIdx]
      rw [List.length_mapIdx] at hi
      dsimp
      omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      rw [List.getElem_mapIdx]
      rw [List.length_mapIdx] at hi
      have := hw _ (List.getElem_mem hi)
      dsimp
      omega
    · dsimp
      omega
  · rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, by simp, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro i j hij
      simpa [Fin.ext_iff] using hij
    · rw [List.nodup_iff_injective_getElem]
      intro i j hij
      simpa [Fin.ext_iff] using hij
    · rintro a ha b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      simp
    · intro a ha b hb
      simp only [List.map_singleton, List.mem_singleton] at hb
      subst b
      rcases List.mem_append.mp ha with ha | ha <;>
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha <;> simp
  · rintro (_ | _ | _ | j) hv h0 h1
    · contradiction
    · contradiction
    · exact Nat.zero_lt_one
    · simp only [List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hw _ (List.getElem_mem _)

private theorem arcs_length (w : List ℕ) (t : ℕ) :
    (arcs w t).length = w.length + w.length + 1 := by
  simp [arcs, entries, exits, Nat.add_assoc]

private theorem entry_at {w : List ℕ} {j : ℕ} (hj : j < w.length) (t : ℕ) :
    (arcs w t).getD j (0, 0, 0) = (0, j + 3, 1) := by
  rw [arcs, List.getD_append _ _ _ _ (by simp [entries, exits]; omega),
    List.getD_append _ _ _ _ (by simp [entries, hj]),
    List.getD_eq_getElem _ _ (by simp [entries, hj])]
  simp [entries]

private theorem exit_at {w : List ℕ} {j : ℕ} (hj : j < w.length) (t : ℕ) :
    (arcs w t).getD (w.length + j) (0, 0, 0) = (j + 3, 2, w.getD j 0) := by
  rw [arcs, List.getD_append _ _ _ _ (by simp [entries, exits, hj]),
    List.getD_append_right _ _ _ _ (by simp [entries])]
  simp only [entries, exits, List.length_mapIdx, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_mapIdx,
    List.getD_eq_getElem _ _ hj]

private theorem final_at (w : List ℕ) (t : ℕ) :
    (arcs w t).getD (w.length + w.length) (0, 0, 0) = (2, 1, t) := by
  rw [arcs, List.getD_append_right _ _ _ _ (by simp [entries, exits])]
  simp [entries, exits]

-- Split a sum indexed by arc positions into the two lists of item arcs and the final arc.
private theorem sum_arcs (w : List ℕ) (t : ℕ) (g : ℕ → Arc → ℕ) :
    ∑ k ∈ Finset.range (arcs w t).length, g k ((arcs w t).getD k (0, 0, 0)) =
      (∑ j ∈ Finset.range w.length, g j (0, j + 3, 1)) +
      (∑ j ∈ Finset.range w.length, g (w.length + j) (j + 3, 2, w.getD j 0)) +
      g (w.length + w.length) (2, 1, t) := by
  rw [arcs_length, Finset.sum_range_succ, Finset.sum_range_add, final_at]
  congr 2
  · exact Finset.sum_congr rfl fun j hj => by rw [entry_at (Finset.mem_range.mp hj)]
  · exact Finset.sum_congr rfl fun j hj => by rw [exit_at (Finset.mem_range.mp hj)]

private theorem item_flow {w : List ℕ} {j : ℕ} (hj : j < w.length) (t : ℕ) (f : ℕ → ℕ) :
    inflow (network w t) f (j + 3) = f j ∧
    outflow (network w t) f (j + 3) = f (w.length + j) := by
  unfold inflow outflow network
  rw [Finset.sum_filter, Finset.sum_filter,
    sum_arcs w t (fun k a => if a.2.1 = j + 3 then f k else 0),
    sum_arcs w t (fun k a => if a.1 = j + 3 then f k else 0)]
  simp [Finset.sum_ite_eq', hj]

private theorem collector_flow (w : List ℕ) (t : ℕ) (f : ℕ → ℕ) :
    inflow (network w t) f 2 = (∑ j ∈ Finset.range w.length, f (w.length + j)) ∧
    outflow (network w t) f 2 = f (w.length + w.length) := by
  unfold inflow outflow network
  rw [Finset.sum_filter, Finset.sum_filter,
    sum_arcs w t (fun k a => if a.2.1 = 2 then f k else 0),
    sum_arcs w t (fun k a => if a.1 = 2 then f k else 0)]
  simp

private theorem sink_flow (w : List ℕ) (t : ℕ) (f : ℕ → ℕ) :
    inflow (network w t) f 1 = f (w.length + w.length) ∧ outflow (network w t) f 1 = 0 := by
  unfold inflow outflow network
  rw [Finset.sum_filter, Finset.sum_filter,
    sum_arcs w t (fun k a => if a.2.1 = 1 then f k else 0),
    sum_arcs w t (fun k a => if a.1 = 1 then f k else 0)]
  simp

private theorem network_feasible (w : List ℕ) (t : ℕ) :
    IntegralFlowWithMultipliersFeasible (network w t) ↔
      ∃ l : List ℕ, l.Sublist w ∧ l.sum = t := by
  have positions := List.exists_sublist_map_sum_eq_iff (List.range w.length)
    List.nodup_range (fun j => w.getD j 0) t
  rw [EmitClique.map_getD_range] at positions
  rw [positions]
  constructor
  · rintro ⟨f, cap, balance, demand⟩
    change ∀ k < (arcs w t).length, f k ≤ ((arcs w t).getD k (0, 0, 0)).2.2 at cap
    rw [arcs_length] at cap
    have bound := cap (w.length + w.length) (by omega)
    rw [final_at] at bound
    change (t : ℤ) ≤ (inflow (network w t) f 1 : ℤ) - outflow (network w t) f 1 at demand
    rw [(sink_flow w t f).1, (sink_flow w t f).2] at demand
    have collect := balance 2 (by simp [network]) (by simp [network]) (by simp [network])
    rw [(collector_flow w t f).1, (collector_flow w t f).2] at collect
    change 1 * _ = _ at collect
    rw [one_mul] at collect
    have total : (∑ j ∈ Finset.range w.length, f (w.length + j)) = t := by
      change f (w.length + w.length) ≤ t at bound
      omega
    refine ⟨(Finset.range w.length).filter (fun j => f j = 1),
      fun j hj => List.mem_range.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hj).1), ?_⟩
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl ?_) total
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h := balance (j + 3) (by simp [network, hj']) (by simp [network]) (by simp [network])
    rw [(item_flow hj' t f).1, (item_flow hj' t f).2] at h
    change w.getD j 0 * f j = f (w.length + j) at h
    have unit := cap j (by omega)
    rw [entry_at hj'] at unit
    change f j ≤ 1 at unit
    rw [← h]
    rcases show f j = 0 ∨ f j = 1 by omega with hj0 | hj1
    · simp [hj0]
    · simp [hj1]
  · rintro ⟨S, hS, hsum⟩
    -- At a selected position the two arcs carry one unit and the full weight, respectively.
    let f (k : ℕ) := if k < w.length then (if k ∈ S then 1 else 0)
      else if k < w.length + w.length then
        (if k - w.length ∈ S then w.getD (k - w.length) 0 else 0) else t
    have enter (j : ℕ) (hj : j < w.length) : f j = if j ∈ S then 1 else 0 := by
      simp [f, hj]
    have leave (j : ℕ) (hj : j < w.length) :
        f (w.length + j) = if j ∈ S then w.getD j 0 else 0 := by
      simp [f, hj]
    have last : f (w.length + w.length) = t := by simp [f]
    refine ⟨f, ?_, ?_, ?_⟩
    · change ∀ k < (arcs w t).length, f k ≤ ((arcs w t).getD k (0, 0, 0)).2.2
      rw [arcs_length]
      intro k hk
      by_cases h : k < w.length
      · rw [entry_at h, enter k h]
        split <;> simp
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · rw [final_at, last]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
        have hj : j < w.length := by omega
        rw [exit_at hj, leave j hj]
        split <;> simp
    · rintro (_ | _ | _ | j) hv h0 h1
      · exact (h0 rfl).elim
      · exact (h1 rfl).elim
      · rw [(collector_flow w t f).1, (collector_flow w t f).2, last]
        change 1 * _ = t
        rw [one_mul, Finset.sum_congr rfl (fun j hj => leave j (Finset.mem_range.mp hj)),
          ← Finset.sum_filter]
        have heq : (Finset.range w.length).filter (· ∈ S) = S := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
          exact fun hj => List.mem_range.mp (hS j hj)
        rwa [heq]
      · have hj : j < w.length := Nat.lt_of_add_lt_add_right hv
        rw [(item_flow hj t f).1, (item_flow hj t f).2, enter j hj, leave j hj]
        change w.getD j 0 * _ = _
        split <;> simp
    · change (t : ℤ) ≤ (inflow (network w t) f 1 : ℤ) - outflow (network w t) f 1
      rw [(sink_flow w t f).1, (sink_flow w t f).2, last]
      simp

/-! ### Writing the two lists of arcs -/

open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap delimit_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open MetaMathlibExt.BinaryNatEncoding (bitEncode_nat length_encodeNat)

private abbrev Bits := List Bool

-- The four fields hold the unprocessed weights, the next vertex number, and the two outputs.
private def fields (r i x y : Bits) : Bits :=
  delimit r ++ (delimit i ++ (delimit x ++ y))

private def tape (p r : List ℕ) : Bits :=
  fields (bitEncode r) (encodeNat (p.length + 3)) (bitEncode (entries p)) (bitEncode (exits p))

private def edge (u v c : Bits) : Bits := delimit (delimit u ++ (delimit v ++ c))

private theorem edge_encode (u v c : ℕ) :
    delimit (bitEncode (u, v, c)) = edge (encodeNat u) (encodeNat v) (encodeNat c) := rfl

private def advance (s : Bits) : Bits :=
  let r := firstFrame s
  let i := firstFrame (afterFrame s)
  let x := firstFrame (afterFrame (afterFrame s))
  let y := afterFrame (afterFrame (afterFrame s))
  if r.isEmpty then s else
    fields (afterFrame r) (SSVerify.incB true i)
      (x ++ edge (encodeNat 0) i (encodeNat 1))
      (y ++ edge i (encodeNat 2) (firstFrame r))

private theorem advance_done (p : List ℕ) : advance (tape p []) = tape p [] := by
  unfold advance tape fields
  simp only [firstFrame_delimit, show bitEncode ([] : List ℕ) = [] from rfl]
  rfl

private theorem edges_snoc (p : List ℕ) (a : ℕ) :
    bitEncode (entries (p ++ [a])) = bitEncode (entries p) ++
      edge (encodeNat 0) (encodeNat (p.length + 3)) (encodeNat 1) ∧
    bitEncode (exits (p ++ [a])) = bitEncode (exits p) ++
      edge (encodeNat (p.length + 3)) (encodeNat 2) (encodeNat a) := by
  simp only [entries, exits, List.mapIdx_append, List.mapIdx_singleton, Nat.zero_add,
    bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_singleton, edge_encode, and_self]

private theorem advance_cons (p r : List ℕ) (a : ℕ) :
    advance (tape p (a :: r)) = tape (p ++ [a]) r := by
  have hne : (bitEncode (a :: r)).isEmpty = false := by
    rw [bitEncode_cons]
    simp [delimit_eq]
  simp only [advance, tape, fields, firstFrame_delimit, afterFrame_delimit, hne,
    Bool.false_eq_true, ↓reduceIte, SSVerify.incB_encodeNat, Bool.toNat_true,
    (edges_snoc p a).1, (edges_snoc p a).2, List.length_append, List.length_singleton]
  rw [bitEncode_cons, firstFrame_delimit, afterFrame_delimit, bitEncode_nat]

private theorem polyAdvance : IsPolyTime advance := by
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have inc : IsPolyTime (SSVerify.incB true) := by
    let step (c b : Bool) := (b && c, [b ^^ c])
    let finish (c : Bool) := if c then [true] else []
    have he (c : Bool) (u : Bits) : scan step finish c u = SSVerify.incB c u := by
      induction u generalizing c with
      | nil => rfl
      | cons b u ih => simp [scan, step, SSVerify.incB, ih]
    rw [← funext (he true)]
    exact polyScan _ _ _
  have i := polyAfterFrame.comp polyFirstFrame
  have rest := polyAfterFrame.comp polyAfterFrame
  exact polyIte (polyFirstFrame.comp polyIsEmpty) hid
    (polyPack (polyFirstFrame.comp polyAfterFrame) (polyPack (i.comp inc)
      (polyPack (polyAppend (rest.comp polyFirstFrame)
        ((polyPack (polyConst _) (polyPack i (polyConst _))).comp polyDelimit))
        (polyAppend (rest.comp polyAfterFrame)
          ((polyPack i (polyPack (polyConst _) (polyFirstFrame.comp polyFirstFrame))).comp
            polyDelimit)))))

-- Keep the workspace at a fixed length even on malformed states. Only the first frame matters.
private def fit (n : ℕ) (s : Bits) : Bits :=
  (delimit s ++ List.replicate n false).take n

private theorem length_fit (n : ℕ) (s : Bits) : (fit n s).length = n := by
  simp [fit]

private theorem read_fit {n : ℕ} {s : Bits} (h : (delimit s).length ≤ n) :
    firstFrame (fit n s) = s := by
  rw [fit, List.take_append, List.take_of_length_le h, firstFrame_delimit]

/-- If `f` is polynomial-time, so is framing `f x` and padding it with zeros or truncating it
to length `q.eval x.length`, for any polynomial `q` with natural coefficients. The truncation
uses the zero-word XOR technique from `CSLibExt.Computability.Complexity.NPHardInBPP`
(`polyTrimCoins`). -/
private theorem polyFit (q : Polynomial ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun x => fit (q.eval x.length) (f x) := by
  have h := (polyPair (polySize q) (polyPack hf (polySize q))).comp
    ZipXor.isPolyTime_zipWith_xor
  have he (n : ℕ) (u : Bits) : List.zipWith xor (List.replicate n false) u = u.take n := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp
  simpa only [Function.comp_def, he, fit] using h

private def step (s : Bits) := fit s.length (advance (firstFrame s))

private theorem polyStep : IsPolyTime step := by
  unfold step
  simpa only [Polynomial.eval_X, Function.comp_def] using
    polyFit Polynomial.X (polyFirstFrame.comp polyAdvance)

-- Moving a weight to the output costs only the extra vertex labels and framing: the bits of
-- the weight itself occupied at least as much space in the list of pending weights.
private theorem tape_growth (p r : List ℕ) (a : ℕ) :
    (delimit (tape (p ++ [a]) r)).length ≤
      (delimit (tape p (a :: r))).length + (32 * p.length + 160) := by
  have h₁ : (p.length + 3).size ≤ p.length + 3 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h₂ : (p.length + 1 + 3).size ≤ p.length + 1 + 3 := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [tape, fields, (edges_snoc p a).1, (edges_snoc p a).2, bitEncode_cons,
    bitEncode_nat, edge, List.length_append, List.length_singleton, length_delimit,
    length_encodeNat, show Nat.size 0 = 0 from rfl, show Nat.size 1 = 1 from rfl,
    show Nat.size 2 = 2 from rfl]
  omega

-- The workspace reserves `32 * n + 160` bits for each pending weight. This pays for
-- `tape_growth` at each step, so no reachable tape is ever truncated by `fit`.
private theorem iterate_tape (n k : ℕ) (p r : List ℕ) (s : Bits)
    (ht : firstFrame s = tape p r) (hk : r.length ≤ k) (hn : p.length + r.length ≤ n)
    (hs : (delimit (tape p r)).length + (32 * n + 160) * r.length ≤ s.length) :
    firstFrame (step^[k] s) = tape (p ++ r) [] := by
  induction k generalizing p r s with
  | zero =>
    have hr := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
    simp [ht, hr]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases r with
    | nil =>
      apply ih p [] (step s) _ (Nat.zero_le _) hn
      · rwa [step, length_fit]
      · rw [step, ht, advance_done, read_fit (by simpa using hs)]
    | cons a r =>
      rw [List.length_cons] at hk hn hs
      rw [Nat.mul_succ] at hs
      have hnext : (delimit (tape (p ++ [a]) r)).length + (32 * n + 160) * r.length ≤
          s.length := by
        have := tape_growth p r a
        omega
      have he : firstFrame (step s) = tape (p ++ [a]) r := by
        rw [step, ht, advance_cons, read_fit (by omega)]
      rw [ih (p ++ [a]) r (step s) he (by omega)
        (by rw [List.length_append, List.length_singleton]; omega) (by rwa [step, length_fit])]
      simp

private noncomputable def space : Polynomial ℕ :=
  let X := Polynomial.X
  (Polynomial.C 32 * X + Polynomial.C 160) * X + Polynomial.C 4 * X + Polynomial.C 32

private noncomputable def initial (w : Bits) : Bits :=
  fit (space.eval w.length) (fields w (encodeNat 3) [] [])

private noncomputable def generate (w : Bits) : Bits :=
  firstFrame (step^[(bitEncode (initial w)).length + 1] (initial w))

private theorem polyGenerate : IsPolyTime generate := by
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hi : IsPolyTime initial := polyFit space (polyPack hid
    (polyPack (polyConst (encodeNat 3)) (polyPack (polyConst []) (polyConst []))))
  have loop := polyStep.iterate 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits, step, length_fit, Nat.add_zero]
  exact (hi.comp loop).comp polyFirstFrame

private theorem generate_encode (w : List ℕ) : generate (bitEncode w) = tape w [] := by
  let n := (bitEncode w).length
  have hw : w.length ≤ n := by
    simpa only [n, bitEncode_eq_flatMap, bitEncode_nat] using SSVerify.length_le_flatMap w
  have hinit : (delimit (tape [] w)).length ≤ 4 * n + 32 := by
    change (delimit (fields (bitEncode w) (encodeNat 3) [] [])).length ≤ _
    simp only [n, fields, length_delimit, List.length_append, List.length_nil,
      show (encodeNat 3).length = 2 from rfl]
    omega
  have hspace : space.eval n = (32 * n + 160) * n + 4 * n + 32 := by simp [space]
  have hs : (delimit (tape [] w)).length + (32 * n + 160) * w.length ≤ space.eval n := by
    rw [hspace]
    have := Nat.mul_le_mul_left (32 * n + 160) hw
    omega
  have hi : initial (bitEncode w) = fit (space.eval n) (tape [] w) := rfl
  unfold generate
  rw [hi]
  apply iterate_tape n _ [] w
  · exact read_fit (by omega)
  · rw [length_bitEncode_bits, length_fit, hspace]
    omega
  · simpa using hw
  · rwa [length_fit]

/-! ### From the canonical SUBSET-SUM encoding to the network encoding -/

-- Dropping the terminator of an empty frame removes a zero weight.
private def dropZeros : Bits → Bits :=
  blocks [] (fun b => [true, b]) (fun b => if b = none then [] else [false])

private theorem dropZeros_encode (w : List ℕ) :
    dropZeros (bitEncode w) = bitEncode (w.filter (· != 0)) := by
  induction w with
  | nil => simp [dropZeros, bitEncode_eq_flatMap]
  | cons a w ih =>
    unfold dropZeros at ih ⊢
    rw [bitEncode_cons, bitEncode_nat, blocks_frame, ih]
    by_cases ha : a = 0
    · subst a
      simp [show encodeNat 0 = [] from rfl]
    · have he : encodeNat a ≠ [] := by
        rw [ne_eq, ← decodeNat_eq_zero_iff, decode_encodeNat]
        exact ha
      rw [List.filter_cons_of_pos (by simp [ha]), bitEncode_cons, bitEncode_nat, delimit_eq]
      simp [he]

private noncomputable def assemble (w t : Bits) : Bits :=
  let s := afterFrame (generate w)
  let i := firstFrame s
  let x := firstFrame (afterFrame s)
  let y := afterFrame (afterFrame s)
  let es := (x ++ y) ++ edge (encodeNat 2) (encodeNat 1) t
  let h := bitEncode ([1, 1, 1] : List ℕ) ++ w
  delimit i ++ (delimit (encodeNat 0) ++ (delimit (encodeNat 1) ++
    (delimit es ++ (delimit h ++ t))))

private theorem assemble_encode (w : List ℕ) (t : ℕ) :
    assemble (bitEncode w) (encodeNat t) = bitEncode (network w t) := by
  have hes : bitEncode (arcs w t) = (bitEncode (entries w) ++ bitEncode (exits w)) ++
      edge (encodeNat 2) (encodeNat 1) (encodeNat t) := by
    simp only [arcs, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_singleton,
      edge_encode]
  have hh : bitEncode ([1, 1, 1] : List ℕ) ++ bitEncode w = bitEncode (1 :: 1 :: 1 :: w) := by
    simp [bitEncode_eq_flatMap]
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (x : α) (y : β) :
      bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [assemble, generate_encode, tape, fields, afterFrame_delimit, firstFrame_delimit,
    ← hes, hh, network, pair, bitEncode_nat]

private noncomputable def convertSS (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then bitEncode (network [1] 1)
  else assemble (dropZeros (afterFrame s)) (firstFrame s)

private theorem polyConvertSS : IsPolyTime convertSS := by
  have w : IsPolyTime (fun s => dropZeros (afterFrame s)) :=
    polyAfterFrame.comp (polyBlocks _ _ _)
  have s := (w.comp polyGenerate).comp polyAfterFrame
  have x := (s.comp polyAfterFrame).comp polyFirstFrame
  have y := (s.comp polyAfterFrame).comp polyAfterFrame
  have last := (polyPack (polyConst (encodeNat 2))
    (polyPack (polyConst (encodeNat 1)) polyFirstFrame)).comp polyDelimit
  have h := polyAppend (polyConst (bitEncode ([1, 1, 1] : List ℕ))) w
  exact polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst _)
    (polyPack (s.comp polyFirstFrame) (polyPack (polyConst _) (polyPack (polyConst _)
      (polyPack (polyAppend (polyAppend x y) last) (polyPack h polyFirstFrame)))))

private theorem convertSS_correct (w : List ℕ) (t : ℕ) :
    subsetSumDec (encodeSS w t) = integralFlowWithMultipliersDec (convertSS (encodeSS w t)) := by
  have he : encodeSS w t = delimit (encodeNat t) ++ bitEncode w := by
    simp only [encodeSS, bitEncode_eq_flatMap, bitEncode_nat]
  rw [Bool.eq_iff_iff, subsetSumDec_encodeSS_eq_true, convertSS, he,
    firstFrame_delimit, afterFrame_delimit, dropZeros_encode, assemble_encode]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [ite_eq_left (by rfl)]
    have h := network_wellFormed (w := [1]) (by simp) (t := 1) (by decide)
    simp only [integralFlowWithMultipliersDec, bitDecode_bitEncode, decide_eq_true_eq,
      h, true_and, network_feasible]
    exact iff_of_true ⟨[], List.nil_sublist _, rfl⟩ ⟨[1], List.Sublist.refl _, rfl⟩
  · have hn : encodeNat t ≠ [] := by
      rw [ne_eq, ← decodeNat_eq_zero_iff, decode_encodeNat]
      exact ht.ne'
    have hw : ∀ a ∈ w.filter (· != 0), 0 < a := by
      intro a ha
      exact Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp ha).2)
    rw [ite_eq_right (by simpa using hn)]
    simp only [integralFlowWithMultipliersDec, bitDecode_bitEncode, decide_eq_true_eq,
      network_wellFormed hw ht, true_and, network_feasible]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨_, hl.filter (· != 0), List.sum_filter_bne_zero l⟩
    · rintro ⟨l, hl, hs⟩
      exact ⟨l, hl.trans (List.filter_sublist), hs⟩

/-- **SAT reduces to INTEGRAL FLOW WITH MULTIPLIERS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND33]; Sahni (1974). -/
public theorem satDec_polyManyOneRed_integralFlowWithMultipliers :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec integralFlowWithMultipliersDec := by
  apply ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans
  refine ⟨convertSS ∘ reduceSS, isPolyTime_reduceSS.comp polyConvertSS, fun x => ?_⟩
  rw [vertexCoverDec_eq_subsetSumDec_reduceSS, Function.comp_apply]
  unfold reduceSS
  split
  · split <;> exact convertSS_correct _ _
  · exact convertSS_correct [] 1

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowWithMultipliers
