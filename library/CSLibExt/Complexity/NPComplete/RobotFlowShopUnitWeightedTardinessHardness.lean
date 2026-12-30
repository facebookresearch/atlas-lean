/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardinessDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# SAT reduces to total weighted tardiness in the unit-time robot flow shop

The reduction is via binary PARTITION.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardiness

open Finset Partition

private def item (a : ℕ) : ℕ × ℕ × ℕ := (2 * a, a + 2, 2 * a)

private def target (xs : List ℕ) : RobotFlowShopUnitWeightedTardinessInstance :=
  ((1, xs.sum + 3, 2) :: xs.map item, 2 * xs.sum ^ 2 + xs.sum)

-- With positive transport times we can put both unit operations immediately adjacent
-- to each transport. The offset s is the transport start time minus one.
private theorem feasible_iff_offsets (I : RobotFlowShopUnitWeightedTardinessInstance)
    (ht : ∀ j, 0 < transportTime I j) :
    RobotFlowShopUnitWeightedTardinessFeasible I ↔
      ∃ s : Job I → ℕ,
        (∀ i j, i ≠ j → s i + transportTime I i ≤ s j ∨ s j + transportTime I j ≤ s i) ∧
        ∑ i, weight I i * (s i + 1 + transportTime I i + 1 - dueDate I i) ≤ I.2 := by
  constructor
  · rintro ⟨σ, ρ, ⟨-, hρ, hsep⟩, hcost⟩
    refine ⟨fun i => ρ i - 1, ?_, le_trans (sum_le_sum ?_) hcost⟩
    · intro i j hij
      have := (hρ i).1
      have := (hρ j).1
      have := hsep i j hij
      dsimp only
      omega
    · intro i _
      apply Nat.mul_le_mul_left
      have := hρ i
      dsimp only
      omega
  · rintro ⟨s, hsep, hc⟩
    let σ (m : Fin 2) (i : Job I) := if m = 0 then s i else s i + 1 + transportTime I i
    refine ⟨σ, fun i => s i + 1, ⟨⟨?_, fun _ => le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩, hc⟩
    · intro m
      refine ⟨?_, fun i j hij => hij⟩
      intro i j h
      by_contra hij
      have := hsep i j hij
      have := ht i
      have := ht j
      unfold σ at h
      split at h <;> omega
    · intro i j hij
      have := hsep i j hij
      dsimp only
      omega

variable {n : ℕ}

-- The pivot has offset b. Each other job lies wholly on one side of the pivot.
private def Fits (a : Fin n → ℕ) (T : ℕ) : Prop :=
  ∃ (b : ℕ) (s : Fin n → ℕ),
    (∀ i, b + 1 ≤ s i ∨ s i + 2 * a i ≤ b) ∧
    (∀ i j, i ≠ j → s i + 2 * a i ≤ s j ∨ s j + 2 * a j ≤ s i) ∧
    2 * (b - T) + ∑ i, 2 * a i * (s i + a i) ≤ 2 * T ^ 2 + T

/-- With positive entries, feasibility is equivalent to the offset constraints and cost in
`Fits`. The head-job indexing argument follows `CoupledTaskSchedulingHardness`. -/
private theorem target_iff (a : Fin n → ℕ) (T : ℕ) (hp : ∀ i, 0 < a i)
    (js : List (ℕ × ℕ × ℕ)) (hj : js = List.ofFn (item ∘ a)) :
    RobotFlowShopUnitWeightedTardinessFeasible ((1, T + 3, 2) :: js, 2 * T ^ 2 + T) ↔
      Fits a T := by
  have hn : js.length = n := by simp [hj]
  subst n
  have hjs : js.get = item ∘ a := List.ofFn_injective (by rwa [List.ofFn_get])
  let I : RobotFlowShopUnitWeightedTardinessInstance := ((1, T + 3, 2) :: js, 2 * T ^ 2 + T)
  have hs (i : Fin js.length) : I.1.get i.succ = item (a i) := congrFun hjs i
  have hz : I.1.get 0 = (1, T + 3, 2) := rfl
  have ht (j : Job I) : 0 < transportTime I j := by
    refine Fin.cases Nat.zero_lt_one (fun i => ?_) j
    rw [transportTime, hs]
    exact Nat.mul_pos (by decide) (hp i)
  rw [feasible_iff_offsets I ht, Fits]
  dsimp only [Job, I, transportTime, dueDate, weight, List.length_cons] at hs hz ⊢
  rw [Fin.exists_fin_succ_pi]
  refine exists_congr fun b => exists_congr fun s => ?_
  have h (i : Fin js.length) : s i + 1 + 2 * a i + 1 - (a i + 2) = s i + a i := by omega
  simp only [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    hz, hs, item, h, show b + 1 + 1 + 1 - (T + 3) = b - T by omega]
  simp [forall_and, or_comm, and_assoc, Ne.symm (Fin.succ_ne_zero _)]

-- A block starting no earlier than d takes at least twice its load and costs at
-- least 2L(d+L), where L is the sum of its entries.
private theorem block_bound (a s : Fin n → ℕ) (d : ℕ)
    (hsep : ∀ i j, i ≠ j → s i + 2 * a i ≤ s j ∨ s j + 2 * a j ≤ s i)
    (S : Finset (Fin n)) (hd : ∀ i ∈ S, d ≤ s i) :
    2 * (∑ i ∈ S, a i) * (d + ∑ i ∈ S, a i) ≤ ∑ i ∈ S, 2 * a i * (s i + a i) ∧
      ∀ t, d ≤ t → (∀ i ∈ S, s i + 2 * a i ≤ t) → d + 2 * ∑ i ∈ S, a i ≤ t := by
  induction S using Finset.induction_on_max_value s with
  | empty => simp
  | insert i S hi hmax ih =>
    obtain ⟨hc, hl⟩ := ih fun j hj => hd j (mem_insert_of_mem hj)
    have hdi := hd i (mem_insert_self ..)
    by_cases hz : a i = 0
    · simp only [sum_insert hi, hz, mul_zero, zero_mul, zero_add]
      exact ⟨hc, fun t ht hu => hl t ht fun j hj => hu j (mem_insert_of_mem hj)⟩
    have hstart := hl (s i) hdi fun j hj => by
      have := hmax j hj
      have := hsep j i (ne_of_mem_of_not_mem hj hi)
      omega
    simp only [sum_insert hi]
    constructor
    · refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left (2 * a i)
        (Nat.add_le_add_right hstart (a i))) hc)
      exact le_of_eq (by ring)
    · intro t _ hu
      have := hu i (mem_insert_self ..)
      omega

/-- A block can run without idle time from offset `d`, attaining both bounds in `block_bound`.
The induction appending one job at a time follows the serial scheduling argument in
`SchedulingToMinimizeWeightedCompletionTimeHardness`. -/
private theorem run_block (a : Fin n → ℕ) (d : ℕ) (S : Finset (Fin n)) :
    ∃ s : Fin n → ℕ,
      (∀ i ∈ S, d ≤ s i ∧ s i + 2 * a i ≤ d + 2 * ∑ j ∈ S, a j) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → s i + 2 * a i ≤ s j ∨ s j + 2 * a j ≤ s i) ∧
      ∑ i ∈ S, 2 * a i * (s i + a i) = 2 * (∑ i ∈ S, a i) * (d + ∑ i ∈ S, a i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => d, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨s, hs, hsep, hc⟩ := ih
    let r := Function.update s i (d + 2 * ∑ j ∈ S, a j)
    have hold (j) (hj : j ∈ S) : r j = s j :=
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    have hnew : r i = d + 2 * ∑ j ∈ S, a j := Function.update_self ..
    refine ⟨r, ?_, ?_, ?_⟩
    · intro j hj
      rw [sum_insert hi]
      rcases mem_insert.mp hj with rfl | hj
      · rw [hnew]; omega
      · rw [hold j hj]; have := hs j hj; omega
    · intro j hj k hk hjk
      rcases mem_insert.mp hj with rfl | hj' <;> rcases mem_insert.mp hk with rfl | hk'
      · contradiction
      · rw [hnew, hold k hk']; exact Or.inr (hs k hk').2
      · rw [hold j hj', hnew]; exact Or.inl (hs j hj').2
      · rw [hold j hj', hold k hk']; exact hsep j hj' k hk' hjk
    · have hrest : ∑ j ∈ S, 2 * a j * (r j + a j) = ∑ j ∈ S, 2 * a j * (s j + a j) :=
        sum_congr rfl fun j hj => by rw [hold j hj]
      rw [sum_insert hi, sum_insert hi, hnew, hrest, hc]
      ring

-- A pivot after load L adds one unit of waiting to every job in the second block.
private theorem block_cost (L R : ℕ) :
    2 * L * (0 + L) + 2 * R * (2 * L + 1 + R) = 2 * (L + R) ^ 2 + 2 * R := by ring

private theorem fits_iff_half (a : Fin n → ℕ) (T : ℕ) (ht : ∑ i, a i = T) :
    Fits a T ↔ ∃ S : Finset (Fin n), (∑ i ∈ S, a i) * 2 = T := by
  constructor
  · rintro ⟨b, s, hb, hsep, hc⟩
    let S := univ.filter fun i => s i + 2 * a i ≤ b
    have hm (i) : i ∈ S ↔ s i + 2 * a i ≤ b := by simp [S]
    obtain ⟨h₁, hl⟩ := block_bound a s 0 hsep S (fun _ _ => Nat.zero_le _)
    have hstart := hl b (Nat.zero_le _) fun i hi => (hm i).mp hi
    have h₂ := (block_bound a s (2 * (∑ i ∈ S, a i) + 1) hsep Sᶜ fun i hi => by
      have := (hb i).resolve_right (mt (hm i).mpr (mem_compl.mp hi))
      omega).1
    have hboth := Nat.add_le_add h₁ h₂
    have hsum := (sum_add_sum_compl S a).trans ht
    rw [block_cost, hsum, sum_add_sum_compl] at hboth
    exact ⟨S, by omega⟩
  · rintro ⟨S, hS⟩
    have hsum := (sum_add_sum_compl S a).trans ht
    let b := 2 * ∑ i ∈ S, a i
    obtain ⟨l, hl, hll, cl⟩ := run_block a 0 S
    obtain ⟨r, hr, hrr, cr⟩ := run_block a (b + 1) Sᶜ
    let s i := if i ∈ S then l i else r i
    have left (i) (hi : i ∈ S) : s i = l i := ite_eq_left hi
    have right (i) (hi : i ∈ Sᶜ) : s i = r i := ite_eq_right (mem_compl.mp hi)
    have ends (i) (hi : i ∈ S) : s i + 2 * a i ≤ b := by
      rw [left i hi]
      simpa only [zero_add] using (hl i hi).2
    have starts (i) (hi : i ∈ Sᶜ) : b + 1 ≤ s i := by rw [right i hi]; exact (hr i hi).1
    refine ⟨b, s, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ S
      · exact .inr (ends i hi)
      · exact .inl (starts i (mem_compl.mpr hi))
    · intro i j hij
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · rw [left i hi, left j hj]; exact hll i hi j hj hij
      · exact .inl ((ends i hi).trans (Nat.le_of_succ_le (starts j (mem_compl.mpr hj))))
      · exact .inr ((ends j hj).trans (Nat.le_of_succ_le (starts i (mem_compl.mpr hi))))
      · replace hi := mem_compl.mpr hi
        replace hj := mem_compl.mpr hj
        rw [right i hi, right j hj]
        exact hrr i hi j hj hij
    · have eq := congrArg₂ (· + ·) cl cr
      rw [block_cost, hsum] at eq
      rw [← sum_add_sum_compl S]
      refine le_of_eq ?_
      have he : (∑ i ∈ S, 2 * a i * (s i + a i)) + ∑ i ∈ Sᶜ, 2 * a i * (s i + a i) =
          2 * T ^ 2 + 2 * ∑ i ∈ Sᶜ, a i := by
        refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) eq
        · exact sum_congr rfl fun i hi => by rw [left i hi]
        · exact sum_congr rfl fun i hi => by rw [right i hi]
      rw [he]
      unfold b
      omega

/-- The pivot and one job per nonzero occurrence give a feasible instance precisely for a
yes-instance of PARTITION. The conversion between positions and
sublist sums follows `CoupledTaskSchedulingHardness`. -/
private theorem target_correct (xs : List ℕ) :
    RobotFlowShopUnitWeightedTardinessFeasible (target (xs.filter (· != 0))) ↔
      PartitionFeasible xs := by
  let ys := xs.filter (· != 0)
  have pos (i : Fin ys.length) : 0 < ys.get i := by
    exact Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp (ys.get_mem i)).2)
  have hj : ys.map item = List.ofFn (item ∘ ys.get) := by rw [← List.map_ofFn, List.ofFn_get]
  have ht : ∑ i, ys.get i = ys.sum := Fin.sum_univ_getElem ys
  rw [target, target_iff ys.get ys.sum pos _ hj, fits_iff_half _ _ ht]
  have sub (k : ℕ) := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange ys.length) ys.get k
  simp only [← List.ofFn_eq_map, List.ofFn_get, List.mem_finRange, implies_true, true_and] at sub
  have hsum : ys.sum = xs.sum := List.sum_filter_bne_zero xs
  constructor
  · rintro ⟨S, h⟩
    obtain ⟨zs, hz, he⟩ := (sub _).mpr ⟨S, rfl⟩
    exact ⟨zs, hz.trans List.filter_sublist, by rw [he, h, hsum]⟩
  · rintro ⟨zs, hz, he⟩
    obtain ⟨S, h⟩ := (sub zs.sum).mp ⟨_, hz.filter (· != 0), List.sum_filter_bne_zero zs⟩
    exact ⟨S, by rw [h, hsum, he]⟩

/-! ### The map on bit strings -/

open BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan

-- A zero contributes nothing to a partition. Omitting its frame keeps all transports positive.
private def emit (p : Bits) : Bits :=
  if decodeNat p = 0 then [] else delimit (bitEncode (item (decodeNat p)))

private def ordinary (x : Bits) : Bits :=
  (List.range (frameMarks x).length).flatMap fun i => emit (frameAt (encodeNat i) x)

/-- Emitting the ordinary jobs is polynomial-time. The index conversion with
`polyFramedLength` follows `IndependentDominatingSetHereditarySat`. -/
private theorem ordinary_poly : IsPolyTime ordinary := by
  have marks : IsPolyTime frameMarks := polyScan _ _ _
  have hn : IsPolyTime (fun x => List.replicate (frameMarks x).length false) := by
    simpa only [Function.comp_def, Polynomial.eval_X] using marks.comp (polySize Polynomial.X)
  apply polyFlatMapRange hn
  have index : IsPolyTime (fun s => encodeNat (firstFrame s).length) := by
    have h := (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
    have eq (x : Bits) : firstFrame (delimit x) = x := by simpa using firstFrame_delimit x []
    simpa only [Function.comp_def, eq] using h
  have payload := polyFrameAt index polyAfterFrame
  have twice := polyEncodeMul (polyConst (encodeNat 2)) payload
  have due := polyEncodeAdd payload (polyConst (encodeNat 2))
  have h := polyIte (polyNatEq payload (polyConst (encodeNat 0))) (polyConst [])
    ((polyPack twice (polyPack due twice)).comp polyDelimit)
  simp only [Function.comp_def, decode_encodeNat, decide_eq_true_eq] at h
  exact h

private theorem ordinary_eq {x : Bits} {xs : List ℕ} (hx : bitDecode x = some xs) :
    ordinary x = bitEncode ((xs.filter (· != 0)).map item) := by
  rw [decode_list_nat] at hx
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hm : (frameMarks x).length = ps.length := by
    rw [blocks_decode_sound hp, frameMarks_frames, List.length_replicate]
  have he (qs : List Bits) : qs.flatMap emit =
      bitEncode (((qs.map decodeNat).filter (· != 0)).map item) := by
    induction qs with
    | nil => rfl
    | cons p qs ih =>
      rw [List.flatMap_cons, ih, List.map_cons]
      by_cases hz : decodeNat p = 0
      · simp [emit, hz]
      · rw [List.filter_cons_of_pos (by simpa using hz), List.map_cons]
        rw [emit, ite_eq_right hz]
        rfl
  have hget := Cslib.Complexity.Karp.EmitClique.map_getD_range ps []
  rw [ordinary, hm, ← he]
  conv_rhs => rw [← hget, List.flatMap_map]
  simp only [frameAt, hp, decode_encodeNat]

-- Read the total from the target field of the PARTITION-to-SUBSET-SUM map.
private def reduce (x : Bits) : Bits :=
  let T := decodeNat (firstFrame (reduceToSubsetSum x))
  if (undelimitBlocks x).isSome then
    delimit (delimit (bitEncode ((1, T + 3, 2) : ℕ × ℕ × ℕ)) ++ ordinary x) ++
      encodeNat (2 * T ^ 2 + T)
  else []

private theorem reduce_poly : IsPolyTime reduce := by
  have total := MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame
  have pivot := polyPack (polyConst (encodeNat 1))
    (polyPack (polyEncodeAdd total (polyConst (encodeNat 3))) (polyConst (encodeNat 2)))
  have budget := polyEncodeAdd (polyEncodeMul (polyConst (encodeNat 2))
    (polyEncodeMul total total)) total
  have h := polyIte polyUndelimitBlocksIsSome (polyPack (polyPack pivot ordinary_poly) budget)
    (polyConst [])
  have layout (u v w : ℕ) : bitEncode (u, v, w) =
      delimit (encodeNat u) ++ (delimit (encodeNat v) ++ encodeNat w) := rfl
  unfold reduce
  simp only [sq, layout]
  simp only [Function.comp_def, decode_encodeNat] at h
  exact h

private theorem reduce_correct (x : Bits) :
    partitionDec x = robotFlowShopUnitWeightedTardinessDec (reduce x) := by
  classical
  have hx : (undelimitBlocks x).isSome = (bitDecode (α := List ℕ) x).isSome := by
    simp [decode_list_nat]
  unfold reduce
  rw [hx]
  cases hd : bitDecode (α := List ℕ) x with
  | none => simp only [partitionDec, hd]; rfl
  | some xs =>
    have ht : firstFrame (reduceToSubsetSum x) = encodeNat xs.sum := by
      simp [reduceToSubsetSum, hd, Cslib.Complexity.Karp.encodeSS]
    rw [ht, decode_encodeNat, ordinary_eq hd]
    have he : xs.sum = (xs.filter (· != 0)).sum := (List.sum_filter_bne_zero xs).symm
    rw [he]
    change partitionDec x = robotFlowShopUnitWeightedTardinessDec
      (bitEncode (target (xs.filter (· != 0))))
    rw [Bool.eq_iff_iff]
    simp only [partitionDec, hd, robotFlowShopUnitWeightedTardinessDec, bitDecode_bitEncode]
    rw [decide_eq_true_eq, decide_eq_true_eq, target_correct, WellFormed, true_and]

/-- **SAT reduces to F2;R1|p_ij=1;t_i|Σw_iT_i.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification, class `f_1ro`, citing
Knust (1999); robot model of Hurink and Knust (2001). -/
public theorem satDec_polyManyOneRed_robotFlowShopUnitWeightedTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopUnitWeightedTardinessDec := by
  exact (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, reduce_poly, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardiness
