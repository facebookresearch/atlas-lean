/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to multiprocessor-task open shop with three jobs

We use the two-window argument from `CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness`.
We preprocess PARTITION as in `CSLibExt.Complexity.NPComplete.JobShopScheduling.Hardness`.
Here there are no precedence constraints, so we force the middle task by contention instead.

Let `b` be the sum of the input weights. The first two jobs each have a task of length `b` on
machine 1 and a task of length `2 * b` on a private machine. To finish by `3 * b`, they must use
machine 1 at opposite ends of the schedule. The third job also needs machine 1 for `b` units,
so its remaining tasks, of lengths twice the input weights, must fit into two windows of length
`b`. All machine sets in this construction are singletons.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance MPMWellFormed Operation eligible opLength)

private def shop (xs : List ℕ) (b : ℕ) : MPMJobShopInstance :=
  (4, [[(b, [1]), (2 * b, [2])], [(b, [1]), (2 * b, [3])],
    (b, [1]) :: xs.map (fun a => (a, [4]))], 3 * b)

private theorem wellFormed_shop (xs : List ℕ) (b : ℕ) : WellFormed (shop xs b) := by
  simp only [WellFormed, MPMWellFormed, shop, List.forall_mem_cons, List.forall_mem_map]
  simp

section Schedule

variable {xs : List ℕ} {b : ℕ}

private def firstJob (xs : List ℕ) (b : ℕ) (k : Fin 2) : Operation (shop xs b) :=
  ⟨(0 : Fin 3), k⟩

private def secondJob (xs : List ℕ) (b : ℕ) (k : Fin 2) : Operation (shop xs b) :=
  ⟨(1 : Fin 3), k⟩

private def divider (xs : List ℕ) (b : ℕ) : Operation (shop xs b) :=
  ⟨(2 : Fin 3), ⟨0, Nat.zero_lt_succ _⟩⟩

private def item (b : ℕ) {j : ℕ} (hj : j < xs.length) : Operation (shop xs b) :=
  ⟨(2 : Fin 3), ⟨j + 1, by simpa [shop] using hj⟩⟩

private theorem item_length (b : ℕ) {j : ℕ} (hj : j < xs.length) :
    opLength _ (item b hj) = xs.getD j 0 := by
  simp [opLength, item, shop, hj]

-- Each of the first two jobs fills the entire horizon, even though it can choose its order.
private theorem divider_start {σ : Operation (shop xs b) → ℕ}
    (sep : IsMPTOpenShopSchedule (shop xs b) σ)
    (finish : ∀ t, σ t + opLength (shop xs b) t ≤ 3 * b) :
    σ (divider xs b) = b := by
  let a := firstJob xs b 0
  let a' := firstJob xs b 1
  let c := secondJob xs b 0
  let c' := secondJob xs b 1
  let d := divider xs b
  have hd : σ d + b ≤ 3 * b := finish d
  rcases Nat.eq_zero_or_pos b with hb | hb
  · change σ d = b
    omega
  have ha : σ a + b ≤ 3 * b := finish a
  have ha' : σ a' + 2 * b ≤ 3 * b := finish a'
  have hc : σ c + b ≤ 3 * b := finish c
  have hc' : σ c' + 2 * b ≤ 3 * b := finish c'
  have h₂ : 0 < 2 * b := by omega
  have hA : σ a + b ≤ σ a' ∨ σ a' + 2 * b ≤ σ a :=
    sep a a' (by simp [a, a', firstJob, shop]) (.inr rfl) hb h₂
  have hC : σ c + b ≤ σ c' ∨ σ c' + 2 * b ≤ σ c :=
    sep c c' (by simp [c, c', secondJob, shop]) (.inr rfl) hb h₂
  have hac : σ a + b ≤ σ c ∨ σ c + b ≤ σ a :=
    sep a c (by simp [a, c, firstJob, secondJob, shop]) (.inl ⟨1, .head _, .head _⟩) hb hb
  have had : σ a + b ≤ σ d ∨ σ d + b ≤ σ a :=
    sep a d (by simp [a, d, firstJob, divider, shop]) (.inl ⟨1, .head _, .head _⟩) hb hb
  have hcd : σ c + b ≤ σ d ∨ σ d + b ≤ σ c :=
    sep c d (by simp [c, d, secondJob, divider, shop]) (.inl ⟨1, .head _, .head _⟩) hb hb
  change σ d = b
  omega

private theorem extract (total : xs.sum = 2 * b)
    (h : MultiprocessorTaskOpenShopThreeJobsFeasible (shop xs b)) :
    ∃ s : List ℕ, s.Sublist xs ∧ s.sum = b := by
  obtain ⟨σ, sep, finish⟩ := h
  have mid := divider_start sep finish
  -- Zero-length tasks occupy no time. Move them to zero so they are also separated in
  -- the sense required by the two-window lemma.
  let t (j : ℕ) := if hj : j < xs.length then
    if xs.getD j 0 = 0 then 0 else σ (item b hj) else 0
  have ends (j : ℕ) (hj : j < xs.length) : σ (item b hj) + xs.getD j 0 ≤ 3 * b := by
    rw [← item_length b hj]
    exact finish _
  refine FlowShop.sublist_of_two_windows (r := 2 * b) total t ?_ ?_ ?_
  · intro j hj
    simp only [t, dite_eq_left hj]
    split
    · omega
    · rename_i hn
      have := ends j hj
      by_cases hb : b = 0
      · omega
      have ne : item b hj ≠ divider xs b := fun he =>
        Nat.succ_ne_zero j (congrArg (fun x : Operation (shop xs b) => x.2.val) he)
      have hs := sep (item b hj) (divider xs b) ne (.inr rfl)
        (by rw [item_length]; omega) (Nat.pos_of_ne_zero hb)
      rw [mid, item_length] at hs
      change _ ∨ b + b ≤ _ at hs
      omega
  · intro j hj
    have := ends j hj
    simp only [t, dite_eq_left hj]
    split <;> omega
  · intro j hj k hk hjk
    simp only [t, dite_eq_left hj, dite_eq_left hk]
    split_ifs
    all_goals try omega
    have ne : item b hj ≠ item b hk := fun he => (Nat.succ_lt_succ hjk).ne
      (congrArg (fun x : Operation (shop xs b) => x.2.val) he)
    have hs := sep (item b hj) (item b hk) ne (.inr rfl)
      (by rw [item_length]; omega) (by rw [item_length]; omega)
    rwa [item_length, item_length] at hs

private theorem operation_cases (x : Operation (shop xs b)) :
    x = firstJob xs b 0 ∨ x = firstJob xs b 1 ∨ x = secondJob xs b 0 ∨
      x = secondJob xs b 1 ∨ x = divider xs b ∨ ∃ j, ∃ hj : j < xs.length, x = item b hj := by
  obtain ⟨j, k⟩ := x
  change Fin 3 at j
  fin_cases j
  · change Fin 2 at k
    fin_cases k <;> simp [firstJob]
  · change Fin 2 at k
    fin_cases k <;> simp [secondJob]
  · obtain ⟨_ | j, h⟩ := k
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
    · have hj : j < xs.length := by simpa [shop] using h
      exact .inr (.inr (.inr (.inr (.inr ⟨j, hj, rfl⟩))))

private def start (t : List ℕ) (x : Operation (shop xs b)) : ℕ :=
  match x.1.val with
  | 0 => if x.2.val = 0 then 0 else b
  | 1 => if x.2.val = 0 then 2 * b else 0
  | _ => (b :: t).getD x.2.val 0

private theorem schedule (total : xs.sum = 2 * b)
    (h : ∃ s : List ℕ, s.Sublist xs ∧ s.sum = b) :
    MultiprocessorTaskOpenShopThreeJobsFeasible (shop xs b) := by
  obtain ⟨s, hs, hsum⟩ := h
  obtain ⟨t, -, win, pair⟩ := FlowShop.placeSublist hs (l := 0) (b := b) (r := 2 * b)
    (d := 3 * b) (by omega) (by omega) (by omega)
  refine ⟨start t, ?_, ?_⟩
  · intro x y ne conflict _ _
    rcases operation_cases x with rfl | rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩ <;>
      rcases operation_cases y with rfl | rfl | rfl | rfl | rfl | ⟨k, hk, rfl⟩ <;>
      try exact (ne rfl).elim
    all_goals simp [eligible, firstJob, secondJob, divider, item, shop] at conflict
    all_goals simp [start, opLength, firstJob, secondJob, divider, item, shop]
    all_goals try omega
    · have hw := win k hk
      simp [hk] at hw
      omega
    · have hw := win j hj
      simp [hj] at hw
      omega
    · have hne : j ≠ k := by rintro rfl; exact ne rfl
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simpa [hj, hk] using pair j hj k hk hlt
      · simpa [hj, hk] using (pair k hk j hj hgt).symm
  · intro x
    rcases operation_cases x with rfl | rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩
    all_goals simp [start, opLength, firstJob, secondJob, divider, item, shop]
    all_goals try omega
    have hw := win j hj
    simp [hj] at hw
    omega

end Schedule

/-! ### The encoded reduction -/

open BitstringEncoding Partition
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- The PARTITION membership machine supplies the pair (total, doubled weights). We use the
-- total for the five fixed tasks and the deadline, and map each doubled weight to one task.
private theorem polyShop : PolyRaw (fun p : ℕ × List ℕ => shop p.2 p.1) := by
  have hb : PolyRaw (fun p : ℕ × List ℕ => p.1) := PolyRaw.fst
  have scale (k : ℕ) : PolyRaw (fun p : ℕ × List ℕ => k * p.1) :=
    ((PolyRaw.const k).pair hb).comp BinaryNatArith.natMul_raw
  have short := hb.pair (PolyRaw.const [1])
  have side (m : ℕ) := short.cons (((scale 2).pair (PolyRaw.const [m])).singleton)
  have items : PolyRaw (fun p : ℕ × List ℕ => p.2.map fun a => (a, [4])) :=
    PolyRaw.listMap (f := fun _ a => (a, [4])) PolyRaw.snd (PolyRaw.snd.pair (PolyRaw.const [4]))
  have jobs := (side 2).cons ((side 3).cons (short.cons items).singleton)
  exact (PolyRaw.const 4).pair (jobs.pair (scale 3))

private theorem partitionReduction :
    Cslib.Complexity.PolyManyOneRed partitionDec multiprocessorTaskOpenShopThreeJobsDec := by
  obtain ⟨write, hw, he⟩ := polyShop
  -- Bad PARTITION framing maps to the empty bit string, which cannot encode a shop.
  have valid := polyDecodable_list polyDecodable_nat _ polyId
  refine ⟨_, polyIte valid (MembershipMachine.isPolyTime_reduceToSubsetSum.comp hw)
    (polyConst []), fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, hx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some xs =>
    let ys := xs.map (· * 2)
    have total : ys.sum = 2 * xs.sum := by
      simpa [ys, Nat.mul_comm] using List.sum_map_mul_right xs id 2
    have code : reduceToSubsetSum x = bitEncode (xs.sum, ys) := by
      simp only [reduceToSubsetSum, hx, Cslib.Complexity.Karp.encodeSS, PolyRaw.encode_pair,
        Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, PolyRaw.encode_nat, ys]
    rw [Bool.eq_iff_iff]
    simp only [hx, partitionDec, Option.isSome_some, ↓reduceIte, Function.comp_apply, code,
      he, multiprocessorTaskOpenShopThreeJobsDec, bitDecode_bitEncode, decide_eq_true_eq,
      wellFormed_shop, true_and, feasible_iff_doubled_sublist]
    exact ⟨schedule total, extract total⟩

/-- **SAT reduces to MULTIPROCESSOR-TASK OPEN SHOP OMPT|n=3|Cmax.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS14]; Gonzalez and Sahni
(1976); Brucker and Knust's classification; Brucker (2004), Chapter 11 (model). -/
public theorem satDec_polyManyOneRed_multiprocessorTaskOpenShopThreeJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopThreeJobsDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partitionReduction

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeJobs
