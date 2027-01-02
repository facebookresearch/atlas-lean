/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to FLOW SHOP WITH TRANSPORTATION DELAYS `F2|p_ij=1;t_i;r_i|∑ C_i`

This module proves `satDec_polyManyOneRed_unitFlowShopTransportationDelaysReleaseTimes`: a
polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`) to
`F2|p_ij=1;t_i;r_i|∑ C_i` (`unitFlowShopTransportationDelaysReleaseTimesDec`).

The construction is derived here by composing the library's SAT-to-3-COLOR reduction
(`Cslib.Complexity.Karp.reduceCol`) with a zero-slack block-permutation reduction from 3-COLOR
to `F2|p_ij=1;t_i;r_i|∑ C_i`. For an `n`-vertex, `m`-edge loopless graph:

* Every block of jobs has size `3` or `1` and its own release date `R`, separated from every other
  block's release date by at least `8`. Setting `K` to the exact lower bound
  `K = ∑_j (r_j + t_j + 2) + 3 * (# three-job blocks)` (equivalently
  `∑_{j ∈ 3-blocks} (r_j + t_j + 3) + ∑_{j ∈ 1-blocks} (r_j + t_j + 2)`, indexed by jobs `j` with
  release date `r_j` and delay `t_j`) forces every 3-block to occupy `{R, R + 1, R + 2}` on `M₁`,
  every 1-block to occupy `{R}` on `M₁`, and every job to incur zero extra waiting before `M₂`
  (`σ 1 j = σ 0 j + 1 + t_j`).
* Each vertex `u` has a 3-block `VC(u)` choosing at least one color `r ∈ {0, 1, 2}` for `u`.
* Each `(u, r, k)` (`k = 0, ..., m`) has a pair of 3-block splitters `(SP₁, SP₂)` constrained by
  three 1-block blockers each so that `SP₁` has a single Boolean state `x_{u,r}` and `SP₂` has the
  negated state `¬x_{u,r}`, chained across `k = 0, ..., m`.
* For each edge `e_k = (u_k, v_k)` and color `r`, `SP₁(u_k, r, k)` and `SP₂(v_k, r, k)` share a
  single `M₂` slot when both `x_{u_k, r}` and `x_{v_k, r}` are true, forbidding monochromatic
  edges.

Block release dates use bit-complement delays so that `R + t` depends only on the target region
and 3-bit offset without binary subtraction. The bit-level reduction runs in polynomial time by
bounded-fuel iteration (`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`) of finite-state
scans (`Cslib.Complexity.PolynomialEncoding.StreamScan` and `FrameLoop`), using a repetition
machine for polynomial fuel and the library's `Partition.reduceToSubsetSum` to sum `K` (following
the `sumBits` pattern in `CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap`).

Under the canonical binary encoding (`MetaMathlibExt.BitstringEncoding`), this establishes ordinary
NP-hardness; it does not prove strong NP-hardness (release dates and delays grow exponentially in
the graph size while their binary representations stay polynomial). The companion result
`unitFlowShopTransportationDelaysReleaseTimes_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesMemNP`.

The problem definition cites Brucker, Cheng, Knust and Shakhlevich (2004)
(not read; unverified) and Brucker and Knust, scheduling classification, class `f_tra`
(not read; unverified). The binary-encoding reduction here is derived independently and was not
compared with theirs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Computability
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)
open Cslib.Complexity.Karp.EmitSS (bitsVal_nil bitsVal_cons bitsVal_append encodeNat_bitsVal)
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyAppend polyDelimit
  polyField field field_delimit)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (firstFrame afterFrame firstFrame_delimit
  afterFrame_delimit polyFirstFrame polyAfterFrame polyPack polyIte polyNotB polyIsEmpty
  polyHead polyNatLt polyNatEq length_afterFrame_le length_bitEncode_bits)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open UnitFlowShopTransportationDelays (IsUnitFlowShopSchedule)

/-! ### Bit-level arithmetic and zero-subtraction slot encoding -/

private theorem bitsVal_flip_add (l : List Bool) :
    bitsVal l + bitsVal (l.map (!·)) + 1 = 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases b <;> simp only [List.map_cons, Bool.not_true, Bool.not_false,
      bitsVal_cons, Bool.toNat_true, Bool.toNat_false, List.length_cons, pow_succ] <;> omega

private theorem bitsVal_inj {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length)
    (hval : bitsVal l₁ = bitsVal l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons b₁ l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b₂ l₂ =>
      simp only [bitsVal_cons] at hval
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · exfalso; simp only [Bool.toNat_true, Bool.toNat_false] at hval; omega
        · exfalso; simp only [Bool.toNat_true, Bool.toNat_false] at hval; omega
        · rfl
      subst hb
      have hv : bitsVal l₁ = bitsVal l₂ := by omega
      exact congrArg (b₁ :: ·) (ih (by simpa using hlen) hv)

private theorem getLast?_append_true (xs : List Bool) :
    (xs ++ [true]).getLast? ≠ some false := by
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  simp

private def rBits (l : List Bool) : List Bool :=
  [false, false, false] ++ l ++ [true]

private def tBits (l c q : List Bool) : List Bool :=
  c ++ l.map (!·) ++ q

private def jobPair (l c q : List Bool) : ℕ × ℕ :=
  (bitsVal (rBits l), bitsVal (tBits l c q))

private def mkJobBits (l c q : List Bool) : List Bool :=
  delimit (delimit (rBits l) ++ tBits l c q)

private theorem rVal_eq (l : List Bool) :
    bitsVal (rBits l) = 8 * (bitsVal l + 2 ^ l.length) := by
  simp only [rBits, bitsVal_append, List.length_append, List.length_cons, List.length_nil]
  have h0 : bitsVal [false, false, false] = 0 := rfl
  have h1 : bitsVal [true] = 1 := rfl
  rw [h0, h1, Nat.pow_add]
  ring

private theorem rVal_add_tVal {l c q : List Bool} (hc : c.length = 3) :
    bitsVal (rBits l) + bitsVal (tBits l c q) + 8 =
      bitsVal c + 8 * 2 ^ l.length * (bitsVal q + 2) := by
  have hflip := bitsVal_flip_add l
  rw [rVal_eq]
  simp only [tBits, bitsVal_append, List.length_append, List.length_map, hc]
  rw [Nat.pow_add]
  have : 2 ^ 3 = 8 := by decide
  rw [this]
  linarith

private theorem bitEncode_jobPair {l c q : List Bool} (hq : q.getLast? = some true) :
    bitEncode (jobPair l c q) = delimit (rBits l) ++ tBits l c q := by
  have hr : encodeNat (bitsVal (rBits l)) = rBits l :=
    encodeNat_bitsVal _ (getLast?_append_true _)
  have htLast : (tBits l c q).getLast? ≠ some false := by
    unfold tBits
    have hqne : q ≠ [] := by intro h; simp [h] at hq
    rw [List.getLast?_append_of_ne_nil _ hqne, hq]
    simp
  have ht : encodeNat (bitsVal (tBits l c q)) = tBits l c q :=
    encodeNat_bitsVal _ htLast
  change delimit (encodeNat (bitsVal (rBits l))) ++ encodeNat (bitsVal (tBits l c q)) = _
  rw [hr, ht]

private theorem mod_div_eq_of_lt {a b d x y : ℕ} (ha : a < d) (hb : b < d)
    (heq : a + d * x = b + d * y) : a = b ∧ x = y := by
  have hxy : x = y := by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have : d * (x + 1) ≤ d * y := Nat.mul_le_mul_left d hlt
      nlinarith
    · rfl
    · have : d * (y + 1) ≤ d * x := Nat.mul_le_mul_left d hgt
      nlinarith
  subst hxy
  exact ⟨by omega, rfl⟩

private theorem rVal_off_inj {l₁ l₂ : List Bool} {p₁ p₂ : ℕ}
    (hlen : l₁.length = l₂.length) (hp₁ : p₁ < 8) (hp₂ : p₂ < 8)
    (heq : bitsVal (rBits l₁) + p₁ = bitsVal (rBits l₂) + p₂) :
    l₁ = l₂ ∧ p₁ = p₂ := by
  rw [rVal_eq, rVal_eq] at heq
  have h := mod_div_eq_of_lt (d := 8) (x := bitsVal l₁ + 2 ^ l₁.length)
    (y := bitsVal l₂ + 2 ^ l₂.length) hp₁ hp₂ (by linarith)
  rw [hlen] at h
  exact ⟨bitsVal_inj hlen (by omega), h.1⟩

private theorem slot_inj {l₁ l₂ c₁ c₂ q₁ q₂ : List Bool} {p₁ p₂ : ℕ}
    (hl : l₁.length = l₂.length) (hc₁ : c₁.length = 3) (hc₂ : c₂.length = 3)
    (hq : q₁.length = q₂.length)
    (h₁ : bitsVal c₁ + p₁ < 8) (h₂ : bitsVal c₂ + p₂ < 8)
    (heq : (jobPair l₁ c₁ q₁).1 + (jobPair l₁ c₁ q₁).2 + 1 + p₁ =
      (jobPair l₂ c₂ q₂).1 + (jobPair l₂ c₂ q₂).2 + 1 + p₂) :
    q₁ = q₂ ∧ bitsVal c₁ + p₁ = bitsVal c₂ + p₂ := by
  have e₁ := rVal_add_tVal (l := l₁) (q := q₁) hc₁
  have e₂ := rVal_add_tVal (l := l₂) (q := q₂) hc₂
  dsimp only [jobPair] at heq
  rw [hl] at e₁
  have hpow : 1 ≤ 2 ^ l₂.length := Nat.one_le_two_pow
  have hd : 8 ≤ 8 * 2 ^ l₂.length := by omega
  have h := mod_div_eq_of_lt (d := 8 * 2 ^ l₂.length)
    (x := bitsVal q₁ + 2) (y := bitsVal q₂ + 2)
    (lt_of_lt_of_le h₁ hd) (lt_of_lt_of_le h₂ hd) (by linarith)
  exact ⟨bitsVal_inj hq (by omega), h.1⟩

/-! ### Small fixed bit encoders and one-hot vectors -/

private def bit2 : Fin 3 → List Bool
  | ⟨0, _⟩ => [false, false] | ⟨1, _⟩ => [true, false] | ⟨2, _⟩ => [false, true]
private theorem bit2_length (r : Fin 3) : (bit2 r).length = 2 := by fin_cases r <;> rfl
private theorem bit2_inj : Function.Injective bit2 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [bit2]
private def bit3 (k : Fin 8) : List Bool :=
  [k.val % 2 == 1, (k.val / 2) % 2 == 1, (k.val / 4) % 2 == 1]
private theorem bit3_length (k : Fin 8) : (bit3 k).length = 3 := rfl
private theorem bitsVal_bit3 (k : Fin 8) : bitsVal (bit3 k) = k.val := by fin_cases k <;> decide
private def bit5 (k : Fin 32) : List Bool :=
  [k.val % 2 == 1, (k.val / 2) % 2 == 1, (k.val / 4) % 2 == 1,
    (k.val / 8) % 2 == 1, (k.val / 16) % 2 == 1]
private theorem bit5_length (k : Fin 32) : (bit5 k).length = 5 := rfl
private theorem bitsVal_bit5 (k : Fin 32) : bitsVal (bit5 k) = k.val := by fin_cases k <;> decide
private theorem bit5_inj : Function.Injective bit5 := fun _ _ h => by
  have hv := congrArg bitsVal h; rw [bitsVal_bit5, bitsVal_bit5] at hv; exact Fin.ext hv

private def oneHot (len idx : ℕ) : List Bool :=
  List.replicate idx false ++ true :: List.replicate (len - 1 - idx) false

private theorem oneHot_length {len idx : ℕ} (h : idx < len) : (oneHot len idx).length = len := by
  simp only [oneHot, List.length_append, List.length_cons, List.length_replicate]; omega

private theorem oneHot_getElem_self {len idx : ℕ} (h : idx < len) :
    (oneHot len idx)[idx]'(by rw [oneHot_length h]; exact h) = true := by simp [oneHot]

private theorem oneHot_getElem_ne {len idx j : ℕ} (h : idx < len) (hj : j < len) (hne : j ≠ idx) :
    (oneHot len idx)[j]'(by rw [oneHot_length h]; exact hj) = false := by
  unfold oneHot; rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [List.getElem_append_left (by simp [hlt])]; simp
  · rw [List.getElem_append_right (by simp; omega)]
    obtain ⟨m, hm⟩ : ∃ m, j - (List.replicate idx false).length = m + 1 :=
      ⟨j - idx - 1, by simp; omega⟩
    simp only [hm, List.getElem_cons_succ, List.getElem_replicate]

private theorem oneHot_inj {len idx₁ idx₂ : ℕ} (h₁ : idx₁ < len) (h₂ : idx₂ < len)
    (heq : oneHot len idx₁ = oneHot len idx₂) : idx₁ = idx₂ := by
  by_contra hne
  have h1 := oneHot_getElem_self h₁; have h2 := oneHot_getElem_ne h₂ h₁ hne
  simp only [heq] at h1; rw [h1] at h2; contradiction

private def shiftRight : List Bool → List Bool :=
  scan (fun prev b => (b, [prev])) (fun _ => []) false

private theorem shiftRight_replicate_false (k : ℕ) (r : List Bool) :
    scan (fun p b => (b, [p])) (fun _ => []) false (List.replicate k false ++ r) =
      List.replicate k false ++ scan (fun p b => (b, [p])) (fun _ => []) false r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, scan, List.nil_append, ih]

private theorem shiftRight_oneHot_lt {len idx : ℕ} (h : idx + 1 < len) :
    shiftRight (oneHot len idx) = oneHot len (idx + 1) := by
  unfold shiftRight oneHot
  rw [shiftRight_replicate_false]
  have hpos : len - 1 - idx = (len - 1 - (idx + 1)) + 1 := by omega
  rw [hpos, List.replicate_succ]
  simp only [scan, List.singleton_append, List.replicate_succ]
  have hz : ∀ k, scan (fun p b => (b, [p])) (fun _ => []) false (List.replicate k false) =
      List.replicate k false := by
    intro k
    have := shiftRight_replicate_false k []
    simpa [scan] using this
  rw [hz]
  change List.replicate idx false ++ false :: true :: List.replicate (len - 1 - (idx + 1)) false =
    List.replicate (idx + 1) false ++ true :: List.replicate (len - 1 - (idx + 1)) false
  rw [List.replicate_succ', List.append_assoc]
  rfl

private theorem shiftRight_oneHot_last {len : ℕ} (h : 0 < len) :
    shiftRight (oneHot len (len - 1)) = List.replicate len false := by
  unfold shiftRight oneHot
  rw [show len - 1 - (len - 1) = 0 by omega, List.replicate_zero, shiftRight_replicate_false]
  simp only [scan, List.append_nil]
  rw [show List.replicate (len - 1) false ++ [false] = List.replicate len false by
    conv_rhs => rw [show len = (len - 1) + 1 by omega, List.replicate_succ']]

private def hasTrue (l : List Bool) : Bool :=
  (scan (fun acc b => (acc || b, [])) (fun acc => [acc]) false l).headD false

private theorem hasTrue_eq (l : List Bool) : hasTrue l = l.any id := by
  have aux : ∀ acc l, scan (fun a b => (a || b, [])) (fun a => [a]) acc l = [acc || l.any id] := by
    intro acc l
    induction l generalizing acc with
    | nil => simp [scan]
    | cons b l ih => simp [scan, ih, Bool.or_assoc]
  simp [hasTrue, aux]

private theorem hasTrue_oneHot {len idx : ℕ} (_h : idx < len) :
    hasTrue (oneHot len idx) = true := by
  rw [hasTrue_eq, oneHot]
  simp

private theorem hasTrue_replicate_false (k : ℕ) : hasTrue (List.replicate k false) = false := by
  rw [hasTrue_eq]
  simp

private def initOH : List Bool → List Bool :=
  scan (fun first _ => (false, [first])) (fun _ => []) true

private theorem initOH_eq_nil : initOH [] = [] := rfl

private theorem initOH_replicate_true_succ (n : ℕ) :
    initOH (List.replicate (n + 1) true) = oneHot (n + 1) 0 := by
  have aux : ∀ k, scan (fun first _ => (false, [first])) (fun _ => []) false
      (List.replicate k true) = List.replicate k false := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, scan, ih]
  simp [initOH, List.replicate_succ, scan, aux, oneHot]

/-! ### Abstract zero-slack block theorem -/

private structure Target where
  c : List Bool
  q : List Bool

private structure Block3 where
  l : List Bool
  t0 : Target
  t1 : Target
  t2 : Target

private structure Block1 where
  l : List Bool
  t : Target

private def Target.val (l : List Bool) (t : Target) : ℕ × ℕ := jobPair l t.c t.q
private def Target.bits (l : List Bool) (t : Target) : List Bool := mkJobBits l t.c t.q
private def Block3.target (b : Block3) : Fin 3 → Target
  | ⟨0, _⟩ => b.t0 | ⟨1, _⟩ => b.t1 | ⟨2, _⟩ => b.t2
private def Block3.jobs (b : Block3) : List (ℕ × ℕ) :=
  [b.t0.val b.l, b.t1.val b.l, b.t2.val b.l]
private def Block3.bits (b : Block3) : List Bool :=
  b.t0.bits b.l ++ b.t1.bits b.l ++ b.t2.bits b.l
private def Block1.job (b : Block1) : ℕ × ℕ := b.t.val b.l
private def Block1.bits (b : Block1) : List Bool := b.t.bits b.l
private def allJobs (bs3 : List Block3) (bs1 : List Block1) : List (ℕ × ℕ) :=
  bs3.flatMap Block3.jobs ++ bs1.map Block1.job
private def targetK (bs3 : List Block3) (bs1 : List Block1) : ℕ :=
  ((bs3.flatMap Block3.jobs).map fun p => p.1 + p.2 + 3).sum +
    ((bs1.map Block1.job).map fun p => p.1 + p.2 + 2).sum

private theorem length_flatMap_jobs (bs3 : List Block3) :
    (bs3.flatMap Block3.jobs).length = 3 * bs3.length := by
  induction bs3 with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, Block3.jobs, List.length_cons,
      List.length_nil, ih]
    omega

private theorem length_allJobs (bs3 : List Block3) (bs1 : List Block1) :
    (allJobs bs3 bs1).length = 3 * bs3.length + bs1.length := by
  rw [allJobs, List.length_append, length_flatMap_jobs, List.length_map]

private theorem flatMap_jobs_getElem (bs3 : List Block3) (i : Fin bs3.length) (j : Fin 3) :
    (bs3.flatMap Block3.jobs)[3 * i.val + j.val]'(by
        rw [length_flatMap_jobs]; omega) =
      ((bs3.get i).target j).val (bs3.get i).l := by
  induction bs3 with
  | nil => exact Fin.elim0 i
  | cons b bs ih =>
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.get_eq_getElem,
        List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp [Block3.jobs])]
      fin_cases j <;> rfl
    | succ i =>
      simp only [List.flatMap_cons, List.get_eq_getElem, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp [Block3.jobs]; omega)]
      have hidx : 3 * (i + 1) + j.val - b.jobs.length = 3 * i + j.val := by
        simp [Block3.jobs]; omega
      simp only [hidx]
      exact ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩

private theorem allJobs_getElem_left (bs3 : List Block3) (bs1 : List Block1)
    (i : Fin bs3.length) (j : Fin 3) :
    (allJobs bs3 bs1)[3 * i.val + j.val]'(by rw [length_allJobs]; omega) =
      ((bs3.get i).target j).val (bs3.get i).l := by
  unfold allJobs
  rw [List.getElem_append_left (by rw [length_flatMap_jobs]; omega)]
  exact flatMap_jobs_getElem bs3 i j

private theorem allJobs_getElem_right (bs3 : List Block3) (bs1 : List Block1)
    (i : Fin bs1.length) :
    (allJobs bs3 bs1)[3 * bs3.length + i.val]'(by rw [length_allJobs]; omega) =
      (bs1.get i).job := by
  unfold allJobs
  rw [List.getElem_append_right (by rw [length_flatMap_jobs]; omega), List.getElem_map]
  have hsub : 3 * bs3.length + i.val - (bs3.flatMap Block3.jobs).length = i.val := by
    rw [length_flatMap_jobs]; omega
  simp only [hsub, List.get_eq_getElem]

private def jobIndexEquiv (bs3 : List Block3) (bs1 : List Block1) :
    (Fin bs3.length × Fin 3) ⊕ Fin bs1.length ≃ Fin (allJobs bs3 bs1).length where
  toFun
    | .inl (i, j) => ⟨3 * i.val + j.val, by rw [length_allJobs]; omega⟩
    | .inr i => ⟨3 * bs3.length + i.val, by rw [length_allJobs]; omega⟩
  invFun k :=
    if h : k.val < 3 * bs3.length then
      .inl (⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩)
    else
      .inr ⟨k.val - 3 * bs3.length, by
        have hk : k.val < 3 * bs3.length + bs1.length := length_allJobs bs3 bs1 ▸ k.isLt
        omega⟩
  left_inv x := by
    rcases x with ⟨i, j⟩ | i
    · have h : 3 * i.val + j.val < 3 * bs3.length := by omega
      simp only [h, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq]
      constructor <;> apply Fin.ext <;> dsimp only <;> omega
    · have h : ¬ (3 * bs3.length + i.val < 3 * bs3.length) := by omega
      simp only [h, ↓reduceDIte, Sum.inr.injEq]
      apply Fin.ext; dsimp only; omega
  right_inv k := by
    by_cases h : k.val < 3 * bs3.length
    · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
    · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega

private theorem targetK_eq_sum (bs3 : List Block3) (bs1 : List Block1) :
    targetK bs3 bs1 =
      (∑ i : Fin bs3.length, ∑ j : Fin 3,
        ((((bs3.get i).target j).val (bs3.get i).l).1 +
          (((bs3.get i).target j).val (bs3.get i).l).2 + 3)) +
      ∑ i : Fin bs1.length, ((bs1.get i).job.1 + (bs1.get i).job.2 + 2) := by
  unfold targetK
  congr 1
  · induction bs3 with
    | nil => simp
    | cons b bs ih =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [List.flatMap_cons, List.map_append, List.sum_append, Block3.jobs,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, Fin.sum_univ_three, Block3.target]
      rw [ih]
      simp only [List.get_eq_getElem, Fin.sum_univ_three, Block3.target]
      omega
  · induction bs1 with
    | nil => simp
    | cons b bs ih =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [List.map_cons, List.sum_cons, List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      rw [ih]
      simp only [List.get_eq_getElem]

private theorem three_distinct_ge_sum {R a b c : ℕ}
    (ha : R ≤ a) (hb : R ≤ b) (hc : R ≤ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 * R + 3 ≤ a + b + c := by omega

private theorem three_distinct_ge_eq {R a b c : ℕ}
    (ha : R ≤ a) (hb : R ≤ b) (hc : R ≤ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (heq : a + b + c = 3 * R + 3) :
    a < R + 3 ∧ b < R + 3 ∧ c < R + 3 := by omega

private theorem sum_fin3_bijective {f : Fin 3 → Fin 3} (hf : Function.Injective f) :
    (f 0).val + (f 1).val + (f 2).val = 3 := by
  have h01 : (f 0).val ≠ (f 1).val := fun h => by have := hf (Fin.ext h); contradiction
  have h02 : (f 0).val ≠ (f 2).val := fun h => by have := hf (Fin.ext h); contradiction
  have h12 : (f 1).val ≠ (f 2).val := fun h => by have := hf (Fin.ext h); contradiction
  have := (f 0).isLt
  have := (f 1).isLt
  have := (f 2).isLt
  omega

private theorem abstract_feasible_of_assign {bs3 : List Block3} {bs1 : List Block1} {M Qlen : ℕ}
    (hM3 : ∀ b ∈ bs3, b.l.length = M) (hM1 : ∀ b ∈ bs1, b.l.length = M)
    (hl_nodup : (bs3.map Block3.l ++ bs1.map Block1.l).Nodup)
    (hc3 : ∀ b ∈ bs3, ∀ j, (b.target j).c.length = 3)
    (hc1 : ∀ b ∈ bs1, b.t.c.length = 3)
    (hq3 : ∀ b ∈ bs3, ∀ j, (b.target j).q.length = Qlen)
    (hq1 : ∀ b ∈ bs1, b.t.q.length = Qlen)
    (π : Block3 → Fin 3 → Fin 3)
    (hπ_inj : ∀ b ∈ bs3, Function.Injective (π b))
    (hoff3 : ∀ b ∈ bs3, ∀ j, bitsVal (b.target j).c + (π b j).val < 8)
    (hoff1 : ∀ b ∈ bs1, bitsVal b.t.c < 8)
    (h33 : ∀ b₁ ∈ bs3, ∀ b₂ ∈ bs3, ∀ j₁ j₂,
      (b₁.target j₁).q = (b₂.target j₂).q →
      bitsVal (b₁.target j₁).c + (π b₁ j₁).val = bitsVal (b₂.target j₂).c + (π b₂ j₂).val →
      b₁.l = b₂.l ∧ j₁ = j₂)
    (h31 : ∀ b₁ ∈ bs3, ∀ j, ∀ b₂ ∈ bs1,
      (b₁.target j).q = b₂.t.q →
      bitsVal (b₁.target j).c + (π b₁ j).val ≠ bitsVal b₂.t.c)
    (h11 : ∀ b₁ ∈ bs1, ∀ b₂ ∈ bs1,
      b₁.t.q = b₂.t.q → bitsVal b₁.t.c = bitsVal b₂.t.c → b₁.l = b₂.l) :
    UnitFlowShopTransportationDelaysReleaseTimesFeasible (allJobs bs3 bs1, targetK bs3 bs1) := by
  let inst : UnitFlowShopTransportationDelaysReleaseTimesInstance :=
    (allJobs bs3 bs1, targetK bs3 bs1)
  obtain ⟨e, hget⟩ : ∃ e : (Fin bs3.length × Fin 3) ⊕ Fin bs1.length ≃
      Fin (allJobs bs3 bs1).length, ∀ x, (allJobs bs3 bs1).get (e x) =
      match x with
      | .inl (i, j) => ((bs3.get i).target j).val (bs3.get i).l
      | .inr i => (bs1.get i).job :=
    ⟨jobIndexEquiv bs3 bs1, fun x => by
      rcases x with ⟨i, j⟩ | i
      · simpa [jobIndexEquiv] using allJobs_getElem_left bs3 bs1 i j
      · simpa [jobIndexEquiv] using allJobs_getElem_right bs3 bs1 i⟩
  have hl3_inj : ∀ i₁ i₂ : Fin bs3.length, (bs3.get i₁).l = (bs3.get i₂).l → i₁ = i₂ := by
    intro i₁ i₂ h
    have hn3 : (bs3.map Block3.l).Nodup := (List.nodup_append.mp hl_nodup).1
    have hv : i₁.val = i₂.val :=
      (hn3.getElem_inj_iff (i := i₁.val) (j := i₂.val) (hi := by simp) (hj := by simp)).mp
        (by simpa [List.get_eq_getElem] using h)
    exact Fin.ext hv
  have hl1_inj : ∀ i₁ i₂ : Fin bs1.length, (bs1.get i₁).l = (bs1.get i₂).l → i₁ = i₂ := by
    intro i₁ i₂ h
    have hn1 : (bs1.map Block1.l).Nodup := (List.nodup_append.mp hl_nodup).2.1
    have hv : i₁.val = i₂.val :=
      (hn1.getElem_inj_iff (i := i₁.val) (j := i₂.val) (hi := by simp) (hj := by simp)).mp
        (by simpa [List.get_eq_getElem] using h)
    exact Fin.ext hv
  have hl31_ne : ∀ (i₁ : Fin bs3.length) (i₂ : Fin bs1.length),
      (bs3.get i₁).l ≠ (bs1.get i₂).l := by
    intro i₁ i₂ h
    exact (List.nodup_append.mp hl_nodup).2.2 (bs3.get i₁).l
      (List.mem_map.mpr ⟨bs3.get i₁, List.get_mem bs3 i₁, rfl⟩)
      (bs1.get i₂).l (List.mem_map.mpr ⟨bs1.get i₂, List.get_mem bs1 i₂, rfl⟩) h
  let s0 : (Fin bs3.length × Fin 3) ⊕ Fin bs1.length → ℕ
    | .inl (i, j) => bitsVal (rBits (bs3.get i).l) + (π (bs3.get i) j).val
    | .inr i => bitsVal (rBits (bs1.get i).l)
  let s1 : (Fin bs3.length × Fin 3) ⊕ Fin bs1.length → ℕ
    | .inl (i, j) =>
      (((bs3.get i).target j).val (bs3.get i).l).1 +
        (((bs3.get i).target j).val (bs3.get i).l).2 + 1 + (π (bs3.get i) j).val
    | .inr i => (bs1.get i).job.1 + (bs1.get i).job.2 + 1
  let σ : Fin 2 → Job inst → ℕ
    | ⟨0, _⟩, k => s0 (e.symm k)
    | ⟨1, _⟩, k => s1 (e.symm k)
  have hs0_inj : Function.Injective s0 := by
    intro a b hab
    rcases a with ⟨i₁, j₁⟩ | i₁ <;> rcases b with ⟨i₂, j₂⟩ | i₂
    · have hm1 := hM3 (bs3.get i₁) (List.get_mem bs3 i₁)
      have hm2 := hM3 (bs3.get i₂) (List.get_mem bs3 i₂)
      have ⟨hl, hp⟩ := rVal_off_inj (p₁ := (π (bs3.get i₁) j₁).val)
        (p₂ := (π (bs3.get i₂) j₂).val) (hm1.trans hm2.symm)
        (by have := (π (bs3.get i₁) j₁).isLt; omega)
        (by have := (π (bs3.get i₂) j₂).isLt; omega) hab
      obtain rfl := hl3_inj i₁ i₂ hl
      exact congrArg (Sum.inl ∘ Prod.mk i₁)
        (hπ_inj (bs3.get i₁) (List.get_mem bs3 i₁) (Fin.ext hp))
    · have hm1 := hM3 (bs3.get i₁) (List.get_mem bs3 i₁)
      have hm2 := hM1 (bs1.get i₂) (List.get_mem bs1 i₂)
      have ⟨hl, _⟩ := rVal_off_inj (p₁ := (π (bs3.get i₁) j₁).val) (p₂ := 0)
        (hm1.trans hm2.symm) (by have := (π (bs3.get i₁) j₁).isLt; omega) (by decide)
        (by simpa only [s0, add_zero] using hab)
      exact absurd hl (hl31_ne i₁ i₂)
    · have hm1 := hM1 (bs1.get i₁) (List.get_mem bs1 i₁)
      have hm2 := hM3 (bs3.get i₂) (List.get_mem bs3 i₂)
      have ⟨hl, _⟩ := rVal_off_inj (p₁ := 0) (p₂ := (π (bs3.get i₂) j₂).val)
        (hm1.trans hm2.symm) (by decide) (by have := (π (bs3.get i₂) j₂).isLt; omega)
        (by simpa only [s0, add_zero] using hab)
      exact absurd hl.symm (hl31_ne i₂ i₁)
    · have hm1 := hM1 (bs1.get i₁) (List.get_mem bs1 i₁)
      have hm2 := hM1 (bs1.get i₂) (List.get_mem bs1 i₂)
      have ⟨hl, _⟩ := rVal_off_inj (p₁ := 0) (p₂ := 0) (hm1.trans hm2.symm)
        (by decide) (by decide) (by simpa only [s0, add_zero] using hab)
      exact congrArg Sum.inr (hl1_inj i₁ i₂ hl)
  have hs1_inj : Function.Injective s1 := by
    have h31_abs : ∀ (i₁ : Fin bs3.length) (j₁ : Fin 3) (i₂ : Fin bs1.length),
        s1 (.inl (i₁, j₁)) = s1 (.inr i₂) → False := fun i₁ j₁ i₂ hab => by
      have m1 := List.get_mem bs3 i₁; have m2 := List.get_mem bs1 i₂
      have hab' : (jobPair (bs3.get i₁).l ((bs3.get i₁).target j₁).c
            ((bs3.get i₁).target j₁).q).1 +
          (jobPair (bs3.get i₁).l ((bs3.get i₁).target j₁).c
            ((bs3.get i₁).target j₁).q).2 + 1 + (π (bs3.get i₁) j₁).val =
          (jobPair (bs1.get i₂).l (bs1.get i₂).t.c (bs1.get i₂).t.q).1 +
          (jobPair (bs1.get i₂).l (bs1.get i₂).t.c (bs1.get i₂).t.q).2 + 1 + 0 := by
        simpa only [s1, Block1.job, Target.val, add_zero] using hab
      have ⟨hqe, hoe⟩ := slot_inj ((hM3 _ m1).trans (hM1 _ m2).symm)
        (hc3 _ m1 j₁) (hc1 _ m2) ((hq3 _ m1 j₁).trans (hq1 _ m2).symm)
        (hoff3 _ m1 j₁) (by simpa only [add_zero] using hoff1 _ m2) hab'
      exact h31 _ m1 j₁ _ m2 hqe (by simpa only [add_zero] using hoe)
    intro a b hab
    rcases a with ⟨i₁, j₁⟩ | i₁ <;> rcases b with ⟨i₂, j₂⟩ | i₂
    · have m1 := List.get_mem bs3 i₁; have m2 := List.get_mem bs3 i₂
      have ⟨hqe, hoe⟩ := slot_inj (p₁ := (π (bs3.get i₁) j₁).val) (p₂ := (π (bs3.get i₂) j₂).val)
        ((hM3 _ m1).trans (hM3 _ m2).symm) (hc3 _ m1 j₁) (hc3 _ m2 j₂)
        ((hq3 _ m1 j₁).trans (hq3 _ m2 j₂).symm) (hoff3 _ m1 j₁) (hoff3 _ m2 j₂) hab
      have ⟨hl, hj⟩ := h33 _ m1 _ m2 j₁ j₂ hqe hoe
      obtain rfl := hl3_inj i₁ i₂ hl; subst hj; rfl
    · exact False.elim (h31_abs i₁ j₁ i₂ hab)
    · exact False.elim (h31_abs i₂ j₂ i₁ hab.symm)
    · have m1 := List.get_mem bs1 i₁; have m2 := List.get_mem bs1 i₂
      have hab' : (jobPair (bs1.get i₁).l (bs1.get i₁).t.c (bs1.get i₁).t.q).1 +
          (jobPair (bs1.get i₁).l (bs1.get i₁).t.c (bs1.get i₁).t.q).2 + 1 + 0 =
          (jobPair (bs1.get i₂).l (bs1.get i₂).t.c (bs1.get i₂).t.q).1 +
          (jobPair (bs1.get i₂).l (bs1.get i₂).t.c (bs1.get i₂).t.q).2 + 1 + 0 := by
        simpa only [s1, Block1.job, Target.val, add_zero] using hab
      have ⟨hqe, hoe⟩ := slot_inj ((hM1 _ m1).trans (hM1 _ m2).symm)
        (hc1 _ m1) (hc1 _ m2) ((hq1 _ m1).trans (hq1 _ m2).symm)
        (by simpa only [add_zero] using hoff1 _ m1)
        (by simpa only [add_zero] using hoff1 _ m2) hab'
      exact congrArg Sum.inr
        (hl1_inj i₁ i₂ (h11 _ m1 _ m2 hqe (by simpa only [add_zero] using hoe)))
  refine ⟨σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro m; fin_cases m
    · exact ⟨hs0_inj.comp e.symm.injective, fun _ _ h => h⟩
    · exact ⟨hs1_inj.comp e.symm.injective, fun _ _ h => h⟩
  · intro k; obtain ⟨x, rfl⟩ := e.surjective k; have hg := hget x
    rcases x with ⟨i, j⟩ | i <;>
      simp only [σ, Equiv.symm_apply_apply, s0, s1, delay, hg, Block1.job, Target.val, jobPair] <;>
      omega
  · intro k; obtain ⟨x, rfl⟩ := e.surjective k; have hg := hget x
    rcases x with ⟨i, j⟩ | i <;>
      simp only [σ, Equiv.symm_apply_apply, s0, releaseDate, hg, Block1.job, Target.val,
        jobPair] <;>
      omega
  · change ∑ k : Job inst, (σ 1 k + 1) ≤ targetK bs3 bs1
    rw [← e.sum_comp (fun k => σ 1 k + 1)]
    have hsplit : (∑ x : (Fin bs3.length × Fin 3) ⊕ Fin bs1.length, (σ 1 (e x) + 1)) =
        (∑ i : Fin bs3.length, ∑ j : Fin 3, (s1 (.inl (i, j)) + 1)) +
        ∑ i : Fin bs1.length, (s1 (.inr i) + 1) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [σ, Equiv.symm_apply_apply]
    rw [hsplit, targetK_eq_sum]
    apply le_of_eq; refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun (i : Fin bs3.length) _ => ?_
      have hpi := sum_fin3_bijective (hπ_inj (bs3.get i) (List.get_mem bs3 i))
      simp only [s1, Fin.sum_univ_three]; linarith
    · refine Finset.sum_congr rfl fun (i : Fin bs1.length) _ => by simp only [s1]

private theorem abstract_assign_of_feasible {bs3 : List Block3} {bs1 : List Block1} {M : ℕ}
    (hM3 : ∀ b ∈ bs3, b.l.length = M) (hM1 : ∀ b ∈ bs1, b.l.length = M)
    (hc3 : ∀ b ∈ bs3, ∀ j, (b.target j).c.length = 3) (hc1 : ∀ b ∈ bs1, b.t.c.length = 3)
    (hfeas : UnitFlowShopTransportationDelaysReleaseTimesFeasible
      (allJobs bs3 bs1, targetK bs3 bs1)) :
    ∃ π : Fin bs3.length → Fin 3 → Fin 3,
      (∀ i, Function.Injective (π i)) ∧
      (∀ (i₁ i₂ : Fin bs3.length) (j₁ j₂ : Fin 3),
        ((bs3.get i₁).target j₁).q = ((bs3.get i₂).target j₂).q →
        bitsVal ((bs3.get i₁).target j₁).c + (π i₁ j₁).val =
          bitsVal ((bs3.get i₂).target j₂).c + (π i₂ j₂).val →
        i₁ = i₂ ∧ j₁ = j₂) ∧
      (∀ (i₁ : Fin bs3.length) (j : Fin 3) (i₂ : Fin bs1.length),
        ((bs3.get i₁).target j).q = (bs1.get i₂).t.q →
        bitsVal ((bs3.get i₁).target j).c + (π i₁ j).val ≠ bitsVal (bs1.get i₂).t.c) := by
  let inst : UnitFlowShopTransportationDelaysReleaseTimesInstance :=
    (allJobs bs3 bs1, targetK bs3 bs1)
  obtain ⟨e, hget⟩ : ∃ e : (Fin bs3.length × Fin 3) ⊕ Fin bs1.length ≃
      Fin (allJobs bs3 bs1).length, ∀ x, (allJobs bs3 bs1).get (e x) =
      match x with
      | .inl (i, j) => ((bs3.get i).target j).val (bs3.get i).l
      | .inr i => (bs1.get i).job :=
    ⟨jobIndexEquiv bs3 bs1, fun x => by
      rcases x with ⟨i, j⟩ | i
      · simpa [jobIndexEquiv] using allJobs_getElem_left bs3 bs1 i j
      · simpa [jobIndexEquiv] using allJobs_getElem_right bs3 bs1 i⟩
  obtain ⟨σ, ⟨hm, hdel⟩, hrel, hsum⟩ := hfeas
  have h0inj : Function.Injective (σ 0) := (hm 0).1
  have h1inj : Function.Injective (σ 1) := (hm 1).1
  have hsum' :
      (∑ i : Fin bs3.length, ∑ j : Fin 3, (σ 1 (e (.inl (i, j))) + 1)) +
      (∑ i : Fin bs1.length, (σ 1 (e (.inr i)) + 1)) ≤ targetK bs3 bs1 := by
    change ∑ k : Job inst, (σ 1 k + 1) ≤ targetK bs3 bs1 at hsum
    rw [← e.sum_comp (fun k => σ 1 k + 1)] at hsum
    simpa [Fintype.sum_sum_type, Fintype.sum_prod_type] using hsum
  rw [targetK_eq_sum] at hsum'
  have hr3 : ∀ (i : Fin bs3.length) (j : Fin 3),
      bitsVal (rBits (bs3.get i).l) ≤ σ 0 (e (.inl (i, j))) := fun i j => by
    have h := hrel (e (.inl (i, j)))
    simp only [releaseDate, hget, Target.val, jobPair] at h; exact h
  have hd3 : ∀ (i : Fin bs3.length) (j : Fin 3),
      σ 0 (e (.inl (i, j))) + 1 + (((bs3.get i).target j).val (bs3.get i).l).2 ≤
        σ 1 (e (.inl (i, j))) := fun i j => by
    have h := hdel (e (.inl (i, j))); simp only [delay, hget] at h; exact h
  have hne3 : ∀ (i : Fin bs3.length) (j₁ j₂ : Fin 3), j₁ ≠ j₂ →
      σ 0 (e (.inl (i, j₁))) ≠ σ 0 (e (.inl (i, j₂))) := fun i j₁ j₂ hne heq => by
    have h := e.injective (h0inj heq); simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hne h.2
  have hlb3 : ∀ i : Fin bs3.length,
      (∑ j : Fin 3, ((((bs3.get i).target j).val (bs3.get i).l).1 +
        (((bs3.get i).target j).val (bs3.get i).l).2 + 3)) ≤
      ∑ j : Fin 3, (σ 1 (e (.inl (i, j))) + 1) := fun i => by
    have h3 := three_distinct_ge_sum (hr3 i 0) (hr3 i 1) (hr3 i 2)
      (hne3 i 0 1 (by decide)) (hne3 i 0 2 (by decide)) (hne3 i 1 2 (by decide))
    have d0 := hd3 i 0; have d1 := hd3 i 1; have d2 := hd3 i 2
    simp only [Fin.sum_univ_three, Target.val, jobPair] at d0 d1 d2 ⊢; omega
  have hlb1 : ∀ i : Fin bs1.length,
      (bs1.get i).job.1 + (bs1.get i).job.2 + 2 ≤ σ 1 (e (.inr i)) + 1 := fun i => by
    have hr := hrel (e (.inr i)); have hd := hdel (e (.inr i))
    simp only [releaseDate, delay, hget] at hr hd; omega
  have hsum3_le : (∑ i : Fin bs3.length, ∑ j : Fin 3,
        ((((bs3.get i).target j).val (bs3.get i).l).1 +
          (((bs3.get i).target j).val (bs3.get i).l).2 + 3)) ≤
      ∑ i : Fin bs3.length, ∑ j : Fin 3, (σ 1 (e (.inl (i, j))) + 1) :=
    Finset.sum_le_sum fun i _ => hlb3 i
  have hsum1_le : (∑ i : Fin bs1.length, ((bs1.get i).job.1 + (bs1.get i).job.2 + 2)) ≤
      ∑ i : Fin bs1.length, (σ 1 (e (.inr i)) + 1) :=
    Finset.sum_le_sum fun i _ => hlb1 i
  have heq3 : ∀ i : Fin bs3.length,
      (∑ j : Fin 3, ((((bs3.get i).target j).val (bs3.get i).l).1 +
        (((bs3.get i).target j).val (bs3.get i).l).2 + 3)) =
      ∑ j : Fin 3, (σ 1 (e (.inl (i, j))) + 1) := fun i =>
    (Finset.sum_eq_sum_iff_of_le (fun k _ => hlb3 k)).mp (by omega) i (Finset.mem_univ i)
  have heq1 : ∀ i : Fin bs1.length,
      (bs1.get i).job.1 + (bs1.get i).job.2 + 2 = σ 1 (e (.inr i)) + 1 := fun i =>
    (Finset.sum_eq_sum_iff_of_le (fun k _ => hlb1 k)).mp (by omega) i (Finset.mem_univ i)
  have h3_tight : ∀ (i : Fin bs3.length) (j : Fin 3),
      bitsVal (rBits (bs3.get i).l) ≤ σ 0 (e (.inl (i, j))) ∧
      σ 0 (e (.inl (i, j))) < bitsVal (rBits (bs3.get i).l) + 3 ∧
      σ 1 (e (.inl (i, j))) =
        σ 0 (e (.inl (i, j))) + 1 + (((bs3.get i).target j).val (bs3.get i).l).2 := by
    intro i j
    have h3 := three_distinct_ge_sum (hr3 i 0) (hr3 i 1) (hr3 i 2)
      (hne3 i 0 1 (by decide)) (hne3 i 0 2 (by decide)) (hne3 i 1 2 (by decide))
    have hi := heq3 i; have d0 := hd3 i 0; have d1 := hd3 i 1; have d2 := hd3 i 2
    simp only [Fin.sum_univ_three, Target.val, jobPair] at hi d0 d1 d2
    have hlt := three_distinct_ge_eq (hr3 i 0) (hr3 i 1) (hr3 i 2)
      (hne3 i 0 1 (by decide)) (hne3 i 0 2 (by decide)) (hne3 i 1 2 (by decide)) (by omega)
    have heq_d :
        σ 1 (e (.inl (i, 0))) =
          σ 0 (e (.inl (i, 0))) + 1 + (((bs3.get i).target 0).val (bs3.get i).l).2 ∧
        σ 1 (e (.inl (i, 1))) =
          σ 0 (e (.inl (i, 1))) + 1 + (((bs3.get i).target 1).val (bs3.get i).l).2 ∧
        σ 1 (e (.inl (i, 2))) =
          σ 0 (e (.inl (i, 2))) + 1 + (((bs3.get i).target 2).val (bs3.get i).l).2 := by
      simp only [Target.val, jobPair]; omega
    fin_cases j
    · exact ⟨hr3 i 0, hlt.1, heq_d.1⟩
    · exact ⟨hr3 i 1, hlt.2.1, heq_d.2.1⟩
    · exact ⟨hr3 i 2, hlt.2.2, heq_d.2.2⟩
  obtain ⟨π, hπ_val⟩ : ∃ π : Fin bs3.length → Fin 3 → Fin 3,
      ∀ (i : Fin bs3.length) (j : Fin 3),
        (π i j).val = σ 0 (e (.inl (i, j))) - bitsVal (rBits (bs3.get i).l) :=
    ⟨fun i j => ⟨σ 0 (e (.inl (i, j))) - bitsVal (rBits (bs3.get i).l),
      by have := h3_tight i j; omega⟩, fun _ _ => rfl⟩
  have hσ1_3 : ∀ (i : Fin bs3.length) (j : Fin 3),
      σ 1 (e (.inl (i, j))) =
        (((bs3.get i).target j).val (bs3.get i).l).1 +
          (((bs3.get i).target j).val (bs3.get i).l).2 + 1 + (π i j).val := fun i j => by
    have ht := h3_tight i j; have hv := hπ_val i j
    simp only [Target.val, jobPair] at ht ⊢; omega
  have hσ1_1 : ∀ (i : Fin bs1.length),
      σ 1 (e (.inr i)) = (bs1.get i).job.1 + (bs1.get i).job.2 + 1 :=
    fun i => by have := heq1 i; omega
  refine ⟨π, ?_, ?_, ?_⟩
  · intro i j₁ j₂ h
    have hv := congrArg Fin.val h; rw [hπ_val, hπ_val] at hv
    have ht1 := h3_tight i j₁; have ht2 := h3_tight i j₂
    simpa using e.injective (h0inj (show σ 0 (e (.inl (i, j₁))) = σ 0 (e (.inl (i, j₂))) by omega))
  · intro i₁ i₂ j₁ j₂ hq hoff
    have e₁ := rVal_add_tVal (l := (bs3.get i₁).l) (q := ((bs3.get i₁).target j₁).q)
      (hc3 _ (List.get_mem bs3 i₁) j₁)
    have e₂ := rVal_add_tVal (l := (bs3.get i₂).l) (q := ((bs3.get i₂).target j₂).q)
      (hc3 _ (List.get_mem bs3 i₂) j₂)
    rw [hM3 _ (List.get_mem bs3 i₁)] at e₁; rw [hM3 _ (List.get_mem bs3 i₂)] at e₂
    have hqv : bitsVal ((bs3.get i₁).target j₁).q = bitsVal ((bs3.get i₂).target j₂).q :=
      congrArg bitsVal hq
    have hσeq : σ 1 (e (.inl (i₁, j₁))) = σ 1 (e (.inl (i₂, j₂))) := by
      rw [hσ1_3, hσ1_3]; dsimp only [Target.val, jobPair]; rw [hqv] at e₁; linarith
    simpa using e.injective (h1inj hσeq)
  · intro i₁ j i₂ hq hoff
    have e₁ := rVal_add_tVal (l := (bs3.get i₁).l) (q := ((bs3.get i₁).target j).q)
      (hc3 _ (List.get_mem bs3 i₁) j)
    have e₂ := rVal_add_tVal (l := (bs1.get i₂).l) (q := (bs1.get i₂).t.q)
      (hc1 _ (List.get_mem bs1 i₂))
    rw [hM3 _ (List.get_mem bs3 i₁)] at e₁; rw [hM1 _ (List.get_mem bs1 i₂)] at e₂
    have hqv : bitsVal ((bs3.get i₁).target j).q = bitsVal (bs1.get i₂).t.q := congrArg bitsVal hq
    have hσeq : σ 1 (e (.inl (i₁, j))) = σ 1 (e (.inr i₂)) := by
      rw [hσ1_3, hσ1_1]; dsimp only [Block1.job, Target.val, jobPair]; rw [hqv] at e₁; linarith
    have := e.injective (h1inj hσeq); simp at this

/-! ### 3-COLORING to zero-slack flow-shop blocks -/

private theorem bit3_inj : Function.Injective bit3 := by
  intro a b h
  have hv := congrArg bitsVal h
  rw [bitsVal_bit3, bitsVal_bit3] at hv
  exact Fin.ext hv

private def mkBlockId (uOH kOH : List Bool) (code : Fin 32) : List Bool :=
  uOH ++ kOH ++ bit5 code

private def mkReg (tag : Fin 8) (r : Fin 3) (uPart kPart : List Bool) : List Bool :=
  bit3 tag ++ bit2 r ++ uPart ++ kPart ++ [true]

private theorem mkReg_length {n m : ℕ} {tag : Fin 8} {r : Fin 3} {uP kP : List Bool}
    (hu : uP.length = n) (hk : kP.length = m + 1) :
    (mkReg tag r uP kP).length = n + m + 7 := by
  simp only [mkReg, List.length_append, bit3_length, bit2_length, hu, hk,
    List.length_cons, List.length_nil]
  omega

private theorem mkReg_getLast? (tag : Fin 8) (r : Fin 3) (uP kP : List Bool) :
    (mkReg tag r uP kP).getLast? = some true := by
  unfold mkReg
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  rfl

private theorem mkReg_tag_eq {t₁ t₂ : Fin 8} {r₁ r₂ : Fin 3} {u₁ u₂ k₁ k₂ : List Bool}
    (h : mkReg t₁ r₁ u₁ k₁ = mkReg t₂ r₂ u₂ k₂) : t₁ = t₂ := by
  have ht := congrArg (List.take 3) h
  simp only [mkReg, List.append_assoc, List.take_left' (bit3_length _)] at ht
  exact bit3_inj ht

private theorem mkReg_inj {n m : ℕ} {tag₁ tag₂ : Fin 8} {r₁ r₂ : Fin 3}
    {uP₁ uP₂ kP₁ kP₂ : List Bool}
    (hu₁ : uP₁.length = n) (hu₂ : uP₂.length = n)
    (_hk₁ : kP₁.length = m + 1) (_hk₂ : kP₂.length = m + 1)
    (h : mkReg tag₁ r₁ uP₁ kP₁ = mkReg tag₂ r₂ uP₂ kP₂) :
    tag₁ = tag₂ ∧ r₁ = r₂ ∧ uP₁ = uP₂ ∧ kP₁ = kP₂ := by
  unfold mkReg at h
  have h1 := List.append_inj_left' h rfl
  have h2 := List.append_inj h1 (by simp [bit3_length, bit2_length, hu₁, hu₂])
  have h3 := List.append_inj h2.1 (by simp [bit3_length, bit2_length])
  have h4 := List.append_inj h3.1 (by simp [bit3_length])
  exact ⟨bit3_inj h4.1, bit2_inj h4.2, h3.2, h2.2⟩

private theorem mkBlockId_length {n m : ℕ} {uOH kOH : List Bool} {code : Fin 32}
    (hu : uOH.length = n) (hk : kOH.length = m + 1) :
    (mkBlockId uOH kOH code).length = n + m + 6 := by
  simp only [mkBlockId, List.length_append, hu, hk, bit5_length]
  omega

private theorem mkBlockId_inj {n m : ℕ} {uOH₁ uOH₂ kOH₁ kOH₂ : List Bool} {cd₁ cd₂ : Fin 32}
    (hu₁ : uOH₁.length = n) (hu₂ : uOH₂.length = n)
    (hk₁ : kOH₁.length = m + 1) (hk₂ : kOH₂.length = m + 1)
    (h : mkBlockId uOH₁ kOH₁ cd₁ = mkBlockId uOH₂ kOH₂ cd₂) :
    uOH₁ = uOH₂ ∧ kOH₁ = kOH₂ ∧ cd₁ = cd₂ := by
  unfold mkBlockId at h
  have h1 := List.append_inj h (by simp [hu₁, hu₂, hk₁, hk₂])
  have h2 := List.append_inj h1.1 (by simp [hu₁, hu₂])
  exact ⟨h2.1, h2.2, bit5_inj h1.2⟩

private def vcBlock (uOH kOH kInit : List Bool) : Block3 where
  l := mkBlockId uOH kOH 0
  t0 := ⟨bit3 1, mkReg 0 0 uOH kInit⟩
  t1 := ⟨bit3 1, mkReg 0 1 uOH kInit⟩
  t2 := ⟨bit3 1, mkReg 0 2 uOH kInit⟩

private def sp1Block (uOH kOH kPrev kInit nZero : List Bool)
    (isK0 isLeft : Bool) (r : Fin 3) : Block3 where
  l := mkBlockId uOH kOH ⟨1 + r.val, by omega⟩
  t0 := if isK0 then ⟨bit3 3, mkReg 0 r uOH kInit⟩ else ⟨bit3 1, mkReg 2 r uOH kPrev⟩
  t1 := ⟨bit3 0, mkReg 1 r uOH kOH⟩
  t2 := if isLeft then ⟨bit3 2, mkReg 3 r nZero kOH⟩ else ⟨bit3 0, mkReg 4 r uOH kOH⟩

private def sp2Block (uOH kOH nZero : List Bool) (isRight : Bool) (r : Fin 3) : Block3 where
  l := mkBlockId uOH kOH ⟨4 + r.val, by omega⟩
  t0 := ⟨bit3 1, mkReg 1 r uOH kOH⟩
  t1 := ⟨bit3 0, mkReg 2 r uOH kOH⟩
  t2 := if isRight then ⟨bit3 0, mkReg 3 r nZero kOH⟩ else ⟨bit3 0, mkReg 5 r uOH kOH⟩

private def sp1Blocker0 (uOH kOH kPrev kInit : List Bool) (isK0 : Bool) (r : Fin 3) : Block1 :=
  ⟨mkBlockId uOH kOH ⟨7 + 3 * r.val, by omega⟩,
    if isK0 then ⟨bit3 5, mkReg 0 r uOH kInit⟩ else ⟨bit3 3, mkReg 2 r uOH kPrev⟩⟩
private def sp1Blocker1 (uOH kOH : List Bool) (r : Fin 3) : Block1 :=
  ⟨mkBlockId uOH kOH ⟨8 + 3 * r.val, by omega⟩, ⟨bit3 0, mkReg 1 r uOH kOH⟩⟩
private def sp1Blocker2 (uOH kOH nZero : List Bool) (isLeft : Bool) (r : Fin 3) : Block1 :=
  ⟨mkBlockId uOH kOH ⟨9 + 3 * r.val, by omega⟩,
    if isLeft then ⟨bit3 3, mkReg 3 r nZero kOH⟩ else ⟨bit3 1, mkReg 4 r uOH kOH⟩⟩
private def sp2Blocker0 (uOH kOH : List Bool) (r : Fin 3) : Block1 :=
  ⟨mkBlockId uOH kOH ⟨16 + 3 * r.val, by omega⟩, ⟨bit3 3, mkReg 1 r uOH kOH⟩⟩
private def sp2Blocker1 (uOH kOH : List Bool) (r : Fin 3) : Block1 :=
  ⟨mkBlockId uOH kOH ⟨17 + 3 * r.val, by omega⟩, ⟨bit3 0, mkReg 2 r uOH kOH⟩⟩
private def sp2Blocker2 (uOH kOH nZero : List Bool) (isRight : Bool) (r : Fin 3) : Block1 :=
  ⟨mkBlockId uOH kOH ⟨18 + 3 * r.val, by omega⟩,
    if isRight then ⟨bit3 1, mkReg 3 r nZero kOH⟩ else ⟨bit3 1, mkReg 5 r uOH kOH⟩⟩

private def stepBlocks3Raw (uOH kOH kPrev kInit nZero : List Bool)
    (isK0 isLeft isRight : Bool) : List Block3 :=
  (if isK0 then [vcBlock uOH kOH kInit] else []) ++
    [sp1Block uOH kOH kPrev kInit nZero isK0 isLeft 0,
     sp2Block uOH kOH nZero isRight 0,
     sp1Block uOH kOH kPrev kInit nZero isK0 isLeft 1,
     sp2Block uOH kOH nZero isRight 1,
     sp1Block uOH kOH kPrev kInit nZero isK0 isLeft 2,
     sp2Block uOH kOH nZero isRight 2]

private def spBlockersR (uOH kOH kPrev kInit nZero : List Bool)
    (isK0 isLeft isRight : Bool) (r : Fin 3) : List Block1 :=
  [sp1Blocker0 uOH kOH kPrev kInit isK0 r, sp1Blocker1 uOH kOH r,
   sp1Blocker2 uOH kOH nZero isLeft r,
   sp2Blocker0 uOH kOH r, sp2Blocker1 uOH kOH r, sp2Blocker2 uOH kOH nZero isRight r]

private def stepBlocks1Raw (uOH kOH kPrev kInit nZero : List Bool)
    (isK0 isLeft isRight : Bool) : List Block1 :=
  spBlockersR uOH kOH kPrev kInit nZero isK0 isLeft isRight 0 ++
    spBlockersR uOH kOH kPrev kInit nZero isK0 isLeft isRight 1 ++
    spBlockersR uOH kOH kPrev kInit nZero isK0 isLeft isRight 2

private def stepBlocks3 (n : ℕ) (es : List (ℕ × ℕ)) (u k : ℕ) : List Block3 :=
  let m := es.length
  stepBlocks3Raw (oneHot n u) (oneHot (m + 1) k) (oneHot (m + 1) (k - 1))
    (oneHot (m + 1) 0) (List.replicate n false)
    (decide (k = 0))
    (decide (k < m ∧ (es.getD k (0, 0)).1 = u))
    (decide (k < m ∧ (es.getD k (0, 0)).2 = u))

private def stepBlocks1 (n : ℕ) (es : List (ℕ × ℕ)) (u k : ℕ) : List Block1 :=
  let m := es.length
  stepBlocks1Raw (oneHot n u) (oneHot (m + 1) k) (oneHot (m + 1) (k - 1))
    (oneHot (m + 1) 0) (List.replicate n false)
    (decide (k = 0))
    (decide (k < m ∧ (es.getD k (0, 0)).1 = u))
    (decide (k < m ∧ (es.getD k (0, 0)).2 = u))

private def graphBlocks3 (n : ℕ) (es : List (ℕ × ℕ)) : List Block3 :=
  (List.range n).flatMap fun u => (List.range (es.length + 1)).flatMap fun k =>
    stepBlocks3 n es u k

private def graphBlocks1 (n : ℕ) (es : List (ℕ × ℕ)) : List Block1 :=
  (List.range n).flatMap fun u => (List.range (es.length + 1)).flatMap fun k =>
    stepBlocks1 n es u k

private def graphInst (n : ℕ) (es : List (ℕ × ℕ)) :
    UnitFlowShopTransportationDelaysReleaseTimesInstance :=
  (allJobs (graphBlocks3 n es) (graphBlocks1 n es),
    targetK (graphBlocks3 n es) (graphBlocks1 n es))

/-! ### Structural invariants of the graph blocks -/

private theorem mem_stepBlocks3_iff {n : ℕ} {es : List (ℕ × ℕ)} {u k : ℕ} {b : Block3} :
    b ∈ stepBlocks3 n es u k ↔
      (k = 0 ∧ b = vcBlock (oneHot n u) (oneHot (es.length + 1) 0) (oneHot (es.length + 1) 0)) ∨
      (∃ r : Fin 3, b = sp1Block (oneHot n u) (oneHot (es.length + 1) k)
        (oneHot (es.length + 1) (k - 1)) (oneHot (es.length + 1) 0) (List.replicate n false)
        (decide (k = 0)) (decide (k < es.length ∧ (es.getD k (0, 0)).1 = u)) r) ∨
      (∃ r : Fin 3, b = sp2Block (oneHot n u) (oneHot (es.length + 1) k)
        (List.replicate n false) (decide (k < es.length ∧ (es.getD k (0, 0)).2 = u)) r) := by
  unfold stepBlocks3 stepBlocks3Raw
  by_cases hk0 : k = 0
  · subst hk0
    simp only [decide_true, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, true_and]
    exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl ⟨_, rfl⟩) | exact Or.inr (Or.inr ⟨_, rfl⟩),
      by rintro (rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩); · exact Or.inl rfl
         · fin_cases r <;> simp
         · fin_cases r <;> simp⟩
  · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, false_and, false_or]
    exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩,
      by rintro (⟨r, rfl⟩ | ⟨r, rfl⟩) <;> fin_cases r <;> simp⟩

private theorem mem_stepBlocks1_iff {n : ℕ} {es : List (ℕ × ℕ)} {u k : ℕ} {b : Block1} :
    b ∈ stepBlocks1 n es u k ↔
      ∃ r : Fin 3,
        b = sp1Blocker0 (oneHot n u) (oneHot (es.length + 1) k)
            (oneHot (es.length + 1) (k - 1)) (oneHot (es.length + 1) 0) (decide (k = 0)) r ∨
        b = sp1Blocker1 (oneHot n u) (oneHot (es.length + 1) k) r ∨
        b = sp1Blocker2 (oneHot n u) (oneHot (es.length + 1) k) (List.replicate n false)
            (decide (k < es.length ∧ (es.getD k (0, 0)).1 = u)) r ∨
        b = sp2Blocker0 (oneHot n u) (oneHot (es.length + 1) k) r ∨
        b = sp2Blocker1 (oneHot n u) (oneHot (es.length + 1) k) r ∨
        b = sp2Blocker2 (oneHot n u) (oneHot (es.length + 1) k) (List.replicate n false)
            (decide (k < es.length ∧ (es.getD k (0, 0)).2 = u)) r := by
  unfold stepBlocks1 stepBlocks1Raw spBlockersR
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, by tauto⟩
    · exact ⟨1, by tauto⟩
    · exact ⟨2, by tauto⟩
  · rintro ⟨r, h⟩
    fin_cases r <;> tauto

private theorem mem_graphBlocks3_iff {n : ℕ} {es : List (ℕ × ℕ)} {b : Block3} :
    b ∈ graphBlocks3 n es ↔
      ∃ u < n, ∃ k < es.length + 1, b ∈ stepBlocks3 n es u k := by
  simp [graphBlocks3, List.mem_flatMap, List.mem_range]

private theorem mem_graphBlocks1_iff {n : ℕ} {es : List (ℕ × ℕ)} {b : Block1} :
    b ∈ graphBlocks1 n es ↔
      ∃ u < n, ∃ k < es.length + 1, b ∈ stepBlocks1 n es u k := by
  simp [graphBlocks1, List.mem_flatMap, List.mem_range]

private theorem graphBlocks3_l_length {n : ℕ} {es : List (ℕ × ℕ)} {b : Block3}
    (hb : b ∈ graphBlocks3 n es) : b.l.length = n + es.length + 6 := by
  obtain ⟨u, hu, k, hk, hb⟩ := mem_graphBlocks3_iff.mp hb
  rcases mem_stepBlocks3_iff.mp hb with ⟨rfl, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact mkBlockId_length (oneHot_length hu) (oneHot_length (Nat.zero_lt_succ _))
  · exact mkBlockId_length (oneHot_length hu) (oneHot_length hk)
  · exact mkBlockId_length (oneHot_length hu) (oneHot_length hk)

private theorem graphBlocks1_l_length {n : ℕ} {es : List (ℕ × ℕ)} {b : Block1}
    (hb : b ∈ graphBlocks1 n es) : b.l.length = n + es.length + 6 := by
  obtain ⟨u, hu, k, hk, hb⟩ := mem_graphBlocks1_iff.mp hb
  obtain ⟨r, h⟩ := mem_stepBlocks1_iff.mp hb
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mkBlockId_length (oneHot_length hu) (oneHot_length hk)

private theorem graphBlocks3_targets {n : ℕ} {es : List (ℕ × ℕ)} {b : Block3}
    (hb : b ∈ graphBlocks3 n es) (j : Fin 3) :
    (b.target j).c.length = 3 ∧ (b.target j).q.length = n + es.length + 7 ∧
    (b.target j).q.getLast? = some true ∧ bitsVal (b.target j).c + 2 < 8 := by
  obtain ⟨u, hu, k, hk, hb⟩ := mem_graphBlocks3_iff.mp hb
  have huL := oneHot_length hu; have hkL := oneHot_length hk
  have hk0L : (oneHot (es.length + 1) 0).length = es.length + 1 :=
    oneHot_length (Nat.zero_lt_succ es.length)
  have hkpL : (oneHot (es.length + 1) (k - 1)).length = es.length + 1 := oneHot_length (by omega)
  have hzL : (List.replicate n false).length = n := List.length_replicate
  rcases mem_stepBlocks3_iff.mp hb with ⟨rfl, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · fin_cases j <;> exact ⟨rfl, mkReg_length huL hk0L, mkReg_getLast? ..,
      by dsimp only [Block3.target, vcBlock]; rw [bitsVal_bit3]; decide⟩
  · fin_cases j <;> dsimp only [Block3.target, sp1Block] <;> try split_ifs
    all_goals exact ⟨rfl, mkReg_length (by first | exact huL | exact hzL)
      (by first | exact hkL | exact hk0L | exact hkpL), mkReg_getLast? ..,
      by (try dsimp only); rw [bitsVal_bit3]; decide⟩
  · fin_cases j <;> dsimp only [Block3.target, sp2Block] <;> try split_ifs
    all_goals exact ⟨rfl, mkReg_length (by first | exact huL | exact hzL) hkL,
      mkReg_getLast? .., by (try dsimp only); rw [bitsVal_bit3]; decide⟩

private theorem graphBlocks1_targets {n : ℕ} {es : List (ℕ × ℕ)} {b : Block1}
    (hb : b ∈ graphBlocks1 n es) :
    b.t.c.length = 3 ∧ b.t.q.length = n + es.length + 7 ∧
    b.t.q.getLast? = some true ∧ bitsVal b.t.c < 8 := by
  obtain ⟨u, hu, k, hk, hb⟩ := mem_graphBlocks1_iff.mp hb
  have huL := oneHot_length hu; have hkL := oneHot_length hk
  have hk0L : (oneHot (es.length + 1) 0).length = es.length + 1 :=
    oneHot_length (Nat.zero_lt_succ es.length)
  have hkpL : (oneHot (es.length + 1) (k - 1)).length = es.length + 1 := oneHot_length (by omega)
  have hzL : (List.replicate n false).length = n := List.length_replicate
  obtain ⟨r, h⟩ := mem_stepBlocks1_iff.mp hb
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [sp1Blocker0, sp1Blocker1, sp1Blocker2, sp2Blocker0, sp2Blocker1, sp2Blocker2] <;>
    try split_ifs
  all_goals exact ⟨rfl, mkReg_length (by first | exact huL | exact hzL)
    (by first | exact hkL | exact hk0L | exact hkpL), mkReg_getLast? ..,
    by (try dsimp only); rw [bitsVal_bit3]; decide⟩

private theorem graphBlocks_l_nodup (n : ℕ) (es : List (ℕ × ℕ)) :
    ((graphBlocks3 n es).map Block3.l ++ (graphBlocks1 n es).map Block1.l).Nodup := by
  let codes3 (k : ℕ) : List (Fin 32) := (if k = 0 then [0] else []) ++ [1, 4, 2, 5, 3, 6]
  let codes1 : List (Fin 32) :=
    [7, 8, 9, 16, 17, 18, 10, 11, 12, 19, 20, 21, 13, 14, 15, 22, 23, 24]
  have h3_eq : (graphBlocks3 n es).map Block3.l =
      (List.range n).flatMap fun u => (List.range (es.length + 1)).flatMap fun k =>
        (codes3 k).map fun cd => mkBlockId (oneHot n u) (oneHot (es.length + 1) k) cd := by
    simp only [graphBlocks3, List.map_flatMap]; congr 1; funext u; congr 1; funext k
    unfold stepBlocks3 stepBlocks3Raw codes3; by_cases hk : k = 0 <;>
      simp [hk, vcBlock, sp1Block, sp2Block]
  have h1_eq : (graphBlocks1 n es).map Block1.l =
      (List.range n).flatMap fun u => (List.range (es.length + 1)).flatMap fun k =>
        codes1.map fun cd => mkBlockId (oneHot n u) (oneHot (es.length + 1) k) cd := by
    simp only [graphBlocks1, List.map_flatMap]; rfl
  have hnodup_flat : ∀ (f : ℕ → List (Fin 32)), (∀ k, (f k).Nodup) →
      ((List.range n).flatMap fun u => (List.range (es.length + 1)).flatMap fun k =>
        (f k).map fun cd => mkBlockId (oneHot n u) (oneHot (es.length + 1) k) cd).Nodup := by
    intro f hf; rw [List.nodup_flatMap]; refine ⟨fun u hu => ?_, ?_⟩
    · rw [List.mem_range] at hu; rw [List.nodup_flatMap]; refine ⟨fun k hk => ?_, ?_⟩
      · rw [List.mem_range] at hk
        exact (hf k).map fun _ _ h => (mkBlockId_inj (oneHot_length hu) (oneHot_length hu)
          (oneHot_length hk) (oneHot_length hk) h).2.2
      · rw [List.pairwise_iff_getElem]; intro i j hi hj hij _ hx hy
        simp only [List.getElem_range, List.mem_map] at hx hy
        obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, heq⟩ := hy
        have hki : i < es.length + 1 := by simpa using hi
        have hkj : j < es.length + 1 := by simpa using hj
        have := oneHot_inj hkj hki (mkBlockId_inj (oneHot_length hu) (oneHot_length hu)
          (oneHot_length hkj) (oneHot_length hki) heq).2.1; omega
    · rw [List.pairwise_iff_getElem]; intro i j hi hj hij _ hx hy
      simp only [List.getElem_range, List.mem_flatMap, List.mem_range, List.mem_map] at hx hy
      obtain ⟨k₁, hk₁, _, _, rfl⟩ := hx; obtain ⟨k₂, hk₂, _, _, heq⟩ := hy
      have hui : i < n := by simpa using hi
      have huj : j < n := by simpa using hj
      have := oneHot_inj huj hui (mkBlockId_inj (oneHot_length huj) (oneHot_length hui)
        (oneHot_length hk₂) (oneHot_length hk₁) heq).1; omega
  rw [h3_eq, h1_eq, List.nodup_append]
  refine ⟨hnodup_flat codes3 (fun k => by by_cases hk : k = 0 <;> simp [codes3, hk]),
    hnodup_flat (fun _ => codes1) (fun _ => by decide), ?_⟩
  intro x hx y hy hxy; subst hxy
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx hy
  obtain ⟨u₁, hu₁, k₁, hk₁, cd₁, hcd₁, rfl⟩ := hx
  obtain ⟨u₂, hu₂, k₂, hk₂, cd₂, hcd₂, heq⟩ := hy
  have hcd := (mkBlockId_inj (oneHot_length hu₂) (oneHot_length hu₁)
    (oneHot_length hk₂) (oneHot_length hk₁) heq).2.2
  subst hcd
  have h1 : cd₂.val < 7 := by
    by_cases hk : k₁ = 0
    · simp only [codes3, hk, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hcd₁
      rcases hcd₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [codes3, hk, ↓reduceIte, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hcd₁
      rcases hcd₁ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h2 : 7 ≤ cd₂.val := by
    simp only [codes1, List.mem_cons, List.not_mem_nil, or_false] at hcd₂
    rcases hcd₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  omega

/-! ### Forward direction: 3-coloring implies schedule feasibility -/

private def uOf (n : ℕ) (l : List Bool) : ℕ :=
  (l.take n).findIdx id

private def codeOf (n m : ℕ) (l : List Bool) : ℕ :=
  bitsVal (l.drop (n + (m + 1)))

private theorem uOf_mkBlockId {n m u k : ℕ} (hu : u < n) (_hk : k < m + 1) (cd : Fin 32) :
    uOf n (mkBlockId (oneHot n u) (oneHot (m + 1) k) cd) = u := by
  unfold uOf mkBlockId
  rw [List.append_assoc, List.take_left' (oneHot_length hu)]
  unfold oneHot
  have haux : ∀ a r, (List.replicate a false ++ true :: r).findIdx id = a := by
    intro a r
    induction a with
    | zero => simp [List.findIdx_cons]
    | succ a iha => simp [List.replicate_succ, List.findIdx_cons, iha]
  exact haux u _

private theorem codeOf_mkBlockId {n m u k : ℕ} (hu : u < n) (hk : k < m + 1) (cd : Fin 32) :
    codeOf n m (mkBlockId (oneHot n u) (oneHot (m + 1) k) cd) = cd.val := by
  unfold codeOf mkBlockId
  have hlen : (oneHot n u ++ oneHot (m + 1) k).length = n + (m + 1) := by
    rw [List.length_append, oneHot_length hu, oneHot_length hk]
  rw [List.drop_left' hlen, bitsVal_bit5]

private def swapFin3 (a : Fin 3) (j : Fin 3) : Fin 3 :=
  if j = a then 2 else if j = 2 then a else j

private theorem swapFin3_inj (a : Fin 3) : Function.Injective (swapFin3 a) := by
  intro x y h
  fin_cases a <;> fin_cases x <;> fin_cases y <;> simp_all [swapFin3]

private def rotFin3 (j : Fin 3) : Fin 3 :=
  ⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

private theorem rotFin3_inj : Function.Injective rotFin3 := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [rotFin3]

private def assignOf (n m : ℕ) (c : ℕ → Fin 3) (b : Block3) : Fin 3 → Fin 3 :=
  let u := uOf n b.l
  let cd := codeOf n m b.l
  if cd = 0 then swapFin3 (c u)
  else if cd ≤ 3 then (if (c u).val + 1 = cd then rotFin3 else id)
  else (if (c u).val + 4 = cd then id else rotFin3)

private theorem assignOf_inj (n m : ℕ) (c : ℕ → Fin 3) (b : Block3) :
    Function.Injective (assignOf n m c b) := by
  unfold assignOf
  dsimp only
  split_ifs
  · exact swapFin3_inj _
  · exact rotFin3_inj
  · exact Function.injective_id
  · exact Function.injective_id
  · exact rotFin3_inj

private theorem assignOf_vc {n m u : ℕ} (hu : u < n) (c : ℕ → Fin 3) :
    assignOf n m c (vcBlock (oneHot n u) (oneHot (m + 1) 0) (oneHot (m + 1) 0)) =
      swapFin3 (c u) := by
  unfold assignOf vcBlock
  rw [uOf_mkBlockId hu (Nat.zero_lt_succ m), codeOf_mkBlockId hu (Nat.zero_lt_succ m)]
  rfl

private theorem assignOf_sp1 {n m u k : ℕ} (hu : u < n) (hk : k < m + 1)
    (kPrev kInit nZero : List Bool) (isK0 isLeft : Bool) (r : Fin 3) (c : ℕ → Fin 3) :
    assignOf n m c (sp1Block (oneHot n u) (oneHot (m + 1) k) kPrev kInit nZero isK0 isLeft r) =
      if c u = r then rotFin3 else id := by
  unfold assignOf sp1Block
  rw [uOf_mkBlockId hu hk, codeOf_mkBlockId hu hk]
  dsimp only
  split_ifs <;> first | rfl | omega

private theorem assignOf_sp2 {n m u k : ℕ} (hu : u < n) (hk : k < m + 1)
    (nZero : List Bool) (isRight : Bool) (r : Fin 3) (c : ℕ → Fin 3) :
    assignOf n m c (sp2Block (oneHot n u) (oneHot (m + 1) k) nZero isRight r) =
      if c u = r then id else rotFin3 := by
  unfold assignOf sp2Block
  rw [uOf_mkBlockId hu hk, codeOf_mkBlockId hu hk]
  dsimp only
  split_ifs <;> first | rfl | omega

-- Every `(b ∈ graphBlocks3, j)` or `b ∈ graphBlocks1` lands at a unique `(tag, r, uP, kP, slot)`
-- when `c` is a proper 3-coloring of `es`, proved by mapping each `(q, slot)` back to the unique
-- block ID `l` and index `j` that can occupy it.
private theorem feasible_of_colProper {n : ℕ} {es : List (ℕ × ℕ)} {c : ℕ → Fin 3}
    (hc : Cslib.Complexity.Karp.ColProper c es) :
    UnitFlowShopTransportationDelaysReleaseTimesFeasible (graphInst n es) := by
  let m := es.length
  let bs3 := graphBlocks3 n es
  let bs1 := graphBlocks1 n es
  let π := assignOf n m c
  let bid (u k : ℕ) (cd : Fin 32) := mkBlockId (oneHot n u) (oneHot (m + 1) k) cd
  have h3_spec : ∀ b ∈ bs3, ∀ j : Fin 3,
      let q := (b.target j).q; let s := bitsVal (b.target j).c + (π b j).val
      (∃ u < n, ∃ r : Fin 3, q = mkReg 0 r (oneHot n u) (oneHot (m + 1) 0) ∧
        ((b.l = bid u 0 0 ∧ j = r ∧ (if c u = r then s = 3 else s = 1 ∨ s = 2)) ∨
         (b.l = bid u 0 ⟨1 + r.val, by omega⟩ ∧ j = 0 ∧
            (if c u = r then s = 4 else s = 3)))) ∨
      (∃ u < n, ∃ k < m + 1, ∃ r : Fin 3, q = mkReg 1 r (oneHot n u) (oneHot (m + 1) k) ∧
        ((b.l = bid u k ⟨1 + r.val, by omega⟩ ∧ j = 1 ∧ (if c u = r then s = 2 else s = 1)) ∨
         (b.l = bid u k ⟨4 + r.val, by omega⟩ ∧ j = 0 ∧ (if c u = r then s = 1 else s = 2)))) ∨
      (∃ u < n, ∃ k < m + 1, ∃ r : Fin 3, q = mkReg 2 r (oneHot n u) (oneHot (m + 1) k) ∧
        ((b.l = bid u k ⟨4 + r.val, by omega⟩ ∧ j = 1 ∧ (if c u = r then s = 1 else s = 2)) ∨
         (b.l = bid u (k + 1) ⟨1 + r.val, by omega⟩ ∧ j = 0 ∧
            (if c u = r then s = 2 else s = 1)))) ∨
      (∃ k < m, ∃ r : Fin 3, q = mkReg 3 r (List.replicate n false) (oneHot (m + 1) k) ∧
        ((∃ u < n, (es.getD k (0, 0)).1 = u ∧ b.l = bid u k ⟨1 + r.val, by omega⟩ ∧ j = 2 ∧
            (if c u = r then s = 2 else s = 4)) ∨
         (∃ v < n, (es.getD k (0, 0)).2 = v ∧ b.l = bid v k ⟨4 + r.val, by omega⟩ ∧ j = 2 ∧
            (if c v = r then s = 2 else s = 0)))) ∨
      (∃ u < n, ∃ k < m + 1, ∃ r : Fin 3, q = mkReg 4 r (oneHot n u) (oneHot (m + 1) k) ∧
        b.l = bid u k ⟨1 + r.val, by omega⟩ ∧ j = 2 ∧ (s = 0 ∨ s = 2)) ∨
      (∃ u < n, ∃ k < m + 1, ∃ r : Fin 3, q = mkReg 5 r (oneHot n u) (oneHot (m + 1) k) ∧
        b.l = bid u k ⟨4 + r.val, by omega⟩ ∧ j = 2 ∧ (s = 0 ∨ s = 2)) := by
    intro b hb j
    obtain ⟨u, hu, k, hk, hb⟩ := mem_graphBlocks3_iff.mp hb
    rcases mem_stepBlocks3_iff.mp hb with ⟨rfl, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
    · left; refine ⟨u, hu, j, by fin_cases j <;> rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩
      dsimp only [π]; rw [assignOf_vc hu c]
      have hcb : bitsVal ((vcBlock (oneHot n u) (oneHot (m + 1) 0)
          (oneHot (m + 1) 0)).target j).c = 1 := by
        fin_cases j <;> dsimp only [Block3.target, vcBlock] <;> rw [bitsVal_bit3] <;> rfl
      rw [hcb]; split_ifs with hcr
      · subst hcr; simp [swapFin3]
      · have hne : j ≠ c u := fun h => hcr h.symm
        have h2 : swapFin3 (c u) (c u) = 2 := by simp [swapFin3]
        have hne2 : swapFin3 (c u) j ≠ 2 := fun h => hne (swapFin3_inj (c u) (h.trans h2.symm))
        have := (swapFin3 (c u) j).isLt; omega
    · have hpi := assignOf_sp1 hu hk (oneHot (m + 1) (k - 1)) (oneHot (m + 1) 0)
        (List.replicate n false) (decide (k = 0))
        (decide (k < es.length ∧ (es.getD k (0, 0)).1 = u)) r c
      fin_cases j
      · by_cases hk0 : k = 0
        · subst hk0; left
          refine ⟨u, hu, r, by simp [Block3.target, sp1Block, m], Or.inr ⟨rfl, rfl, ?_⟩⟩
          dsimp only [π]; rw [hpi]; dsimp only [Block3.target, sp1Block]
          simp only [decide_true, ↓reduceIte, bitsVal_bit3]; split_ifs <;> decide
        · right; right; left
          refine ⟨u, hu, k - 1, by omega, r, by simp [Block3.target, sp1Block, hk0, m],
            Or.inr ⟨by simp [sp1Block, bid, m, show k - 1 + 1 = k by omega], rfl, ?_⟩⟩
          dsimp only [π]; rw [hpi]; dsimp only [Block3.target, sp1Block]
          simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte, bitsVal_bit3]
          split_ifs <;> decide
      · right; left; refine ⟨u, hu, k, hk, r, rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩
        dsimp only [π]; rw [hpi]; dsimp only [Block3.target, sp1Block]
        simp only [bitsVal_bit3]; split_ifs <;> decide
      · by_cases hl : k < es.length ∧ (es.getD k (0, 0)).1 = u
        · right; right; right; left
          refine ⟨k, hl.1, r,
            by simp only [Block3.target, sp1Block, hl, and_self, decide_true, ↓reduceIte, m],
            Or.inl ⟨u, hu, hl.2, rfl, rfl, ?_⟩⟩
          dsimp only [π]; rw [hpi]
          simp only [Block3.target, sp1Block, hl, and_self, decide_true, ↓reduceIte, bitsVal_bit3]
          split_ifs <;> decide
        · right; right; right; right; left
          refine ⟨u, hu, k, hk, r,
            by simp only [Block3.target, sp1Block, hl, decide_false, Bool.false_eq_true,
              ↓reduceIte, m], rfl, rfl, ?_⟩
          dsimp only [π]; rw [hpi]
          simp only [Block3.target, sp1Block, hl, decide_false, Bool.false_eq_true, ↓reduceIte,
            bitsVal_bit3]
          split_ifs <;> decide
    · have hpi := assignOf_sp2 hu hk (List.replicate n false)
        (decide (k < es.length ∧ (es.getD k (0, 0)).2 = u)) r c
      fin_cases j
      · right; left; refine ⟨u, hu, k, hk, r, rfl, Or.inr ⟨rfl, rfl, ?_⟩⟩
        dsimp only [π]; rw [hpi]; dsimp only [Block3.target, sp2Block]
        rw [bitsVal_bit3]; split_ifs <;> decide
      · right; right; left; refine ⟨u, hu, k, hk, r, rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩
        dsimp only [π]; rw [hpi]; dsimp only [Block3.target, sp2Block]
        rw [bitsVal_bit3]; split_ifs <;> decide
      · by_cases hr : k < es.length ∧ (es.getD k (0, 0)).2 = u
        · right; right; right; left
          refine ⟨k, hr.1, r,
            by simp only [Block3.target, sp2Block, hr, and_self, decide_true, ↓reduceIte, m],
            Or.inr ⟨u, hu, hr.2, rfl, rfl, ?_⟩⟩
          dsimp only [π]; rw [hpi]
          simp only [Block3.target, sp2Block, hr, and_self, decide_true, ↓reduceIte, bitsVal_bit3]
          split_ifs <;> decide
        · right; right; right; right; right
          refine ⟨u, hu, k, hk, r,
            by simp only [Block3.target, sp2Block, hr, decide_false, Bool.false_eq_true,
              ↓reduceIte, m], rfl, rfl, ?_⟩
          dsimp only [π]; rw [hpi]
          simp only [Block3.target, sp2Block, hr, decide_false, Bool.false_eq_true, ↓reduceIte,
            bitsVal_bit3]
          split_ifs <;> decide
  have h1_spec : ∀ b ∈ bs1,
      let q := b.t.q; let s := bitsVal b.t.c
      (∃ u < n, ∃ r : Fin 3, q = mkReg 0 r (oneHot n u) (oneHot (m + 1) 0) ∧ s = 5 ∧
        b.l = bid u 0 ⟨7 + 3 * r.val, by omega⟩) ∨
      (∃ u < n, ∃ k < m + 1, ∃ r : Fin 3, q = mkReg 1 r (oneHot n u) (oneHot (m + 1) k) ∧
        ((s = 0 ∧ b.l = bid u k ⟨8 + 3 * r.val, by omega⟩) ∨
         (s = 3 ∧ b.l = bid u k ⟨16 + 3 * r.val, by omega⟩))) ∨
      (∃ u < n, ∃ k < m + 1, ∃ r : Fin 3, q = mkReg 2 r (oneHot n u) (oneHot (m + 1) k) ∧
        ((s = 0 ∧ b.l = bid u k ⟨17 + 3 * r.val, by omega⟩) ∨
         (s = 3 ∧ b.l = bid u (k + 1) ⟨7 + 3 * r.val, by omega⟩))) ∨
      (∃ k < m, ∃ r : Fin 3, q = mkReg 3 r (List.replicate n false) (oneHot (m + 1) k) ∧
        ((s = 3 ∧ ∃ u < n, (es.getD k (0, 0)).1 = u ∧
            b.l = bid u k ⟨9 + 3 * r.val, by omega⟩) ∨
         (s = 1 ∧ ∃ v < n, (es.getD k (0, 0)).2 = v ∧
            b.l = bid v k ⟨18 + 3 * r.val, by omega⟩))) ∨
      (∃ u < n, ∃ k < m + 1, ∃ r : Fin 3, q = mkReg 4 r (oneHot n u) (oneHot (m + 1) k) ∧
        s = 1 ∧ b.l = bid u k ⟨9 + 3 * r.val, by omega⟩) ∨
      (∃ u < n, ∃ k < m + 1, ∃ r : Fin 3, q = mkReg 5 r (oneHot n u) (oneHot (m + 1) k) ∧
        s = 1 ∧ b.l = bid u k ⟨18 + 3 * r.val, by omega⟩) := by
    intro b hb
    obtain ⟨u, hu, k, hk, hb⟩ := mem_graphBlocks1_iff.mp hb
    obtain ⟨r, h⟩ := mem_stepBlocks1_iff.mp hb
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hk0 : k = 0
      · subst hk0; left
        exact ⟨u, hu, r, by simp [sp1Blocker0, m], by simp [sp1Blocker0, bitsVal_bit3], rfl⟩
      · right; right; left
        exact ⟨u, hu, k - 1, by omega, r, by simp [sp1Blocker0, hk0, m],
          Or.inr ⟨by simp [sp1Blocker0, hk0, bitsVal_bit3],
            by simp [sp1Blocker0, bid, m, show k - 1 + 1 = k by omega]⟩⟩
    · right; left; exact ⟨u, hu, k, hk, r, rfl, Or.inl ⟨by simp [sp1Blocker1, bitsVal_bit3], rfl⟩⟩
    · by_cases hl : k < es.length ∧ (es.getD k (0, 0)).1 = u
      · right; right; right; left
        exact ⟨k, hl.1, r, by simp only [sp1Blocker2, hl, and_self, decide_true, ↓reduceIte, m],
          Or.inl ⟨by simp only [sp1Blocker2, hl, and_self, decide_true, ↓reduceIte,
            bitsVal_bit3]; rfl, u, hu, hl.2, rfl⟩⟩
      · right; right; right; right; left
        exact ⟨u, hu, k, hk, r,
          by simp only [sp1Blocker2, hl, decide_false, Bool.false_eq_true, ↓reduceIte, m],
          by simp only [sp1Blocker2, hl, decide_false, Bool.false_eq_true, ↓reduceIte,
            bitsVal_bit3]; rfl, rfl⟩
    · right; left; exact ⟨u, hu, k, hk, r, rfl, Or.inr ⟨by simp [sp2Blocker0, bitsVal_bit3], rfl⟩⟩
    · right; right; left
      exact ⟨u, hu, k, hk, r, rfl, Or.inl ⟨by simp [sp2Blocker1, bitsVal_bit3], rfl⟩⟩
    · by_cases hr : k < es.length ∧ (es.getD k (0, 0)).2 = u
      · right; right; right; left
        exact ⟨k, hr.1, r, by simp only [sp2Blocker2, hr, and_self, decide_true, ↓reduceIte, m],
          Or.inr ⟨by simp only [sp2Blocker2, hr, and_self, decide_true, ↓reduceIte,
            bitsVal_bit3]; rfl, u, hu, hr.2, rfl⟩⟩
      · right; right; right; right; right
        exact ⟨u, hu, k, hk, r,
          by simp only [sp2Blocker2, hr, decide_false, Bool.false_eq_true, ↓reduceIte, m],
          by simp only [sp2Blocker2, hr, decide_false, Bool.false_eq_true, ↓reduceIte,
            bitsVal_bit3]; rfl, rfl⟩
  apply abstract_feasible_of_assign (M := n + m + 6) (Qlen := n + m + 7)
    (fun b hb => graphBlocks3_l_length hb) (fun b hb => graphBlocks1_l_length hb)
    (graphBlocks_l_nodup n es)
    (fun b hb j => (graphBlocks3_targets hb j).1) (fun b hb => (graphBlocks1_targets hb).1)
    (fun b hb j => (graphBlocks3_targets hb j).2.1) (fun b hb => (graphBlocks1_targets hb).2.1)
    π (fun b _ => assignOf_inj n m c b)
    (fun b hb j => by have := (graphBlocks3_targets hb j).2.2.2; have := (π b j).isLt; omega)
    (fun b hb => (graphBlocks1_targets hb).2.2.2)
  · intro b₁ hb₁ b₂ hb₂ j₁ j₂ hq hs
    have s1 := h3_spec b₁ hb₁ j₁; have s2 := h3_spec b₂ hb₂ j₂
    dsimp only at s1 s2
    have h0L := oneHot_length (Nat.zero_lt_succ m)
    have hzL : (List.replicate n false).length = n := List.length_replicate
    rcases s1 with ⟨u₁, hu₁, r₁, hq₁, h₁⟩ | ⟨u₁, hu₁, k₁, hk₁, r₁, hq₁, h₁⟩ |
      ⟨u₁, hu₁, k₁, hk₁, r₁, hq₁, h₁⟩ | ⟨k₁, hk₁, r₁, hq₁, h₁⟩ |
      ⟨u₁, hu₁, k₁, hk₁, r₁, hq₁, h₁⟩ | ⟨u₁, hu₁, k₁, hk₁, r₁, hq₁, h₁⟩ <;>
    rcases s2 with ⟨u₂, hu₂, r₂, hq₂, h₂⟩ | ⟨u₂, hu₂, k₂, hk₂, r₂, hq₂, h₂⟩ |
      ⟨u₂, hu₂, k₂, hk₂, r₂, hq₂, h₂⟩ | ⟨k₂, hk₂, r₂, hq₂, h₂⟩ |
      ⟨u₂, hu₂, k₂, hk₂, r₂, hq₂, h₂⟩ | ⟨u₂, hu₂, k₂, hk₂, r₂, hq₂, h₂⟩
    all_goals rw [hq₁, hq₂] at hq
    all_goals try exact absurd (mkReg_tag_eq hq) (by decide)
    · have ⟨_, hr, huOH, _⟩ := mkReg_inj (oneHot_length hu₁) (oneHot_length hu₂) h0L h0L hq
      obtain rfl := oneHot_inj hu₁ hu₂ huOH; subst hr
      rcases h₁ with ⟨hl1, rfl, h1⟩ | ⟨hl1, rfl, h1⟩ <;>
        rcases h₂ with ⟨hl2, rfl, h2⟩ | ⟨hl2, rfl, h2⟩ <;>
        first | exact ⟨hl1.trans hl2.symm, rfl⟩ | (split_ifs at h1 h2 <;> omega)
    · have ⟨_, hr, huOH, hkOH⟩ := mkReg_inj (oneHot_length hu₁) (oneHot_length hu₂)
        (oneHot_length hk₁) (oneHot_length hk₂) hq
      obtain rfl := oneHot_inj hu₁ hu₂ huOH; obtain rfl := oneHot_inj hk₁ hk₂ hkOH; subst hr
      rcases h₁ with ⟨hl1, rfl, h1⟩ | ⟨hl1, rfl, h1⟩ <;>
        rcases h₂ with ⟨hl2, rfl, h2⟩ | ⟨hl2, rfl, h2⟩ <;>
        first | exact ⟨hl1.trans hl2.symm, rfl⟩ | (split_ifs at h1 h2 <;> omega)
    · have ⟨_, hr, huOH, hkOH⟩ := mkReg_inj (oneHot_length hu₁) (oneHot_length hu₂)
        (oneHot_length hk₁) (oneHot_length hk₂) hq
      obtain rfl := oneHot_inj hu₁ hu₂ huOH; obtain rfl := oneHot_inj hk₁ hk₂ hkOH; subst hr
      rcases h₁ with ⟨hl1, rfl, h1⟩ | ⟨hl1, rfl, h1⟩ <;>
        rcases h₂ with ⟨hl2, rfl, h2⟩ | ⟨hl2, rfl, h2⟩ <;>
        first | exact ⟨hl1.trans hl2.symm, rfl⟩ | (split_ifs at h1 h2 <;> omega)
    · have ⟨_, hr, _, hkOH⟩ := mkReg_inj hzL hzL
        (oneHot_length (by omega : k₁ < m + 1)) (oneHot_length (by omega : k₂ < m + 1)) hq
      obtain rfl := oneHot_inj (by omega : k₁ < m + 1) (by omega : k₂ < m + 1) hkOH; subst hr
      have hmem : es.getD k₁ (0, 0) ∈ es := by
        rw [List.getD_eq_getElem _ _ hk₁]; exact List.getElem_mem hk₁
      rcases h₁ with ⟨u₁, _, he₁, hl1, rfl, h1⟩ | ⟨v₁, _, he₁, hl1, rfl, h1⟩ <;>
        rcases h₂ with ⟨u₂, _, he₂, hl2, rfl, h2⟩ | ⟨v₂, _, he₂, hl2, rfl, h2⟩
      · obtain rfl : u₁ = u₂ := he₁.symm.trans he₂; exact ⟨hl1.trans hl2.symm, rfl⟩
      · have hne := hc _ hmem; rw [he₁, he₂] at hne; split_ifs at h1 h2 <;> omega
      · have hne := hc _ hmem; rw [he₁, he₂] at hne; split_ifs at h1 h2 <;> omega
      · obtain rfl : v₁ = v₂ := he₁.symm.trans he₂; exact ⟨hl1.trans hl2.symm, rfl⟩
    · have ⟨_, hr, huOH, hkOH⟩ := mkReg_inj (oneHot_length hu₁) (oneHot_length hu₂)
        (oneHot_length hk₁) (oneHot_length hk₂) hq
      obtain rfl := oneHot_inj hu₁ hu₂ huOH; obtain rfl := oneHot_inj hk₁ hk₂ hkOH; subst hr
      rcases h₁ with ⟨hl1, rfl, _⟩; rcases h₂ with ⟨hl2, rfl, _⟩
      exact ⟨hl1.trans hl2.symm, rfl⟩
    · have ⟨_, hr, huOH, hkOH⟩ := mkReg_inj (oneHot_length hu₁) (oneHot_length hu₂)
        (oneHot_length hk₁) (oneHot_length hk₂) hq
      obtain rfl := oneHot_inj hu₁ hu₂ huOH; obtain rfl := oneHot_inj hk₁ hk₂ hkOH; subst hr
      rcases h₁ with ⟨hl1, rfl, _⟩; rcases h₂ with ⟨hl2, rfl, _⟩
      exact ⟨hl1.trans hl2.symm, rfl⟩
  · intro b₁ hb₁ j b₂ hb₂ hq hs
    have s1 := h3_spec b₁ hb₁ j; have s2 := h1_spec b₂ hb₂
    dsimp only at s1 s2
    rcases s1 with ⟨_, _, _, hq₁, h₁⟩ | ⟨_, _, _, _, _, hq₁, h₁⟩ |
      ⟨_, _, _, _, _, hq₁, h₁⟩ | ⟨_, _, _, hq₁, h₁⟩ |
      ⟨_, _, _, _, _, hq₁, h₁⟩ | ⟨_, _, _, _, _, hq₁, h₁⟩ <;>
    rcases s2 with ⟨_, _, _, hq₂, hs₂, _⟩ | ⟨_, _, _, _, _, hq₂, h₂⟩ |
      ⟨_, _, _, _, _, hq₂, h₂⟩ | ⟨_, _, _, hq₂, h₂⟩ |
      ⟨_, _, _, _, _, hq₂, hs₂, _⟩ | ⟨_, _, _, _, _, hq₂, hs₂, _⟩
    all_goals rw [hq₁, hq₂] at hq
    all_goals try exact absurd (mkReg_tag_eq hq) (by decide)
    · rcases h₁ with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> split_ifs at h1 <;> omega
    · rcases h₁ with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> rcases h₂ with ⟨hs₂, _⟩ | ⟨hs₂, _⟩ <;>
        split_ifs at h1 <;> omega
    · rcases h₁ with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> rcases h₂ with ⟨hs₂, _⟩ | ⟨hs₂, _⟩ <;>
        split_ifs at h1 <;> omega
    · rcases h₁ with ⟨_, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, h1⟩ <;>
        rcases h₂ with ⟨hs₂, _⟩ | ⟨hs₂, _⟩ <;> split_ifs at h1 <;> omega
    · rcases h₁ with ⟨_, _, h1⟩; omega
    · rcases h₁ with ⟨_, _, h1⟩; omega
  · intro b₁ hb₁ b₂ hb₂ hq hs
    have s1 := h1_spec b₁ hb₁; have s2 := h1_spec b₂ hb₂
    dsimp only at s1 s2
    have h0L := oneHot_length (Nat.zero_lt_succ m)
    have hzL : (List.replicate n false).length = n := List.length_replicate
    rcases s1 with ⟨u₁, hu₁, r₁, hq₁, hs₁, hl1⟩ | ⟨u₁, hu₁, k₁, hk₁, r₁, hq₁, h₁⟩ |
      ⟨u₁, hu₁, k₁, hk₁, r₁, hq₁, h₁⟩ | ⟨k₁, hk₁, r₁, hq₁, h₁⟩ |
      ⟨u₁, hu₁, k₁, hk₁, r₁, hq₁, hs₁, hl1⟩ | ⟨u₁, hu₁, k₁, hk₁, r₁, hq₁, hs₁, hl1⟩ <;>
    rcases s2 with ⟨u₂, hu₂, r₂, hq₂, hs₂, hl2⟩ | ⟨u₂, hu₂, k₂, hk₂, r₂, hq₂, h₂⟩ |
      ⟨u₂, hu₂, k₂, hk₂, r₂, hq₂, h₂⟩ | ⟨k₂, hk₂, r₂, hq₂, h₂⟩ |
      ⟨u₂, hu₂, k₂, hk₂, r₂, hq₂, hs₂, hl2⟩ | ⟨u₂, hu₂, k₂, hk₂, r₂, hq₂, hs₂, hl2⟩
    all_goals rw [hq₁, hq₂] at hq
    all_goals try exact absurd (mkReg_tag_eq hq) (by decide)
    · have ⟨_, hr, huOH, _⟩ := mkReg_inj (oneHot_length hu₁) (oneHot_length hu₂) h0L h0L hq
      obtain rfl := oneHot_inj hu₁ hu₂ huOH; subst hr; exact hl1.trans hl2.symm
    · have ⟨_, hr, huOH, hkOH⟩ := mkReg_inj (oneHot_length hu₁) (oneHot_length hu₂)
        (oneHot_length hk₁) (oneHot_length hk₂) hq
      obtain rfl := oneHot_inj hu₁ hu₂ huOH; obtain rfl := oneHot_inj hk₁ hk₂ hkOH; subst hr
      rcases h₁ with ⟨hs₁, hl1⟩ | ⟨hs₁, hl1⟩ <;> rcases h₂ with ⟨hs₂, hl2⟩ | ⟨hs₂, hl2⟩ <;>
        first | exact hl1.trans hl2.symm | omega
    · have ⟨_, hr, huOH, hkOH⟩ := mkReg_inj (oneHot_length hu₁) (oneHot_length hu₂)
        (oneHot_length hk₁) (oneHot_length hk₂) hq
      obtain rfl := oneHot_inj hu₁ hu₂ huOH; obtain rfl := oneHot_inj hk₁ hk₂ hkOH; subst hr
      rcases h₁ with ⟨hs₁, hl1⟩ | ⟨hs₁, hl1⟩ <;> rcases h₂ with ⟨hs₂, hl2⟩ | ⟨hs₂, hl2⟩ <;>
        first | exact hl1.trans hl2.symm | omega
    · have ⟨_, hr, _, hkOH⟩ := mkReg_inj hzL hzL
        (oneHot_length (by omega : k₁ < m + 1)) (oneHot_length (by omega : k₂ < m + 1)) hq
      obtain rfl := oneHot_inj (by omega : k₁ < m + 1) (by omega : k₂ < m + 1) hkOH; subst hr
      rcases h₁ with ⟨hs₁, u₁, _, he₁, hl1⟩ | ⟨hs₁, v₁, _, he₁, hl1⟩ <;>
        rcases h₂ with ⟨hs₂, u₂, _, he₂, hl2⟩ | ⟨hs₂, v₂, _, he₂, hl2⟩
      · obtain rfl : u₁ = u₂ := he₁.symm.trans he₂; exact hl1.trans hl2.symm
      · omega
      · omega
      · obtain rfl : v₁ = v₂ := he₁.symm.trans he₂; exact hl1.trans hl2.symm
    · have ⟨_, hr, huOH, hkOH⟩ := mkReg_inj (oneHot_length hu₁) (oneHot_length hu₂)
        (oneHot_length hk₁) (oneHot_length hk₂) hq
      obtain rfl := oneHot_inj hu₁ hu₂ huOH; obtain rfl := oneHot_inj hk₁ hk₂ hkOH; subst hr
      exact hl1.trans hl2.symm
    · have ⟨_, hr, huOH, hkOH⟩ := mkReg_inj (oneHot_length hu₁) (oneHot_length hu₂)
        (oneHot_length hk₁) (oneHot_length hk₂) hq
      obtain rfl := oneHot_inj hu₁ hu₂ huOH; obtain rfl := oneHot_inj hk₁ hk₂ hkOH; subst hr
      exact hl1.trans hl2.symm

/-! ### Backward direction: schedule feasibility implies 3-coloring -/

private theorem splitter_cases {f : Fin 3 → Fin 3} (hf : Function.Injective f)
    (h0 : f 0 ≠ 2) (h1 : f 1 ≠ 0) (h2 : f 2 ≠ 1) :
    (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2) ∨ (f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 0) := by
  have h01 : f 0 ≠ f 1 := fun h => by have := hf h; contradiction
  have h02 : f 0 ≠ f 2 := fun h => by have := hf h; contradiction
  have h12 : f 1 ≠ f 2 := fun h => by have := hf h; contradiction
  have : (f 0).val < 3 := (f 0).isLt
  have : (f 1).val < 3 := (f 1).isLt
  have : (f 2).val < 3 := (f 2).isLt
  have : (f 0).val ≠ 2 := fun h => h0 (Fin.ext h)
  have : (f 1).val ≠ 0 := fun h => h1 (Fin.ext h)
  have : (f 2).val ≠ 1 := fun h => h2 (Fin.ext h)
  have : (f 0).val ≠ (f 1).val := fun h => h01 (Fin.ext h)
  have : (f 0).val ≠ (f 2).val := fun h => h02 (Fin.ext h)
  have : (f 1).val ≠ (f 2).val := fun h => h12 (Fin.ext h)
  by_cases ha : (f 0).val = 0
  · left; exact ⟨Fin.ext ha, Fin.ext (by omega), Fin.ext (by omega)⟩
  · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem fin3_surj_of_inj {f : Fin 3 → Fin 3} (hf : Function.Injective f) :
    ∃ r : Fin 3, f r = 2 := by
  have h01 : (f 0).val ≠ (f 1).val := fun h => by have := hf (Fin.ext h); contradiction
  have h02 : (f 0).val ≠ (f 2).val := fun h => by have := hf (Fin.ext h); contradiction
  have h12 : (f 1).val ≠ (f 2).val := fun h => by have := hf (Fin.ext h); contradiction
  have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt
  by_cases h0 : (f 0).val = 2
  · exact ⟨0, Fin.ext h0⟩
  · by_cases h1 : (f 1).val = 2
    · exact ⟨1, Fin.ext h1⟩
    · exact ⟨2, Fin.ext (by omega)⟩

private theorem colProper_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hfeas : UnitFlowShopTransportationDelaysReleaseTimesFeasible (graphInst n es)) :
    ∃ c : ℕ → Fin 3, Cslib.Complexity.Karp.ColProper c es := by
  let m := es.length
  let bs3 := graphBlocks3 n es
  let bs1 := graphBlocks1 n es
  obtain ⟨π, hπ_inj, h33, h31⟩ := abstract_assign_of_feasible (M := n + m + 6)
    (fun b h => graphBlocks3_l_length h) (fun b h => graphBlocks1_l_length h)
    (fun b h j => (graphBlocks3_targets h j).1) (fun b h => (graphBlocks1_targets h).1)
    hfeas
  -- Look up indices of blocks in `bs3` and `bs1`.
  have idx3 : ∀ b ∈ bs3, ∃ i : Fin bs3.length, bs3.get i = b := fun b h => List.mem_iff_get.mp h
  have idx1 : ∀ b ∈ bs1, ∃ i : Fin bs1.length, bs1.get i = b := fun b h => List.mem_iff_get.mp h
  -- Helper: `sp1` and `sp2` blocks for `(u, k, r)`.
  let B1 (u k : ℕ) (r : Fin 3) :=
    sp1Block (oneHot n u) (oneHot (m + 1) k) (oneHot (m + 1) (k - 1))
      (oneHot (m + 1) 0) (List.replicate n false)
      (decide (k = 0)) (decide (k < m ∧ (es.getD k (0, 0)).1 = u)) r
  let B2 (u k : ℕ) (r : Fin 3) :=
    sp2Block (oneHot n u) (oneHot (m + 1) k) (List.replicate n false)
      (decide (k < m ∧ (es.getD k (0, 0)).2 = u)) r
  have hB1_mem : ∀ u < n, ∀ k < m + 1, ∀ r : Fin 3, B1 u k r ∈ bs3 := fun u hu k hk r =>
    mem_graphBlocks3_iff.mpr ⟨u, hu, k, hk, mem_stepBlocks3_iff.mpr (Or.inr (Or.inl ⟨r, rfl⟩))⟩
  have hB2_mem : ∀ u < n, ∀ k < m + 1, ∀ r : Fin 3, B2 u k r ∈ bs3 := fun u hu k hk r =>
    mem_graphBlocks3_iff.mpr ⟨u, hu, k, hk, mem_stepBlocks3_iff.mpr (Or.inr (Or.inr ⟨r, rfl⟩))⟩
  -- Each `B1` satisfies `splitter_cases`.
  have hB1_split : ∀ (u : ℕ) (hu : u < n) (k : ℕ) (hk : k < m + 1) (r : Fin 3)
      (i : Fin bs3.length), bs3.get i = B1 u k r →
      (π i 0 = 0 ∧ π i 1 = 1 ∧ π i 2 = 2) ∨ (π i 0 = 1 ∧ π i 1 = 2 ∧ π i 2 = 0) := by
    intro u hu k hk r i hi
    apply splitter_cases (hπ_inj i)
    · intro h0
      obtain ⟨j1, hj1⟩ := idx1 (sp1Blocker0 (oneHot n u) (oneHot (m + 1) k)
        (oneHot (m + 1) (k - 1)) (oneHot (m + 1) 0) (decide (k = 0)) r)
        (mem_graphBlocks1_iff.mpr ⟨u, hu, k, hk, mem_stepBlocks1_iff.mpr ⟨r, Or.inl rfl⟩⟩)
      have hq : ((bs3.get i).target 0).q = (bs1.get j1).t.q := by
        rw [hi, hj1]; dsimp only [B1, Block3.target, sp1Block, sp1Blocker0]; split_ifs <;> rfl
      refine h31 i 0 j1 hq ?_
      rw [hi, hj1, h0]; dsimp only [B1, Block3.target, sp1Block, sp1Blocker0]
      split_ifs <;> simp [bitsVal_bit3]
    · intro h1
      obtain ⟨j1, hj1⟩ := idx1 (sp1Blocker1 (oneHot n u) (oneHot (m + 1) k) r)
        (mem_graphBlocks1_iff.mpr ⟨u, hu, k, hk, mem_stepBlocks1_iff.mpr ⟨r, Or.inr (Or.inl rfl)⟩⟩)
      have hq : ((bs3.get i).target 1).q = (bs1.get j1).t.q := by rw [hi, hj1]; rfl
      refine h31 i 1 j1 hq ?_
      rw [hi, hj1, h1]; simp [B1, Block3.target, sp1Block, sp1Blocker1, bitsVal_bit3]
    · intro h2
      obtain ⟨j1, hj1⟩ := idx1 (sp1Blocker2 (oneHot n u) (oneHot (m + 1) k)
        (List.replicate n false) (decide (k < m ∧ (es.getD k (0, 0)).1 = u)) r)
        (mem_graphBlocks1_iff.mpr ⟨u, hu, k, hk,
          mem_stepBlocks1_iff.mpr ⟨r, Or.inr (Or.inr (Or.inl rfl))⟩⟩)
      have hq : ((bs3.get i).target 2).q = (bs1.get j1).t.q := by
        rw [hi, hj1]; dsimp only [B1, Block3.target, sp1Block, sp1Blocker2]; split_ifs <;> rfl
      refine h31 i 2 j1 hq ?_
      rw [hi, hj1, h2]; dsimp only [B1, Block3.target, sp1Block, sp1Blocker2]
      split_ifs <;> simp [bitsVal_bit3]
  -- Each `B2` satisfies `splitter_cases`.
  have hB2_split : ∀ (u : ℕ) (hu : u < n) (k : ℕ) (hk : k < m + 1) (r : Fin 3)
      (i : Fin bs3.length), bs3.get i = B2 u k r →
      (π i 0 = 0 ∧ π i 1 = 1 ∧ π i 2 = 2) ∨ (π i 0 = 1 ∧ π i 1 = 2 ∧ π i 2 = 0) := by
    intro u hu k hk r i hi
    apply splitter_cases (hπ_inj i)
    · intro h0
      obtain ⟨j1, hj1⟩ := idx1 (sp2Blocker0 (oneHot n u) (oneHot (m + 1) k) r)
        (mem_graphBlocks1_iff.mpr ⟨u, hu, k, hk,
          mem_stepBlocks1_iff.mpr ⟨r, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩)
      have hq : ((bs3.get i).target 0).q = (bs1.get j1).t.q := by rw [hi, hj1]; rfl
      refine h31 i 0 j1 hq ?_
      rw [hi, hj1, h0]; simp [B2, Block3.target, sp2Block, sp2Blocker0, bitsVal_bit3]
    · intro h1
      obtain ⟨j1, hj1⟩ := idx1 (sp2Blocker1 (oneHot n u) (oneHot (m + 1) k) r)
        (mem_graphBlocks1_iff.mpr ⟨u, hu, k, hk,
          mem_stepBlocks1_iff.mpr ⟨r, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩⟩)
      have hq : ((bs3.get i).target 1).q = (bs1.get j1).t.q := by rw [hi, hj1]; rfl
      refine h31 i 1 j1 hq ?_
      rw [hi, hj1, h1]; simp [B2, Block3.target, sp2Block, sp2Blocker1, bitsVal_bit3]
    · intro h2
      obtain ⟨j1, hj1⟩ := idx1 (sp2Blocker2 (oneHot n u) (oneHot (m + 1) k)
        (List.replicate n false) (decide (k < m ∧ (es.getD k (0, 0)).2 = u)) r)
        (mem_graphBlocks1_iff.mpr ⟨u, hu, k, hk,
          mem_stepBlocks1_iff.mpr ⟨r, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩⟩)
      have hq : ((bs3.get i).target 2).q = (bs1.get j1).t.q := by
        rw [hi, hj1]; dsimp only [B2, Block3.target, sp2Block, sp2Blocker2]; split_ifs <;> rfl
      refine h31 i 2 j1 hq ?_
      rw [hi, hj1, h2]; dsimp only [B2, Block3.target, sp2Block, sp2Blocker2]
      split_ifs <;> simp [bitsVal_bit3]
  have hne_code : ∀ {i₁ i₂ : Fin bs3.length} {u₁ u₂ k₁ k₂ : ℕ} (c₁ c₂ : Fin 32),
      u₁ < n → u₂ < n → k₁ < m + 1 → k₂ < m + 1 →
      (bs3.get i₁).l = mkBlockId (oneHot n u₁) (oneHot (m + 1) k₁) c₁ →
      (bs3.get i₂).l = mkBlockId (oneHot n u₂) (oneHot (m + 1) k₂) c₂ →
      c₁.val ≠ c₂.val → i₁ ≠ i₂ := by
    intro i₁ i₂ u₁ u₂ k₁ k₂ c₁ c₂ hu₁ hu₂ hk₁ hk₂ h1 h2 hne heq
    subst heq; rw [h1] at h2
    exact hne (congrArg Fin.val (mkBlockId_inj (oneHot_length hu₁) (oneHot_length hu₂)
      (oneHot_length hk₁) (oneHot_length hk₂) h2).2.2)
  have hwire1 : ∀ (u : ℕ) (hu : u < n) (k : ℕ) (hk : k < m + 1) (r : Fin 3)
      (i₁ i₂ : Fin bs3.length), bs3.get i₁ = B1 u k r → bs3.get i₂ = B2 u k r →
      (π i₁ 0 = 1 → π i₂ 0 = 0 ∧ π i₂ 1 = 1 ∧ π i₂ 2 = 2) ∧
      (π i₁ 0 = 0 → π i₂ 0 = 1 ∧ π i₂ 1 = 2 ∧ π i₂ 2 = 0) := by
    intro u hu k hk r i₁ i₂ hi₁ hi₂
    have hne : i₁ ≠ i₂ := hne_code ⟨1 + r.val, by omega⟩ ⟨4 + r.val, by omega⟩
      hu hu hk hk (by rw [hi₁]; rfl) (by rw [hi₂]; rfl) (by dsimp only; omega)
    have hq : ((bs3.get i₁).target 1).q = ((bs3.get i₂).target 0).q := by rw [hi₁, hi₂]; rfl
    have hc1 : bitsVal ((bs3.get i₁).target 1).c = 0 := by
      rw [hi₁]; dsimp only [B1, Block3.target, sp1Block]; rw [bitsVal_bit3]; rfl
    have hc2 : bitsVal ((bs3.get i₂).target 0).c = 1 := by
      rw [hi₂]; dsimp only [B2, Block3.target, sp2Block]; rw [bitsVal_bit3]; rfl
    have hs1 := hB1_split u hu k hk r i₁ hi₁; have hs2 := hB2_split u hu k hk r i₂ hi₂
    constructor
    · intro h10; rcases hs1 with ⟨h0, _, _⟩ | ⟨_, h11, _⟩
      · rw [h0] at h10; contradiction
      · rcases hs2 with h2a | ⟨h20, _, _⟩
        · exact h2a
        · exact absurd (h33 i₁ i₂ 1 0 hq (by rw [hc1, hc2, h11, h20]; rfl)).1 hne
    · intro h10; rcases hs1 with ⟨_, h11, _⟩ | ⟨h0, _, _⟩
      · rcases hs2 with ⟨h20, _, _⟩ | h2b
        · exact absurd (h33 i₁ i₂ 1 0 hq (by rw [hc1, hc2, h11, h20]; rfl)).1 hne
        · exact h2b
      · rw [h0] at h10; contradiction
  have hB1_const : ∀ (u : ℕ) (hu : u < n) (r : Fin 3) (k : ℕ) (hk : k < m + 1)
      (i₀ i : Fin bs3.length), bs3.get i₀ = B1 u 0 r → bs3.get i = B1 u k r →
      π i₀ 0 = 1 → π i 0 = 1 ∧ π i 1 = 2 ∧ π i 2 = 0 := by
    intro u hu r k
    induction k with
    | zero =>
      intro hk i₀ i hi₀ hi h1
      have hn3 : (bs3.map Block3.l).Nodup := (List.nodup_append.mp (graphBlocks_l_nodup n es)).1
      have heq : i₀ = i := Fin.ext ((hn3.getElem_inj_iff (i := i₀.val) (j := i.val)
        (hi := by rw [List.length_map]; exact i₀.isLt)
        (hj := by rw [List.length_map]; exact i.isLt)).mp
        (by simp [← List.get_eq_getElem, hi₀, hi]))
      subst heq; rcases hB1_split u hu 0 hk r i₀ hi₀ with ⟨h0, _, _⟩ | h
      · rw [h0] at h1; contradiction
      · exact h
    | succ k ih =>
      intro hk i₀ i hi₀ hi h1
      have hk' : k < m + 1 := by omega
      obtain ⟨ik, hik⟩ := idx3 (B1 u k r) (hB1_mem u hu k hk' r)
      obtain ⟨i2, hi2⟩ := idx3 (B2 u k r) (hB2_mem u hu k hk' r)
      have h2 := (hwire1 u hu k hk' r ik i2 hik hi2).1 (ih hk' i₀ ik hi₀ hik h1).1
      have hne : i2 ≠ i := hne_code ⟨4 + r.val, by omega⟩ ⟨1 + r.val, by omega⟩
        hu hu hk' hk (by rw [hi2]; rfl) (by rw [hi]; rfl) (by dsimp only; omega)
      have hq : ((bs3.get i2).target 1).q = ((bs3.get i).target 0).q := by
        rw [hi2, hi]; simp [B1, B2, Block3.target, sp1Block, sp2Block]
      have hc2 : bitsVal ((bs3.get i2).target 1).c = 0 := by
        rw [hi2]; dsimp only [B2, Block3.target, sp2Block]; rw [bitsVal_bit3]; rfl
      have hc1 : bitsVal ((bs3.get i).target 0).c = 1 := by
        rw [hi]; simp [B1, Block3.target, sp1Block, bitsVal_bit3]
      rcases hB1_split u hu (k + 1) hk r i hi with ⟨h0, _, _⟩ | h
      · exact absurd (h33 i2 i 1 0 hq (by rw [hc2, hc1, h2.2.1, h0]; rfl)).1 hne
      · exact h
  have hex_color : ∀ u < n, ∃ r : Fin 3, ∀ i : Fin bs3.length,
      bs3.get i = B1 u 0 r → π i 0 = 1 := by
    intro u hu
    obtain ⟨ivc, hivc⟩ := idx3
      (vcBlock (oneHot n u) (oneHot (m + 1) 0) (oneHot (m + 1) 0))
      (mem_graphBlocks3_iff.mpr ⟨u, hu, 0, Nat.zero_lt_succ m,
        mem_stepBlocks3_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩)
    obtain ⟨r, hr⟩ := fin3_surj_of_inj (hπ_inj ivc)
    refine ⟨r, fun i hi => ?_⟩
    have hne : ivc ≠ i := hne_code 0 ⟨1 + r.val, by omega⟩ hu hu (Nat.zero_lt_succ m)
      (Nat.zero_lt_succ m) (by rw [hivc]; rfl) (by rw [hi]; rfl) (by dsimp only; omega)
    have hq : ((bs3.get ivc).target r).q = ((bs3.get i).target 0).q := by
      rw [hivc, hi]; fin_cases r <;> rfl
    have hc_vc : bitsVal ((bs3.get ivc).target r).c = 1 := by
      rw [hivc]; fin_cases r <;> dsimp only [Block3.target, vcBlock] <;> rw [bitsVal_bit3] <;> rfl
    have hc_sp : bitsVal ((bs3.get i).target 0).c = 3 := by
      rw [hi]; simp [B1, Block3.target, sp1Block, bitsVal_bit3]
    rcases hB1_split u hu 0 (Nat.zero_lt_succ m) r i hi with ⟨h0, _, _⟩ | ⟨h0, _, _⟩
    · exact absurd (h33 ivc i r 0 hq (by rw [hc_vc, hc_sp, hr, h0]; rfl)).1 hne
    · exact h0
  classical
  let c : ℕ → Fin 3 := fun u => if hu : u < n then Classical.choose (hex_color u hu) else 0
  refine ⟨c, fun e he => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  have hbu := (hb _ (List.getElem_mem hk)).1; have hbv := (hb _ (List.getElem_mem hk)).2
  intro hceq; set r := c es[k].1
  have hcu : ∀ i : Fin bs3.length, bs3.get i = B1 es[k].1 0 r → π i 0 = 1 := by
    simpa only [r, c, hbu, ↓reduceDIte] using Classical.choose_spec (hex_color es[k].1 hbu)
  have hcv : ∀ i : Fin bs3.length, bs3.get i = B1 es[k].2 0 r → π i 0 = 1 := by
    simpa only [r, hceq, c, hbv, ↓reduceDIte] using Classical.choose_spec (hex_color es[k].2 hbv)
  obtain ⟨iu0, hiu0⟩ := idx3 (B1 es[k].1 0 r) (hB1_mem _ hbu 0 (Nat.zero_lt_succ m) r)
  obtain ⟨iuk, hiuk⟩ := idx3 (B1 es[k].1 k r) (hB1_mem _ hbu k (by omega) r)
  obtain ⟨iv0, hiv0⟩ := idx3 (B1 es[k].2 0 r) (hB1_mem _ hbv 0 (Nat.zero_lt_succ m) r)
  obtain ⟨ivk1, hivk1⟩ := idx3 (B1 es[k].2 k r) (hB1_mem _ hbv k (by omega) r)
  obtain ⟨ivk2, hivk2⟩ := idx3 (B2 es[k].2 k r) (hB2_mem _ hbv k (by omega) r)
  have hu_st := hB1_const es[k].1 hbu r k (by omega) iu0 iuk hiu0 hiuk (hcu iu0 hiu0)
  have hv1_st := hB1_const es[k].2 hbv r k (by omega) iv0 ivk1 hiv0 hivk1 (hcv iv0 hiv0)
  have hv2_st := (hwire1 es[k].2 hbv k (by omega) r ivk1 ivk2 hivk1 hivk2).1 hv1_st.1
  have hkm : k < m + 1 := by omega
  have hne : iuk ≠ ivk2 := hne_code ⟨1 + r.val, by omega⟩ ⟨4 + r.val, by omega⟩
    hbu hbv hkm hkm (by rw [hiuk]; rfl) (by rw [hivk2]; rfl) (by dsimp only; omega)
  have hq : ((bs3.get iuk).target 2).q = ((bs3.get ivk2).target 2).q := by
    rw [hiuk, hivk2]; simp [B1, B2, Block3.target, sp1Block, sp2Block, hk, m]
  have hc_u : bitsVal ((bs3.get iuk).target 2).c = 2 := by
    rw [hiuk]; simp [B1, Block3.target, sp1Block, hk, m, bitsVal_bit3]
  have hc_v : bitsVal ((bs3.get ivk2).target 2).c = 0 := by
    rw [hivk2]; simp [B2, Block3.target, sp2Block, hk, m, bitsVal_bit3]
  exact hne (h33 iuk ivk2 2 2 hq (by rw [hc_u, hc_v, hu_st.2.2, hv2_st.2.2]; rfl)).1

/-! ### Polynomial-time repetition, bounded-fuel iteration, and `K` summation -/

private def repRaw (s : List Bool) : List Bool :=
  match undelimit s with
  | none => []
  | some (a, b) => (List.replicate a.length b).flatten

private inductive RepK | input | cnt | scratch | out
  deriving DecidableEq

private instance : Fintype RepK where
  elems := ⟨↑[RepK.input, .cnt, .scratch, .out], by decide⟩
  complete k := by cases k <;> decide

private inductive RepLab | read | loop | copy1 | copy2 | done
  deriving DecidableEq

private instance : Fintype RepLab where
  elems := ⟨↑[RepLab.read, .loop, .copy1, .copy2, .done], by decide⟩
  complete l := by cases l <;> decide

private def repProg : RepLab → Turing.TM2.Stmt (fun _ : RepK => Bool) RepLab Bool
  | .read => Cslib.Complexity.FramedCNF.Block.read .input .cnt some id .read .loop .done
  | .loop => .pop .cnt (fun _ o => o.isSome)
      (.branch id (.goto fun _ => .copy1) (.goto fun _ => .done))
  | .copy1 => MetaMathlibExt.TM2Program.moveB .input .scratch some id .copy1 .copy2
  | .copy2 => Cslib.Complexity.PolynomialEncoding.splitB .scratch .input .out some id id
      .copy2 .loop
  | .done => .halt

private theorem repRead_none (x : List Bool) :
    ∀ (v : Bool) (S : RepK → List Bool), S .input = x → S .out = [] → undelimit x = none →
      ∃ v' S', MetaMathlibExt.TM2Program.RunLe repProg (x.length + 1)
        ⟨some .read, v, S⟩ ⟨some .done, v', S'⟩ ∧ S' .out = [] := by
  induction x using undelimit.induct with
  | case1 r =>
    intro _ _ _ _ hn; simp [undelimit] at hn
  | case2 b r ih =>
    intro v S hS hO hn
    have hr : undelimit r = none := by simpa [undelimit] using hn
    let S₁ := Function.update (Function.update S .input r) .cnt (b :: S .cnt)
    have hstep : MetaMathlibExt.TM2Program.Run repProg 1
        ⟨some .read, v, S⟩ ⟨some .read, b, S₁⟩ := by
      apply MetaMathlibExt.TM2Program.Run.single
      simp [repProg, Cslib.Complexity.FramedCNF.Block.read, Turing.TM2.stepAux,
        MetaMathlibExt.TM2Program.isBit, MetaMathlibExt.TM2Program.bitOf, hS, S₁]
    obtain ⟨v', S', hrun, hO'⟩ := ih b S₁ (by simp [S₁]) (by simp [S₁, hO]) hr
    exact ⟨v', S', ((hstep.le le_rfl).trans hrun).mono (by simp; omega), hO'⟩
  | case3 x h1 h2 =>
    intro v S hS hO _
    have hx : x = [] ∨ x = [true] := by
      cases x with
      | nil => exact Or.inl rfl
      | cons b xs => cases b <;> cases xs <;> simp_all
    rcases hx with rfl | rfl
    · refine ⟨false, S, ⟨1, by simp, MetaMathlibExt.TM2Program.Run.single ?_⟩, hO⟩
      simp [repProg, Cslib.Complexity.FramedCNF.Block.read, Turing.TM2.stepAux,
        MetaMathlibExt.TM2Program.isBit, hS]
    · refine ⟨false, Function.update S .input [],
        ⟨1, by simp, MetaMathlibExt.TM2Program.Run.single ?_⟩, by simp [hO]⟩
      simp [repProg, Cslib.Complexity.FramedCNF.Block.read, Turing.TM2.stepAux,
        MetaMathlibExt.TM2Program.isBit, MetaMathlibExt.TM2Program.bitOf, hS]

private theorem repLoop_run (b : List Bool) (c : List Bool) :
    ∀ (acc : List Bool) (v : Bool) (S : RepK → List Bool),
      S .input = b → S .cnt = c → S .scratch = [] → S .out = acc →
      ∃ v' S', MetaMathlibExt.TM2Program.Run repProg (c.length * (2 * b.length + 3) + 1)
        ⟨some .loop, v, S⟩ ⟨some .done, v', S'⟩ ∧
        S' .out = (List.replicate c.length b).flatten ++ acc := by
  induction c with
  | nil =>
    intro acc v S _ hC _ hO
    refine ⟨false, S, (MetaMathlibExt.TM2Program.Run.single ?_).of_eq (by simp), by simpa using hO⟩
    simp [repProg, Turing.TM2.stepAux, hC]
  | cons bit cs ih =>
    intro acc v S hI hC hSc hO
    let S₁ := Function.update S .cnt cs
    have r1 : MetaMathlibExt.TM2Program.Run repProg 1
        ⟨some .loop, v, S⟩ ⟨some .copy1, true, S₁⟩ := by
      apply MetaMathlibExt.TM2Program.Run.single
      simp [repProg, Turing.TM2.stepAux, hC, S₁]
    obtain ⟨S₂, r2, h2I, h2Sc, h2O, h2k⟩ :=
      Cslib.Complexity.PolynomialEncoding.copyB_run
        (M := repProg) (a := RepK.input) (b := RepK.out) (t := RepK.scratch)
        (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
        (first := RepLab.copy1) (second := RepLab.copy2) (next := RepLab.loop)
        rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
        b [] true S₁ (by simp [S₁, hI]) rfl (by simp [S₁, hSc,
          MetaMathlibExt.TM2Program.EndsBitBlock])
    have h2C : S₂ .cnt = cs := by
      rw [h2k .cnt (by decide) (by decide) (by decide)]; simp [S₁]
    obtain ⟨v', S₃, r3, h3O⟩ := ih (b ++ acc) false S₂
      (by simpa [S₁, hI] using h2I) h2C (by simpa [S₁, hSc] using h2Sc)
      (by simpa [S₁, hO] using h2O)
    refine ⟨v', S₃, ((r1.trans r2).trans r3).of_eq ?_, ?_⟩
    · simp only [List.length_cons]; ring
    · rw [h3O, List.length_cons, List.replicate_succ', List.flatten_append,
        List.flatten_singleton, List.append_assoc]

private abbrev repComp : Cslib.Complexity.Host.Comp where
  K := RepK
  Γ := fun _ => Bool
  L := RepLab
  prog := repProg
  ks := [.input, .cnt, .scratch, .out]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private theorem isPolyTime_repRaw : IsPolyTime repRaw := by
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := repComp) (cX := RepK.input)
    (cO := RepK.out) (gX := id) (start := RepLab.read) (done := RepLab.done) (Equiv.refl Bool)
    repRaw (Polynomial.C 4 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  let S₀ : RepK → List Bool := Function.update (fun _ => []) RepK.input (x.map id)
  cases h : undelimit x with
  | none =>
    obtain ⟨v', S', hr, hO⟩ := repRead_none x false S₀ (by simp [S₀]) (by simp [S₀]) h
    refine ⟨v', S', hr.mono ?_, ?_⟩
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      nlinarith
    · simpa [repRaw, h] using hO
  | some p =>
    obtain ⟨a, b⟩ := p
    have hx := (Cslib.CookLevin.undelimit_eq_some_iff x a b).mp h
    obtain ⟨S₁, r1, h1I, h1C, h1k⟩ := Cslib.Complexity.FramedCNF.Block.run_delimit
      (M := repProg) (a := RepK.input) (b := RepK.cnt) (d := some) (g := id)
      (self := RepLab.read) (good := RepLab.loop) (bad := RepLab.done)
      rfl (by decide) id (fun _ => rfl) a b false S₀ (by simp [S₀, hx])
    obtain ⟨v', S₂, r2, h2O⟩ := repLoop_run b a.reverse [] false S₁ h1I
      (by simpa [S₀] using h1C) (by rw [h1k .scratch (by decide) (by decide)]; simp [S₀])
      (by rw [h1k .out (by decide) (by decide)]; simp [S₀])
    refine ⟨v', S₂, (r1.trans r2).le ?_, ?_⟩
    · have hlen : x.length = 2 * a.length + 1 + b.length := by
        rw [hx, List.length_append, length_delimit]
      simp only [List.length_reverse, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      nlinarith
    · simpa [repRaw, h] using h2O

private def toOnes : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) ()

private theorem toOnes_eq (l : List Bool) : toOnes l = List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons _ l ih =>
    change true :: toOnes l = _
    rw [ih, List.length_cons, List.replicate_succ]

private theorem decodeNat_replicate_true (n : ℕ) :
    decodeNat (List.replicate n true) = 2 ^ n - 1 := by
  have hv : bitsVal (List.replicate n true) = 2 ^ n - 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, bitsVal_cons, Bool.toNat_true, ih]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
  have hlast : (List.replicate n true).getLast? ≠ some false := by
    cases n with
    | zero => simp
    | succ n => simp [List.getLast?_replicate]
  calc decodeNat (List.replicate n true)
      = decodeNat (encodeNat (bitsVal (List.replicate n true))) := by
        rw [encodeNat_bitsVal _ hlast]
    _ = bitsVal (List.replicate n true) := Computability.decode_encodeNat _
    _ = 2 ^ n - 1 := hv

private def lenLe (a b : List Bool) : Bool :=
  !decide (decodeNat (toOnes b) < decodeNat (toOnes a))

private theorem lenLe_eq (a b : List Bool) : lenLe a b = decide (a.length ≤ b.length) := by
  simp only [lenLe, toOnes_eq, decodeNat_replicate_true]
  by_cases h : a.length ≤ b.length
  · have hpow : 2 ^ a.length ≤ 2 ^ b.length := Nat.pow_le_pow_right (by decide) h
    have : ¬ (2 ^ b.length - 1 < 2 ^ a.length - 1) := by omega
    simp [h, this]
  · have hlt : b.length < a.length := by omega
    have hpow : 2 ^ b.length < 2 ^ a.length := Nat.pow_lt_pow_right (by decide) hlt
    have h1 : 1 ≤ 2 ^ b.length := Nat.one_le_two_pow
    have : 2 ^ b.length - 1 < 2 ^ a.length - 1 := by omega
    simp [h, this]

private theorem polyLenLe {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => lenLe (f x) (g x)) :=
  polyNotB (polyNatLt (hg.comp (polyScan _ _ _)) (hf.comp (polyScan _ _ _)))

private def boundedStep (step : List Bool → List Bool) (s : List Bool) : List Bool :=
  let s' := delimit (afterFrame (firstFrame s)) ++ step (afterFrame s)
  if lenLe s' s then s' else s

private theorem polyBoundedStep {step : List Bool → List Bool} (hs : IsPolyTime step) :
    IsPolyTime (boundedStep step) := by
  let next : List Bool → List Bool := fun s =>
    delimit (afterFrame (firstFrame s)) ++ step (afterFrame s)
  have hnext : IsPolyTime next :=
    polyPack (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp hs)
  exact polyIte (polyLenLe hnext ⟨Turing.idComputableInPolyTime _⟩) hnext
    ⟨Turing.idComputableInPolyTime _⟩

private theorem length_boundedStep_le (step : List Bool → List Bool) (s : List Bool) :
    (boundedStep step s).length ≤ s.length := by
  unfold boundedStep
  dsimp only
  rw [lenLe_eq]
  split_ifs with h
  · exact decide_eq_true_eq.mp h
  · exact le_rfl

private theorem polyBoundedIter {step : List Bool → List Bool} (hs : IsPolyTime step) :
    IsPolyTime (fun s : List Bool => (boundedStep step)^[3 * s.length + 1] s) := by
  have hit := (polyBoundedStep hs).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
    exact Nat.mul_le_mul_left 3 (length_boundedStep_le step s))
  simpa [length_bitEncode_bits] using hit

private theorem boundedStep_iterate {step : List Bool → List Bool} {blk : List Bool}
    (t : ℕ) (fuelTail : List Bool) (st : List Bool)
    (hgrow : ∀ k < t, (step (step^[k] st)).length ≤ (step^[k] st).length + 4 * blk.length + 2) :
    (boundedStep step)^[t]
      (delimit ((List.replicate t (delimit blk)).flatten ++ fuelTail) ++ st) =
      delimit fuelTail ++ step^[t] st := by
  induction t generalizing st with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, List.replicate_succ, List.flatten_cons, List.append_assoc]
    have hstep : boundedStep step
        (delimit (delimit blk ++ ((List.replicate t (delimit blk)).flatten ++ fuelTail)) ++ st) =
        delimit ((List.replicate t (delimit blk)).flatten ++ fuelTail) ++ step st := by
      unfold boundedStep
      dsimp only
      simp only [firstFrame_delimit, afterFrame_delimit, lenLe_eq]
      have h0 := hgrow 0 (Nat.zero_lt_succ t)
      simp only [Function.iterate_zero_apply] at h0
      have hle : (delimit ((List.replicate t (delimit blk)).flatten ++ fuelTail) ++
            step st).length ≤
          (delimit (delimit blk ++ ((List.replicate t (delimit blk)).flatten ++ fuelTail)) ++
            st).length := by
        simp only [List.length_append, length_delimit]
        omega
      simp only [hle, decide_true, ↓reduceIte]
    rw [hstep, Function.iterate_succ_apply]
    exact ih (step st) (fun k hk => by
      have := hgrow (k + 1) (Nat.succ_lt_succ hk)
      simpa [Function.iterate_succ_apply] using this)

private theorem boundedStep_fix {step : List Bool → List Bool} {st : List Bool}
    (hfix : step st = st) (k : ℕ) (fuel : List Bool) :
    afterFrame ((boundedStep step)^[k] (delimit fuel ++ st)) = st := by
  induction k generalizing fuel with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 : boundedStep step (delimit fuel ++ st) = delimit (afterFrame fuel) ++ st := by
      unfold boundedStep
      dsimp only
      simp only [firstFrame_delimit, afterFrame_delimit, hfix, lenLe_eq]
      have hle : (delimit (afterFrame fuel) ++ st).length ≤ (delimit fuel ++ st).length := by
        simp only [List.length_append, length_delimit]
        have := length_afterFrame_le fuel
        omega
      simp only [hle, decide_true, ↓reduceIte]
    rw [h1]
    exact ih (afterFrame fuel)

/-! ### Expanding encoded job lists and summing `K` -/

private def expandStep (cBits : List Bool) : Fin 6 → Bool → Fin 6 × List Bool
  | ⟨0, _⟩, true => (1, [])
  | ⟨0, _⟩, false => (0, [])
  | ⟨1, _⟩, true => (2, [])
  | ⟨1, _⟩, false => (4, [false])
  | ⟨2, _⟩, true => (3, [])
  | ⟨2, _⟩, false => (0, [])
  | ⟨3, _⟩, x => (0, [true, x])
  | ⟨4, _⟩, true => (5, [])
  | ⟨4, _⟩, false => (0, [false] ++ delimit cBits)
  | ⟨5, _⟩, y => (4, [true, y])

private def expandJobs (cBits : List Bool) : List Bool → List Bool :=
  scan (expandStep cBits) (fun _ => []) 0

private theorem expandJobs_tail (cBits q r : List Bool) :
    scan (expandStep cBits) (fun _ => []) 4 (delimit q ++ r) =
      delimit q ++ delimit cBits ++ expandJobs cBits r := by
  induction q with
  | nil => simp [delimit, scan, expandStep, expandJobs]
  | cons y q ih => simp [delimit, scan, expandStep, ih, List.append_assoc]

private theorem expandJobs_pair (cBits p q r : List Bool) :
    expandJobs cBits (delimit (delimit p ++ q) ++ r) =
      delimit p ++ delimit q ++ delimit cBits ++ expandJobs cBits r := by
  induction p with
  | nil =>
    change scan (expandStep cBits) (fun _ => []) 0
      (true :: false :: (delimit q ++ r)) = _
    simp [scan, expandStep, expandJobs_tail, delimit, List.append_assoc]
  | cons x p ih =>
    change scan (expandStep cBits) (fun _ => []) 0
      (true :: true :: true :: x :: (delimit (delimit p ++ q) ++ r)) = _
    simp only [scan, expandStep, List.nil_append, List.cons_append]
    change [true, x] ++ expandJobs cBits (delimit (delimit p ++ q) ++ r) = _
    rw [ih]
    simp [delimit, List.append_assoc]

private theorem expandJobs_bitEncode (cBits : List Bool) (ls : List (ℕ × ℕ)) :
    expandJobs cBits (bitEncode ls) =
      ((ls.flatMap fun p => [encodeNat p.1, encodeNat p.2, cBits]).map delimit).flatten := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    change expandJobs cBits
      (delimit (delimit (encodeNat a.1) ++ encodeNat a.2) ++ bitEncode ls) = _
    rw [expandJobs_pair, ih]
    simp [List.append_assoc]

private def sumBits (y : List Bool) : List Bool :=
  field true false (MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum y)

private theorem isPolyTime_sumBits : IsPolyTime sumBits :=
  MetaMathlibExt.Complexity.NPComplete.Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    (polyField true false)

private theorem sumBits_flatten (ps : List (List Bool)) :
    sumBits (ps.map delimit).flatten = encodeNat (ps.map decodeNat).sum := by
  have h : bitDecode (α := List ℕ) (ps.map delimit).flatten = some (ps.map decodeNat) := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat,
      MetaMathlibExt.BitstringEncoding.undelimitBlocks_flatten_delimit]
    rfl
  rw [sumBits, MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum, h]
  simp [Cslib.Complexity.Karp.encodeSS, field_delimit]

private theorem sumBits_targetK (bs3 : List Block3) (bs1 : List Block1) :
    sumBits (expandJobs (encodeNat 3) (bitEncode (bs3.flatMap Block3.jobs)) ++
      expandJobs (encodeNat 2) (bitEncode (bs1.map Block1.job))) =
      encodeNat (targetK bs3 bs1) := by
  rw [expandJobs_bitEncode, expandJobs_bitEncode, ← List.flatten_append, ← List.map_append,
    sumBits_flatten]
  congr 1
  simp only [List.map_append, List.sum_append]
  unfold targetK
  congr 1
  · induction (bs3.flatMap Block3.jobs) with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Computability.decode_encodeNat, ih]
      omega
  · induction (bs1.map Block1.job) with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Computability.decode_encodeNat, ih]
      omega

/-! ### Bit-level reduction from `encodeE n es` to `bitEncode (graphInst n es)` -/

private def nUnary : List Bool → List Bool :=
  scan (fun keep b => if keep && b then (true, [true]) else (false, [])) (fun _ => []) true

private theorem nUnary_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    nUnary (Cslib.Complexity.Karp.encodeE n es) = List.replicate n true := by
  have hdrop : ∀ l, scan (fun keep b => if keep && b then (true, [true]) else (false, []))
      (fun _ => []) false l = [] := fun l => by
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa [scan] using ih
  induction n with
  | zero => simpa [nUnary, Cslib.Complexity.Karp.encodeE, scan] using hdrop _
  | succ n ih =>
    change true :: nUnary (Cslib.Complexity.Karp.encodeE n es) = List.replicate (n + 1) true
    rw [ih, List.replicate_succ]

private def mUnaryStep : Fin 3 → Bool → Fin 3 × List Bool
  | ⟨0, _⟩, true => (0, [])
  | ⟨0, _⟩, false => (1, [true])
  | ⟨1, _⟩, true => (1, [])
  | ⟨1, _⟩, false => (2, [])
  | ⟨2, _⟩, true => (2, [])
  | ⟨2, _⟩, false => (1, [true])

private def mUnary : List Bool → List Bool :=
  scan mUnaryStep (fun _ => []) 0

private theorem mUnary_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    mUnary (Cslib.Complexity.Karp.encodeE n es) = List.replicate (es.length + 1) true := by
  have skip : ∀ (q : Fin 3) (k : ℕ) (r : List Bool),
      scan mUnaryStep (fun _ => []) q (List.replicate k true ++ r) =
        scan mUnaryStep (fun _ => []) q r := by
    intro q k r
    fin_cases q <;>
      (induction k with
        | zero => rfl
        | succ k ih => simpa [List.replicate_succ, scan, mUnaryStep] using ih)
  have edges : ∀ l : List (ℕ × ℕ),
      scan mUnaryStep (fun _ => []) 1 (l.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
        List.replicate l.length true := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append,
        skip, scan, mUnaryStep, List.nil_append, ih, List.length_cons, List.replicate_succ]
  unfold mUnary Cslib.Complexity.Karp.encodeE
  rw [skip]
  simp [scan, mUnaryStep, edges, List.replicate_succ]

private def edgesStep : Fin 4 → Bool → Fin 4 × List Bool
  | ⟨0, _⟩, true => (0, [])
  | ⟨0, _⟩, false => (1, [])
  | ⟨1, _⟩, true => (2, [true, true, true, true])
  | ⟨1, _⟩, false => (3, [true, false])
  | ⟨2, _⟩, true => (2, [true, true, true, true])
  | ⟨2, _⟩, false => (3, [true, false])
  | ⟨3, _⟩, true => (3, [true, true])
  | ⟨3, _⟩, false => (1, [false])

private def edgesFramed : List Bool → List Bool :=
  scan edgesStep (fun _ => []) 0

private def encodeEdgesFramed (es : List (ℕ × ℕ)) : List Bool :=
  es.flatMap fun e => delimit (delimit (List.replicate e.1 true) ++ List.replicate e.2 true)

private theorem edgesFramed_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    edgesFramed (Cslib.Complexity.Karp.encodeE n es) = encodeEdgesFramed es := by
  have h0 : ∀ k r, scan edgesStep (fun _ => []) 0 (List.replicate k true ++ false :: r) =
      scan edgesStep (fun _ => []) 1 r := by
    intro k r; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, scan, edgesStep, ih]
  have h3 : ∀ k r, scan edgesStep (fun _ => []) 3 (List.replicate k true ++ false :: r) =
      delimit (List.replicate k true) ++ scan edgesStep (fun _ => []) 1 r := by
    intro k r; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, scan, edgesStep, delimit, ih]
  have h2 : ∀ k r, scan edgesStep (fun _ => []) 2 (List.replicate k true ++ false :: r) =
      (List.replicate k true).flatMap (fun _ => [true, true, true, true]) ++
        [true, false] ++ scan edgesStep (fun _ => []) 3 r := by
    intro k r; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, scan, edgesStep, ih, List.append_assoc]
  have hdel : ∀ k v, delimit (delimit (List.replicate k true) ++ List.replicate v true) =
      (List.replicate k true).flatMap (fun _ => [true, true, true, true]) ++
        [true, false] ++ delimit (List.replicate v true) := by
    intro k v; induction k with
    | zero => rfl
    | succ k ih =>
      change true :: true :: true :: true ::
          delimit (delimit (List.replicate k true) ++ List.replicate v true) = _
      rw [ih]
      simp [List.replicate_succ, List.append_assoc]
  have hedge : ∀ l : List (ℕ × ℕ),
      scan edgesStep (fun _ => []) 1 (l.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
        encodeEdgesFramed l := by
    intro l; induction l with
    | nil => rfl
    | cons e l ih =>
      obtain ⟨u, v⟩ := e
      simp only [List.flatMap_cons, encodeEdgesFramed, List.append_assoc, List.cons_append]
      rw [hdel u v]
      cases u with
      | zero =>
        change [true, false] ++ scan edgesStep (fun _ => []) 3
          (List.replicate v true ++ false ::
            (l.flatMap fun e => List.replicate e.1 true ++ false ::
              (List.replicate e.2 true ++ [false]))) = _
        rw [h3, ih]
        simp only [List.replicate_zero, List.flatMap_nil, List.nil_append, List.append_assoc]
        rfl
      | succ u =>
        change [true, true, true, true] ++ scan edgesStep (fun _ => []) 2
          (List.replicate u true ++ false :: (List.replicate v true ++ false ::
            (l.flatMap fun e => List.replicate e.1 true ++ false ::
              (List.replicate e.2 true ++ [false])))) = _
        rw [h2, h3, ih]
        simp only [List.replicate_succ, List.flatMap_cons, List.append_assoc]
        rfl
  unfold edgesFramed Cslib.Complexity.Karp.encodeE
  rw [h0, hedge]

private theorem length_edgesFramed_le (x : List Bool) :
    (edgesFramed x).length ≤ 4 * x.length := by
  have aux : ∀ q l, (scan edgesStep (fun _ => []) q l).length ≤ 4 * l.length := fun q l => by
    induction l generalizing q with
    | nil => simp [scan]
    | cons b l ih =>
      have hq : (edgesStep q b).2.length ≤ 4 := by fin_cases q <;> cases b <;> decide
      have := ih (edgesStep q b).1
      simp only [scan, List.length_append, List.length_cons]; omega
  exact aux 0 x

private theorem encodeE_length_ge (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 2 * es.length + 1 ≤ (Cslib.Complexity.Karp.encodeE n es).length := by
  unfold Cslib.Complexity.Karp.encodeE
  simp only [List.length_append, List.length_replicate, List.length_cons]
  have h : 2 * es.length ≤ (es.flatMap fun e =>
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_replicate,
        List.length_nil]; omega
  omega

private def toZeros : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) ()
private theorem toZeros_eq (l : List Bool) : toZeros l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons _ l ih => change false :: toZeros l = _; rw [ih, List.length_cons, List.replicate_succ]

private def bitFlip : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), [!b])) (fun _ => []) ()
private theorem bitFlip_eq (l : List Bool) : bitFlip l = l.map (!·) := by
  induction l with
  | nil => rfl
  | cons b l ih => change (!b) :: bitFlip l = _; rw [ih]; rfl

private theorem polyMkJob {l c q : List Bool → List Bool}
    (hl : IsPolyTime l) (hc : IsPolyTime c) (hq : IsPolyTime q) :
    IsPolyTime fun s => mkJobBits (l s) (c s) (q s) := by
  have hr : IsPolyTime fun s => rBits (l s) :=
    polyAppend (polyAppend (polyConst [false, false, false]) hl) (polyConst [true])
  have ht : IsPolyTime fun s => tBits (l s) (c s) (q s) :=
    have hflip : IsPolyTime fun s => (l s).map (!·) := by
      have : (fun s => (l s).map (!·)) = bitFlip ∘ l := funext fun s => (bitFlip_eq _).symm
      rw [this]; exact hl.comp (polyScan _ _ _)
    polyAppend (polyAppend hc hflip) hq
  exact (polyPack hr ht).comp polyDelimit

private def fld (i : ℕ) (s : List Bool) : List Bool := firstFrame (afterFrame^[i] s)
private def tailFld (i : ℕ) (s : List Bool) : List Bool := afterFrame^[i] s
private theorem polyTailFld (i : ℕ) : IsPolyTime (tailFld i) := by
  induction i with
  | zero => exact ⟨Turing.idComputableInPolyTime _⟩
  | succ i ih =>
    have : tailFld (i + 1) = afterFrame ∘ tailFld i := funext fun s => by
      simp [tailFld, Function.iterate_succ_apply']
    rw [this]; exact ih.comp polyAfterFrame
private theorem polyFld (i : ℕ) : IsPolyTime (fld i) := (polyTailFld i).comp polyFirstFrame

private def packSt (uOH uUn kOH kPrev curE edgesAll nZero kInit j3 j1 : List Bool) : List Bool :=
  delimit uOH ++ (delimit uUn ++ (delimit kOH ++ (delimit kPrev ++ (delimit curE ++
    (delimit edgesAll ++ (delimit nZero ++ (delimit kInit ++ (delimit j3 ++ j1))))))))

private theorem fld_packSt (uOH uUn kOH kPrev curE edgesAll nZero kInit j3 j1 : List Bool) :
    let s := packSt uOH uUn kOH kPrev curE edgesAll nZero kInit j3 j1
    fld 0 s = uOH ∧ fld 1 s = uUn ∧ fld 2 s = kOH ∧ fld 3 s = kPrev ∧
    fld 4 s = curE ∧ fld 5 s = edgesAll ∧ fld 6 s = nZero ∧ fld 7 s = kInit ∧
    fld 8 s = j3 ∧ tailFld 9 s = j1 := by simp [packSt, fld, tailFld]

private def stepJobs3BitsRaw (uOH kOH kPrev kInit nZero : List Bool)
    (isK0 isLeft isRight : Bool) : List Bool :=
  (stepBlocks3Raw uOH kOH kPrev kInit nZero isK0 isLeft isRight).flatMap Block3.bits
private def stepJobs1BitsRaw (uOH kOH kPrev kInit nZero : List Bool)
    (isK0 isLeft isRight : Bool) : List Bool :=
  (stepBlocks1Raw uOH kOH kPrev kInit nZero isK0 isLeft isRight).flatMap Block1.bits

private theorem polyBid {uOH kOH : List Bool → List Bool} (hu : IsPolyTime uOH)
    (hk : IsPolyTime kOH) (cd : Fin 32) : IsPolyTime fun s => mkBlockId (uOH s) (kOH s) cd :=
  polyAppend (polyAppend hu hk) (polyConst (bit5 cd))

private theorem polyReg {uP kP : List Bool → List Bool} (tag : Fin 8) (r : Fin 3)
    (huP : IsPolyTime uP) (hkP : IsPolyTime kP) :
    IsPolyTime fun s => mkReg tag r (uP s) (kP s) :=
  polyAppend (polyAppend (polyAppend (polyAppend (polyConst (bit3 tag)) (polyConst (bit2 r)))
    huP) hkP) (polyConst [true])

private theorem polyTargetIte {l q₁ q₂ : List Bool → List Bool} {g : List Bool → Bool}
    (c₁ c₂ : Fin 8) (hl : IsPolyTime l) (hg : IsPolyTime g)
    (hq₁ : IsPolyTime q₁) (hq₂ : IsPolyTime q₂) :
    IsPolyTime fun s =>
      (if g s then Target.mk (bit3 c₁) (q₁ s) else Target.mk (bit3 c₂) (q₂ s)).bits (l s) := by
  have h : (fun s => (if g s then Target.mk (bit3 c₁) (q₁ s)
        else Target.mk (bit3 c₂) (q₂ s)).bits (l s)) =
      fun s => if g s then mkJobBits (l s) (bit3 c₁) (q₁ s)
        else mkJobBits (l s) (bit3 c₂) (q₂ s) := by
    funext s; split_ifs <;> rfl
  rw [h]
  exact polyIte hg (polyMkJob hl (polyConst (bit3 c₁)) hq₁)
    (polyMkJob hl (polyConst (bit3 c₂)) hq₂)

private theorem polyStepJobs3Bits {uOH kOH kPrev kInit nZero : List Bool → List Bool}
    {isK0 isLeft isRight : List Bool → Bool}
    (hu : IsPolyTime uOH) (hk : IsPolyTime kOH) (hkp : IsPolyTime kPrev)
    (hki : IsPolyTime kInit) (hz : IsPolyTime nZero)
    (hk0 : IsPolyTime isK0) (hl : IsPolyTime isLeft) (hr : IsPolyTime isRight) :
    IsPolyTime fun s => stepJobs3BitsRaw (uOH s) (kOH s) (kPrev s) (kInit s) (nZero s)
      (isK0 s) (isLeft s) (isRight s) := by
  have hvc : IsPolyTime fun s => (vcBlock (uOH s) (kOH s) (kInit s)).bits :=
    polyAppend (polyAppend
      (polyMkJob (polyBid hu hk 0) (polyConst (bit3 1)) (polyReg 0 0 hu hki))
      (polyMkJob (polyBid hu hk 0) (polyConst (bit3 1)) (polyReg 0 1 hu hki)))
      (polyMkJob (polyBid hu hk 0) (polyConst (bit3 1)) (polyReg 0 2 hu hki))
  have hsp1 : ∀ r : Fin 3, IsPolyTime fun s =>
      (sp1Block (uOH s) (kOH s) (kPrev s) (kInit s) (nZero s) (isK0 s) (isLeft s) r).bits :=
    fun r => polyAppend (polyAppend
      (polyTargetIte 3 1 (polyBid hu hk ⟨1 + r.val, by omega⟩) hk0
        (polyReg 0 r hu hki) (polyReg 2 r hu hkp))
      (polyMkJob (polyBid hu hk ⟨1 + r.val, by omega⟩) (polyConst (bit3 0)) (polyReg 1 r hu hk)))
      (polyTargetIte 2 0 (polyBid hu hk ⟨1 + r.val, by omega⟩) hl
        (polyReg 3 r hz hk) (polyReg 4 r hu hk))
  have hsp2 : ∀ r : Fin 3, IsPolyTime fun s =>
      (sp2Block (uOH s) (kOH s) (nZero s) (isRight s) r).bits := fun r =>
    polyAppend (polyAppend
      (polyMkJob (polyBid hu hk ⟨4 + r.val, by omega⟩) (polyConst (bit3 1)) (polyReg 1 r hu hk))
      (polyMkJob (polyBid hu hk ⟨4 + r.val, by omega⟩) (polyConst (bit3 0)) (polyReg 2 r hu hk)))
      (polyTargetIte 0 0 (polyBid hu hk ⟨4 + r.val, by omega⟩) hr
        (polyReg 3 r hz hk) (polyReg 5 r hu hk))
  have hflat : (fun s => stepJobs3BitsRaw (uOH s) (kOH s) (kPrev s) (kInit s) (nZero s)
        (isK0 s) (isLeft s) (isRight s)) =
      fun s => (if isK0 s then (vcBlock (uOH s) (kOH s) (kInit s)).bits else []) ++
        ((sp1Block (uOH s) (kOH s) (kPrev s) (kInit s) (nZero s) (isK0 s) (isLeft s) 0).bits ++
        ((sp2Block (uOH s) (kOH s) (nZero s) (isRight s) 0).bits ++
        ((sp1Block (uOH s) (kOH s) (kPrev s) (kInit s) (nZero s) (isK0 s) (isLeft s) 1).bits ++
        ((sp2Block (uOH s) (kOH s) (nZero s) (isRight s) 1).bits ++
        ((sp1Block (uOH s) (kOH s) (kPrev s) (kInit s) (nZero s) (isK0 s) (isLeft s) 2).bits ++
         (sp2Block (uOH s) (kOH s) (nZero s) (isRight s) 2).bits))))) := by
    funext s; unfold stepJobs3BitsRaw stepBlocks3Raw; split_ifs <;> simp
  rw [hflat]
  exact polyAppend (polyIte hk0 hvc (polyConst []))
    (polyAppend (hsp1 0) (polyAppend (hsp2 0)
      (polyAppend (hsp1 1) (polyAppend (hsp2 1) (polyAppend (hsp1 2) (hsp2 2))))))

private theorem polyStepJobs1Bits {uOH kOH kPrev kInit nZero : List Bool → List Bool}
    {isK0 isLeft isRight : List Bool → Bool}
    (hu : IsPolyTime uOH) (hk : IsPolyTime kOH) (hkp : IsPolyTime kPrev)
    (hki : IsPolyTime kInit) (hz : IsPolyTime nZero)
    (hk0 : IsPolyTime isK0) (hl : IsPolyTime isLeft) (hr : IsPolyTime isRight) :
    IsPolyTime fun s => stepJobs1BitsRaw (uOH s) (kOH s) (kPrev s) (kInit s) (nZero s)
      (isK0 s) (isLeft s) (isRight s) := by
  have hgrp : ∀ r : Fin 3, IsPolyTime fun s =>
      (spBlockersR (uOH s) (kOH s) (kPrev s) (kInit s) (nZero s)
        (isK0 s) (isLeft s) (isRight s) r).flatMap Block1.bits := fun r => by
    have : (fun s => (spBlockersR (uOH s) (kOH s) (kPrev s) (kInit s) (nZero s)
          (isK0 s) (isLeft s) (isRight s) r).flatMap Block1.bits) =
        fun s => (sp1Blocker0 (uOH s) (kOH s) (kPrev s) (kInit s) (isK0 s) r).bits ++
          ((sp1Blocker1 (uOH s) (kOH s) r).bits ++
          ((sp1Blocker2 (uOH s) (kOH s) (nZero s) (isLeft s) r).bits ++
          ((sp2Blocker0 (uOH s) (kOH s) r).bits ++
          ((sp2Blocker1 (uOH s) (kOH s) r).bits ++
           (sp2Blocker2 (uOH s) (kOH s) (nZero s) (isRight s) r).bits)))) := by
      funext s; simp [spBlockersR]
    rw [this]
    exact polyAppend
      (polyTargetIte 5 3 (polyBid hu hk ⟨7 + 3 * r.val, by omega⟩) hk0
        (polyReg 0 r hu hki) (polyReg 2 r hu hkp))
      (polyAppend (polyMkJob (polyBid hu hk ⟨8 + 3 * r.val, by omega⟩)
          (polyConst (bit3 0)) (polyReg 1 r hu hk))
        (polyAppend (polyTargetIte 3 1 (polyBid hu hk ⟨9 + 3 * r.val, by omega⟩) hl
            (polyReg 3 r hz hk) (polyReg 4 r hu hk))
          (polyAppend (polyMkJob (polyBid hu hk ⟨16 + 3 * r.val, by omega⟩)
              (polyConst (bit3 3)) (polyReg 1 r hu hk))
            (polyAppend (polyMkJob (polyBid hu hk ⟨17 + 3 * r.val, by omega⟩)
                (polyConst (bit3 0)) (polyReg 2 r hu hk))
              (polyTargetIte 1 1 (polyBid hu hk ⟨18 + 3 * r.val, by omega⟩) hr
                (polyReg 3 r hz hk) (polyReg 5 r hu hk))))))
  have hflat : (fun s => stepJobs1BitsRaw (uOH s) (kOH s) (kPrev s) (kInit s) (nZero s)
        (isK0 s) (isLeft s) (isRight s)) =
      fun s =>
        ((spBlockersR (uOH s) (kOH s) (kPrev s) (kInit s) (nZero s)
            (isK0 s) (isLeft s) (isRight s) 0).flatMap Block1.bits ++
          (spBlockersR (uOH s) (kOH s) (kPrev s) (kInit s) (nZero s)
            (isK0 s) (isLeft s) (isRight s) 1).flatMap Block1.bits) ++
        (spBlockersR (uOH s) (kOH s) (kPrev s) (kInit s) (nZero s)
          (isK0 s) (isLeft s) (isRight s) 2).flatMap Block1.bits := by
    funext s; simp [stepJobs1BitsRaw, stepBlocks1Raw]
  rw [hflat]
  exact polyAppend (polyAppend (hgrp 0) (hgrp 1)) (hgrp 2)

private def isLeftTest (s : List Bool) : Bool :=
  !(fld 4 s).isEmpty &&
    decide (decodeNat (fld 1 s) = decodeNat (firstFrame (firstFrame (fld 4 s))))

private def isRightTest (s : List Bool) : Bool :=
  !(fld 4 s).isEmpty &&
    decide (decodeNat (fld 1 s) = decodeNat (afterFrame (firstFrame (fld 4 s))))

private def stepState (s : List Bool) : List Bool :=
  let uOH := fld 0 s
  if hasTrue uOH then
    let uUn := fld 1 s; let kOH := fld 2 s; let kPrev := fld 3 s
    let curE := fld 4 s; let edgesAll := fld 5 s; let nZero := fld 6 s; let kInit := fld 7 s
    let isK0 := kOH.headD false
    let j3' := fld 8 s ++
      stepJobs3BitsRaw uOH kOH kPrev kInit nZero isK0 (isLeftTest s) (isRightTest s)
    let j1' := tailFld 9 s ++
      stepJobs1BitsRaw uOH kOH kPrev kInit nZero isK0 (isLeftTest s) (isRightTest s)
    let kOH' := shiftRight kOH
    let moreK := hasTrue kOH'
    packSt
      (if moreK then uOH else shiftRight uOH) (if moreK then uUn else true :: uUn)
      (if moreK then kOH' else kInit) (if moreK then kOH else kInit)
      (if moreK then afterFrame curE else edgesAll)
      edgesAll nZero kInit j3' j1'
  else s

private theorem polyHasTrue {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => hasTrue (f s) :=
  polyHead (hf.comp (polyScan _ _ _))

private theorem polyStepState : IsPolyTime stepState := by
  have h0 := polyFld 0; have h1 := polyFld 1; have h2 := polyFld 2; have h3 := polyFld 3
  have h4 := polyFld 4; have h5 := polyFld 5; have h6 := polyFld 6; have h7 := polyFld 7
  have h8 := polyFld 8; have h9 := polyTailFld 9
  have hsh2 : IsPolyTime fun s => shiftRight (fld 2 s) := h2.comp (polyScan _ _ _)
  have hsh0 : IsPolyTime fun s => shiftRight (fld 0 s) := h0.comp (polyScan _ _ _)
  have hmoreK : IsPolyTime fun s => hasTrue (shiftRight (fld 2 s)) := polyHasTrue hsh2
  have hisK0 : IsPolyTime fun s => (fld 2 s).headD false := polyHead h2
  have hhasE : IsPolyTime fun s => !(fld 4 s).isEmpty := polyNotB (h4.comp polyIsEmpty)
  have heF : IsPolyTime fun s => firstFrame (fld 4 s) := h4.comp polyFirstFrame
  have polyAndB : ∀ {a b : List Bool → Bool}, IsPolyTime a → IsPolyTime b →
      IsPolyTime fun s => a s && b s := by
    intro a b ha hb
    have h := Cslib.Complexity.PolynomialEncoding.FrameLoop.polyIteB ha hb
      (polyHasTrue (polyConst []))
    have hfalse : hasTrue [] = false := by decide
    convert h using 1; funext s; rw [hfalse]; cases a s <;> rfl
  have hisL : IsPolyTime isLeftTest := polyAndB hhasE (polyNatEq h1 (heF.comp polyFirstFrame))
  have hisR : IsPolyTime isRightTest := polyAndB hhasE (polyNatEq h1 (heF.comp polyAfterFrame))
  have hj3' : IsPolyTime fun s => fld 8 s ++ stepJobs3BitsRaw (fld 0 s) (fld 2 s) (fld 3 s)
      (fld 7 s) (fld 6 s) ((fld 2 s).headD false) (isLeftTest s) (isRightTest s) :=
    polyAppend h8 (polyStepJobs3Bits h0 h2 h3 h7 h6 hisK0 hisL hisR)
  have hj1' : IsPolyTime fun s => tailFld 9 s ++ stepJobs1BitsRaw (fld 0 s) (fld 2 s) (fld 3 s)
      (fld 7 s) (fld 6 s) ((fld 2 s).headD false) (isLeftTest s) (isRightTest s) :=
    polyAppend h9 (polyStepJobs1Bits h0 h2 h3 h7 h6 hisK0 hisL hisR)
  have hcons : IsPolyTime fun s => true :: fld 1 s := polyAppend (polyConst [true]) h1
  have hbody :=
    polyPack (polyIte hmoreK h0 hsh0)
      (polyPack (polyIte hmoreK h1 hcons)
        (polyPack (polyIte hmoreK hsh2 h7)
          (polyPack (polyIte hmoreK h2 h7)
            (polyPack (polyIte hmoreK (h4.comp polyAfterFrame) h5)
              (polyPack h5 (polyPack h6 (polyPack h7 (polyPack hj3' hj1'))))))))
  exact polyIte (polyHasTrue h0) hbody ⟨Turing.idComputableInPolyTime _⟩

/-! ### Correctness of `stepState` iteration and the full reduction -/

private def initState (x : List Bool) : List Bool :=
  let nu := nUnary x
  let mu := mUnary x
  let ef := edgesFramed x
  let ki := initOH mu
  packSt (initOH nu) [] ki ki ef ef (toZeros nu) ki [] []

private theorem polyInitState : IsPolyTime initState := by
  have hnu : IsPolyTime nUnary := polyScan _ _ _
  have hmu : IsPolyTime mUnary := polyScan _ _ _
  have hef : IsPolyTime edgesFramed := polyScan _ _ _
  have hki : IsPolyTime fun x => initOH (mUnary x) := hmu.comp (polyScan _ _ _)
  have hui : IsPolyTime fun x => initOH (nUnary x) := hnu.comp (polyScan _ _ _)
  have hnz : IsPolyTime fun x => toZeros (nUnary x) := hnu.comp (polyScan _ _ _)
  exact polyPack hui (polyPack (polyConst []) (polyPack hki (polyPack hki
    (polyPack hef (polyPack hef (polyPack hnz (polyPack hki (polyPack (polyConst [])
      (polyConst [])))))))))

private def stAt (n : ℕ) (es : List (ℕ × ℕ)) (u k : ℕ) (j3 j1 : List Bool) : List Bool :=
  let m := es.length
  packSt
    (if u < n then oneHot n u else List.replicate n false)
    (List.replicate u true)
    (oneHot (m + 1) k)
    (oneHot (m + 1) (k - 1))
    (encodeEdgesFramed (es.drop k))
    (encodeEdgesFramed es)
    (List.replicate n false)
    (oneHot (m + 1) 0)
    j3 j1

private theorem targetBits_eq_delimit {l : List Bool} {t : Target}
    (hq : t.q.getLast? = some true) :
    t.bits l = delimit (bitEncode (t.val l)) :=
  congrArg delimit (bitEncode_jobPair hq).symm

private theorem flatMap_block3Bits_eq_bitEncode (bs : List Block3)
    (hq : ∀ b ∈ bs, ∀ j, (b.target j).q.getLast? = some true) :
    bs.flatMap Block3.bits = bitEncode (bs.flatMap Block3.jobs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb0 := targetBits_eq_delimit (l := b.l) (hq b (List.mem_cons_self ..) 0)
    have hb1 := targetBits_eq_delimit (l := b.l) (hq b (List.mem_cons_self ..) 1)
    have hb2 := targetBits_eq_delimit (l := b.l) (hq b (List.mem_cons_self ..) 2)
    dsimp only [Block3.target] at hb0 hb1 hb2
    have hrest := ih fun b' hb' j => hq b' (List.mem_cons_of_mem _ hb') j
    simp only [List.flatMap_cons, Block3.bits, hb0, hb1, hb2, hrest]
    change delimit (bitEncode (b.t0.val b.l)) ++ delimit (bitEncode (b.t1.val b.l)) ++
      delimit (bitEncode (b.t2.val b.l)) ++ bitEncode (bs.flatMap Block3.jobs) =
      (((b.t0.val b.l :: b.t1.val b.l :: b.t2.val b.l :: bs.flatMap Block3.jobs).map
        bitEncode).map delimit).flatten
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rfl

private theorem flatMap_block1Bits_eq_bitEncode (bs : List Block1)
    (hq : ∀ b ∈ bs, b.t.q.getLast? = some true) :
    bs.flatMap Block1.bits = bitEncode (bs.map Block1.job) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := bitEncode_jobPair (l := b.l) (c := b.t.c) (hq b (List.mem_cons_self ..))
    have hrest := ih fun b' hb' => hq b' (List.mem_cons_of_mem _ hb')
    simp only [List.flatMap_cons, Block1.bits, Target.bits, mkJobBits, ← hb, hrest]
    change delimit (bitEncode b.job) ++ bitEncode (bs.map Block1.job) =
      (((b.job :: bs.map Block1.job).map bitEncode).map delimit).flatten
    rfl

private theorem stepState_at {n : ℕ} {es : List (ℕ × ℕ)} {u k : ℕ}
    (hu : u < n) (hk : k < es.length + 1) (j3 j1 : List Bool) :
    stepState (stAt n es u k j3 j1) =
      let j3' := j3 ++ (stepBlocks3 n es u k).flatMap Block3.bits
      let j1' := j1 ++ (stepBlocks1 n es u k).flatMap Block1.bits
      if k + 1 < es.length + 1 then stAt n es u (k + 1) j3' j1'
      else stAt n es (u + 1) 0 j3' j1' := by
  unfold stepState isLeftTest isRightTest stAt
  have hf := fld_packSt (if u < n then oneHot n u else List.replicate n false)
    (List.replicate u true) (oneHot (es.length + 1) k) (oneHot (es.length + 1) (k - 1))
    (encodeEdgesFramed (es.drop k)) (encodeEdgesFramed es)
    (List.replicate n false) (oneHot (es.length + 1) 0) j3 j1
  dsimp only at hf ⊢
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2]
  simp only [hu, ↓reduceIte, hasTrue_oneHot hu]
  have hisK0 : (oneHot (es.length + 1) k).headD false = decide (k = 0) := by
    cases k with
    | zero => simp [oneHot]
    | succ k => simp [oneHot, List.replicate_succ]
  have hcurE : (!(encodeEdgesFramed (es.drop k)).isEmpty) = decide (k < es.length) := by
    by_cases hkm : k < es.length
    · rw [List.drop_eq_getElem_cons hkm]
      simp only [encodeEdgesFramed, List.flatMap_cons, hkm, decide_true]
      cases List.replicate es[k].1 true <;> simp [delimit]
    · rw [List.drop_of_length_le (by omega)]
      simp [encodeEdgesFramed, hkm]
  have hLR :
      ((!(encodeEdgesFramed (es.drop k)).isEmpty) &&
          decide (decodeNat (List.replicate u true) =
            decodeNat (firstFrame (firstFrame (encodeEdgesFramed (es.drop k)))))) =
        decide (k < es.length ∧ (es.getD k (0, 0)).1 = u) ∧
      ((!(encodeEdgesFramed (es.drop k)).isEmpty) &&
          decide (decodeNat (List.replicate u true) =
            decodeNat (afterFrame (firstFrame (encodeEdgesFramed (es.drop k)))))) =
        decide (k < es.length ∧ (es.getD k (0, 0)).2 = u) := by
    by_cases hkm : k < es.length
    · rw [hcurE, decide_eq_true hkm, Bool.true_and, Bool.true_and,
        List.drop_eq_getElem_cons hkm, List.getD_eq_getElem _ _ hkm]
      simp only [encodeEdgesFramed, List.flatMap_cons, firstFrame_delimit, afterFrame_delimit,
        decodeNat_replicate_true, hkm, true_and]
      have inj2 : ∀ a b : ℕ, (2 ^ a - 1 = 2 ^ b - 1) ↔ b = a := fun a b => by
        constructor
        · intro h
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · have : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) hlt
            have : 1 ≤ 2 ^ a := Nat.one_le_two_pow; omega
          · rfl
          · have : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by decide) hgt
            have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; omega
        · rintro rfl; rfl
      exact ⟨by simp [inj2], by simp [inj2]⟩
    · rw [hcurE, decide_eq_false hkm]; simp [hkm]
  rw [hisK0, hLR.1, hLR.2]
  change packSt _ _ _ _ _ _ _ _ (j3 ++ (stepBlocks3 n es u k).flatMap Block3.bits)
    (j1 ++ (stepBlocks1 n es u k).flatMap Block1.bits) = _
  by_cases hkm : k + 1 < es.length + 1
  · have hkm' : k < es.length := by omega
    rw [shiftRight_oneHot_lt hkm, hasTrue_oneHot hkm]
    simp only [hkm, ↓reduceIte, Nat.add_sub_cancel]
    have hafter : afterFrame (encodeEdgesFramed (es.drop k)) =
        encodeEdgesFramed (es.drop (k + 1)) := by
      rw [List.drop_eq_getElem_cons hkm']
      simp only [encodeEdgesFramed, List.flatMap_cons, afterFrame_delimit]
    rw [hafter]
  · have hklast : k = es.length := by omega
    subst hklast
    have hsh : shiftRight (oneHot (es.length + 1) es.length) =
        List.replicate (es.length + 1) false := by
      simpa using shiftRight_oneHot_last (Nat.zero_lt_succ es.length)
    rw [hsh, hasTrue_replicate_false]
    simp only [hkm, Bool.false_eq_true, ↓reduceIte, List.drop_zero, Nat.zero_sub,
      List.replicate_succ]
    congr 1
    by_cases hu' : u + 1 < n
    · rw [shiftRight_oneHot_lt hu']; simp only [hu', ↓reduceIte]
    · have hulast : u = n - 1 := by omega
      have hn : 0 < n := by omega
      conv_lhs => rw [hulast, shiftRight_oneHot_last hn]
      simp only [hu', ↓reduceIte]

private theorem stepState_done {n : ℕ} {es : List (ℕ × ℕ)} (j3 j1 : List Bool) :
    stepState (stAt n es n 0 j3 j1) = stAt n es n 0 j3 j1 := by
  unfold stepState stAt
  have hf := fld_packSt (if n < n then oneHot n n else List.replicate n false)
    (List.replicate n true) (oneHot (es.length + 1) 0) (oneHot (es.length + 1) (0 - 1))
    (encodeEdgesFramed (es.drop 0)) (encodeEdgesFramed es)
    (List.replicate n false) (oneHot (es.length + 1) 0) j3 j1
  dsimp only at hf ⊢
  rw [hf.1]
  simp [hasTrue_replicate_false]

private theorem stepState_inner {n : ℕ} {es : List (ℕ × ℕ)} {u : ℕ} (hu : u < n) :
    ∀ (t : ℕ), t ≤ es.length + 1 → ∀ (j3 j1 : List Bool),
      stepState^[t] (stAt n es u 0 j3 j1) =
        let b3 := ((List.range t).flatMap fun k => stepBlocks3 n es u k).flatMap Block3.bits
        let b1 := ((List.range t).flatMap fun k => stepBlocks1 n es u k).flatMap Block1.bits
        if t < es.length + 1 then stAt n es u t (j3 ++ b3) (j1 ++ b1)
        else stAt n es (u + 1) 0 (j3 ++ b3) (j1 ++ b1) := by
  intro t
  induction t with
  | zero => intro _ j3 j1; simp
  | succ t ih =>
    intro ht j3 j1
    rw [Function.iterate_succ_apply']
    have htlt : t < es.length + 1 := by omega
    rw [ih (by omega) j3 j1]
    simp only [htlt, ↓reduceIte]
    rw [stepState_at hu htlt]
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

private theorem stepState_outer {n : ℕ} {es : List (ℕ × ℕ)} :
    ∀ (u : ℕ), u ≤ n → ∀ (j3 j1 : List Bool),
      stepState^[u * (es.length + 1)] (stAt n es 0 0 j3 j1) =
        stAt n es u 0
          (j3 ++ (((List.range u).flatMap fun v => (List.range (es.length + 1)).flatMap fun k =>
            stepBlocks3 n es v k).flatMap Block3.bits))
          (j1 ++ (((List.range u).flatMap fun v => (List.range (es.length + 1)).flatMap fun k =>
            stepBlocks1 n es v k).flatMap Block1.bits)) := by
  intro u
  induction u with
  | zero => intro _ j3 j1; simp
  | succ u ih =>
    intro hu j3 j1
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih (by omega),
      stepState_inner (by omega) (es.length + 1) le_rfl]
    simp only [lt_self_iff_false, ↓reduceIte, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc]

private theorem initState_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    initState (Cslib.Complexity.Karp.encodeE n es) = stAt n es 0 0 [] [] := by
  unfold initState stAt
  dsimp only
  rw [nUnary_encodeE, mUnary_encodeE, edgesFramed_encodeE, toZeros_eq,
    initOH_replicate_true_succ]
  simp only [List.length_replicate, List.drop_zero, Nat.zero_sub]
  cases n with
  | zero => simp [initOH_eq_nil]
  | succ n => simp [initOH_replicate_true_succ]

private theorem length_mkJobBits (l c q : List Bool) :
    (mkJobBits l c q).length = 6 * l.length + 2 * c.length + 2 * q.length + 19 := by
  simp only [mkJobBits, rBits, tBits, length_delimit, List.length_append, List.length_cons,
    List.length_nil, List.length_map]
  omega

private theorem stepState_growth {n : ℕ} {es : List (ℕ × ℕ)} {u k : ℕ}
    (hu : u < n) (hk : k < es.length + 1) (j3 j1 : List Bool) :
    (stepState (stAt n es u k j3 j1)).length ≤
      (stAt n es u k j3 j1).length +
        4 * (125 * (Cslib.Complexity.Karp.encodeE n es).length + 1200) + 2 := by
  let x := Cslib.Complexity.Karp.encodeE n es
  have hlenX : n + 2 * es.length + 1 ≤ x.length := encodeE_length_ge n es
  have hnm : n + es.length ≤ x.length := by omega
  have heL : (encodeEdgesFramed es).length ≤ 4 * x.length := by
    rw [← edgesFramed_encodeE n es]; exact length_edgesFramed_le x
  have h3_job : ∀ b ∈ stepBlocks3 n es u k, b.bits.length ≤ 24 * (n + es.length) + 225 := by
    intro b hb
    have hmem : b ∈ graphBlocks3 n es :=
      mem_graphBlocks3_iff.mpr ⟨u, hu, k, hk, hb⟩
    have hl := graphBlocks3_l_length hmem
    have ht0 := graphBlocks3_targets hmem 0
    have ht1 := graphBlocks3_targets hmem 1
    have ht2 := graphBlocks3_targets hmem 2
    dsimp only [Block3.target] at ht0 ht1 ht2
    simp only [Block3.bits, Target.bits, List.length_append, length_mkJobBits, hl,
      ht0.1, ht0.2.1, ht1.1, ht1.2.1, ht2.1, ht2.2.1]
    omega
  have h1_job : ∀ b ∈ stepBlocks1 n es u k, b.bits.length ≤ 8 * (n + es.length) + 75 := by
    intro b hb
    have hmem : b ∈ graphBlocks1 n es :=
      mem_graphBlocks1_iff.mpr ⟨u, hu, k, hk, hb⟩
    have hl := graphBlocks1_l_length hmem
    have ht := graphBlocks1_targets hmem
    simp only [Block1.bits, Target.bits, length_mkJobBits, hl, ht.1, ht.2.1]
    omega
  have hflat_le : ∀ {α : Type} (ls : List α) (f : α → List Bool) (B : ℕ),
      (∀ a ∈ ls, (f a).length ≤ B) → (ls.flatMap f).length ≤ ls.length * B := by
    intro α ls f B hB
    induction ls with
    | nil => simp
    | cons a ls ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := hB a (List.mem_cons_self ..)
      have h2 := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
      omega
  have hlen3 : (stepBlocks3 n es u k).length ≤ 7 := by
    unfold stepBlocks3 stepBlocks3Raw; split_ifs <;> simp
  have hlen1 : (stepBlocks1 n es u k).length ≤ 18 := by
    unfold stepBlocks1 stepBlocks1Raw spBlockersR; simp
  have hJ3 : ((stepBlocks3 n es u k).flatMap Block3.bits).length ≤ 168 * x.length + 1575 := by
    have := hflat_le _ _ _ h3_job
    nlinarith
  have hJ1 : ((stepBlocks1 n es u k).flatMap Block1.bits).length ≤ 144 * x.length + 1350 := by
    have := hflat_le _ _ _ h1_job
    nlinarith
  have hpack_len : ∀ a b c d e f g h i j,
      (packSt a b c d e f g h i j).length =
        2 * (a.length + b.length + c.length + d.length + e.length +
          f.length + g.length + h.length + i.length) + j.length + 9 := by
    intro a b c d e f g h i j
    simp only [packSt, List.length_append, length_delimit]; omega
  change (stepState (stAt n es u k j3 j1)).length ≤
    (stAt n es u k j3 j1).length + 4 * (125 * x.length + 1200) + 2
  rw [stepState_at hu hk j3 j1]
  dsimp only
  split_ifs with hkm
  · simp only [stAt, hpack_len, hu, ↓reduceIte, oneHot_length hu, oneHot_length hk,
      oneHot_length hkm, oneHot_length (by omega : k - 1 < es.length + 1),
      oneHot_length (by omega : k + 1 - 1 < es.length + 1),
      oneHot_length (Nat.zero_lt_succ es.length), List.length_replicate, List.length_append]
    have hdrop : (encodeEdgesFramed (es.drop (k + 1))).length ≤
        (encodeEdgesFramed (es.drop k)).length := by
      rw [List.drop_eq_getElem_cons (by omega : k < es.length)]
      simp only [encodeEdgesFramed, List.flatMap_cons, List.length_append]
      omega
    omega
  · simp only [stAt, hpack_len, hu, ↓reduceIte, oneHot_length hu, oneHot_length hk,
      oneHot_length (by omega : k - 1 < es.length + 1), Nat.zero_sub,
      oneHot_length (Nat.zero_lt_succ es.length), List.length_replicate, List.length_append,
      List.drop_zero]
    have huNext : (if u + 1 < n then oneHot n (u + 1) else List.replicate n false).length = n := by
      split_ifs with hu'
      · exact oneHot_length hu'
      · exact List.length_replicate
    rw [huNext]
    omega

private def blkBits : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), List.replicate 125 false)) (fun _ => List.replicate 1200 false) ()

private theorem blkBits_length (x : List Bool) :
    (blkBits x).length = 125 * x.length + 1200 := by
  induction x with
  | nil =>
    change (List.replicate 1200 false).length = 125 * 0 + 1200
    rw [List.length_replicate]
  | cons _ x ih =>
    change (List.replicate 125 false ++ blkBits x).length = _
    simp only [List.length_append, List.length_replicate, List.length_cons, ih]
    omega

private def fuelBits (x : List Bool) : List Bool :=
  repRaw (delimit (repRaw (delimit x ++ x)) ++ delimit (blkBits x))

private theorem polyFuelBits : IsPolyTime fuelBits := by
  have hsq : IsPolyTime fun x => repRaw (delimit x ++ x) :=
    (polyPack ⟨Turing.idComputableInPolyTime _⟩ ⟨Turing.idComputableInPolyTime _⟩).comp
      isPolyTime_repRaw
  have hblk : IsPolyTime blkBits := polyScan _ _ _
  exact (polyPack hsq (hblk.comp polyDelimit)).comp isPolyTime_repRaw

private def runLoop (x : List Bool) : List Bool :=
  let s := delimit (fuelBits x) ++ initState x
  afterFrame ((boundedStep stepState)^[3 * s.length + 1] s)

private theorem polyRunLoop : IsPolyTime runLoop :=
  (polyPack polyFuelBits polyInitState).comp ((polyBoundedIter polyStepState).comp polyAfterFrame)

private theorem polyExpandJobs (cBits : List Bool) : IsPolyTime (expandJobs cBits) :=
  polyScan (expandStep cBits) (fun _ => []) 0

private def reduceFromColOut (st : List Bool) : List Bool :=
  delimit (fld 8 st ++ tailFld 9 st) ++
    sumBits (expandJobs [true, true] (fld 8 st) ++ expandJobs [false, true] (tailFld 9 st))

private theorem isPolyTime_reduceFromColOut : IsPolyTime reduceFromColOut := by
  have hj3 := polyFld 8
  have hj1 := polyTailFld 9
  have he3 : IsPolyTime fun st => expandJobs [true, true] (fld 8 st) :=
    hj3.comp (polyExpandJobs [true, true])
  have he2 : IsPolyTime fun st => expandJobs [false, true] (tailFld 9 st) :=
    hj1.comp (polyExpandJobs [false, true])
  have hsum : IsPolyTime fun st =>
      sumBits (expandJobs [true, true] (fld 8 st) ++ expandJobs [false, true] (tailFld 9 st)) :=
    (polyAppend he3 he2).comp isPolyTime_sumBits
  exact polyPack (polyAppend hj3 hj1) hsum

private def reduceFromCol (x : List Bool) : List Bool :=
  reduceFromColOut (runLoop x)

private theorem isPolyTime_reduceFromCol : IsPolyTime reduceFromCol :=
  polyRunLoop.comp isPolyTime_reduceFromColOut

private theorem reduceFromCol_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    reduceFromCol (Cslib.Complexity.Karp.encodeE n es) = bitEncode (graphInst n es) := by
  let x := Cslib.Complexity.Karp.encodeE n es
  let T := n * (es.length + 1)
  have hlenX : n + 2 * es.length + 1 ≤ x.length := encodeE_length_ge n es
  have hsq : repRaw (delimit x ++ x) = (List.replicate x.length x).flatten := by
    simp [repRaw, undelimit_delimit]
  have hsqLen : (repRaw (delimit x ++ x)).length = x.length * x.length := by
    rw [hsq, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hfuel :
      fuelBits x = (List.replicate (x.length * x.length) (delimit (blkBits x))).flatten := by
    unfold fuelBits
    rw [repRaw, undelimit_delimit]
    dsimp only
    rw [hsqLen]
  have hTle : T ≤ x.length * x.length := by
    have h1 : n ≤ x.length := by omega
    have h2 : es.length + 1 ≤ x.length := by omega
    exact Nat.mul_le_mul h1 h2
  have hfuelSplit : fuelBits x =
      (List.replicate T (delimit (blkBits x))).flatten ++
      (List.replicate (x.length * x.length - T) (delimit (blkBits x))).flatten := by
    rw [hfuel, ← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hTle]
  have hgrow : ∀ i < T,
      (stepState (stepState^[i] (stAt n es 0 0 [] []))).length ≤
        (stepState^[i] (stAt n es 0 0 [] [])).length + 4 * (blkBits x).length + 2 := by
    intro i hi
    have hq : i / (es.length + 1) < n := Nat.div_lt_of_lt_mul (by simpa [T, Nat.mul_comm] using hi)
    have hr : i % (es.length + 1) < es.length + 1 := Nat.mod_lt i (Nat.zero_lt_succ _)
    have hdecomp : i = (i / (es.length + 1)) * (es.length + 1) + i % (es.length + 1) := by
      have := Nat.div_add_mod i (es.length + 1); linarith
    rw [hdecomp, Nat.add_comm, Function.iterate_add_apply,
      stepState_outer (i / (es.length + 1)) (by omega) [] [],
      stepState_inner hq (i % (es.length + 1)) (by omega)]
    simp only [hr, ↓reduceIte, blkBits_length]
    exact stepState_growth hq hr _ _
  have hiterT : stepState^[T] (stAt n es 0 0 [] []) =
      stAt n es n 0 ((graphBlocks3 n es).flatMap Block3.bits)
        ((graphBlocks1 n es).flatMap Block1.bits) := by
    simpa [T, graphBlocks3, graphBlocks1] using stepState_outer (n := n) (es := es) n le_rfl [] []
  let s := delimit (fuelBits x) ++ initState x
  have hTleS : T ≤ 3 * s.length + 1 := by
    have hfl : x.length * x.length ≤ (fuelBits x).length := by
      rw [hfuel, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      have hpos : 1 ≤ (delimit (blkBits x)).length := by simp [length_delimit]
      exact Nat.le_mul_of_pos_right _ hpos
    have : (fuelBits x).length ≤ s.length := by
      simp only [s, List.length_append, length_delimit]; omega
    omega
  have hrun : runLoop x = stAt n es n 0 ((graphBlocks3 n es).flatMap Block3.bits)
      ((graphBlocks1 n es).flatMap Block1.bits) := by
    unfold runLoop
    change afterFrame ((boundedStep stepState)^[3 * s.length + 1] s) = _
    rw [show 3 * s.length + 1 = (3 * s.length + 1 - T) + T by omega,
      Function.iterate_add_apply]
    have hs : s = delimit ((List.replicate T (delimit (blkBits x))).flatten ++
        (List.replicate (x.length * x.length - T) (delimit (blkBits x))).flatten) ++
        stAt n es 0 0 [] [] := by
      dsimp only [s]
      rw [hfuelSplit]
      congr 1
      exact initState_encodeE n es
    rw [hs, boundedStep_iterate T _ _ hgrow, hiterT]
    exact boundedStep_fix (stepState_done _ _) _ _
  have hf := fld_packSt (if n < n then oneHot n n else List.replicate n false)
    (List.replicate n true) (oneHot (es.length + 1) 0) (oneHot (es.length + 1) (0 - 1))
    (encodeEdgesFramed (es.drop 0)) (encodeEdgesFramed es)
    (List.replicate n false) (oneHot (es.length + 1) 0)
    ((graphBlocks3 n es).flatMap Block3.bits) ((graphBlocks1 n es).flatMap Block1.bits)
  have hj3 : fld 8 (runLoop x) = bitEncode ((graphBlocks3 n es).flatMap Block3.jobs) := by
    rw [hrun]; dsimp only [stAt]; rw [hf.2.2.2.2.2.2.2.2.1]
    exact flatMap_block3Bits_eq_bitEncode _ fun b hb j => (graphBlocks3_targets hb j).2.2.1
  have hj1 : tailFld 9 (runLoop x) = bitEncode ((graphBlocks1 n es).map Block1.job) := by
    rw [hrun]; dsimp only [stAt]; rw [hf.2.2.2.2.2.2.2.2.2]
    exact flatMap_block1Bits_eq_bitEncode _ fun b hb => (graphBlocks1_targets hb).2.2.1
  unfold reduceFromCol reduceFromColOut
  rw [hj3, hj1]
  have h3 : [true, true] = encodeNat 3 := rfl
  have h2 : [false, true] = encodeNat 2 := rfl
  rw [h3, h2, sumBits_targetK]
  have happ : bitEncode ((graphBlocks3 n es).flatMap Block3.jobs) ++
      bitEncode ((graphBlocks1 n es).map Block1.job) =
      bitEncode (allJobs (graphBlocks3 n es) (graphBlocks1 n es)) := by
    change ((((graphBlocks3 n es).flatMap Block3.jobs).map bitEncode).map delimit).flatten ++
      ((((graphBlocks1 n es).map Block1.job).map bitEncode).map delimit).flatten = _
    rw [← List.flatten_append, ← List.map_append, ← List.map_append]
    rfl
  rw [happ]
  rfl

private theorem reduceFromCol_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    Cslib.Complexity.Karp.col3Dec (Cslib.Complexity.Karp.encodeE n es) =
      unitFlowShopTransportationDelaysReleaseTimesDec
        (reduceFromCol (Cslib.Complexity.Karp.encodeE n es)) := by
  classical
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, Cslib.Complexity.Karp.col3Dec_encodeE_eq_true, reduceFromCol_encodeE]
  simp only [and_iff_right hr, unitFlowShopTransportationDelaysReleaseTimesDec, bitDecode_bitEncode,
    decide_eq_true_eq, WellFormed, true_and,
    Cslib.Complexity.Karp.colorable_iff_exists_colProper hb]
  exact ⟨fun ⟨c, hc⟩ => feasible_of_colProper hc, colProper_of_feasible hr⟩

/-- **SAT reduces to FLOW SHOP WITH TRANSPORTATION DELAYS `F2|p_ij=1;t_i;r_i|∑ C_i`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker, Cheng, Knust and Shakhlevich (2004); Brucker and
Knust, scheduling classification, class `f_tra`. -/
public theorem satDec_polyManyOneRed_unitFlowShopTransportationDelaysReleaseTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitFlowShopTransportationDelaysReleaseTimesDec := by
  refine ⟨reduceFromCol ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp isPolyTime_reduceFromCol, ?_⟩
  intro x
  apply (Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, Cslib.Complexity.Karp.reduceCol, hd,
      Cslib.Complexity.Karp.toCol]
    apply reduceFromCol_correct
    intro e he
    exact (Cslib.Complexity.Karp.colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  | none =>
    simp only [Function.comp_apply, Cslib.Complexity.Karp.reduceCol, hd,
      Cslib.Complexity.Karp.noCol]
    apply reduceFromCol_correct
    decide

/-! ### Direct tests of the concrete reduction -/

-- The threshold `targetK` equals `∑_j (r_j + t_j + 2) + 3 * (# three-job blocks)`.
private theorem targetK_eq_job_sum (bs3 : List Block3) (bs1 : List Block1) :
    targetK bs3 bs1 =
      ((allJobs bs3 bs1).map fun p => p.1 + p.2 + 2).sum + 3 * bs3.length := by
  unfold targetK allJobs
  rw [List.map_append, List.sum_append]
  suffices h :
      ((bs3.flatMap Block3.jobs).map fun p => p.1 + p.2 + 3).sum =
        ((bs3.flatMap Block3.jobs).map fun p => p.1 + p.2 + 2).sum + 3 * bs3.length by
    omega
  induction bs3 with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, Block3.jobs,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons]
    omega

private theorem length_graphBlocks3 (n : ℕ) (es : List (ℕ × ℕ)) :
    (graphBlocks3 n es).length = n * (7 + 6 * es.length) := by
  have hinner : ∀ u, ((List.range (es.length + 1)).flatMap fun k =>
      stepBlocks3 n es u k).length = 7 + 6 * es.length := by
    intro u
    rw [List.range_succ_eq_map, List.flatMap_cons, List.length_append, List.flatMap_map,
      List.length_flatMap]
    have h0 : (stepBlocks3 n es u 0).length = 7 := by
      unfold stepBlocks3 stepBlocks3Raw; rfl
    have hsucc : ∀ k, (stepBlocks3 n es u (k + 1)).length = 6 := fun k => by
      unfold stepBlocks3 stepBlocks3Raw; rfl
    simp only [h0, hsucc, List.map_const', List.sum_replicate,
      List.length_range, smul_eq_mul, Nat.mul_comm]
  rw [graphBlocks3, List.length_flatMap]
  simp only [hinner, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]

private theorem length_graphBlocks1 (n : ℕ) (es : List (ℕ × ℕ)) :
    (graphBlocks1 n es).length = 18 * n * (es.length + 1) := by
  have hstep : ∀ u k, (stepBlocks1 n es u k).length = 18 := fun u k => by
    unfold stepBlocks1 stepBlocks1Raw spBlockersR; rfl
  rw [graphBlocks1, List.length_flatMap]
  have hinner : ∀ u, ((List.range (es.length + 1)).flatMap fun k =>
      stepBlocks1 n es u k).length = 18 * (es.length + 1) := by
    intro u
    rw [List.length_flatMap]
    simp only [hstep, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    omega
  simp only [hinner, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  ring

private theorem take_three_graphInst {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ)) :
    (graphInst n es).1.take 3 =
      (vcBlock (oneHot n 0) (oneHot (es.length + 1) 0) (oneHot (es.length + 1) 0)).jobs := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [graphInst, allJobs, graphBlocks3, List.range_succ_eq_map, List.flatMap_cons,
    List.append_assoc, stepBlocks3, stepBlocks3Raw, decide_true, ↓reduceIte, List.cons_append,
    Block3.jobs]
  rfl

-- Edge case: the empty graph `(0, [])` emits the empty job list and bound `0`, and `stepState`
-- reaches its fixed point immediately on `initState (encodeE 0 [])`.
example :
    graphInst 0 [] = ([], 0) ∧
      stepState (initState (Cslib.Complexity.Karp.encodeE 0 [])) =
        initState (Cslib.Complexity.Karp.encodeE 0 []) ∧
      reduceFromCol (Cslib.Complexity.Karp.encodeE 0 []) =
        bitEncode (([], 0) : UnitFlowShopTransportationDelaysReleaseTimesInstance) ∧
      bitDecode (α := UnitFlowShopTransportationDelaysReleaseTimesInstance)
        (reduceFromCol (Cslib.Complexity.Karp.encodeE 0 [])) = some ([], 0) ∧
      unitFlowShopTransportationDelaysReleaseTimesDec
        (reduceFromCol (Cslib.Complexity.Karp.encodeE 0 [])) = true := by
  have hstep : stepState (initState (Cslib.Complexity.Karp.encodeE 0 [])) =
      initState (Cslib.Complexity.Karp.encodeE 0 []) := by
    rw [initState_encodeE]
    exact stepState_done [] []
  refine ⟨rfl, hstep, by rw [reduceFromCol_encodeE]; rfl,
    by rw [reduceFromCol_encodeE, bitDecode_bitEncode]; rfl, ?_⟩
  rw [← reduceFromCol_correct 0 [] (by decide)]
  classical
  rw [Cslib.Complexity.Karp.col3Dec_encodeE_eq_true]
  exact ⟨by decide, fun _ => 0, by decide⟩

-- Small edgeless graph `(1, [])`: 7 three-job blocks, 18 one-job blocks, 39 jobs, exact bound
-- `9424728`, concrete head and tail job pairs, and exact job-indexed threshold identity.
example :
    bitDecode (α := UnitFlowShopTransportationDelaysReleaseTimesInstance)
        (reduceFromCol (Cslib.Complexity.Karp.encodeE 1 [])) = some (graphInst 1 []) ∧
      (graphBlocks3 1 []).length = 7 ∧
      (graphBlocks1 1 []).length = 18 ∧
      (graphInst 1 []).1.length = 39 ∧
      (graphInst 1 []).1.take 3 = [(1048, 230369), (1048, 238561), (1048, 246753)] ∧
      (graphInst 1 []).1.drop 36 = [(1752, 247075), (1784, 248064), (1816, 251105)] ∧
      (graphInst 1 []).2 = 9424728 ∧
      (graphInst 1 []).2 =
        ((graphInst 1 []).1.map fun p => p.1 + p.2 + 2).sum + 3 * 7 := by
  have hb3 : (graphBlocks3 1 []).length = 7 := by rw [length_graphBlocks3]; decide
  have hb1 : (graphBlocks1 1 []).length = 18 := by rw [length_graphBlocks1]; decide
  have htake : (graphInst 1 []).1.take 3 =
      [(1048, 230369), (1048, 238561), (1048, 246753)] := by
    rw [take_three_graphInst (by decide)]
    decide
  refine ⟨by rw [reduceFromCol_encodeE, bitDecode_bitEncode], hb3, hb1,
    by rw [graphInst, length_allJobs, hb3, hb1], htake, by decide, by decide,
    by rw [graphInst, targetK_eq_job_sum, hb3]⟩

-- Small graph with an edge `K_2 = (2, [(0, 1)])`: exercises both `isLeft` and `isRight` edge
-- gadgets, emitting 26 three-job blocks, 72 one-job blocks, 150 jobs, concrete head and potentially
-- colliding edge-gadget jobs `(4264, 2637650)` and `(4656, 2637256)` (both require `M₂` slot
-- `2641915` if both endpoints choose color `0`, i.e. first offsets `0` and `2`), and the exact
-- job-indexed bound `∑_j (r_j + t_j + 2) + 3 * 26`.
example :
    bitDecode (α := UnitFlowShopTransportationDelaysReleaseTimesInstance)
        (reduceFromCol (Cslib.Complexity.Karp.encodeE 2 [(0, 1)])) =
        some (graphInst 2 [(0, 1)]) ∧
      (graphBlocks3 2 [(0, 1)]).length = 26 ∧
      (graphBlocks1 2 [(0, 1)]).length = 72 ∧
      (graphInst 2 [(0, 1)]).1.length = 150 ∧
      (graphInst 2 [(0, 1)]).1.take 3 = [(4136, 2756561), (4136, 2789329), (4136, 2822097)] ∧
      (sp1Block (oneHot 2 0) (oneHot 2 0) (oneHot 2 0) (oneHot 2 0) (List.replicate 2 false)
        true true 0).t2.val (mkBlockId (oneHot 2 0) (oneHot 2 0) 1) = (4264, 2637650) ∧
      (sp2Block (oneHot 2 1) (oneHot 2 0) (List.replicate 2 false) true 0).t2.val
        (mkBlockId (oneHot 2 1) (oneHot 2 0) 4) = (4656, 2637256) ∧
      (graphInst 2 [(0, 1)]).2 =
        ((graphInst 2 [(0, 1)]).1.map fun p => p.1 + p.2 + 2).sum + 3 * 26 ∧
      unitFlowShopTransportationDelaysReleaseTimesDec
        (reduceFromCol (Cslib.Complexity.Karp.encodeE 2 [(0, 1)])) = true := by
  have hb3 : (graphBlocks3 2 [(0, 1)]).length = 26 := by rw [length_graphBlocks3]; decide
  have hb1 : (graphBlocks1 2 [(0, 1)]).length = 72 := by rw [length_graphBlocks1]; decide
  have htake : (graphInst 2 [(0, 1)]).1.take 3 =
      [(4136, 2756561), (4136, 2789329), (4136, 2822097)] := by
    rw [take_three_graphInst (by decide)]
    decide
  refine ⟨by rw [reduceFromCol_encodeE, bitDecode_bitEncode], hb3, hb1,
    by rw [graphInst, length_allJobs, hb3, hb1], htake, by decide, by decide,
    by rw [graphInst, targetK_eq_job_sum, hb3], ?_⟩
  rw [← reduceFromCol_correct 2 [(0, 1)] (by decide)]
  classical
  rw [Cslib.Complexity.Karp.col3Dec_encodeE_eq_true]
  refine ⟨by decide, fun v => if v.val = 0 then 0 else 1, ?_⟩
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all [Cslib.Complexity.Karp.edgeGraph]

-- Malformed-SAT fallback: undecodable inputs `[]` and `[true]` route through `noCol` (`K_4`),
-- emitting 172 three-job blocks, 504 one-job blocks, 1020 jobs, concrete head jobs, and the exact
-- job-indexed threshold `∑_j (r_j + t_j + 2) + 3 * 172`, which is rejected by the target problem.
example :
    let k4Edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    Cslib.CookLevin.decodeCNF [] = none ∧
      Cslib.CookLevin.decodeCNF [true] = none ∧
      bitDecode (α := UnitFlowShopTransportationDelaysReleaseTimesInstance)
        (reduceFromCol (Cslib.Complexity.Karp.reduceCol [])) =
        some (graphInst 4 k4Edges) ∧
      bitDecode (α := UnitFlowShopTransportationDelaysReleaseTimesInstance)
        (reduceFromCol (Cslib.Complexity.Karp.reduceCol [true])) =
        some (graphInst 4 k4Edges) ∧
      (graphBlocks3 4 k4Edges).length = 172 ∧
      (graphBlocks1 4 k4Edges).length = 504 ∧
      (graphInst 4 k4Edges).1.length = 1020 ∧
      (graphInst 4 k4Edges).1.take 3 =
        [(524424, 34645475185), (524424, 34649669489), (524424, 34653863793)] ∧
      (graphInst 4 k4Edges).2 =
        ((graphInst 4 k4Edges).1.map fun p => p.1 + p.2 + 2).sum + 3 * 172 ∧
      unitFlowShopTransportationDelaysReleaseTimesDec
        (reduceFromCol (Cslib.Complexity.Karp.reduceCol [])) = false := by
  dsimp only
  have hd0 : Cslib.CookLevin.decodeCNF [] = none := rfl
  have hd1 : Cslib.CookLevin.decodeCNF [true] = none := rfl
  have hcol0 : Cslib.Complexity.Karp.reduceCol [] =
      Cslib.Complexity.Karp.encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := rfl
  have hcol1 : Cslib.Complexity.Karp.reduceCol [true] =
      Cslib.Complexity.Karp.encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := rfl
  have hr0 : reduceFromCol (Cslib.Complexity.Karp.reduceCol []) =
      bitEncode (graphInst 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) :=
    (congrArg reduceFromCol hcol0).trans
      (reduceFromCol_encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
  have hr1 : reduceFromCol (Cslib.Complexity.Karp.reduceCol [true]) =
      bitEncode (graphInst 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) :=
    (congrArg reduceFromCol hcol1).trans
      (reduceFromCol_encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
  have hb3 : (graphBlocks3 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]).length = 172 := by
    rw [length_graphBlocks3]; decide
  have hb1 : (graphBlocks1 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]).length = 504 := by
    rw [length_graphBlocks1]; decide
  have htake : (graphInst 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]).1.take 3 =
      [(524424, 34645475185), (524424, 34649669489), (524424, 34653863793)] := by
    rw [take_three_graphInst (by decide)]
    decide
  have hlen : (graphInst 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]).1.length = 1020 := by
    dsimp only [graphInst]
    rw [length_allJobs, hb3, hb1]
  have hbound : (graphInst 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]).2 =
      ((graphInst 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]).1.map
        fun p => p.1 + p.2 + 2).sum + 3 * 172 := by
    dsimp only [graphInst]
    rw [targetK_eq_job_sum, hb3]
  refine ⟨hd0, hd1,
    (congrArg (bitDecode (α := UnitFlowShopTransportationDelaysReleaseTimesInstance)) hr0).trans
      (bitDecode_bitEncode _),
    (congrArg (bitDecode (α := UnitFlowShopTransportationDelaysReleaseTimesInstance)) hr1).trans
      (bitDecode_bitEncode _),
    hb3, hb1, hlen, htake, hbound, ?_⟩
  have hdecEq : unitFlowShopTransportationDelaysReleaseTimesDec
      (reduceFromCol (Cslib.Complexity.Karp.reduceCol [])) =
      Cslib.Complexity.Karp.col3Dec
        (Cslib.Complexity.Karp.encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) :=
    (congrArg (fun s => unitFlowShopTransportationDelaysReleaseTimesDec (reduceFromCol s))
      hcol0).trans
      (reduceFromCol_correct 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] (by decide)).symm
  rw [hdecEq]
  classical
  rw [Bool.eq_false_iff, ne_eq, Cslib.Complexity.Karp.col3Dec_encodeE_eq_true]
  rintro ⟨-, c, hc⟩
  have h01 : c ⟨0, by decide⟩ ≠ c ⟨1, by decide⟩ :=
    hc (by simp [Cslib.Complexity.Karp.edgeGraph])
  have h02 : c ⟨0, by decide⟩ ≠ c ⟨2, by decide⟩ :=
    hc (by simp [Cslib.Complexity.Karp.edgeGraph])
  have h03 : c ⟨0, by decide⟩ ≠ c ⟨3, by decide⟩ :=
    hc (by simp [Cslib.Complexity.Karp.edgeGraph])
  have h12 : c ⟨1, by decide⟩ ≠ c ⟨2, by decide⟩ :=
    hc (by simp [Cslib.Complexity.Karp.edgeGraph])
  have h13 : c ⟨1, by decide⟩ ≠ c ⟨3, by decide⟩ :=
    hc (by simp [Cslib.Complexity.Karp.edgeGraph])
  have h23 : c ⟨2, by decide⟩ ≠ c ⟨3, by decide⟩ :=
    hc (by simp [Cslib.Complexity.Karp.edgeGraph])
  have c0 := (c ⟨0, by decide⟩).isLt
  have c1 := (c ⟨1, by decide⟩).isLt
  have c2 := (c ⟨2, by decide⟩).isLt
  have c3 := (c ⟨3, by decide⟩).isLt
  omega

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes
