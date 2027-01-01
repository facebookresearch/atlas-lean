/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardinessDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.MultipleKnapsackHardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to sequencing to minimize weighted tardiness

Use the two reductions between SUBSET-SUM and PARTITION to obtain positive items of total
length `2t` and target `t`, dropping zero entries. Each item has weight equal to its length
and deadline one. Insert a separator of length `L`, weight `2L` and deadline `L + t`.
Each unit of work after the separator costs at least `L`, and the separator costs `2L` per
unit of delay beyond start time `t`. With `L = 2^(2 * t.size + 3)`, the budget `L * t + L / 2`
leaves room for the item completion costs of a perfect split, but not a one-unit imbalance.

The bit-string map uses the MULTIPLE KNAPSACK emitter to duplicate each item, then scans
inside the frames to add deadlines. The large constants require only binary shifts and
concatenations. The initial SUBSET-SUM to PARTITION map handles malformed input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness

open Finset

/-! ### Schedules and the work before a separator -/

public theorem work_le_start {n : ℕ} {l σ : Fin n → ℕ} (h : IsOneProcessorSchedule l σ)
    (S : Finset (Fin n)) (z : Fin n) (hs : ∀ j ∈ S, σ j < σ z) :
    ∑ j ∈ S, l j ≤ σ z := by
  induction S using Finset.strongInductionOn generalizing z with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simp
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image σ hn
    rw [← sum_erase_add _ _ ha]
    refine (Nat.add_le_add_right (ih (S.erase a) (erase_ssubset ha) a ?_) _).trans
      (h.2 z a (hs a ha))
    intro j hj
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    exact lt_of_le_of_ne (hmax j hj) (h.1.ne hne)

-- Schedule jobs back to back in order of rank.
@[expose] public def packed {n : ℕ} (l r : Fin n → ℕ) (j : Fin n) : ℕ :=
  ∑ k with r k < r j, l k

public theorem packed_finish {n : ℕ} (l r : Fin n → ℕ) (j : Fin n) (S : Finset (Fin n))
    (hj : j ∈ S) (hs : ∀ k, r k < r j → k ∈ S) :
    packed l r j + l j ≤ ∑ k ∈ S, l k := by
  rw [← sum_erase_add _ _ hj]
  apply Nat.add_le_add_right
  apply sum_le_sum_of_subset
  intro k hk
  have h := (mem_filter.mp hk).2
  exact mem_erase.mpr ⟨fun e => (ne_of_lt h) (congrArg r e), hs k h⟩

public theorem packed_schedule {n : ℕ} {l r : Fin n → ℕ} (hl : ∀ j, 0 < l j)
    (hr : Function.Injective r) : IsOneProcessorSchedule l (packed l r) := by
  have h {a b : Fin n} (hab : r a < r b) : packed l r a + l a ≤ packed l r b :=
    packed_finish l r a _ (mem_filter.mpr ⟨mem_univ _, hab⟩)
      fun k hk => mem_filter.mpr ⟨mem_univ _, hk.trans hab⟩
  have hlt {a b : Fin n} (hab : r a < r b) : packed l r a < packed l r b :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (hl a)) (h hab)
  constructor
  · intro a b he
    rcases lt_trichotomy (r a) (r b) with hab | hab | hab
    · exact ((hlt hab).ne he).elim
    · exact hr hab
    · exact ((hlt hab).ne he.symm).elim
  · intro b a hab
    apply h
    rcases lt_trichotomy (r a) (r b) with e | e | e
    · exact e
    · exact (hab.ne (congrArg _ (hr e))).elim
    · exact (hab.asymm (hlt e)).elim

private abbrev Instance := SequencingToMinimizeWeightedTardinessInstance

private def charge (i : Instance) (σ : Task i → ℕ) (j : Task i) : ℕ :=
  (σ j + taskLength i j - deadline i j) * weight i j

private theorem feasible_iff (i : Instance) : SequencingToMinimizeWeightedTardinessFeasible i ↔
    ∃ σ, IsOneProcessorSchedule (taskLength i) σ ∧ ∑ j, charge i σ j ≤ i.2 := by
  unfold SequencingToMinimizeWeightedTardinessFeasible
  refine exists_congr fun σ => and_congr_right fun _ => ?_
  rw [sum_filter_of_ne (by
    intro j _ h
    exact lt_of_not_ge fun e => h (by rw [Nat.sub_eq_zero_of_le e, zero_mul]))]
  rfl

private theorem split_iff (i : Instance) (z : Task i) (t L R : ℕ)
    (hl : ∀ j, 0 < taskLength i j) (hz : taskLength i z = L)
    (hw : weight i z = 2 * L) (hd : deadline i z = L + t)
    (ho : ∀ j ≠ z, weight i j = taskLength i j ∧ deadline i j = 1)
    (hsum : ∑ j ∈ univ.erase z, taskLength i j = 2 * t)
    (hk : i.2 = L * t + R) (hsmall : 2 * t * (2 * t) ≤ R) (hgap : R < L) :
    SequencingToMinimizeWeightedTardinessFeasible i ↔
      ∃ S : Finset (Task i), z ∉ S ∧ ∑ j ∈ S, taskLength i j = t := by
  let A := univ.erase z
  let l := taskLength i
  have hA : ∑ j ∈ A, l j = 2 * t := hsum
  rw [feasible_iff, hk]
  constructor
  · rintro ⟨σ, hσ, hc⟩
    let S := A.filter fun j => σ j < σ z
    have hS : S ⊆ A := filter_subset _ _
    refine ⟨S, fun h => notMem_erase _ _ (hS h), ?_⟩
    have hb : ∑ j ∈ S, l j ≤ σ z := work_le_start hσ S z fun _ h => (mem_filter.mp h).2
    have hlate : (∑ j ∈ A \ S, l j) * L ≤ ∑ j ∈ A, charge i σ j := by
      rw [sum_mul]
      refine le_trans ?_ (sum_le_sum_of_subset (sdiff_subset : A \ S ⊆ A))
      apply sum_le_sum
      intro j hj
      obtain ⟨ha, hns⟩ := mem_sdiff.mp hj
      have hn := (mem_erase.mp ha).1
      have hlt : σ z < σ j := lt_of_le_of_ne
        (le_of_not_gt fun h => hns (mem_filter.mpr ⟨ha, h⟩)) (hσ.1.ne hn.symm)
      have hfinish := hσ.2 j z hlt
      rw [hz] at hfinish
      rw [charge, (ho j hn).1, (ho j hn).2, mul_comm (l j)]
      exact Nat.mul_le_mul_right _ (by have := hl j; omega)
    rw [← sum_erase_add _ _ (mem_univ z)] at hc
    have hsep : charge i σ z = (σ z - t) * (2 * L) := by
      rw [charge, hz, hw, hd, show σ z + L - (L + t) = σ z - t by omega]
    rw [hsep] at hc
    have ht := sum_sdiff (f := l) hS
    rw [hA] at ht
    change (∑ j ∈ A, charge i σ j) + _ ≤ _ at hc
    change ∑ j ∈ S, l j = t
    have hbound : (∑ j ∈ A \ S, l j) + 2 * (σ z - t) ≤ t := by
      by_contra! h
      have := Nat.mul_le_mul_right L h
      nlinarith
    change (∑ j ∈ A \ S, l j) + (∑ j ∈ S, l j) = 2 * t at ht
    omega
  · rintro ⟨S, hn, he⟩
    change l z = L at hz
    change ∑ j ∈ S, l j = t at he
    have hS : S ⊆ A := fun j hj => mem_erase.mpr ⟨by rintro rfl; contradiction, mem_univ _⟩
    let n := i.1.length
    let r : Task i → ℕ := fun j => if j ∈ S then j.val else if j = z then n else n + 1 + j.val
    have hr : Function.Injective r := by
      intro a b hab
      have ha : a.val < n := a.isLt
      have hb : b.val < n := b.isLt
      apply Fin.ext
      unfold r at hab
      split_ifs at hab <;> first | omega | grind
    let σ := packed l r
    have start : σ z = t := by
      have hset : univ.filter (fun j => r j < r z) = S := by
        ext j
        have hj : j.val < n := j.isLt
        by_cases h : j ∈ S
        · simp [r, hn, h, hj]
        · simp [r, hn, h]
          split <;> omega
      change ∑ j with r j < r z, l j = t
      rw [hset, he]
    refine ⟨σ, packed_schedule hl hr, ?_⟩
    have cz : charge i σ z = 0 := by
      change (σ z + l z - deadline i z) * weight i z = 0
      simp [start, hz, hd, add_comm]
    rw [← sum_erase_add _ _ (mem_univ z), cz, add_zero, ← sum_sdiff hS]
    have bound (U : Finset (Task i)) (hu : U ⊆ A) (m : ℕ)
        (hm : ∀ j ∈ U, σ j + l j ≤ m) :
        ∑ j ∈ U, charge i σ j ≤ m * ∑ j ∈ U, l j := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      rw [charge, (ho j (mem_erase.mp (hu hj)).1).1]
      exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (hm j hj))
    have early := bound S hS t (by
      intro j hj
      rw [← he]
      apply packed_finish l r j S hj
      intro k h
      have hj' : j.val < n := j.isLt
      simp only [r, ite_eq_left hj] at h
      split_ifs at h <;> first | assumption | omega)
    have late := bound (A \ S) sdiff_subset (2 * t + L) (by
      intro j _
      have h := packed_finish l r j univ (mem_univ _) (fun _ _ => mem_univ _)
      rw [← sum_erase_add _ _ (mem_univ z), hA, hz] at h
      exact h)
    have hrest : ∑ j ∈ A \ S, l j = t := by
      have h := sum_sdiff (f := l) hS
      rw [hA, he] at h
      omega
    rw [hrest] at late
    rw [he] at early
    change (∑ j ∈ A \ S, charge i σ j) + (∑ j ∈ S, charge i σ j) ≤ _
    nlinarith

/-! ### From a balanced SUBSET-SUM instance to a list of jobs -/

private def slack (t : ℕ) := 2 ^ (t.size + t.size + 2)

private def span (t : ℕ) := 2 * slack t

private def item (a : ℕ) : ℕ × ℕ × ℕ := (a, a, 1)

private def jobs (as : List ℕ) (t : ℕ) : Instance :=
  ((span t, 2 * span t, span t + t) :: as.map item, span t * t + slack t)

private theorem jobs_correct (as : List ℕ) (t : ℕ) (hp : ∀ a ∈ as, 0 < a)
    (hs : as.sum = 2 * t) :
    sequencingToMinimizeWeightedTardinessDec (BitstringEncoding.bitEncode (jobs as t)) = true ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum = t := by
  let i := jobs as t
  let z : Task i := ⟨0, by simp [i, jobs]⟩
  have hR : 0 < slack t := Nat.two_pow_pos _
  have hL : 0 < span t := by unfold span; omega
  have hwf : WellFormed i := by
    refine ⟨?_, Nat.add_pos_right _ hR⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hL, by change 0 < 2 * span t; omega, Nat.add_pos_left hL _⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact ⟨hp a ha, hp a ha, Nat.zero_lt_one⟩
  let indices := (List.finRange i.1.length).filter (· ≠ z)
  have hmap : indices.map (taskLength i) = as := by
    change indices.map (Prod.fst ∘ i.1.get) = as
    rw [← List.map_map, List.map_get_filter_ne_finRange]
    change (as.map item).map Prod.fst = as
    simp [Function.comp_def, item]
  have hsum : ∑ j ∈ univ.erase z, taskLength i j = 2 * t := by
    have hi : indices.toFinset = univ.erase z := by ext; simp [indices]
    rw [← hi, List.sum_toFinset _ ((List.nodup_finRange _).filter _), hmap, hs]
  have ho (j : Task i) (hj : j ≠ z) : weight i j = taskLength i j ∧ deadline i j = 1 := by
    have hmem : i.1.get j ∈ indices.map i.1.get := List.mem_map.mpr ⟨j, by simp [indices, hj], rfl⟩
    rw [List.map_get_filter_ne_finRange] at hmem
    change i.1.get j ∈ as.map item at hmem
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
    rw [weight, taskLength, deadline, ← ha]
    exact ⟨rfl, rfl⟩
  have hsmall : 2 * t * (2 * t) ≤ slack t := by
    have h := Nat.lt_size_self t
    rw [slack, pow_add, pow_add]
    nlinarith
  have hsub := List.exists_sublist_map_sum_eq_iff indices ((List.nodup_finRange _).filter _)
    (taskLength i) t
  rw [hmap] at hsub
  change sequencingToMinimizeWeightedTardinessDec (BitstringEncoding.bitEncode i) = true ↔ _
  simp only [sequencingToMinimizeWeightedTardinessDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, hwf, true_and]
  rw [split_iff i z t (span t) (slack t) (fun j => (hwf.1 _ (i.1.get_mem j)).1)
    rfl rfl rfl ho hsum rfl hsmall (by unfold span; omega), hsub]
  refine exists_congr fun S => and_congr_left fun _ => ?_
  simp only [indices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun h j hj e => h (e ▸ hj), fun h hj => h z hj rfl⟩

/-! ### Binary fields of the separator and the budget -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

private def pad (x : Bits) := List.replicate x.length false

private theorem pad_poly : IsPolyTime pad := by
  let step (_ : Unit) (_ : Bool) : Unit × Bits := ((), [false])
  have h : scan step (fun _ => []) () = pad := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => rw [scan, ih]; rfl
  rw [← h]
  exact polyScan _ _ _

private def halfBits (x : Bits) := pad x ++ pad x ++ [false, false, true]

private def separatorBits (x : Bits) :=
  delimit ([false] ++ halfBits x) ++
    (delimit ([false, false] ++ halfBits x) ++ (x ++ pad x ++ [false, false, false, true]))

private theorem halfBits_eq (t : ℕ) : halfBits (encodeNat t) = encodeNat (slack t) := by
  rw [slack, Emit3.encodeNat_two_pow, List.replicate_add, List.replicate_add, halfBits, pad,
    BinaryNatEncoding.length_encodeNat, List.append_assoc _ (List.replicate 2 false)]
  rfl

private theorem separatorBits_eq (t : ℕ) :
    separatorBits (encodeNat t) = bitEncode (span t, 2 * span t, span t + t) := by
  have h : 0 < slack t := Nat.two_pow_pos _
  have hL : 0 < span t := by unfold span; omega
  have hd : encodeNat (span t + t) = encodeNat t ++ (pad (encodeNat t) ++
      [false, false, false, true]) := by
    have he : pad (encodeNat t) ++ [false, false, false, true] = encodeNat (2 ^ (t.size + 3)) := by
      rw [Emit3.encodeNat_two_pow, List.replicate_add, List.append_assoc, pad,
        BinaryNatEncoding.length_encodeNat]
      rfl
    have hv : bitsVal (encodeNat t ++ (pad (encodeNat t) ++ [false, false, false, true])) =
        span t + t := by
      rw [he, EmitSS.bitsVal_append, bitsVal_encodeNat, bitsVal_encodeNat,
        BinaryNatEncoding.length_encodeNat, span, slack, pow_add, pow_add, pow_add]
      ring
    exact hv ▸ EmitSS.encodeNat_bitsVal _ (by simp [List.getLast?_append])
  change separatorBits (encodeNat t) = delimit (encodeNat (span t)) ++
    (delimit (encodeNat (2 * span t)) ++ encodeNat (span t + t))
  rw [hd, Emit3.encodeNat_bit0 _ hL, separatorBits, halfBits_eq, span,
    Emit3.encodeNat_bit0 _ h, List.append_assoc (encodeNat t)]
  rfl

private theorem budgetBits_eq (t : ℕ) :
    halfBits (encodeNat t) ++ encodeNat t = encodeNat (span t * t + slack t) := by
  rw [halfBits_eq]
  have hv : bitsVal (encodeNat (slack t) ++ encodeNat t) = span t * t + slack t := by
    rw [EmitSS.bitsVal_append, bitsVal_encodeNat, bitsVal_encodeNat, span, slack,
      Emit3.encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton,
      pow_succ]
    ring
  rw [← hv]
  symm
  apply EmitSS.encodeNat_bitsVal
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [TM2Recursive.encodeNat_zero, List.append_nil]
    exact EmitSS.encodeNat_getLast _
  rw [List.getLast?_append_of_ne_nil _ (mt Emit3.encodeNat_eq_nil.mp ht.ne')]
  exact EmitSS.encodeNat_getLast _

/-! ### Turning the pair `(a, a)` into `(a, a, 1)` inside each item frame -/

-- Copy the first field unchanged. Frame the suffix and append the deadline in the final output.
private def pairStep : Option Bool → Bool → Option Bool × Bits
  | some false, b => (if b then some true else none, [b])
  | some true, b => (some false, [b])
  | none, b => (none, [true, b])

private def addDeadlines := frameMap pairStep (fun _ => [false, true]) (some false)

private theorem pairStep_eq (p q : Bits) :
    scan pairStep (fun _ => [false, true]) (some false) (delimit p ++ q) =
      delimit p ++ (delimit q ++ [true]) := by
  have h : scan pairStep (fun _ => [false, true]) none q = delimit q ++ [true] := by
    induction q with
    | nil => rfl
    | cons b q ih => simp [scan, pairStep, delimit, ih]
  induction p with
  | nil => simp [delimit, scan, pairStep, h]
  | cons b p ih => simp [delimit, scan, pairStep, ih]

private theorem addDeadlines_eq (as : List ℕ) :
    addDeadlines (bitEncode (as.map fun a => (a, a))) = bitEncode (as.map item) := by
  change addDeadlines ((((as.map fun a => (a, a)).map bitEncode).map delimit).flatten) =
    (((as.map item).map bitEncode).map delimit).flatten
  rw [addDeadlines, frameMap_frames]
  simp only [List.map_map, Function.comp_def]
  congr 2
  funext a
  apply congrArg delimit
  rw [show bitEncode (a, a) = delimit (encodeNat a) ++ encodeNat a by rfl, pairStep_eq]
  have triple (u v w : ℕ) : bitEncode (u, v, w) =
      delimit (encodeNat u) ++ (delimit (encodeNat v) ++ encodeNat w) := rfl
  rw [item, triple, show encodeNat 1 = [true] by simpa using Emit3.encodeNat_two_pow 0]

private def itemsBits (x : Bits) :=
  addDeadlines (field true false (MultipleKnapsack.reduceFromSubsetSum x))

private theorem itemsBits_eq (as : List ℕ) (t : ℕ) :
    itemsBits (encodeSS as t) = bitEncode (as.map item) := by
  have h : SSVerify.decodeSS (encodeSS as t) = some (as, t) := SSVerify.decodeSS_eq_some.mpr rfl
  rw [itemsBits, MultipleKnapsack.reduceFromSubsetSum, h]
  change addDeadlines (field true false (delimit (bitEncode (as.map fun a => (a, a))) ++
    bitEncode ([t], t))) = _
  simp [field_delimit, addDeadlines_eq]

private def emitJobs (x : Bits) :=
  let p := field true false x
  delimit (delimit (separatorBits p) ++ itemsBits x) ++ (halfBits p ++ p)

private theorem emitJobs_poly : IsPolyTime emitJobs := by
  have hp := polyField true false
  have hz := hp.comp pad_poly
  have hh := (polyAppend (polyAppend hz hz) (polyConst [false, false, true]))
  have hsep : IsPolyTime (fun x => separatorBits (field true false x)) :=
    polyAppend ((polyAppend (polyConst [false]) hh).comp polyDelimit)
      (polyAppend ((polyAppend (polyConst [false, false]) hh).comp polyDelimit)
        (polyAppend (polyAppend hp hz) (polyConst [false, false, false, true])))
  have hi : IsPolyTime itemsBits :=
    (MultipleKnapsack.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp hp).comp
      (polyFrameMap pairStep (fun _ => [false, true]) (some false))
  exact polyAppend ((polyAppend (hsep.comp polyDelimit) hi).comp polyDelimit) (polyAppend hh hp)

private theorem emitJobs_eq (as : List ℕ) (t : ℕ) :
    emitJobs (encodeSS as t) = bitEncode (jobs as t) := by
  have ht : field true false (encodeSS as t) = encodeNat t := by simp [encodeSS, field_delimit]
  simp only [emitJobs, ht, itemsBits_eq, separatorBits_eq, budgetBits_eq]
  rfl

/-! ### Removing zero items and composing the reduction -/

private def positive (as : List ℕ) := as.filter fun a => decide (0 < a)

private theorem positive_sum (as : List ℕ) : (positive as).sum = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha <;> simp_all [positive]

private theorem positive_feasible (as : List ℕ) :
    Partition.PartitionFeasible (positive as) ↔ Partition.PartitionFeasible as := by
  unfold Partition.PartitionFeasible
  rw [positive_sum]
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs.trans List.filter_sublist, he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨positive s, hs.filter _, by rwa [positive_sum]⟩

private def trim := blocks [] (fun b => [true, b]) (fun q => if q.isSome then [false] else [])

private theorem trim_eq (as : List ℕ) : trim (bitEncode as) = bitEncode (positive as) := by
  induction as with
  | nil => exact blocks_nil _ _ _
  | cons a as ih =>
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, BinaryNatEncoding.bitEncode_nat,
      trim, blocks_frame, ← trim, ih]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [TM2Recursive.encodeNat_zero, positive]
    have hn : (encodeNat a).getLast?.isSome = true := by
      simp [Emit3.encodeNat_eq_nil, ha.ne']
    have he : (encodeNat a).flatMap (fun b => [true, b]) ++ [false] = delimit (encodeNat a) := by
      simpa [delimit] using (delimit_append (encodeNat a) []).symm
    rw [List.nil_append, hn, ite_eq_left rfl, he]
    simp [positive, ha, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]

private def scheduleMap := emitJobs ∘ Partition.reduceToSubsetSum ∘ trim

private theorem scheduleMap_poly : IsPolyTime scheduleMap :=
  (polyBlocks [] (fun b => [true, b]) (fun q => if q.isSome then [false] else [])).comp
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp emitJobs_poly)

private theorem scheduleMap_correct (as : List ℕ) :
    Partition.partitionDec (bitEncode as) =
      sequencingToMinimizeWeightedTardinessDec (scheduleMap (bitEncode as)) := by
  let bs := positive as
  have hp : ∀ a ∈ bs.map (· * 2), 0 < a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have := of_decide_eq_true (List.mem_filter.mp hb).2
    omega
  have hs : (bs.map (· * 2)).sum = 2 * bs.sum := by
    simpa [mul_comm] using List.sum_map_mul_right bs id 2
  rw [Bool.eq_iff_iff, Partition.partitionDec_bitEncode, ← positive_feasible,
    Partition.feasible_iff_doubled_sublist]
  simp only [scheduleMap, Function.comp_apply, trim_eq, Partition.reduceToSubsetSum,
    bitDecode_bitEncode, emitJobs_eq]
  exact (jobs_correct _ _ hp hs).symm

/-- **SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED TARDINESS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS5]; Lawler (1977); Lenstra,
Rinnooy Kan, and Brucker (1977), Theorem 4(d). -/
public theorem satDec_polyManyOneRed_sequencingToMinimizeWeightedTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sequencingToMinimizeWeightedTardinessDec := by
  obtain ⟨f, hf, he⟩ := subsetSumDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  refine ⟨scheduleMap ∘ Partition.reduceFromSubsetSum ∘ f,
    (hf.comp Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum).comp scheduleMap_poly, ?_⟩
  intro x
  rw [he, Partition.reduceFromSubsetSum_correct]
  simp only [Function.comp_apply, Partition.reduceFromSubsetSum]
  cases SSVerify.decodeSS (f x) with
  | none => exact scheduleMap_correct _
  | some p => exact scheduleMap_correct _

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
