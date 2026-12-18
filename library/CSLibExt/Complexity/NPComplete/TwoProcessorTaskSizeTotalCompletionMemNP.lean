/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# TWO-PROCESSOR TASKS, TOTAL COMPLETION TIME `P2|size_i|ΣC_i` belongs to NP

A certificate lists one entry `(k, s, c, q, a, b)` per task `(p, z)`, in the order of the tasks:
the number `k` of the task, counting from `1`, its start time `s`, its completion time `c`, the
running total `q` of the completion times of the tasks up to it, and the numbers `a` and `b` of
the tasks that may run at time `s`. The check `check i T` asks that every size is `1` or `2`, that
`c = s + p` for each task, that the numbers are `1, 2, …`, that the running totals add up the
completion times and the last one is at most `K`, and that every task running at the start time of
an entry has the number `a` or `b` of that entry, and size `1` unless `a = b`.

The capacity is checked at the start times only: the tasks running at a time `t` all run at the
latest start time among them (`fits_of_startTimes`). At most two tasks run at a start time, both
of size `1` if there are two, so the numbers `a` and `b` can name them. Every start time,
completion time and running total of a yes-instance is at most `K`, so the certificate is short.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and start
  times that fit on two processors within the bound, and a well-formed instance passes the
  certificate of such start times (`certificateOf`), which has at most `33 (|x| + 1)²` bits on an
  encoding `x` (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and a carry scan that checks a sum of
  binary numbers (`polyAddEq`); `checkRaw_eq` relates it to `check`.
* `twoProcessorTaskSizeTotalCompletion_mem_NP`: the problem belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)

/-! ### Sums of binary numbers -/

-- The NP-membership proofs of the other two-processor task problems need the same carry scan.

private theorem bitsVal_headD_tail (l : List Bool) :
    bitsVal l = (l.headD false).toNat + 2 * bitsVal l.tail := by
  cases l with
  | nil => rfl
  | cons b l => cases b <;> simp [bitsVal]; omega

/-- One step of the carry scan on `delimit a ++ delimit b ++ delimit c ++ [r, v]`: it reads the
lowest bits of `a`, `b` and `c`, compares the bit of `c` with the sum bit of `a`, `b` and the carry
`r`, and passes on the next carry. -/
private def addStep (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := firstFrame (afterFrame (afterFrame s))
  let v := afterFrame (afterFrame (afterFrame s))
  delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
    [a.headD false && b.headD false || v.headD false && (a.headD false ^^ b.headD false),
      v.tail.headD false &&
        (c.headD false == (a.headD false ^^ b.headD false ^^ v.headD false))]))

private theorem addStep_st (a b c : List Bool) (r v : Bool) :
    addStep (delimit a ++ (delimit b ++ (delimit c ++ [r, v]))) =
      delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
        [a.headD false && b.headD false || r && (a.headD false ^^ b.headD false),
          v && (c.headD false == (a.headD false ^^ b.headD false ^^ r))])) := by
  simp [addStep]

private theorem add_bit (x y z r : Bool) (A B C : ℕ) :
    ((z == (x ^^ y ^^ r)) && decide (A + B + (x && y || r && (x ^^ y)).toNat = C)) =
      decide (x.toNat + 2 * A + (y.toNat + 2 * B) + r.toNat = z.toNat + 2 * C) := by
  cases x <;> cases y <;> cases z <;> cases r <;> simp <;> omega

private theorem addStep_iterate : ∀ (k : ℕ) (a b c : List Bool) (r v : Bool),
    a.length ≤ k → b.length ≤ k → c.length ≤ k →
      addStep^[k + 1] (delimit a ++ (delimit b ++ (delimit c ++ [r, v]))) =
        delimit [] ++ (delimit [] ++ (delimit [] ++
          [false, v && decide (bitsVal a + bitsVal b + r.toNat = bitsVal c)])) := by
  intro k
  induction k with
  | zero =>
    intro a b c r v ha hb hc
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : c.length = 0)]
    cases r <;> simp [addStep_st, bitsVal]
  | succ k ih =>
    intro a b c r v ha hb hc
    rw [Function.iterate_succ_apply, addStep_st,
      ih _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega),
      bitsVal_headD_tail a, bitsVal_headD_tail b, bitsVal_headD_tail c, Bool.and_assoc, add_bit]

private theorem length_addStep (s : List Bool) : (addStep s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  simp only [addStep, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyAddStep : IsPolyTime addStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := polyHead hF
  have hb := polyHead (hA.comp hF)
  have hc := polyHead ((hA.comp hA).comp hF)
  have hr := polyHead ((hA.comp hA).comp hA)
  have hv := polyHead (((hA.comp hA).comp hA).comp polyTail)
  have hxy := combine (fun x y => x ^^ y) ha hb
  have hcarry := combine Bool.or (combine Bool.and ha hb) (combine Bool.and hr hxy)
  have hok := combine Bool.and hv
    (combine (fun x y => x == y) hc (combine (fun x y => x ^^ y) hxy hr))
  exact polyPack (hF.comp polyTail) (polyPack ((hA.comp hF).comp polyTail)
    (polyPack (((hA.comp hA).comp hF).comp polyTail)
      (polyAppend (hcarry.comp isPolyTime_singleton) (hok.comp isPolyTime_singleton))))

/-- The carry scan on the normalized payloads of a raw triple `delimit a ++ delimit b ++ c`. -/
private def addRun (s : List Bool) : List Bool :=
  let t := delimit (normalizeNat (firstFrame s)) ++
    (delimit (normalizeNat (firstFrame (afterFrame s))) ++
      (delimit (normalizeNat (afterFrame (afterFrame s))) ++ [false, true]))
  addStep^[(bitEncode t).length + 1] t

private theorem addRun_eq (s : List Bool) :
    addRun s = delimit [] ++ (delimit [] ++ (delimit [] ++ [false,
      decide (decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)) =
        decodeNat (afterFrame (afterFrame s)))])) := by
  simp only [addRun]
  rw [addStep_iterate]
  · simp [normalizeNat_eq_encode_decode, bitsVal_encodeNat]
  all_goals rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega

private theorem polyAddRun : IsPolyTime addRun := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinit := polyPack (polyFirstFrame.comp hN)
    (polyPack ((polyAfterFrame.comp polyFirstFrame).comp hN)
      (polyPack ((polyAfterFrame.comp polyAfterFrame).comp hN)
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [false, true])))
  have hiter := IsPolyTime.iterate polyAddStep 15 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_addStep t
    omega)
  exact hinit.comp hiter

/-- **Checking a sum of binary numbers** on the raw triple `delimit a ++ delimit b ++ c`, by the
values that `Computability.decodeNat` gives the payloads. -/
private theorem polyAddEqRaw :
    IsPolyTime fun s => decide (decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)) =
      decodeNat (afterFrame (afterFrame s))) := by
  have h := polyHead ((((polyAddRun.comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame).comp polyTail)
  simpa [Function.comp_def, addRun_eq] using h

/-- **Checking a sum of binary numbers is polynomial-time:** whether
`decodeNat (a s) + decodeNat (b s) = decodeNat (c s)`, for polynomial-time maps `a`, `b`, `c`. -/
private theorem polyAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have h := (polyPack ha (polyPack hb hc)).comp polyAddEqRaw
  simpa [Function.comp_def] using h

/-! ### Capacity at the start times -/

/-- If at every start time the tasks running there have total size at most `2`, the start times
fit on two processors: the tasks running at a time `t` all run at the latest start time among
them. -/
private theorem fits_of_startTimes {tasks : List (ℕ × ℕ)} {s : Fin tasks.length → ℕ}
    (h : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => s j ≤ s i ∧ s i < s j + (tasks.get j).1),
      (tasks.get j).2 ≤ 2) :
    FitsOnTwoProcessors tasks s := by
  intro t
  rcases (Finset.univ.filter fun j => s j ≤ t ∧ t < s j + (tasks.get j).1).eq_empty_or_nonempty
    with he | hne
  · rw [he, Finset.sum_empty]
    omega
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ s hne
    refine le_trans (Finset.sum_le_sum_of_subset fun j hj => ?_) (h i)
    have hji := hmax j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
    omega

/-- At most two tasks have total size at most `2` when they have size at most `2`, are numbered
`a` or `b` counting from `1`, and have size `1` unless `a = b`. -/
private theorem sum_le_two_of_covered {n : ℕ} (z : Fin n → ℕ) (R : Finset (Fin n)) (a b : ℕ)
    (hz : ∀ k ∈ R, z k ≤ 2) (hR : ∀ k ∈ R, (k.1 + 1 = a ∨ k.1 + 1 = b) ∧ (a = b ∨ z k < 2)) :
    ∑ k ∈ R, z k ≤ 2 := by
  have hcard : R.card ≤ ({a, b} : Finset ℕ).card := by
    rw [← Finset.card_image_of_injective R (f := fun k : Fin n => k.1 + 1)
      fun x y hxy => Fin.ext (by simpa using hxy)]
    refine Finset.card_le_card fun m hm => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    rcases (hR k hk).1 with h | h <;> simp [h]
  by_cases hab : a = b
  · subst hab
    have h1 : R.card ≤ 1 := by simpa using hcard
    calc ∑ k ∈ R, z k ≤ R.card • 2 := Finset.sum_le_card_nsmul _ _ _ hz
      _ ≤ 2 := by rw [smul_eq_mul]; omega
  · have h1 : ∀ k ∈ R, z k ≤ 1 := fun k hk => by
      have := (hR k hk).2
      omega
    have h2 : R.card ≤ 2 := hcard.trans Finset.card_le_two
    calc ∑ k ∈ R, z k ≤ R.card • 1 := Finset.sum_le_card_nsmul _ _ _ h1
      _ ≤ 2 := by rw [smul_eq_mul]; omega

/-- In a nonempty set `R` of tasks of size at least `1` and total size at most `2`, every task is
the least or the greatest one, and has size `1` unless the least and the greatest coincide. -/
private theorem covered_of_sum {n : ℕ} (z : Fin n → ℕ) {R : Finset (Fin n)} (hne : R.Nonempty)
    (hz : ∀ j, 1 ≤ z j) (hR : ∑ j ∈ R, z j ≤ 2) {k : Fin n} (hk : k ∈ R) :
    (k = R.min' hne ∨ k = R.max' hne) ∧ (R.min' hne = R.max' hne ∨ z k < 2) := by
  have hcard : R.card ≤ 2 := by
    have := Finset.card_nsmul_le_sum R z 1 (fun j _ => hz j)
    rw [smul_eq_mul, mul_one] at this
    exact this.trans hR
  have hkm : k = R.min' hne ∨ k = R.max' hne := by
    by_contra hc
    rw [not_or] at hc
    have h₁ : R.min' hne < k := lt_of_le_of_ne (R.min'_le k hk) (Ne.symm hc.1)
    have h₂ : k < R.max' hne := lt_of_le_of_ne (R.le_max' k hk) hc.2
    have : 2 < R.card := Finset.two_lt_card.mpr
      ⟨_, R.min'_mem hne, k, hk, _, R.max'_mem hne, h₁.ne, (h₁.trans h₂).ne, h₂.ne⟩
    omega
  refine ⟨hkm, ?_⟩
  by_cases he : R.min' hne = R.max' hne
  · exact Or.inl he
  · right
    have hpair : z (R.min' hne) + z (R.max' hne) ≤ 2 := by
      rw [← Finset.sum_pair he]
      refine le_trans (Finset.sum_le_sum_of_subset fun x hx => ?_) hR
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact R.min'_mem hne
      · rw [Finset.mem_singleton.mp hx]
        exact R.max'_mem hne
    have h₁ := hz (R.min' hne)
    have h₂ := hz (R.max' hne)
    rcases hkm with rfl | rfl <;> omega

/-! ### The check on decoded instances -/

/-- A certificate entry `(k, s, c, q, a, b)` for a task: its number `k`, counting from `1`, its
start time `s`, its completion time `c`, the running total `q` of the completion times up to it,
and the numbers `a`, `b` of the tasks that may run at time `s`. -/
private abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The certificate: one entry per task, in the order of the tasks. -/
private abbrev Certificate := List Entry

/-- A task `(p, z)` has size `z ∈ {1, 2}`. -/
private def sizeOk (t : ℕ × ℕ) : Bool := !decide (t.2 < 1) && decide (t.2 < 3)

/-- The entry of a task `(p, z)` has completion time `c = s + p`. -/
private def completionOk (t : ℕ × ℕ) (e : Entry) : Bool := decide (e.2.1 + t.1 = e.2.2.1)

/-- The entries number the tasks `k + 1, k + 2, …`, their running totals add the completion times
to `q`, and the last total is at most `K`. -/
private def chainOk (K : ℕ) : ℕ → ℕ → Certificate → Bool
  | _, q, [] => !decide (K < q)
  | k, q, e :: es => (decide (k + 1 = e.1) && decide (q + e.2.2.1 = e.2.2.2.1)) &&
      chainOk K e.1 e.2.2.2.1 es

/-- A task `(p, z)` with entry `f` that runs at the start time of the entry `e` has the number `a`
or `b` of `e`, and size `1` unless `a = b`. -/
private def coveredOk (e : Entry) (t : ℕ × ℕ) (f : Entry) : Bool :=
  !(!decide (e.2.1 < f.2.1) && decide (e.2.1 < f.2.2.1)) ||
    ((decide (f.1 = e.2.2.2.2.1) || decide (f.1 = e.2.2.2.2.2)) &&
      (decide (e.2.2.2.2.1 = e.2.2.2.2.2) || decide (t.2 < 2)))

private theorem coveredOk_eq_true (e : Entry) (t : ℕ × ℕ) (f : Entry) :
    coveredOk e t f = true ↔ (¬ e.2.1 < f.2.1 ∧ e.2.1 < f.2.2.1 →
      (f.1 = e.2.2.2.2.1 ∨ f.1 = e.2.2.2.2.2) ∧ (e.2.2.2.2.1 = e.2.2.2.2.2 ∨ t.2 < 2)) := by
  simp only [coveredOk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]
  tauto

/-- Every task running at the start time of the entry `e` is covered by `e`. -/
private def loadOk (tasks : List (ℕ × ℕ)) (T : Certificate) (e : Entry) : Bool :=
  decide (tasks.length = T.length) && (tasks.zip T).all fun p => coveredOk e p.1 p.2

/-- The check of a certificate against a decoded instance. -/
private def check (i : TwoProcessorTaskSizeTotalCompletionInstance) (T : Certificate) : Bool :=
  i.1.all sizeOk &&
    (decide (i.1.length = T.length) && (i.1.zip T).all fun p => completionOk p.1 p.2) &&
    chainOk i.2 0 0 T && T.all (loadOk i.1 T)

private theorem all_zip_getElem {X Y : Type} {f : X × Y → Bool} {l₁ : List X} {l₂ : List Y}
    (h : (l₁.zip l₂).all f = true) (j : ℕ) (h₁ : j < l₁.length) (h₂ : j < l₂.length) :
    f (l₁[j], l₂[j]) = true := by
  refine List.all_eq_true.mp h _ (List.mem_iff_getElem.mpr ⟨j, by simp [h₁, h₂], ?_⟩)
  simp

private theorem all_zip_of_getElem {X Y : Type} {f : X × Y → Bool} {l₁ : List X} {l₂ : List Y}
    (h : ∀ j (h₁ : j < l₁.length) (h₂ : j < l₂.length), f (l₁[j], l₂[j]) = true) :
    (l₁.zip l₂).all f = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  simp only [List.length_zip, Nat.lt_min] at hj
  rw [List.getElem_zip]
  exact h j hj.1 hj.2

private theorem chainOk_sound {K : ℕ} : ∀ {k q : ℕ} {T : Certificate}, chainOk K k q T = true →
    (∀ j (hj : j < T.length), T[j].1 = k + j + 1) ∧ q + (T.map fun e => e.2.2.1).sum ≤ K
  | k, q, [], h => by
    simp only [chainOk, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
    exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), by simpa using h⟩
  | k, q, e :: es, h => by
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    obtain ⟨ih₁, ih₂⟩ := chainOk_sound h₃
    refine ⟨fun j hj => ?_, ?_⟩
    · cases j with
      | zero =>
        simp only [List.getElem_cons_zero]
        omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        rw [ih₁ j (by simpa using hj)]
        omega
    · simp only [List.map_cons, List.sum_cons]
      omega

/-- **Soundness.** A passing certificate gives a well-formed instance with start times that fit on
two processors within the bound. -/
private theorem check_sound {i : TwoProcessorTaskSizeTotalCompletionInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ TwoProcessorTaskSizeTotalCompletionFeasible i := by
  obtain ⟨tasks, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsize, hlen, hcomp⟩, hchain⟩, hload⟩ := h
  obtain ⟨hnum, hsum⟩ := chainOk_sound hchain
  have hT : ∀ j, j < tasks.length → j < T.length := fun j hj => lt_of_lt_of_eq hj hlen
  have hz : ∀ j (hj : j < tasks.length), 1 ≤ tasks[j].2 ∧ tasks[j].2 ≤ 2 := fun j hj => by
    have := List.all_eq_true.mp hsize _ (List.getElem_mem hj)
    simp only [sizeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt] at this
    omega
  have hc : ∀ j (hj : j < tasks.length),
      (T[j]'(hT j hj)).2.1 + tasks[j].1 = (T[j]'(hT j hj)).2.2.1 := fun j hj => by
    simpa [completionOk] using all_zip_getElem hcomp j hj (hT j hj)
  refine ⟨fun t ht => ?_, fun j => (T[j.1]'(hT j.1 j.2)).2.1, ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    exact hz j hj
  · refine fits_of_startTimes fun i => ?_
    have hl := List.all_eq_true.mp hload _ (List.getElem_mem (hT i.1 i.2))
    simp only [loadOk, Bool.and_eq_true, decide_eq_true_eq] at hl
    refine sum_le_two_of_covered _ _ (T[i.1]'(hT i.1 i.2)).2.2.2.2.1
      (T[i.1]'(hT i.1 i.2)).2.2.2.2.2 (fun k _ => (hz k k.2).2) fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.get_eq_getElem] at hk
    have hcov := (coveredOk_eq_true _ _ _).mp (all_zip_getElem hl.2 k k.2 (hT k k.2))
    have hck := hc k k.2
    dsimp only at hcov
    rw [hnum k (hT k k.2), zero_add] at hcov
    exact hcov ⟨by omega, by omega⟩
  · change ∑ j : Fin tasks.length, ((T[j.1]'(hT j.1 j.2)).2.1 + (tasks.get j).1) ≤ K
    have hs : ∀ j : Fin tasks.length,
        (T[j.1]'(hT j.1 j.2)).2.1 + (tasks.get j).1 = (T[j.1]'(hT j.1 j.2)).2.2.1 := fun j => by
      simpa using hc j j.2
    simp only [hs]
    rw [show ∑ j : Fin tasks.length, (T[j.1]'(hT j.1 j.2)).2.2.1 =
        (T.map fun e => e.2.2.1).sum by
      rw [← Fin.sum_univ_fun_getElem T (fun e => e.2.2.1)]
      exact Fintype.sum_equiv (finCongr hlen) _ _ fun j => rfl]
    simpa using hsum

/-! ### The certificate of a schedule -/

/-- The tasks running at the start time of task `i`. -/
private def runningAt (tasks : List (ℕ × ℕ)) (s : Fin tasks.length → ℕ) (i : Fin tasks.length) :
    Finset (Fin tasks.length) :=
  Finset.univ.filter fun j => s j ≤ s i ∧ s i < s j + (tasks.get j).1

/-- The number, counting from `1`, of the first task running at the start time of task `i`, and
`0` if none runs there. -/
private def firstRunning (tasks : List (ℕ × ℕ)) (s : Fin tasks.length → ℕ)
    (i : Fin tasks.length) : ℕ :=
  if h : (runningAt tasks s i).Nonempty then ((runningAt tasks s i).min' h).1 + 1 else 0

/-- The number, counting from `1`, of the last task running at the start time of task `i`, and
`0` if none runs there. -/
private def lastRunning (tasks : List (ℕ × ℕ)) (s : Fin tasks.length → ℕ)
    (i : Fin tasks.length) : ℕ :=
  if h : (runningAt tasks s i).Nonempty then ((runningAt tasks s i).max' h).1 + 1 else 0

/-- The certificate of start times `s`. -/
private def certificateOf (tasks : List (ℕ × ℕ)) (s : Fin tasks.length → ℕ) : Certificate :=
  List.ofFn fun j : Fin tasks.length =>
    (j.1 + 1, s j, s j + (tasks.get j).1,
      ((List.ofFn fun l : Fin tasks.length => s l + (tasks.get l).1).take (j.1 + 1)).sum,
      firstRunning tasks s j, lastRunning tasks s j)

/-- If the tasks running at the start time of task `i` have total size at most `2`, and every task
has size at least `1`, each of them is the first or the last of them, and has size `1` unless the
first and the last coincide. -/
private theorem covered_of_load {tasks : List (ℕ × ℕ)} {s : Fin tasks.length → ℕ}
    {i k : Fin tasks.length} (hz : ∀ j : Fin tasks.length, 1 ≤ (tasks.get j).2)
    (hload : ∑ j ∈ runningAt tasks s i, (tasks.get j).2 ≤ 2) (hk : k ∈ runningAt tasks s i) :
    (k.1 + 1 = firstRunning tasks s i ∨ k.1 + 1 = lastRunning tasks s i) ∧
      (firstRunning tasks s i = lastRunning tasks s i ∨ (tasks.get k).2 < 2) := by
  have hne : (runningAt tasks s i).Nonempty := ⟨k, hk⟩
  obtain ⟨h₁, h₂⟩ := covered_of_sum (fun j => (tasks.get j).2) hne hz hload hk
  rw [firstRunning, lastRunning, dite_eq_left hne, dite_eq_left hne]
  refine ⟨by rcases h₁ with h | h <;> simp [h], ?_⟩
  rcases h₂ with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr h

private theorem chainOk_of {K : ℕ} : ∀ {k q : ℕ} {T : Certificate},
    (∀ j (hj : j < T.length), T[j].1 = k + j + 1) →
    (∀ j (hj : j < T.length), T[j].2.2.2.1 = q + ((T.map fun e => e.2.2.1).take (j + 1)).sum) →
    q + (T.map fun e => e.2.2.1).sum ≤ K → chainOk K k q T = true
  | k, q, [], _, _, h => by simpa [chainOk] using h
  | k, q, e :: es, h₁, h₂, h₃ => by
    have e₁ := h₁ 0 (by simp)
    have e₂ := h₂ 0 (by simp)
    simp only [List.getElem_cons_zero, List.map_cons, List.take_succ_cons, List.take_zero,
      List.sum_cons, List.sum_nil] at e₁ e₂
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by omega, by omega⟩, chainOk_of (fun j hj => ?_) (fun j hj => ?_) ?_⟩
    · have := h₁ (j + 1) (by simpa using hj)
      simp only [List.getElem_cons_succ] at this
      omega
    · have := h₂ (j + 1) (by simpa using hj)
      simp only [List.getElem_cons_succ, List.map_cons, List.take_succ_cons, List.sum_cons] at this
      omega
    · simp only [List.map_cons, List.sum_cons] at h₃
      omega

/-- **Completeness.** A well-formed instance passes the certificate of start times that fit on two
processors within the bound. -/
private theorem check_complete {tasks : List (ℕ × ℕ)} {K : ℕ} (hw : WellFormed (tasks, K))
    {s : Fin tasks.length → ℕ} (hfit : FitsOnTwoProcessors tasks s)
    (hsum : ∑ j, (s j + (tasks.get j).1) ≤ K) :
    check (tasks, K) (certificateOf tasks s) = true := by
  have hz : ∀ j : Fin tasks.length, 1 ≤ (tasks.get j).2 ∧ (tasks.get j).2 ≤ 2 :=
    fun j => hw _ (List.get_mem tasks j)
  have hlen : (certificateOf tasks s).length = tasks.length := by simp [certificateOf]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨List.all_eq_true.mpr fun t ht => ?_, hlen.symm, all_zip_of_getElem fun j h₁ h₂ => ?_⟩,
    chainOk_of (fun j hj => ?_) (fun j hj => ?_) ?_⟩, List.all_eq_true.mpr fun e he => ?_⟩
  · have := hw t ht
    simp only [sizeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt]
    omega
  · simp only [completionOk, certificateOf, List.getElem_ofFn, List.get_eq_getElem,
      decide_eq_true_eq]
  · simp only [certificateOf, List.getElem_ofFn]
    omega
  · simp only [certificateOf, List.getElem_ofFn, List.map_ofFn, Function.comp_def, zero_add]
  · simpa only [certificateOf, List.map_ofFn, Function.comp_def, List.sum_ofFn, zero_add]
      using hsum
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    simp only [loadOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hlen.symm, all_zip_of_getElem fun k h₁ h₂ => (coveredOk_eq_true _ _ _).mpr ?_⟩
    have hcov := covered_of_load (k := ⟨k, h₁⟩) (fun j => (hz j).1) (hfit (s i))
    simp only [runningAt, Finset.mem_filter, Finset.mem_univ, true_and] at hcov
    simp only [certificateOf, List.getElem_ofFn]
    intro hr
    exact hcov ⟨by omega, by omega⟩

/-! ### The check on raw bit strings -/

/-- The number `k` of a raw entry
`delimit k ++ delimit s ++ delimit c ++ delimit q ++ delimit a ++ b`. -/
private def numF (f : List Bool) : List Bool := firstFrame f

/-- The start time of a raw entry. -/
private def startF (f : List Bool) : List Bool := firstFrame (afterFrame f)

/-- The completion time of a raw entry. -/
private def complF (f : List Bool) : List Bool := firstFrame (afterFrame (afterFrame f))

/-- The running total of a raw entry. -/
private def totalF (f : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame f)))

/-- The first covering number of a raw entry. -/
private def slotAF (f : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame f))))

/-- The second covering number of a raw entry. -/
private def slotBF (f : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame f))))

/-- The size of the raw task `t` is `1` or `2`. -/
private def sizeOkRaw (_ t : List Bool) : Bool :=
  !decide (decodeNat (afterFrame t) < decodeNat [true]) &&
    decide (decodeNat (afterFrame t) < decodeNat [true, true])

/-- The completion time of the raw entry `f` of the raw task `t`. -/
private def completionOkRaw (_ t f : List Bool) : Bool :=
  decide (decodeNat (startF f) + decodeNat (firstFrame t) = decodeNat (complF f))

/-- Consecutive raw entries `f` and `g`, where `f` is empty before the first entry and `g` is empty
after the last one. -/
private def chainRaw (K f g : List Bool) : Bool :=
  if g.isEmpty then !decide (decodeNat K < decodeNat (totalF f))
  else decide (decodeNat (numF f) + decodeNat [true] = decodeNat (numF g)) &&
    decide (decodeNat (totalF f) + decodeNat (complF g) = decodeNat (totalF g))

/-- The raw entry `f` of the raw task `t` is covered by the raw entry `e`. -/
private def coveredOkRaw (e t f : List Bool) : Bool :=
  !(!decide (decodeNat (startF e) < decodeNat (startF f)) &&
      decide (decodeNat (startF e) < decodeNat (complF f))) ||
    ((decide (decodeNat (numF f) = decodeNat (slotAF e)) ||
        decide (decodeNat (numF f) = decodeNat (slotBF e))) &&
      (decide (decodeNat (slotAF e) = decodeNat (slotBF e)) ||
        decide (decodeNat (afterFrame t) < decodeNat [false, true])))

/-- The covering check of the raw entry `e`, read on `delimit tasks ++ entries`. -/
private def loadOkRaw (c e : List Bool) : Bool := all2 coveredOkRaw e (firstFrame c) (afterFrame c)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF sizeOkRaw [] (firstFrame x) &&
    all2 completionOkRaw [] (firstFrame x) w &&
    all2 chainRaw (afterFrame x) (delimit [] ++ w) (w ++ delimit []) &&
    allF loadOkRaw (delimit (firstFrame x) ++ w) w

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TwoProcessorTaskSizeTotalCompletionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem entry_fields {f : List Bool} {e : Entry} (h : bitDecode f = some e) :
    decodeNat (numF f) = e.1 ∧ decodeNat (startF f) = e.2.1 ∧ decodeNat (complF f) = e.2.2.1 ∧
      decodeNat (totalF f) = e.2.2.2.1 ∧ decodeNat (slotAF f) = e.2.2.2.2.1 ∧
        decodeNat (slotBF f) = e.2.2.2.2.2 := by
  obtain ⟨k, s, c, q, a, b⟩ := e
  obtain ⟨h₁, h⟩ := decode_pair_fields h
  obtain ⟨h₂, h⟩ := decode_pair_fields h
  obtain ⟨h₃, h⟩ := decode_pair_fields h
  obtain ⟨h₄, h⟩ := decode_pair_fields h
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h
  exact ⟨Option.some.inj h₁, Option.some.inj h₂, Option.some.inj h₃, Option.some.inj h₄,
    Option.some.inj h₅, Option.some.inj h₆⟩

private theorem task_fields {t : List Bool} {p z : ℕ} (h : bitDecode t = some (p, z)) :
    decodeNat (firstFrame t) = p ∧ decodeNat (afterFrame t) = z :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private theorem sizeOkRaw_eq (c t : List Bool) {task : ℕ × ℕ} (ht : bitDecode t = some task) :
    sizeOkRaw c t = sizeOk task := by
  obtain ⟨p, z⟩ := task
  simp only [sizeOkRaw, sizeOk, (task_fields ht).2]
  rfl

private theorem completionOkRaw_eq (c t f : List Bool) {task : ℕ × ℕ} {e : Entry}
    (ht : bitDecode t = some task) (hf : bitDecode f = some e) :
    completionOkRaw c t f = completionOk task e := by
  obtain ⟨p, z⟩ := task
  obtain ⟨-, e₂, e₃, -, -, -⟩ := entry_fields hf
  simp only [completionOkRaw, completionOk, e₂, e₃, (task_fields ht).1]

private theorem coveredOkRaw_eq (e t f : List Bool) {ee : Entry} {task : ℕ × ℕ} {ef : Entry}
    (he : bitDecode e = some ee) (ht : bitDecode t = some task) (hf : bitDecode f = some ef) :
    coveredOkRaw e t f = coveredOk ee task ef := by
  obtain ⟨p, z⟩ := task
  obtain ⟨-, e₂, -, -, e₅, e₆⟩ := entry_fields he
  obtain ⟨f₁, f₂, f₃, -, -, -⟩ := entry_fields hf
  simp only [coveredOkRaw, coveredOk, e₂, e₅, e₆, f₁, f₂, f₃, (task_fields ht).2]
  rfl

private theorem isEmpty_of_decode {f : List Bool} {e : Entry} (h : bitDecode f = some e) :
    f.isEmpty = false := by
  obtain ⟨p, r, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  cases p <;> rfl

private theorem chain_frames (K : List Bool) {ws : List (List Bool)} {T : Certificate}
    (h : List.Forall₂ (fun b e => bitDecode b = some e) ws T) (p : List Bool) :
    ((p :: ws).zip (ws ++ [[]])).all (fun q => chainRaw K q.1 q.2) =
      chainOk (decodeNat K) (decodeNat (numF p)) (decodeNat (totalF p)) T := by
  induction h generalizing p with
  | nil => simp [chainRaw, chainOk]
  | @cons w e ws T hw _ ih =>
    obtain ⟨e₁, -, e₃, e₄, -, -⟩ := entry_fields hw
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, ih w]
    simp only [chainRaw, isEmpty_of_decode hw, chainOk, e₁, e₃, e₄]
    rfl

private theorem chainRaw_eq {x w : List Bool} {K : ℕ} {T : Certificate}
    (hK : bitDecode (α := ℕ) x = some K) (hw : bitDecode w = some T) :
    all2 chainRaw x (delimit [] ++ w) (w ++ delimit []) = chainOk K 0 0 T := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some T at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have ew := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have e₁ : delimit [] ++ w = (([] :: bs).map delimit).flatten := by
    rw [ew]
    rfl
  have e₂ : w ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by
    rw [ew]
    simp
  rw [e₁, e₂, all2_frames, chain_frames x (List.mapM_eq_some_iff_forall₂.mp hm) [],
    Option.some.inj hK]
  simp
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : TwoProcessorTaskSizeTotalCompletionInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨tasks, K⟩ := i
  obtain ⟨htasks, hK⟩ := decode_pair_fields hx
  simp only [checkRaw, check]
  rw [allF_decode htasks (fun t task ht => sizeOkRaw_eq [] t ht),
    all2_decode htasks hw (fun t f task e ht hf => completionOkRaw_eq [] t f ht hf),
    chainRaw_eq hK hw,
    allF_decode hw (fun f e hf => by
      simp only [loadOkRaw, firstFrame_delimit, afterFrame_delimit]
      exact all2_decode htasks hw (fun t g task e' ht hg => coveredOkRaw_eq f t g hf ht hg))]
  rfl

private theorem verify_of_decode {x w : List Bool} {i : TwoProcessorTaskSizeTotalCompletionInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := TwoProcessorTaskSizeTotalCompletionInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hNum : IsPolyTime numF := hF
  have hStart : IsPolyTime startF := hA.comp hF
  have hCompl : IsPolyTime complF := (hA.comp hA).comp hF
  have hTotal : IsPolyTime totalF := ((hA.comp hA).comp hA).comp hF
  have hSlotA : IsPolyTime slotAF := (((hA.comp hA).comp hA).comp hA).comp hF
  have hSlotB : IsPolyTime slotBF := (((hA.comp hA).comp hA).comp hA).comp hA
  have hSize : IsPolyTime fun s => sizeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyNatLt (hA.comp hA) (hc [true])))
      (polyNatLt (hA.comp hA) (hc [true, true]))
  have hCompletion : IsPolyTime fun s => completionOkRaw (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAddEq ((hA.comp hA).comp hStart) ((hA.comp hF).comp hF) ((hA.comp hA).comp hCompl)
  have hChain : IsPolyTime fun s => chainRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB ((hA.comp hA).comp polyIsEmpty)
      (polyNotB (polyNatLt hF ((hA.comp hF).comp hTotal)))
      (combine Bool.and
        (polyAddEq ((hA.comp hF).comp hNum) (hc [true]) ((hA.comp hA).comp hNum))
        (polyAddEq ((hA.comp hF).comp hTotal) ((hA.comp hA).comp hCompl)
          ((hA.comp hA).comp hTotal)))
  have hCovered : IsPolyTime fun s => coveredOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or
      (polyNotB (combine Bool.and
        (polyNotB (polyNatLt (hF.comp hStart) ((hA.comp hA).comp hStart)))
        (polyNatLt (hF.comp hStart) ((hA.comp hA).comp hCompl))))
      (combine Bool.and
        (combine Bool.or (polyNatEq ((hA.comp hA).comp hNum) (hF.comp hSlotA))
          (polyNatEq ((hA.comp hA).comp hNum) (hF.comp hSlotB)))
        (combine Bool.or (polyNatEq (hF.comp hSlotA) (hF.comp hSlotB))
          (polyNatLt ((hA.comp hF).comp hA) (hc [false, true]))))
  have hLoad : IsPolyTime fun s => loadOkRaw (firstFrame s) (afterFrame s) :=
    polyAll2 hCovered hA (hF.comp hF) (hF.comp hA)
  have hTasks := hX.comp hF
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hSize (hc []) hTasks)
    (polyAll2 hCompletion (hc []) hTasks hW))
    (polyAll2 hChain (hX.comp hA) (polyAppend (hc (delimit [])) hW)
      (polyAppend hW (hc (delimit [])))))
    (polyAllF hLoad (polyPack hTasks hW) hW)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable TwoProcessorTaskSizeTotalCompletionInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_bitEncode_entry (e : Entry) :
    (bitEncode e).length = 2 * e.1.size + 2 * e.2.1.size + 2 * e.2.2.1.size +
      2 * e.2.2.2.1.size + 2 * e.2.2.2.2.1.size + e.2.2.2.2.2.size + 5 := by
  obtain ⟨k, s, c, q, a, b⟩ := e
  change (delimit (encodeNat k) ++ (delimit (encodeNat s) ++ (delimit (encodeNat c) ++
    (delimit (encodeNat q) ++ (delimit (encodeNat a) ++ encodeNat b))))).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  omega

private theorem length_bitEncode_certificate (T : Certificate) (m : ℕ)
    (h : ∀ e ∈ T, e.1.size ≤ m ∧ e.2.1.size ≤ m ∧ e.2.2.1.size ≤ m ∧ e.2.2.2.1.size ≤ m ∧
      e.2.2.2.2.1.size ≤ m ∧ e.2.2.2.2.2.size ≤ m) :
    (bitEncode T).length ≤ T.length * (22 * m + 11) := by
  induction T with
  | nil => exact Nat.zero_le _
  | cons e T ih =>
    have he := h e (by simp)
    have hT := ih fun f hf => h f (by simp [hf])
    change (delimit (bitEncode e) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, length_bitEncode_entry, List.length_cons,
      Nat.add_mul]
    omega

/-- **The certificate is short.** The certificate of start times within the bound `K` of an
instance with encoding `x` has at most `33 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool} {tasks : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (tasks, K)) {s : Fin tasks.length → ℕ}
    (hsum : ∑ j, (s j + (tasks.get j).1) ≤ K) :
    (bitEncode (certificateOf tasks s)).length ≤ 33 * (x.length + 1) ^ 2 := by
  have hn := Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  obtain ⟨P, R, rfl, -, hR⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hKsize : K.size ≤ R.length + 1 := by
    rw [← (Option.some.inj hR : decodeNat R = K), ← BinaryNatEncoding.length_encodeNat,
      ← normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le R
  have hxl : (delimit P ++ R).length = 2 * P.length + 1 + R.length := by
    simp only [List.length_append, length_delimit]
  set X := (delimit P ++ R).length
  have hsz : ∀ v, v ≤ tasks.length ∨ v ≤ K → v.size ≤ X + 1 := by
    intro v hv
    rcases hv with hv | hv
    · exact (Nat.size_le_size hv).trans ((Nat.size_le.mpr (Nat.lt_two_pow_self)).trans (by omega))
    · exact (Nat.size_le_size hv).trans (by omega)
  have hsj : ∀ j : Fin tasks.length, s j + (tasks.get j).1 ≤ K := fun j =>
    le_trans (Finset.single_le_sum (fun l _ => Nat.zero_le (s l + (tasks.get l).1))
      (Finset.mem_univ j)) hsum
  have hrun : ∀ j : Fin tasks.length, firstRunning tasks s j ≤ tasks.length ∧
      lastRunning tasks s j ≤ tasks.length := by
    intro j
    simp only [firstRunning, lastRunning]
    split_ifs with h
    · exact ⟨((runningAt tasks s j).min' h).2, ((runningAt tasks s j).max' h).2⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hfields : ∀ e ∈ certificateOf tasks s, e.1.size ≤ X + 1 ∧ e.2.1.size ≤ X + 1 ∧
      e.2.2.1.size ≤ X + 1 ∧ e.2.2.2.1.size ≤ X + 1 ∧ e.2.2.2.2.1.size ≤ X + 1 ∧
      e.2.2.2.2.2.size ≤ X + 1 := by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    have htake : ((List.ofFn fun l : Fin tasks.length => s l + (tasks.get l).1).take
        (j.1 + 1)).sum ≤ K :=
      le_trans (List.Sublist.sum_le_sum (List.take_sublist _ _) fun _ _ => Nat.zero_le _)
        (by rw [List.sum_ofFn]; exact hsum)
    have hj := hsj j
    exact ⟨hsz (j.1 + 1) (Or.inl j.2), hsz (s j) (Or.inr (by omega)),
      hsz (s j + (tasks.get j).1) (Or.inr hj), hsz _ (Or.inr htake),
      hsz (firstRunning tasks s j) (Or.inl (hrun j).1),
      hsz (lastRunning tasks s j) (Or.inl (hrun j).2)⟩
  have hl := length_bitEncode_certificate _ (X + 1) hfields
  have hlen : (certificateOf tasks s).length = tasks.length := by simp [certificateOf]
  rw [hlen] at hl
  have h₁ : tasks.length * (22 * (X + 1) + 11) ≤ X * (22 * X + 33) :=
    Nat.mul_le_mul hn (by omega)
  calc (bitEncode (certificateOf tasks s)).length ≤ X * (22 * X + 33) := hl.trans h₁
    _ ≤ 33 * (X + 1) ^ 2 := by nlinarith

/-- **TWO-PROCESSOR TASKS, TOTAL COMPLETION TIME `P2|size_i|ΣC_i` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorTaskSizeTotalCompletion_mem_NP :
    twoProcessorTaskSizeTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 33 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TwoProcessorTaskSizeTotalCompletionInstance) x with
  | none =>
    simp [twoProcessorTaskSizeTotalCompletionDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨tasks, K⟩ := i
    simp only [twoProcessorTaskSizeTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, hfit, hsum⟩
      refine ⟨bitEncode (certificateOf tasks s), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hsum
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hfit hsum
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletion
