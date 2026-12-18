/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FacilityLocationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# FACILITY LOCATION belongs to NP

A certificate for an instance with opening costs $o_0, \dots, o_{n-1}$, assignment-cost rows
$D_0, \dots, D_{m-1}$ and budget $B$ is a triple `(u, V, s)`: a list `u` of bits, the open
facilities; a list `V` of rows of bits, one per client, the row of a client marking facilities
that may serve it; and a natural number `s`, the unused budget. The check `check i T` asks that
every row of $D$ has $n$ entries, that `u` has $n$ bits and `V` has $m$ rows, that every row of
`V` has $n$ bits, marks some facility and marks only facilities that `u` opens, and that the
opening costs of the facilities that `u` opens, the assignment costs that the rows of `V` mark
and `s` sum to $B$. That sum is the SUBSET-SUM certificate check
`Cslib.Complexity.Karp.SSVerify.ssCheck` on the numbers $o_0, \dots, o_{n-1}$, then the entries
of $D_0, \dots, D_{m-1}$ row after row, then `s`, with target $B$ and with the mask `u`, then the
rows of `V`, then `true`. Costs are only added, never enumerated, so the certificate stays short
when the costs are large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a plan
  within the budget (each client goes to the first facility that its row marks, and the
  facilities used are those that some client goes to), and a well-formed instance with a plan
  within the budget passes the certificate that opens the facilities of the plan and marks the
  facility of each client; on an encoding `x` it has at most `8 (|x| + 1)` bits
  (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, the binary payloads normalized frame
  by frame (`Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`) for the polynomial-time
  `ssCheck` (`polyVerify`); `checkRaw_eq` relates it to `check`.
* `facilityLocation_mem_NP`: FACILITY LOCATION belongs to NP.

The decoding steps and the assembly of the verifier follow
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`; the normalizing scan and the
decoding of framed lists follow `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FacilityLocation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Masked sums

The SUBSET-SUM verifier sums the numbers that its mask selects
(`Cslib.Complexity.Karp.SSVerify.pick`). Sibling membership proofs that check sums with that
verifier may carry the same glue. -/

/-- A mask as long as a first block of numbers selects from that block and the rest separately. -/
private theorem pick_append (l₁ l₂ : List ℕ) (w₁ w₂ : List Bool) (h : w₁.length = l₁.length) :
    pick (l₁ ++ l₂) (w₁ ++ w₂) = pick l₁ w₁ ++ pick l₂ w₂ := by
  induction l₁ generalizing w₁ with
  | nil =>
    rw [List.length_nil, List.length_eq_zero_iff] at h
    subst h
    rfl
  | cons a l₁ ih =>
    cases w₁ with
    | nil => simp at h
    | cons c w₁ =>
      simp only [List.cons_append, pick, List.headD_cons, List.tail_cons,
        ih w₁ (by simpa using h)]
      cases c <;> rfl

/-- The sum that a mask selects, as a sum over positions. -/
private theorem sum_pick (as : List ℕ) (w : List Bool) :
    (pick as w).sum =
      ∑ j ∈ Finset.range as.length, if w.getD j false then as.getD j 0 else 0 := by
  induction as generalizing w with
  | nil => simp [pick]
  | cons a as ih =>
    rw [Cslib.Complexity.Karp.SSVerify.sum_pick_cons, ih, List.length_cons,
      Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      cases w <;> simp
    · cases w <;> simp

/-- A mask cut into blocks as long as the blocks of numbers selects block by block. -/
private theorem sum_pick_flatten : ∀ (D : List (List ℕ)) (V : List (List Bool)),
    V.length = D.length → (∀ c < D.length, (V.getD c []).length = (D.getD c []).length) →
      V.flatten.length = D.flatten.length ∧ (pick D.flatten V.flatten).sum =
        ∑ c ∈ Finset.range D.length, (pick (D.getD c []) (V.getD c [])).sum
  | [], [], _, _ => by simp [pick]
  | row :: D, v :: V, hl, h => by
    have h0 : v.length = row.length := by simpa using h 0 (by simp)
    obtain ⟨ih₁, ih₂⟩ := sum_pick_flatten D V (by simpa using hl)
      (fun c hc => by simpa using h (c + 1) (by simpa using hc))
    refine ⟨by simp [h0, ih₁], ?_⟩
    rw [List.flatten_cons, List.flatten_cons, pick_append _ _ _ _ h0, List.sum_append, ih₂,
      List.length_cons, Finset.sum_range_succ']
    simp [add_comm]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- A selected number is at most the selected sum. -/
private theorem getD_le_sum_pick {as : List ℕ} {w : List Bool} {j : ℕ} (hj : j < as.length)
    (hw : w.getD j false = true) : as.getD j 0 ≤ (pick as w).sum := by
  rw [sum_pick]
  have h := Finset.single_le_sum (f := fun j => if w.getD j false then as.getD j 0 else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  simp only [hw, ↓reduceIte] at h
  exact h

/-- The numbers at duplicate-free selected positions sum to at most the selected sum. -/
private theorem sum_le_sum_pick {as : List ℕ} {w : List Bool} {l : List ℕ} (hl : l.Nodup)
    (hlt : ∀ j ∈ l, j < as.length) (hw : ∀ j ∈ l, w.getD j false = true) :
    (l.map fun j => as.getD j 0).sum ≤ (pick as w).sum := by
  classical
  rw [← List.sum_toFinset _ hl, sum_pick]
  calc ∑ j ∈ l.toFinset, as.getD j 0
      = ∑ j ∈ l.toFinset, if w.getD j false then as.getD j 0 else 0 :=
        Finset.sum_congr rfl fun j hj => by rw [hw j (List.mem_toFinset.mp hj)]; rfl
    _ ≤ ∑ j ∈ Finset.range as.length, if w.getD j false then as.getD j 0 else 0 :=
        Finset.sum_le_sum_of_subset fun j hj =>
          Finset.mem_range.mpr (hlt j (List.mem_toFinset.mp hj))

/-- The mask of the positions below `n` that lie in `l`. -/
private def indicator (n : ℕ) (l : List ℕ) : List Bool :=
  (List.range n).map fun j => decide (j ∈ l)

private theorem getD_indicator {n j : ℕ} {l : List ℕ} (hj : j < n) :
    (indicator n l).getD j false = decide (j ∈ l) := by
  rw [indicator, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

/-- The mask of a duplicate-free list of positions selects exactly the numbers there. -/
private theorem sum_pick_indicator {as : List ℕ} {l : List ℕ} (hl : l.Nodup)
    (hlt : ∀ j ∈ l, j < as.length) :
    (pick as (indicator as.length l)).sum = (l.map fun j => as.getD j 0).sum := by
  classical
  rw [sum_pick, ← List.sum_toFinset _ hl]
  calc ∑ j ∈ Finset.range as.length, (if (indicator as.length l).getD j false then
        as.getD j 0 else 0)
      = ∑ j ∈ Finset.range as.length, if j ∈ l.toFinset then as.getD j 0 else 0 :=
        Finset.sum_congr rfl fun j hj => by
          rw [getD_indicator (Finset.mem_range.mp hj)]
          simp
    _ = ∑ j ∈ l.toFinset, as.getD j 0 := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
        intro j hj
        exact Finset.mem_range.mpr (hlt j (List.mem_toFinset.mp hj))

/-! ### The check on decoded instances -/

/-- The certificate `(u, V, s)`: the open facilities `u`, one row `V_c` of marked facilities per
client `c`, and the unused budget `s`. -/
private abbrev Certificate := List Bool × List (List Bool) × ℕ

/-- A row `v` of marked facilities: it has as many bits as `u`, marks only facilities that `u`
opens, and marks some facility. -/
private def rowOk (u v : List Bool) : Bool :=
  decide (v.length = u.length) && (v.zip u).all (fun p => !p.1 || p.2) && v.any fun b => b

/-- The check of a certificate `(u, V, s)` against a decoded instance `(o, D, B)`. -/
private def check (i : FacilityLocationInstance) (T : Certificate) : Bool :=
  i.2.1.all (fun row => decide (row.length = i.1.length)) &&
    decide (T.1.length = i.1.length) && decide (T.2.1.length = i.2.1.length) &&
    T.2.1.all (rowOk T.1) &&
    decide ((pick (i.1 ++ (i.2.1.flatten ++ [T.2.2])) (T.1 ++ (T.2.1.flatten ++ [true]))).sum =
      i.2.2)

private theorem getD_mem {α : Type} {l : List α} {c : ℕ} (hc : c < l.length) (d : α) :
    l.getD c d ∈ l := by
  rw [List.getD_eq_getElem _ _ hc]
  exact List.getElem_mem hc

/-- A passing row marks a facility, at its first marked position, that `u` opens. -/
private theorem rowOk_spec {u v : List Bool} (h : rowOk u v = true) :
    v.length = u.length ∧ v.findIdx (fun b => b) < v.length ∧
      v.getD (v.findIdx fun b => b) false = true ∧ u.getD (v.findIdx fun b => b) false = true := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true] at h
  obtain ⟨⟨hlen, himp⟩, hany⟩ := h
  have hlt : v.findIdx (fun b => b) < v.length := List.findIdx_lt_length_of_exists hany
  have hv : v.getD (v.findIdx fun b => b) false = true := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.findIdx_getElem (w := hlt)
  have hlt' : v.findIdx (fun b => b) < u.length := hlen ▸ hlt
  have hz : v.findIdx (fun b => b) < (v.zip u).length := by simp [hlt, hlt']
  have hp := himp _ (List.getElem_mem hz)
  rw [List.getElem_zip] at hp
  rw [List.getD_eq_getElem _ _ hlt] at hv
  refine ⟨hlen, hlt, by rw [List.getD_eq_getElem _ _ hlt]; exact hv, ?_⟩
  rw [List.getD_eq_getElem _ _ hlt']
  simpa [hv] using hp

/-- **Soundness.** A passing certificate gives a well-formed instance with a plan within the
budget. -/
private theorem check_sound {i : FacilityLocationInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ FacilityLocationFeasible i := by
  classical
  obtain ⟨o, D, B⟩ := i
  obtain ⟨u, V, s⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hD, hu⟩, hV⟩, hrows⟩, hsum⟩ := h
  refine ⟨hD, ?_⟩
  -- Client `c` goes to the first facility that its row marks.
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ c, a c = (V.getD c []).findIdx fun b => b :=
    ⟨_, fun _ => rfl⟩
  have hrow (c : ℕ) (hc : c < D.length) :
      (V.getD c []).length = o.length ∧ a c < o.length ∧
        (V.getD c []).getD (a c) false = true ∧ u.getD (a c) false = true := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := rowOk_spec (hrows _ (getD_mem (hV ▸ hc) []))
    rw [← ha c] at h₂ h₃ h₄
    exact ⟨h₁.trans hu, by omega, h₃, h₄⟩
  have hDc (c : ℕ) (hc : c < D.length) : (D.getD c []).length = o.length :=
    hD _ (getD_mem hc [])
  have hassign (c : ℕ) (hc : c < D.length) : ((List.range D.length).map a).getD c 0 = a c := by
    rw [List.getD_eq_getElem _ _ (by simpa using hc)]
    simp
  obtain ⟨hflat, hsplit⟩ := sum_pick_flatten D V hV fun c hc => (hrow c hc).1.trans (hDc c hc).symm
  rw [pick_append _ _ _ _ hu, pick_append _ _ _ _ hflat] at hsum
  simp only [List.sum_append, hsplit] at hsum
  refine ⟨(List.range D.length).map a, by simp, fun c hc => ?_,
    (List.range o.length).filter fun j => decide (∃ c < D.length, a c = j),
    List.nodup_range.filter _, fun f hf => ?_, fun c hc => ?_, ?_⟩
  · rw [hassign c hc]
    exact (hrow c hc).2.1
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hf
    obtain ⟨c, hc, rfl⟩ := hf.2
    exact ⟨c, hc, hassign c hc⟩
  · rw [hassign c hc]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨(hrow c hc).2.1, c, hc, rfl⟩
  · have hopen : ((List.filter (fun j => decide (∃ c < D.length, a c = j))
        (List.range o.length)).map fun f => o.getD f 0).sum ≤ (pick o u).sum := by
      refine sum_le_sum_pick (List.nodup_range.filter _) (fun j hj => ?_) (fun j hj => ?_)
      · simp only [List.mem_filter, List.mem_range] at hj
        exact hj.1
      · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        obtain ⟨c, hc, rfl⟩ := hj.2
        exact (hrow c hc).2.2.2
    have hserve : (∑ c ∈ Finset.range D.length,
        (D.getD c []).getD (((List.range D.length).map a).getD c 0) 0) ≤
          ∑ c ∈ Finset.range D.length, (pick (D.getD c []) (V.getD c [])).sum := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hc' := Finset.mem_range.mp hc
      rw [hassign c hc']
      exact getD_le_sum_pick (by rw [hDc c hc']; exact (hrow c hc').2.1) (hrow c hc').2.2.1
    dsimp only
    simp only [pick, List.headD_cons, ↓reduceIte, List.sum_cons, List.sum_nil] at hsum
    omega

/-- The certificate of a plan: the open facilities, the facility of each client, and the unused
budget. -/
private def certificateOf (i : FacilityLocationInstance) (assign used : List ℕ) : Certificate :=
  (indicator i.1.length used,
    (List.range i.2.1.length).map fun c => indicator i.1.length [assign.getD c 0],
    i.2.2 - ((used.map fun f => i.1.getD f 0).sum +
      ∑ c ∈ Finset.range i.2.1.length, (i.2.1.getD c []).getD (assign.getD c 0) 0))

/-- **Completeness.** A well-formed instance with a plan within the budget passes the certificate
of the plan. -/
private theorem check_complete {i : FacilityLocationInstance} (hw : WellFormed i)
    {assign : List ℕ} (hassign : ∀ c < i.2.1.length, assign.getD c 0 < i.1.length)
    {used : List ℕ} (hnd : used.Nodup) (hused : ∀ f ∈ used, ∃ c < i.2.1.length, assign.getD c 0 = f)
    (hcov : ∀ c < i.2.1.length, assign.getD c 0 ∈ used)
    (hsum : (used.map fun f => i.1.getD f 0).sum +
      ∑ c ∈ Finset.range i.2.1.length, (i.2.1.getD c []).getD (assign.getD c 0) 0 ≤ i.2.2) :
    check i (certificateOf i assign used) = true := by
  obtain ⟨o, D, B⟩ := i
  dsimp only at hassign hused hcov hsum ⊢
  have hlt : ∀ f ∈ used, f < o.length := by
    intro f hf
    obtain ⟨c, hc, rfl⟩ := hused f hf
    exact hassign c hc
  have hDc (c : ℕ) (hc : c < D.length) : (D.getD c []).length = o.length :=
    hw _ (getD_mem hc [])
  have hVc (c : ℕ) (hc : c < D.length) :
      (((List.range D.length).map fun c => indicator o.length [assign.getD c 0]).getD c []) =
        indicator o.length [assign.getD c 0] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hc)]
    simp
  have hlenV (c : ℕ) (hc : c < D.length) :
      (((List.range D.length).map fun c => indicator o.length [assign.getD c 0]).getD c []).length =
        (D.getD c []).length := by
    rw [hVc c hc, hDc c hc]
    simp [indicator]
  obtain ⟨hflat, hsplit⟩ := sum_pick_flatten D _ (by simp) hlenV
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hw, by simp [indicator]⟩, by simp⟩, fun v hv => ?_⟩, ?_⟩
  · simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    have ha := hassign c hc
    have hcv := hcov c hc
    generalize assign.getD c 0 = a at ha hcv
    simp only [rowOk, indicator, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, List.length_map, List.length_range, List.zip_map', List.mem_map,
      List.mem_range]
    refine ⟨⟨trivial, ?_⟩, ⟨true, ⟨a, ha, by simp⟩, rfl⟩⟩
    rintro _ ⟨j, -, rfl⟩
    by_cases hj : j = a
    · subst hj
      simp [hcv]
    · simp [hj]
  · rw [pick_append _ _ _ _ (by simp [indicator]), pick_append _ _ _ _ hflat]
    simp only [List.sum_append, hsplit]
    rw [sum_pick_indicator hnd hlt]
    have hserve : ∑ c ∈ Finset.range D.length, (pick (D.getD c [])
        (((List.range D.length).map fun c => indicator o.length [assign.getD c 0]).getD c [])).sum =
          ∑ c ∈ Finset.range D.length, (D.getD c []).getD (assign.getD c 0) 0 := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := Finset.mem_range.mp hc
      rw [hVc c hc', ← hDc c hc', sum_pick_indicator (List.nodup_singleton _)]
      · simp
      · intro j hj
        rw [List.mem_singleton.mp hj, hDc c hc']
        exact hassign c hc'
    rw [hserve]
    simp only [pick, List.headD_cons, ↓reduceIte, List.sum_cons, List.sum_nil]
    omega

/-! ### The check on raw bit strings -/

-- Normalizing a binary payload as a finite-state scan whose state is the last bit read. Sibling
-- membership proofs that normalize payloads inside frames may carry the same glue.
private def normStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def normFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_norm_aux (p : List Bool) (q : Option Bool) :
    scan normStep normFinish q p = p ++ normFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, normStep, ih, List.cons_append]
    cases p with
    | nil => rfl
    | cons c p =>
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (show (c :: p).getLast?.isSome by simp)
      rw [List.getLast?_cons_cons, hz]
      rfl

private theorem scan_norm (p : List Bool) : scan normStep normFinish none p = normalizeNat p := by
  rw [scan_norm_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [normFinish]
  | some b => cases b <;> simp [normFinish]

private theorem polyNormalizeNat : IsPolyTime normalizeNat := by
  have h := polyScan normStep normFinish none
  rwa [show scan normStep normFinish none = normalizeNat from funext scan_norm] at h

/-- Two lists of frames with equally many frames. -/
private def sameLen (xs ys : List Bool) : Bool := all2 (fun _ _ _ => true) [] xs ys

/-- A row of assignment costs with as many entries as `o`, read on `delimit o ++ row`. -/
private def rowLenRaw (o row : List Bool) : Bool := sameLen row o

/-- A marked bit `vb` whose facility bit `ub` is open, read on `delimit c ++ delimit vb ++ ub`. -/
private def impRaw (_c vb ub : List Bool) : Bool := !vb.headD false || ub.headD false

/-- A marked bit `vb`, read on `delimit c ++ vb`. -/
private def bitRaw (_c vb : List Bool) : Bool := vb.headD false

/-- A row `v` of marked facilities, read on `delimit u ++ v`. -/
private def rowOkRaw (u v : List Bool) : Bool := all2 impRaw [] v u && anyF bitRaw [] v

/-- The SUBSET-SUM instance: the budget, then the opening costs, the assignment costs row by row,
and the unused budget, each normalized. -/
private def ssInst (x w : List Bool) : List Bool :=
  delimit (normalizeNat (afterFrame (afterFrame x))) ++
    (frameMap normStep normFinish none (firstFrame x) ++
      (frameMap normStep normFinish none (unframeBits (firstFrame (afterFrame x))) ++
        delimit (normalizeNat (afterFrame (afterFrame w)))))

/-- The mask: the open facilities, the rows of marked facilities, and `true` for the unused
budget. -/
private def ssMask (w : List Bool) : List Bool :=
  unframeBits (firstFrame w) ++ (unframeBits (unframeBits (firstFrame (afterFrame w))) ++ [true])

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF rowLenRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    sameLen (firstFrame w) (firstFrame x) &&
    sameLen (firstFrame (afterFrame w)) (firstFrame (afterFrame x)) &&
    allF rowOkRaw (firstFrame w) (firstFrame (afterFrame w)) &&
    ssCheck (ssInst x w) (ssMask w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := FacilityLocationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem decode_list_iff {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α} :
    bitDecode r = some as ↔ ∃ bs : List (List Bool), r = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode b = some a) bs as := by
  constructor
  · intro h
    change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
      List.mapM_eq_some_iff_forall₂.mp hm⟩
  · rintro ⟨bs, rfl, hf⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = some as
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hf

private theorem decode_append {α : Type} [BitstringEncoding α] {x y : List Bool}
    {a b : List α} (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (x ++ y) = some (a ++ b) := by
  obtain ⟨bs, rfl, hbs⟩ := decode_list_iff.mp hx
  obtain ⟨cs, rfl, hcs⟩ := decode_list_iff.mp hy
  exact decode_list_iff.mpr ⟨bs ++ cs, by simp, List.rel_append hbs hcs⟩

private theorem unframeBits_frames (zs : List (List Bool)) :
    unframeBits (zs.map delimit).flatten = zs.flatten := by
  induction zs with
  | nil => simp [unframeBits]
  | cons z zs ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

/-- Removing the row frames of a decoded table lists its entries row after row. -/
private theorem decode_unframe_rows {r : List Bool} {D : List (List ℕ)}
    (h : bitDecode r = some D) : bitDecode (α := List ℕ) (unframeBits r) = some D.flatten := by
  obtain ⟨rs, rfl, hf⟩ := decode_list_iff.mp h
  clear h
  rw [unframeBits_frames]
  induction hf with
  | nil => rfl
  | cons hρ _ ih => exact decode_append hρ ih

/-- Normalizing every payload of a decoded list of naturals gives its canonical encoding. -/
private theorem frameMap_norm {r : List Bool} {as : List ℕ} (h : bitDecode r = some as) :
    frameMap normStep normFinish none r = bitEncode as := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, frameMap_frames,
    Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]
  simp only [scan_norm]

private theorem encode_nats (as : List ℕ) :
    bitEncode as = as.flatMap fun a => delimit (encodeNat a) := by
  change ((as.map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

/-- A bit string that decodes as a list over a type whose decoder reads only encodings is the
encoding of that list. -/
private theorem eq_encode_of_decode_list {α : Type} [BitstringEncoding α]
    (hα : ∀ (b : List Bool) (a : α), bitDecode b = some a → b = bitEncode a) {r : List Bool}
    {as : List α} (h : bitDecode r = some as) : r = bitEncode as := by
  obtain ⟨bs, rfl, hf⟩ := decode_list_iff.mp h
  clear h
  have hbs : bs = as.map bitEncode := by
    induction hf with
    | nil => rfl
    | cons hb _ ih => rw [List.map_cons, ← hα _ _ hb, ih]
  subst hbs
  rfl

private theorem eq_encode_of_decode_bits {r u : List Bool} (h : bitDecode r = some u) :
    r = bitEncode u :=
  eq_encode_of_decode_list (fun _ _ hb => bool_eq_of_decode hb) h

private theorem eq_encode_of_decode_table {r : List Bool} {V : List (List Bool)}
    (h : bitDecode r = some V) : r = bitEncode V :=
  eq_encode_of_decode_list (fun _ _ hb => eq_encode_of_decode_bits hb) h

private theorem encode_flatten (V : List (List Bool)) :
    bitEncode V.flatten = (V.map bitEncode).flatten := by
  induction V with
  | nil => rfl
  | cons v V ih =>
    rw [List.flatten_cons, List.map_cons, List.flatten_cons, ← ih]
    change (((v ++ V.flatten).map bitEncode).map delimit).flatten =
      ((v.map bitEncode).map delimit).flatten ++ ((V.flatten.map bitEncode).map delimit).flatten
    simp

private theorem ssCheck_encodeSS (as : List ℕ) (t : ℕ) (w : List Bool) :
    ssCheck (Cslib.Complexity.Karp.encodeSS as t) w = decide ((pick as w).sum = t) := by
  rw [Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, decide_eq_true_iff]

private theorem sameLen_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {xs ys : List Bool} {as : List α} {bs : List β} (hx : bitDecode xs = some as)
    (hy : bitDecode ys = some bs) : sameLen xs ys = decide (as.length = bs.length) := by
  rw [sameLen, all2_decode hx hy (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)]
  simp

private theorem rowOkRaw_eq {ur vr u v : List Bool} (hu : bitDecode ur = some u)
    (hv : bitDecode vr = some v) : rowOkRaw ur vr = rowOk u v := by
  rw [rowOkRaw, rowOk, all2_decode hv hu (Q := fun a b => !a || b)
    (fun x y a b hx hy => by rw [bool_eq_of_decode hx, bool_eq_of_decode hy]; rfl),
    anyF_decode hv (Q := fun b => b) (fun x a hx => by rw [bool_eq_of_decode hx]; rfl)]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : FacilityLocationInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨o, D, B⟩ := i
  obtain ⟨u, V, s⟩ := T
  obtain ⟨ho, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hD, hB⟩ := decode_pair_fields hx₁
  obtain ⟨hu, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hV, hs⟩ := decode_pair_fields hw₁
  have hinst : ssInst x w = Cslib.Complexity.Karp.encodeSS (o ++ (D.flatten ++ [s])) B := by
    rw [ssInst, frameMap_norm ho, frameMap_norm (decode_unframe_rows hD),
      normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode, decodeNat_eq_of_decode hB,
      decodeNat_eq_of_decode hs, Cslib.Complexity.Karp.encodeSS, encode_nats, encode_nats]
    simp
  have hmask : ssMask w = u ++ (V.flatten ++ [true]) := by
    rw [ssMask, eq_encode_of_decode_bits hu, unframeBits_encode, eq_encode_of_decode_table hV]
    change u ++ (unframeBits (unframeBits ((V.map bitEncode).map delimit).flatten) ++ [true]) = _
    rw [unframeBits_frames, ← encode_flatten, unframeBits_encode]
  simp only [checkRaw, check]
  rw [allF_decode (P := rowLenRaw) hD (fun ρ row hρ => sameLen_decode hρ ho),
    sameLen_decode hu ho, sameLen_decode hV hD,
    allF_decode hV (fun vr v hvr => rowOkRaw_eq hu hvr), hinst, hmask, ssCheck_encodeSS]

private theorem verify_of_decode {x w : List Bool} {i : FacilityLocationInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := FacilityLocationInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun z => checkRaw (X z) (W z) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hT : IsPolyTime fun _ : List Bool => true := polyHead (polyConst [true])
  have hSame {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun z => sameLen (a z) (b z) :=
    polyAll2 (P := fun _ _ _ => true) hT (polyConst []) ha hb
  have hRowLen : IsPolyTime fun s => rowLenRaw (firstFrame s) (afterFrame s) := hSame hA hF
  have hImp : IsPolyTime fun s => impRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyHead (hA.comp hF))) (polyHead (hA.comp hA))
  have hBit : IsPolyTime fun s => bitRaw (firstFrame s) (afterFrame s) := polyHead hA
  have hRowOk : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAll2 hImp (polyConst []) hA hF) (polyAnyF hBit (polyConst []) hA)
  have hO := hX.comp hF
  have hD := (hX.comp hA).comp hF
  have hB := (hX.comp hA).comp hA
  have hU := hW.comp hF
  have hV := (hW.comp hA).comp hF
  have hS := (hW.comp hA).comp hA
  have hun : IsPolyTime unframeBits := polyBlocks _ _ _
  have hFM := polyFrameMap normStep normFinish none
  have hInst : IsPolyTime fun z => ssInst (X z) (W z) :=
    polyAppend ((hB.comp polyNormalizeNat).comp polyDelimit) (polyAppend (hO.comp hFM)
      (polyAppend ((hD.comp hun).comp hFM) ((hS.comp polyNormalizeNat).comp polyDelimit)))
  have hMask : IsPolyTime fun z => ssMask (W z) :=
    polyAppend (hU.comp hun) (polyAppend ((hV.comp hun).comp hun) (polyConst [true]))
  have hSS : IsPolyTime fun z => ssCheck (ssInst (X z) (W z)) (ssMask (W z)) :=
    (polyPair hInst hMask).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hRowLen hO hD) (hSame hU hO)) (hSame hV hD)) (polyAllF hRowOk hU hV)) hSS

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable FacilityLocationInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
        polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encode_table (V : List (List Bool)) (n : ℕ) (h : ∀ v ∈ V, v.length = n) :
    (bitEncode V).length = V.length * (6 * n + 1) := by
  induction V with
  | nil => rw [List.length_nil, Nat.zero_mul]; rfl
  | cons v V ih =>
    change (delimit (bitEncode v) ++ bitEncode V).length = _
    rw [List.length_append, length_delimit, length_bitEncode_bits, h v (by simp),
      ih fun v' hv' => h v' (by simp [hv']), List.length_cons]
    ring

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate of
a plan within the budget has at most `8 (|x| + 1)` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : FacilityLocationInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (assign used : List ℕ) :
    (bitEncode (certificateOf i assign used)).length ≤ 8 * (x.length + 1) := by
  obtain ⟨o, D, B⟩ := i
  obtain ⟨Op, r₁, rfl, hOp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Dp, Bp, rfl, hDp, hBp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have hn : o.length ≤ Op.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hOp
  have hm : D.length ≤ Dp.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hDp
  have hmn : D.length * o.length ≤ Dp.length := by
    have h := sum_le_of_decode List.length
      (fun _ _ hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hDp
    have he : D.map List.length = List.replicate D.length o.length := by
      rw [List.eq_replicate_iff]
      exact ⟨by simp, fun k hk => by
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hk
        exact hw row hrow⟩
    rw [he, List.sum_replicate, smul_eq_mul] at h
    exact h
  have hB : B.size ≤ Bp.length + 1 := decodeNat_eq_of_decode hBp ▸ size_decodeNat_le Bp
  set s := B - ((used.map fun f => o.getD f 0).sum +
    ∑ c ∈ Finset.range D.length, (D.getD c []).getD (assign.getD c 0) 0) with hs
  have hsB : s.size ≤ B.size := Nat.size_le_size (by omega)
  change (delimit (bitEncode (indicator o.length used)) ++ (delimit (bitEncode
    ((List.range D.length).map fun c => indicator o.length [assign.getD c 0])) ++
      bitEncode s)).length ≤ _
  rw [List.length_append, List.length_append, length_delimit, length_delimit,
    length_bitEncode_bits, length_encode_table _ o.length (fun v hv => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hv
      simp [indicator]), BinaryNatEncoding.length_bitEncode]
  simp only [indicator, List.length_map, List.length_range, List.length_append, length_delimit]
  nlinarith

/-- **FACILITY LOCATION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem facilityLocation_mem_NP :
    facilityLocationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 8 * (Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := FacilityLocationInstance) x with
  | none =>
    simp [facilityLocationDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [facilityLocationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, assign, -, hassign, used, hnd, hused, hcov, hsum⟩
      refine ⟨bitEncode (certificateOf i assign used), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw assign used
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hassign hnd hused hcov hsum
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.FacilityLocation
