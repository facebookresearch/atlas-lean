/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervalsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# 3SAT reduces to multiple-choice scheduling within intervals

The reduction composes the Cook–Levin reduction to dense CNF-SAT with a construction using one
processor and jobs of length two. Each clause has a job with one possible start per literal.
For each variable, a cycle of implication jobs forces its copies in the clause rows to agree.

References
* D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983), 189-203.
* B. Simons and M. Sipser, "On scheduling unit-length jobs with multiple release time/deadline
  intervals", Operations Research 32 (1984), 80-88.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals

open BitstringEncoding ComplexityTheory
open Cslib.Complexity (PolyManyOneRed)
open Cslib.Complexity.DenseSAT (CNF Clause cnfSat)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private inductive Job
  | clause (row : ℕ)
  | pick (row col : ℕ)
  | link (row col : ℕ)

private def jobsIn (n r : ℕ) : List Job :=
  .clause r :: ((List.range n).map (Job.pick r) ++ (List.range n).map (Job.link r))

private def jobs (n : ℕ) : List Job := (List.range n).flatMap (jobsIn n)

private theorem mem_jobsIn {n r : ℕ} {t : Job} :
    t ∈ jobsIn n r ↔ match t with
      | .clause i => i = r
      | .pick i j | .link i j => i = r ∧ j < n := by
  cases t <;> simp [jobsIn, eq_comm, and_comm]

@[simp] private theorem clause_mem {n r : ℕ} : Job.clause r ∈ jobs n ↔ r < n := by
  simp [jobs, List.mem_flatMap, mem_jobsIn]

@[simp] private theorem pick_mem {n r j : ℕ} : Job.pick r j ∈ jobs n ↔ r < n ∧ j < n := by
  simp [jobs, List.mem_flatMap, mem_jobsIn]

@[simp] private theorem link_mem {n r j : ℕ} : Job.link r j ∈ jobs n ↔ r < n ∧ j < n := by
  simp [jobs, List.mem_flatMap, mem_jobsIn]

private theorem jobs_nodup (n : ℕ) : (jobs n).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun r _ => ?_, List.pairwise_lt_range.imp ?_⟩
  · rw [jobsIn, List.nodup_cons]
    refine ⟨by simp, List.nodup_append.mpr ⟨?_, ?_, ?_⟩⟩
    · exact List.nodup_range.map (fun _ _ h => (Job.pick.inj h).2)
    · exact List.nodup_range.map (fun _ _ h => (Job.link.inj h).2)
    · intro t ht v hv he
      subst v
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      simp at hv
  · intro r s hrs
    change List.Disjoint (jobsIn n r) (jobsIn n s)
    rw [List.disjoint_left]
    intro t ht hs
    cases t <;> simp only [mem_jobsIn] at ht hs <;> omega

private def next (n r : ℕ) : ℕ := if r + 1 < n then r + 1 else 0

private theorem next_lt {n r : ℕ} (hr : r < n) : next n r < n := by
  unfold next
  split <;> omega

private theorem next_inj {n r s : ℕ} (hr : r < n) (hs : s < n)
    (h : next n r = next n s) : r = s := by
  unfold next at h
  split at h <;> split at h <;> omega

private theorem cycle_constant {n : ℕ} {a : ℕ → Bool}
    (h : ∀ r < n, a r = true → a (next n r) = true) {r : ℕ} (hr : r < n) : a r = a 0 := by
  have propagate (i k : ℕ) (hk : i + k < n) (hi : a i = true) : a (i + k) = true := by
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      have hh := h (i + k) (by omega) (ih (by omega))
      have he : next n (i + k) = i + (k + 1) := by
        rw [next, ite_eq_left (by omega)]
        omega
      rwa [he] at hh
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro ha
    have hr' := propagate r (n - 1 - r) (by omega) ha
    have hlast : r + (n - 1 - r) = n - 1 := by omega
    rw [hlast] at hr'
    simpa [next, show ¬ n - 1 + 1 < n by omega] using h (n - 1) (by omega) hr'
  · intro ha
    simpa using propagate 0 r (by omega) ha

private def cell (n r j : ℕ) : ℕ := r * (n + 1) + j

private theorem cell_inj {n r j s k : ℕ} (hj : j ≤ n) (hk : k ≤ n)
    (h : cell n r j = cell n s k) : r = s ∧ j = k := by
  have bound {a b : ℕ} (hab : a < b) :
      a * (n + 1) + n < b * (n + 1) := by
    have hm := Nat.mul_le_mul_right (n + 1) (show a + 1 ≤ b by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  unfold cell at h
  have hrow : r = s := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · have := bound hl
      omega
    · have := bound hl
      omega
  subst s
  exact ⟨rfl, by omega⟩

private def slot (n r j d : ℕ) : ℕ := 8 * cell n r j + d

private def side (b : Bool) : ℕ := if b then 0 else 4

private def literal (φ : CNF) (r j : ℕ) : Option Bool :=
  (((φ[r]?).getD [])[j]?).join

private def choices (n : ℕ) (φ : CNF) : Job → List ℕ
  | .clause r =>
    if r < φ.length then
      (List.range n).filterMap fun j => (literal φ r j).map fun b => slot n r j (side b)
    else [slot n r n 0, slot n r n 4]
  | .pick r j => [slot n r j 1, slot n r j 5]
  | .link r j => [slot n r j 6, slot n (next n r) j 2]

private def instanceOf (n : ℕ) (φ : CNF) : MultipleChoiceSchedulingWithinIntervalsInstance :=
  (1, 2, (jobs n).map fun t => (choices n φ t).map fun a => (a, a + 2))

private def Placement (n : ℕ) (φ : CNF) (s : Job → ℕ) : Prop :=
  (∀ t ∈ jobs n, s t ∈ choices n φ t) ∧
    ∀ t ∈ jobs n, ∀ v ∈ jobs n, ∀ u,
      s t ≤ u → u < s t + 2 → s v ≤ u → u < s v + 2 → t = v

private theorem feasible_iff (n : ℕ) (φ : CNF) :
    MultipleChoiceSchedulingWithinIntervalsFeasible (instanceOf n φ) ↔ ∃ s, Placement n φ s := by
  classical
  let T := (instanceOf n φ).2.2
  have hlen : T.length = (jobs n).length := List.length_map _
  let key (i : Fin T.length) : Job := (jobs n).get (Fin.cast hlen i)
  have hmem (i : Fin T.length) : key i ∈ jobs n := List.get_mem ..
  have hsurj (t : Job) (ht : t ∈ jobs n) : ∃ i, key i = t := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht
    exact ⟨Fin.cast hlen.symm i, hi⟩
  have hinj : Function.Injective key := fun i j h =>
    Fin.ext (congrArg (fun j : Fin (jobs n).length => j.val)
      (List.nodup_iff_injective_get.mp (jobs_nodup n) h))
  have hget (i : Fin T.length) : T[i] = (choices n φ (key i)).map fun a => (a, a + 2) := by
    change ((jobs n).map _)[i.val] = _
    rw [List.getElem_map]
    rfl
  have hstart (i : Fin T.length) (a : ℕ) :
      (∃ I ∈ T[i], I.1 ≤ a ∧ a + 2 ≤ I.2) ↔ a ∈ choices n φ (key i) := by
    rw [hget]
    constructor
    · rintro ⟨_, hI, h₁, h₂⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hI
      have : a = b := by dsimp at h₁ h₂; omega
      rwa [this]
    · intro ha
      exact ⟨(a, a + 2), List.mem_map.mpr ⟨a, ha, rfl⟩, le_rfl, le_rfl⟩
  change (∃ s : Fin T.length → ℕ, _ ∧ ∀ i, ∃ I ∈ T[i], I.1 ≤ s i ∧ s i + 2 ≤ I.2) ↔ _
  simp only [hstart]
  constructor
  · rintro ⟨s, hcap, hallowed⟩
    let time (t : Job) := if h : t ∈ jobs n then s (hsurj t h).choose else 0
    have htime (i : Fin T.length) : time (key i) = s i := by
      dsimp only [time]
      rw [dite_eq_left (hmem i), hinj (hsurj _ (hmem i)).choose_spec]
    refine ⟨time, ?_, ?_⟩
    · intro t ht
      obtain ⟨i, rfl⟩ := hsurj t ht
      rw [htime]
      exact hallowed i
    · intro t ht v hv u h₁ h₂ h₃ h₄
      obtain ⟨i, rfl⟩ := hsurj t ht
      obtain ⟨j, rfl⟩ := hsurj v hv
      rw [htime] at h₁ h₂ h₃ h₄
      refine congrArg key (Finset.card_le_one.mp (hcap u) i ?_ j ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₃, h₄⟩
  · rintro ⟨s, ha, hd⟩
    refine ⟨s ∘ key, ?_, fun i => ha _ (hmem i)⟩
    intro u
    apply Finset.card_le_one.mpr
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi hj
    exact hinj (hd _ (hmem i) _ (hmem j) u hi.1 hi.2 hj.1 hj.2)

private theorem instanceOf_wellFormed (n : ℕ) (φ : CNF) : WellFormed (instanceOf n φ) := by
  simp [WellFormed, instanceOf]

private theorem sound {n : ℕ} {φ : CNF} (hrows : φ.length ≤ n)
    (hs : ∃ s, Placement n φ s) : ∃ a, cnfSat φ a := by
  obtain ⟨s, ha, hd⟩ := hs
  let val (r j : ℕ) : Bool := decide (s (.pick r j) = slot n r j 5)
  have selected {r j} (hr : r < n) (hj : j < n) :
      s (.pick r j) = slot n r j (side (!(val r j)) + 1) := by
    have h := ha (.pick r j) (pick_mem.mpr ⟨hr, hj⟩)
    simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · have hne : slot n r j 1 ≠ slot n r j 5 := by unfold slot; omega
      simp [val, h, hne, side]
    · simp [val, h, side]
  have allowed {t : Job} {r j d : ℕ} {b : Bool} (ht : t ∈ jobs n)
      (hr : r < n) (hj : j < n) (hne : t ≠ .pick r j) (hoff : d = 0 ∨ d = 2)
      (he : s t = slot n r j (side b + d)) : val r j = b := by
    by_contra hv
    have hneg : (!(val r j)) = b := by cases b <;> cases h : val r j <;> simp_all
    have hp := selected hr hj
    rw [hneg] at hp
    apply hne
    refine hd t ht (.pick r j) (pick_mem.mpr ⟨hr, hj⟩)
      (max (s t) (s (.pick r j))) (Nat.le_max_left ..) ?_ (Nat.le_max_right ..) ?_
    all_goals rw [he, hp]; unfold slot; omega
  have advance (j : ℕ) (hj : j < n) (r : ℕ) (hr : r < n) (h : val r j = true) :
      val (next n r) j = true := by
    have ht : Job.link r j ∈ jobs n := link_mem.mpr ⟨hr, hj⟩
    have hv := ha (.link r j) ht
    simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with hl | hl
    · have hb := allowed (b := false) ht hr hj (by simp) (Or.inr rfl) hl
      simp [h] at hb
    · exact allowed (b := true) ht (next_lt hr) hj (by simp) (Or.inr rfl) hl
  refine ⟨List.ofFn fun j : Fin n => val 0 j, ?_⟩
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
  have ht : Job.clause r ∈ jobs n := clause_mem.mpr (by omega)
  have hv := ha (.clause r) ht
  simp only [choices, hr, ↓reduceIte, List.mem_filterMap] at hv
  obtain ⟨j, hj, hb⟩ := hv
  rw [List.mem_range] at hj
  cases h : literal φ r j with
  | none => simp [h] at hb
  | some b =>
    simp only [h, Option.map_some, Option.some.injEq] at hb
    have hv := allowed (r := r) (j := j) (d := 0) ht (by omega) hj (by simp)
      (Or.inl rfl) (by simpa using hb.symm)
    refine ⟨j, b, ?_, ?_⟩
    · simpa only [literal, List.getElem?_eq_getElem hr, Option.getD_some,
        Option.join_eq_some_iff] using h
    · rw [List.getElem?_eq_getElem (by simpa using hj)]
      simp [← cycle_constant (advance j hj) (r := r) (by omega), hv]

private def role : Job → ℕ
  | .clause _ => 0
  | .pick _ _ => 1
  | .link _ _ => 2

private def offset (b : Bool) (d : ℕ) : ℕ := side (if d = 1 then !b else b) + d

private theorem offset_le (b : Bool) {d : ℕ} (hd : d ≤ 2) : offset b d ≤ 6 := by
  cases b <;> unfold offset side <;> split <;> simp_all <;> omega

private theorem role_eq_of_overlap (b : Bool) {d e z : ℕ} (hd : d ≤ 2) (he : e ≤ 2)
    (h₁ : offset b d ≤ z) (h₂ : z < offset b d + 2)
    (h₃ : offset b e ≤ z) (h₄ : z < offset b e + 2) : d = e := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  have he' : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases hd' with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;> cases b <;>
    dsimp [offset, side] at h₁ h₂ h₃ h₄ <;> omega

private theorem complete {n : ℕ} {φ : CNF} (hwidth : ∀ c ∈ φ, c.length ≤ n)
    (hs : ∃ a, cnfSat φ a) : ∃ s, Placement n φ s := by
  classical
  obtain ⟨a, ha⟩ := hs
  let val (j : ℕ) := a[j]?.getD false
  have witness (r : ℕ) (hr : r < φ.length) :
      ∃ j < n, literal φ r j = some (val j) := by
    obtain ⟨j, b, hj, hab⟩ := ha φ[r] (List.getElem_mem hr)
    have hj' : j < φ[r].length := List.getElem?_eq_some_iff.mp hj |>.1
    exact ⟨j, lt_of_lt_of_le hj' (hwidth _ (List.getElem_mem hr)), by
      simp [literal, List.getElem?_eq_getElem hr, hj, val, hab]⟩
  let col (r : ℕ) := if h : r < φ.length then (witness r h).choose else n
  let loc : Job → ℕ × ℕ
    | .clause r => (r, col r)
    | .pick r j => (r, j)
    | .link r j => (if val j then next n r else r, j)
  have col_le (r : ℕ) : col r ≤ n := by
    unfold col
    split
    · rename_i hr
      exact Nat.le_of_lt (witness r hr).choose_spec.1
    · exact le_rfl
  have loc_le (t : Job) (ht : t ∈ jobs n) : (loc t).2 ≤ n := by
    cases t with
    | clause r => exact col_le r
    | pick r j => exact Nat.le_of_lt (pick_mem.mp ht).2
    | link r j => exact Nat.le_of_lt (link_mem.mp ht).2
  let s (t : Job) := slot n (loc t).1 (loc t).2 (offset (val (loc t).2) (role t))
  refine ⟨s, ?_, ?_⟩
  · intro t ht
    cases t with
    | clause r =>
      simp only [choices, s, loc, role, offset, Nat.zero_ne_one, ↓reduceIte, Nat.add_zero]
      split
      · rename_i hr
        exact List.mem_filterMap.mpr ⟨col r, List.mem_range.mpr (by
          simpa only [col, dite_eq_left hr] using (witness _ hr).choose_spec.1), by
          have hh : literal φ r (col r) = some (val (col r)) :=
            by simpa only [col, dite_eq_left hr] using (witness _ hr).choose_spec.2
          simp [hh]⟩
      · rename_i hr
        simp only [col, dite_eq_right hr]
        cases val n <;> simp [side]
    | pick r j => cases h : val j <;> simp [s, loc, role, offset, choices, h, side]
    | link r j => cases h : val j <;> simp [s, loc, role, offset, choices, h, side]
  · intro t ht v hv u h₁ h₂ h₃ h₄
    have hrole (q : Job) : role q ≤ 2 := by cases q <;> simp [role]
    have hbound₁ := offset_le (val (loc t).2) (hrole t)
    have hbound₂ := offset_le (val (loc v).2) (hrole v)
    simp only [s, slot] at h₁ h₂ h₃ h₄
    have he : cell n (loc t).1 (loc t).2 = cell n (loc v).1 (loc v).2 := by omega
    obtain ⟨hr, hc⟩ := cell_inj (loc_le t ht) (loc_le v hv) he
    have h₀ : 8 * cell n (loc t).1 (loc t).2 ≤ u := by omega
    rw [← he, ← hc] at h₃ h₄
    have hh := role_eq_of_overlap (val (loc t).2) (hrole t) (hrole v)
      (z := u - 8 * cell n (loc t).1 (loc t).2)
      (by omega) (by omega) (by omega) (by omega)
    cases t <;> cases v <;> simp only [role] at hh <;> try omega
    · exact congrArg Job.clause hr
    · exact congrArg₂ Job.pick hr hc
    · rename_i r j r' j'
      change j = j' at hc
      subst j'
      change (if val j then next n r else r) = (if val j then next n r' else r') at hr
      apply congrArg (fun i => Job.link i j)
      by_cases hj : val j = true
      · simp only [ite_eq_left hj] at hr
        exact next_inj (link_mem.mp ht).1 (link_mem.mp hv).1 hr
      · simpa only [ite_eq_right hj] using hr

private theorem feasible_iff_sat {n : ℕ} {φ : CNF} (hrows : φ.length ≤ n)
    (hwidth : ∀ c ∈ φ, c.length ≤ n) :
    MultipleChoiceSchedulingWithinIntervalsFeasible (instanceOf n φ) ↔ ∃ a, cnfSat φ a :=
  (feasible_iff n φ).trans ⟨sound hrows, complete hwidth⟩


/-! ### Enumerating rows and columns in polynomial time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyEncode polyDecode polySize polyLengthLe)
open Computability (encodeNat decodeNat decode_encodeNat)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode

open MetaMathlibExt.Complexity.NPComplete.Partition in
private theorem polyBinaryLength : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  let one (_ : Unit) (_ : Bool) := ((), delimit (encodeNat 1))
  have emit (x : Bits) :
      scan one (fun _ => []) () x = bitEncode (List.replicate x.length (1 : ℕ)) := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      simp only [scan, one, List.length_cons, List.replicate_succ, bitEncode_eq_flatMap,
        List.flatMap_cons] at ih ⊢
      rw [ih, BinaryNatEncoding.bitEncode_nat]
  have h := ((polyScan one (fun _ => []) ()).comp
    MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
  convert h using 2 with x
  simp [Function.comp_def, emit, reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS,
    List.sum_replicate]

private theorem polyAdd {f g : Bits → ℕ}
    (hf : IsPolyTime fun x => encodeNat (f x)) (hg : IsPolyTime fun x => encodeNat (g x)) :
    IsPolyTime fun x => encodeNat (f x + g x) := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem polyMul {f g : Bits → ℕ}
    (hf : IsPolyTime fun x => encodeNat (f x)) (hg : IsPolyTime fun x => encodeNat (g x)) :
    IsPolyTime fun x => encodeNat (f x * g x) := by
  simpa only [decode_encodeNat] using polyEncodeMul hf hg

-- The remaining counter and the immutable context determine how much space is reserved for
-- future output. One counter step releases a polynomial upper bound on one output fragment.
private def loopState (p : Polynomial ℕ) (x fuel out : Bits) : Bits :=
  delimit x ++ delimit fuel ++ delimit out ++ List.replicate (p.eval (x.length + fuel.length)) false

private theorem polyLoopState (p : Polynomial ℕ) {x fuel out : Bits → Bits}
    (hx : IsPolyTime x) (hf : IsPolyTime fuel) (ho : IsPolyTime out) :
    IsPolyTime fun s => loopState p (x s) (fuel s) (out s) := by
  have hp := (polyAppend hx hf).comp (polySize p)
  simpa only [loopState, List.append_assoc, Function.comp_def, List.length_append] using
    polyPack hx (polyPack hf (polyPack ho hp))

private def candidate (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let x := firstFrame s
  let y := afterFrame s
  let fuel := (firstFrame y).tail
  loopState p x fuel (f x fuel.length ++ firstFrame (afterFrame y))

private def loopStep (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  if (firstFrame (afterFrame s)).isEmpty then s
  else if decide ((candidate p f s).length ≤ s.length) then candidate p f s else s

private theorem polyLoopStep (p : Polynomial ℕ) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) :
    IsPolyTime (loopStep p f) := by
  have hFuel := (polyAfterFrame.comp polyFirstFrame).comp polyTail
  have hEmit := (polyPack polyFirstFrame hFuel).comp hf
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] at hEmit
  have hCandidate : IsPolyTime (candidate p f) :=
    polyLoopState p polyFirstFrame hFuel
      (polyAppend hEmit ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame))
  exact polyIte ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty) polyId
    (polyIte ((polyPair polyId hCandidate).comp polyLengthLe) hCandidate polyId)

private noncomputable def reserve (q : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X * q.comp (Polynomial.C 2 * Polynomial.X + 1)

private theorem eval_reserve (q : Polynomial ℕ) (m : ℕ) :
    (reserve q).eval m = 2 * m * q.eval (2 * m + 1) := by
  simp [reserve, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_add]

private theorem loopRun {q : Polynomial ℕ} {f : Bits → ℕ → Bits}
    (hlen : ∀ s, (f (firstFrame s) (afterFrame s).length).length ≤ q.eval s.length)
    (x fuel out : Bits) {k : ℕ} (hk : fuel.length ≤ k) :
    (loopStep (reserve q) f)^[k] (loopState (reserve q) x fuel out) =
      loopState (reserve q) x [] ((List.range fuel.length).flatMap (f x) ++ out) := by
  induction fuel generalizing k out with
  | nil =>
    have hfix : loopStep (reserve q) f (loopState (reserve q) x [] out) =
        loopState (reserve q) x [] out := by simp [loopStep, loopState, List.append_assoc]
    simpa using Function.iterate_fixed hfix k
  | cons b fuel ih =>
    have hk₀ : k ≠ 0 := by simp only [List.length_cons] at hk; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
    let m := x.length + fuel.length
    have hm : x.length + (b :: fuel).length = m + 1 := by simp [m, Nat.add_assoc]
    have hf : (f x fuel.length).length ≤ q.eval (2 * m + 1) := by
      refine le_trans (by simpa using hlen (delimit x ++ fuel)) (TM2Composition.eval_mono q ?_)
      dsimp [m]
      omega
    have hp : (reserve q).eval m + 2 * (f x fuel.length).length ≤ (reserve q).eval (m + 1) := by
      simp only [eval_reserve]
      calc
        _ ≤ (2 * m + 2) * q.eval (2 * m + 1) := by
          rw [Nat.add_mul]
          omega
        _ ≤ _ := by
          have h : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [h]
          exact Nat.mul_le_mul_left _ (TM2Composition.eval_mono q (by omega))
    have hfits : (loopState (reserve q) x fuel (f x fuel.length ++ out)).length ≤
        (loopState (reserve q) x (b :: fuel) out).length := by
      simp only [loopState, List.length_append, List.length_replicate, length_delimit]
      rw [hm]
      change _ + (reserve q).eval m ≤ _
      simp only [List.length_cons]
      omega
    have hstep : loopStep (reserve q) f (loopState (reserve q) x (b :: fuel) out) =
        loopState (reserve q) x fuel (f x fuel.length ++ out) := by
      have hcand : candidate (reserve q) f (loopState (reserve q) x (b :: fuel) out) =
          loopState (reserve q) x fuel (f x fuel.length ++ out) := by
        simp [candidate, loopState, List.append_assoc]
      have hactive :
          (firstFrame (afterFrame (loopState (reserve q) x (b :: fuel) out))).isEmpty = false := by
        simp [loopState, List.append_assoc]
      simp [loopStep, hactive, hcand, hfits]
    rw [Function.iterate_succ_apply, hstep, ih _ (by simpa using hk)]
    simp [List.range_succ]

private theorem polyTabulate {fuel : Bits → Bits} {f : Bits → ℕ → Bits}
    (hu : IsPolyTime fuel) (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) :
    IsPolyTime fun x => (List.range (fuel x).length).flatMap (f x) := by
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hf
  let p := reserve q
  have hinit := polyLoopState p polyId hu (polyConst [])
  have hiter := IsPolyTime.iterate (polyLoopStep p hf) 0 (fun s => by
    simp only [length_bitEncode_bits, Nat.add_zero, loopStep, decide_eq_true_eq]
    split_ifs <;> omega)
  have hout := ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  convert (hinit.comp hiter).comp hout using 2 with x
  simp only [Function.comp_apply, id_eq]
  rw [loopRun hq x (fuel x) [] (by
    simp only [length_bitEncode_bits, loopState, List.length_append, length_delimit]
    omega)]
  simp [loopState, List.append_assoc]

/-! ### Reading dense CNF input -/

private def payload (c : Clause) : Bits := c.flatMap fun o => delimit o.toList

private def lifted (s : Bits) : Bits := s.flatMap fun b => [true, b]

private theorem lifted_close (s : Bits) : lifted s ++ [false] = delimit s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change true :: b :: (lifted s ++ [false]) = true :: b :: delimit s
    rw [ih]

private def parseStep : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, lifted (delimit []))
  | some true, b => (none, lifted (delimit [!b]))

private def parse : Bits → Bits := scan parseStep (fun _ => [false]) none

private theorem parse_aux (x : Bits) (cur : Clause) :
    ∃ tail : Clause, lifted (payload cur.reverse) ++ parse x =
      (Cslib.Complexity.DenseSAT.decodeAux x cur).flatMap (delimit ∘ payload) ++
        delimit (payload tail) := by
  induction x, cur using Cslib.Complexity.DenseSAT.decodeAux.induct with
  | case1 x cur ih =>
    obtain ⟨tail, ht⟩ := ih
    refine ⟨tail, ?_⟩
    change lifted (payload cur.reverse) ++ ([false] ++ parse x) =
      _
    simp only [Cslib.Complexity.DenseSAT.decodeAux, List.flatMap_cons, Function.comp_apply]
    rw [← List.append_assoc, lifted_close, List.append_assoc]
    exact congrArg (delimit (payload cur.reverse) ++ ·) (by simpa [payload, lifted] using ht)
  | case2 x cur ih =>
    obtain ⟨tail, ht⟩ := ih
    exact ⟨tail, by
      simpa [parse, scan, parseStep, Cslib.Complexity.DenseSAT.decodeAux, payload, lifted,
        List.flatMap_append, List.append_assoc] using ht⟩
  | case3 b x cur ih =>
    obtain ⟨tail, ht⟩ := ih
    exact ⟨tail, by
      simpa [parse, scan, parseStep, Cslib.Complexity.DenseSAT.decodeAux, payload, lifted,
        List.flatMap_append, List.append_assoc] using ht⟩
  | case4 x cur h₀ h₁ h₂ =>
    have hs : x = [] ∨ ∃ b, x = [b] := by
      cases x with
      | nil => exact Or.inl rfl
      | cons b t =>
        cases t with
        | nil => exact Or.inr ⟨b, rfl⟩
        | cons b' t =>
          cases b
          · cases b'
            · exact (h₀ t rfl).elim
            · exact (h₁ t rfl).elim
          · exact (h₂ b' t rfl).elim
    refine ⟨cur.reverse, ?_⟩
    rw [Cslib.Complexity.DenseSAT.decodeAux.eq_4 _ _ h₀ h₁ h₂]
    rcases hs with rfl | ⟨b, rfl⟩ <;> exact lifted_close _

private theorem parse_eq (x : Bits) :
    ∃ tail : Clause, parse x =
      (((Cslib.Complexity.DenseSAT.decodeCNF x ++ [tail]).map payload).map delimit).flatten := by
  obtain ⟨tail, ht⟩ := parse_aux x []
  exact ⟨tail, by simpa [Cslib.Complexity.DenseSAT.decodeCNF, payload, List.flatMap_map,
    List.map_append, List.flatten_append, List.flatMap_def, Function.comp_def, lifted] using ht⟩

private theorem frameAt_frames (ps : List Bits) (j : ℕ) :
    frameAt (encodeNat j) (ps.map delimit).flatten = ps[j]?.getD [] := by
  simp [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat, List.getD_eq_getElem?_getD]

private theorem parse_row (x : Bits) (r : ℕ) :
    frameLt (encodeNat (r + 1)) (parse x) =
      decide (r < (Cslib.Complexity.DenseSAT.decodeCNF x).length) := by
  obtain ⟨tail, ht⟩ := parse_eq x
  simp only [ht, frameLt, undelimitBlocks_flatten_delimit, decode_encodeNat, List.length_map,
    List.length_append, List.length_singleton, Nat.add_lt_add_iff_right]

private theorem parse_literal (x : Bits) {r : ℕ}
    (hr : r < (Cslib.Complexity.DenseSAT.decodeCNF x).length) (j : ℕ) :
    frameAt (encodeNat j) (frameAt (encodeNat r) (parse x)) =
      (literal (Cslib.Complexity.DenseSAT.decodeCNF x) r j).toList := by
  obtain ⟨tail, he⟩ := parse_eq x
  rw [he, frameAt_frames]
  have hrow := List.getElem?_eq_getElem (l := Cslib.Complexity.DenseSAT.decodeCNF x) hr
  rw [List.getElem?_map, List.getElem?_append_left (by simpa using hr), hrow]
  simp only [Option.map_some, Option.getD_some, payload, List.flatMap_def]
  change frameAt (encodeNat j)
    ((List.map (delimit ∘ Option.toList) (Cslib.Complexity.DenseSAT.decodeCNF x)[r]).flatten) = _
  rw [← List.map_map, frameAt_frames, List.getElem?_map]
  unfold literal
  rw [hrow]
  simp only [Option.getD_some]
  cases ((Cslib.Complexity.DenseSAT.decodeCNF x)[r])[j]? <;> rfl

private theorem rows_le (x : Bits) (cur : Clause) :
    (Cslib.Complexity.DenseSAT.decodeAux x cur).length ≤ x.length := by
  induction x, cur using Cslib.Complexity.DenseSAT.decodeAux.induct with
  | case1 x cur ih => simp only [Cslib.Complexity.DenseSAT.decodeAux, List.length_cons]; omega
  | case2 x cur ih => simp only [Cslib.Complexity.DenseSAT.decodeAux, List.length_cons]; omega
  | case3 b x cur ih => simp only [Cslib.Complexity.DenseSAT.decodeAux, List.length_cons]; omega
  | case4 x cur h₀ h₁ h₂ => simp [Cslib.Complexity.DenseSAT.decodeAux.eq_4 _ _ h₀ h₁ h₂]

/-! ### Emitting exact-length intervals -/

private def intervalBits (a : ℕ) : Bits := delimit (delimit (encodeNat a) ++ encodeNat (a + 2))

private theorem polyInterval {a : Bits → ℕ} (ha : IsPolyTime fun s => encodeNat (a s)) :
    IsPolyTime fun s => intervalBits (a s) :=
  (polyPack ha (polyAdd ha (polyConst (encodeNat 2)))).comp polyDelimit

private theorem polySlot {n r j : Bits → ℕ} (hn : IsPolyTime fun s => encodeNat (n s))
    (hr : IsPolyTime fun s => encodeNat (r s)) (hj : IsPolyTime fun s => encodeNat (j s))
    (d : ℕ) : IsPolyTime fun s => encodeNat (slot (n s) (r s) (j s) d) :=
  polyAdd (polyMul (polyConst (encodeNat 8))
    (polyAdd (polyMul hr (polyAdd hn (polyConst (encodeNat 1)))) hj)) (polyConst (encodeNat d))

private theorem polyNext {n r : Bits → ℕ} (hn : IsPolyTime fun s => encodeNat (n s))
    (hr : IsPolyTime fun s => encodeNat (r s)) :
    IsPolyTime fun s => encodeNat (next (n s) (r s)) := by
  have hs := polyAdd hr (polyConst (encodeNat 1))
  have hlt := polyNatLt hs hn
  simp only [decode_encodeNat] at hlt
  convert polyIte hlt hs (polyConst (encodeNat 0)) using 2 with s
  unfold next
  simp only [decide_eq_true_eq]
  split <;> rfl

private def literalBits (x : Bits) (r j : ℕ) : Bits :=
  let v := frameAt (encodeNat j) (frameAt (encodeNat r) (parse x))
  if v.isEmpty then [] else intervalBits (slot x.length r j (side (v.headD false)))

private theorem polyLiteral {x r j : Bits → Bits} (hx : IsPolyTime x)
    (hr : IsPolyTime r) (hj : IsPolyTime j) :
    IsPolyTime fun s => literalBits (x s) ((r s).length) ((j s).length) := by
  have hn := hx.comp polyBinaryLength
  have hr' := hr.comp polyBinaryLength
  have hj' := hj.comp polyBinaryLength
  have hp : IsPolyTime parse := polyScan parseStep (fun _ => [false]) none
  have hv := polyFrameAt hj' (polyFrameAt hr' (hx.comp hp))
  convert polyIte (hv.comp polyIsEmpty) (polyConst [])
    (polyIte (polyHead hv) (polyInterval (polySlot hn hr' hj' 0))
      (polyInterval (polySlot hn hr' hj' 4))) using 2 with s
  simp only [literalBits, side, Function.comp_apply]
  split
  · rfl
  · split <;> rfl

private def clauseBits (x : Bits) (r : ℕ) : Bits :=
  delimit (if frameLt (encodeNat (r + 1)) (parse x) then
    (List.range x.length).flatMap (literalBits x r)
  else intervalBits (slot x.length r x.length 0) ++ intervalBits (slot x.length r x.length 4))

private theorem polyClause :
    IsPolyTime fun s => clauseBits (firstFrame s) (afterFrame s).length := by
  have hx := polyFirstFrame
  have hn := hx.comp polyBinaryLength
  have hr := polyAfterFrame.comp polyBinaryLength
  have hp : IsPolyTime parse := polyScan parseStep (fun _ => [false]) none
  have hh := polyFrameLt (polyAdd hr (polyConst (encodeNat 1))) (hx.comp hp)
  have body := polyTabulate (f := fun s j => literalBits (firstFrame s) (afterFrame s).length j) hx
    (polyLiteral (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame)
      polyAfterFrame)
  exact (polyIte hh body
    (polyAppend (polyInterval (polySlot hn hr hn 0)) (polyInterval (polySlot hn hr hn 4)))).comp
      polyDelimit

private def pickBits (n r j : ℕ) : Bits :=
  delimit (intervalBits (slot n r j 1) ++ intervalBits (slot n r j 5))

private def linkBits (n r j : ℕ) : Bits :=
  delimit (intervalBits (slot n r j 6) ++ intervalBits (slot n (next n r) j 2))

private theorem polyPick {n r j : Bits → ℕ} (hn : IsPolyTime fun s => encodeNat (n s))
    (hr : IsPolyTime fun s => encodeNat (r s)) (hj : IsPolyTime fun s => encodeNat (j s)) :
    IsPolyTime fun s => pickBits (n s) (r s) (j s) :=
  (polyAppend (polyInterval (polySlot hn hr hj 1)) (polyInterval (polySlot hn hr hj 5))).comp
    polyDelimit

private theorem polyLink {n r j : Bits → ℕ} (hn : IsPolyTime fun s => encodeNat (n s))
    (hr : IsPolyTime fun s => encodeNat (r s)) (hj : IsPolyTime fun s => encodeNat (j s)) :
    IsPolyTime fun s => linkBits (n s) (r s) (j s) :=
  (polyAppend (polyInterval (polySlot hn hr hj 6))
    (polyInterval (polySlot hn (polyNext hn hr) hj 2))).comp polyDelimit

private def rowBits (x : Bits) (r : ℕ) : Bits :=
  clauseBits x r ++ (List.range x.length).flatMap (pickBits x.length r) ++
    (List.range x.length).flatMap (linkBits x.length r)

private theorem polyRow : IsPolyTime fun s => rowBits (firstFrame s) (afterFrame s).length := by
  have hn := (polyFirstFrame.comp polyFirstFrame).comp polyBinaryLength
  have hr := (polyFirstFrame.comp polyAfterFrame).comp polyBinaryLength
  have hj := polyAfterFrame.comp polyBinaryLength
  exact polyAppend (polyAppend polyClause (polyTabulate polyFirstFrame (polyPick hn hr hj)))
    (polyTabulate polyFirstFrame (polyLink hn hr hj))

private def reduce (x : Bits) : Bits :=
  delimit (encodeNat 1) ++ (delimit (encodeNat 2) ++ (List.range x.length).flatMap (rowBits x))

private theorem polyReduce : IsPolyTime reduce :=
  polyAppend (polyConst _) (polyAppend (polyConst _) (polyTabulate polyId polyRow))

private theorem encode_choices (as : List ℕ) :
    bitEncode (as.map fun a => (a, a + 2)) = as.flatMap intervalBits := by
  simp only [bitEncode_eq_flatMap, List.flatMap_map]
  rfl

private theorem emitted_clause (x : Bits) (r : ℕ) :
    clauseBits x r =
      delimit (bitEncode ((choices x.length (Cslib.Complexity.DenseSAT.decodeCNF x)
        (.clause r)).map fun a => (a, a + 2))) := by
  unfold clauseBits
  rw [parse_row, encode_choices]
  simp only [choices, decide_eq_true_eq]
  split_ifs with hr
  · congr 1
    generalize List.range x.length = js
    induction js with
    | nil => rfl
    | cons j js ih =>
      have h := parse_literal x hr j
      cases he : literal (Cslib.Complexity.DenseSAT.decodeCNF x) r j <;>
        simp [literalBits, h, he, ih]
  · simp

private theorem emitted_row (x : Bits) (r : ℕ) :
    rowBits x r = (jobsIn x.length r).flatMap fun t =>
      delimit (bitEncode ((choices x.length (Cslib.Complexity.DenseSAT.decodeCNF x) t).map
        fun a => (a, a + 2))) := by
  simp only [rowBits, jobsIn, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
    emitted_clause, encode_choices, choices, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

private theorem encode_instance (m l : ℕ) (ts : List (List (ℕ × ℕ))) :
    bitEncode ((m, l, ts) : MultipleChoiceSchedulingWithinIntervalsInstance) =
      delimit (encodeNat m) ++ (delimit (encodeNat l) ++ bitEncode ts) := rfl

private theorem reduce_eq (x : Bits) :
    reduce x =
      bitEncode (instanceOf x.length (Cslib.Complexity.DenseSAT.decodeCNF x)) := by
  rw [instanceOf, encode_instance, bitEncode_eq_flatMap, jobs]
  simp only [reduce, List.flatMap_map, List.flatMap_assoc]
  exact congrArg (fun bits => delimit (encodeNat 1) ++ (delimit (encodeNat 2) ++ bits))
    (List.flatMap_congr fun r _ => emitted_row x r)

private theorem denseSat_reduces :
    PolyManyOneRed Cslib.Complexity.DenseSAT.denseSatDec
      multipleChoiceSchedulingWithinIntervalsDec := by
  refine ⟨reduce, polyReduce, fun x => ?_⟩
  classical
  rw [Bool.eq_iff_iff, Cslib.Complexity.DenseSAT.denseSatDec, decide_eq_true_iff]
  simp only [Cslib.Complexity.DenseSAT.SAT, decide_eq_true_eq, reduce_eq,
    multipleChoiceSchedulingWithinIntervalsDec, bitDecode_bitEncode, instanceOf_wellFormed,
    true_and]
  exact (feasible_iff_sat (rows_le x []) (fun c hc => by
    simpa using Cslib.Complexity.DenseSAT.length_le_of_mem_decodeAux x [] c hc)).symm

/-- **3SAT reduces to MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1983), problem [1]; Simons and Sipser (1984). -/
public theorem sat3Dec_polyManyOneRed_multipleChoiceSchedulingWithinIntervals :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec multipleChoiceSchedulingWithinIntervalsDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.sat3Dec_mem_NP).trans denseSat_reduces

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals
