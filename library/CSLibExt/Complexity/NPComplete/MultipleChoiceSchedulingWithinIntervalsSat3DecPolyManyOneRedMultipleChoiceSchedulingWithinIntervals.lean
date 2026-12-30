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
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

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

open BitstringEncoding
open Cslib.Complexity (PolyManyOneRed)
open Cslib.Complexity.DenseSAT (CNF Clause SAT cnfSat decodeAux decodeCNF denseSatDec)
open Cslib.Complexity.DenseSAT.Converter (delimit_eq)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan)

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

/-! ### Reading dense CNF input -/

private abbrev Bits := List Bool

-- Each slot becomes the list of its literals, so an absent variable becomes the empty list.
private def table (φ : CNF) : List (List Bits) := φ.map (List.map Option.toList)

-- `lifted s` is `delimit s` without the final `false`.
private def lifted (s : Bits) : Bits := s.flatMap fun b => [true, b]

private def slotBits (o : Option Bool) : Bits := lifted (delimit (bitEncode o.toList))

private def parseStep : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, slotBits none)
  | some true, b => (none, slotBits (some !b))

private def parse : Bits → Bits := scan parseStep (fun _ => [false]) none

-- The slots after the last clause terminator are not a clause, but `parse` writes them as one
-- extra row at the end.
private theorem parse_aux : ∀ (x : Bits) (cur : Clause), ∃ tail : Clause,
    lifted (bitEncode (cur.reverse.map Option.toList)) ++ parse x =
      bitEncode (table (decodeAux x cur ++ [tail]))
  | [], cur | [false], cur | [true], cur =>
    ⟨cur.reverse, (delimit_eq _).symm.trans (List.append_nil _).symm⟩
  | false :: false :: x, cur => by
    obtain ⟨tail, ht⟩ := parse_aux x []
    refine ⟨tail, ?_⟩
    change lifted _ ++ ([false] ++ parse x) =
      delimit _ ++ bitEncode (table (decodeAux x [] ++ [tail]))
    rw [← ht, delimit_eq, List.append_assoc]
    rfl
  | false :: true :: x, cur => by
    obtain ⟨tail, ht⟩ := parse_aux x (none :: cur)
    refine ⟨tail, ht ▸ ?_⟩
    simp [parse, scan, parseStep, slotBits, lifted, PolyRaw.encode_append, PolyRaw.encode_cons,
      PolyRaw.encode_nil]
  | true :: b :: x, cur => by
    obtain ⟨tail, ht⟩ := parse_aux x (some (!b) :: cur)
    refine ⟨tail, ht ▸ ?_⟩
    simp [parse, scan, parseStep, slotBits, lifted, PolyRaw.encode_append, PolyRaw.encode_cons,
      PolyRaw.encode_nil]

/-! ### Computing the encoded instance in polynomial time -/

-- The lists of possible starts of the jobs, computed from the table of the formula.
private def starts (n : ℕ) (T : List (List Bits)) : List (List ℕ) :=
  (List.range n).flatMap fun r =>
    (if r < T.length then
      (List.range n).flatMap fun j => ((T.getD r []).getD j []).map fun b => slot n r j (side b)
    else [slot n r n 0, slot n r n 4]) ::
      ((List.range n).map (fun j => [slot n r j 1, slot n r j 5]) ++
        (List.range n).map fun j => [slot n r j 6, slot n (next n r) j 2])

private theorem starts_table (n : ℕ) (φ : CNF) :
    starts n (table φ) = (jobs n).map (choices n φ) := by
  have hl (r j : ℕ) : ((table φ).getD r []).getD j [] = (literal φ r j).toList := by
    cases hr : φ[r]? with
    | none => simp [table, literal, List.getD_eq_getElem?_getD, hr]
    | some c =>
      cases hj : c[j]? <;> simp [table, literal, List.getD_eq_getElem?_getD, hr, hj]
  simp only [starts, jobs, jobsIn, choices, hl, List.map_flatMap, List.map_cons, List.map_append,
    List.map_map, Function.comp_def, List.filterMap_eq_flatMap_toList, Option.toList_map]
  simp [table]

-- The number of slots plus the number of clauses bounds the number of clauses and their lengths.
private def width (φ : CNF) : ℕ := φ.flatten.length + φ.length

private theorem polyInstance :
    ∃ g : List (List Bits) → MultipleChoiceSchedulingWithinIntervalsInstance,
      PolyRaw g ∧ ∀ φ tail, g (table (φ ++ [tail])) = instanceOf (width φ) φ := by
  -- A list of length `width φ` gives the range of rows and columns. The extra last row is dropped.
  let g (T : List (List Bits)) : MultipleChoiceSchedulingWithinIntervalsInstance :=
    (1, 2, (starts (T.flatten ++ T.map fun _ => []).length T).map
      fun as => as.map fun a => (a, a + 2))
  refine ⟨fun T => g (T.take (T.length - 1)), ?_, fun φ tail => ?_⟩
  · simp only [g, starts, slot, cell, side, next]
    fun_prop
  · have ht : (table (φ ++ [tail])).take ((table (φ ++ [tail])).length - 1) = table φ := by
      simp [table]
    have hn : ((table φ).flatten ++ (table φ).map fun _ => []).length = width φ := by
      simp [table, width, ← List.map_flatten]
    simp only [g, ht, hn, starts_table, instanceOf, List.map_map, Function.comp_def]

private theorem denseSat_reduces :
    PolyManyOneRed denseSatDec multipleChoiceSchedulingWithinIntervalsDec := by
  classical
  obtain ⟨g, ⟨f, hf, he⟩, hg⟩ := polyInstance
  refine ⟨f ∘ parse, (polyScan _ _ _).comp hf, fun x => ?_⟩
  obtain ⟨tail, ht⟩ := parse_aux x []
  change parse x = bitEncode (table (decodeCNF x ++ [tail])) at ht
  have h := feasible_iff_sat (φ := decodeCNF x) (n := width (decodeCNF x)) (Nat.le_add_left ..)
    fun c hc => (List.sublist_flatten_of_mem hc).length_le.trans (Nat.le_add_right ..)
  simp [denseSatDec, SAT, ht, he, hg, multipleChoiceSchedulingWithinIntervalsDec,
    instanceOf_wellFormed, ← h]

/-- **3SAT reduces to MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1983), problem [1]; Simons and Sipser (1984). -/
public theorem sat3Dec_polyManyOneRed_multipleChoiceSchedulingWithinIntervals :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec multipleChoiceSchedulingWithinIntervalsDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.sat3Dec_mem_NP).trans denseSat_reduces

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals
