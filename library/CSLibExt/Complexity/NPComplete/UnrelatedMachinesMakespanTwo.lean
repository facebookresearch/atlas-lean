/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwoDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# SAT reduces to unrelated parallel machines with makespan two

Each clause has a copy of the variables, with a pair of machines for the two truth values
of each variable. An extra copy keeps the cycle nonempty even for an empty formula.
A job of duration two occupies one machine of each pair. Unit jobs join consecutive pairs
in the cycle and force the same truth value to remain free in every pair for a variable.
Each clause job needs a free machine for one of that clause's literals.

The polynomial-time map from SAT passes through dense CNF-SAT and uses processing times 1, 2 and 3.

J. K. Lenstra, D. B. Shmoys and É. Tardos, "Approximation algorithms for scheduling unrelated
parallel machines", Mathematical Programming 46 (1990), 259-271, Theorem 5.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwo

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity (PolyManyOneRed isPolyTime_id)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyEncode polyLengthLe polySize)

private abbrev Clause := Cslib.Complexity.DenseSAT.Clause
private abbrev Copy (m n : ℕ) := Fin (m + 1) × Fin n
private abbrev GadgetJob (m n : ℕ) := Copy m n ⊕ (Copy m n ⊕ Fin m)
private abbrev GadgetMachine (m n : ℕ) := Copy m n × Bool

private def next {m n : ℕ} (p : Copy m n) : Copy m n :=
  (finRotate (m + 1) p.1, p.2)

private def cost {m n : ℕ} (lit : Fin m → Fin n → Bool → Bool)
    (j : GadgetJob m n) (k : GadgetMachine m n) : ℕ :=
  match j with
  | .inl p => if p = k.1 then 2 else 3
  | .inr (.inl p) => if k = (p, true) ∨ k = (next p, false) then 1 else 3
  | .inr (.inr c) => if k.1.1 = c.castSucc ∧ lit c k.1.2 k.2 then 1 else 3

private theorem next_injective {m n : ℕ} : Function.Injective (@next m n) := by
  intro p q h
  have h₂ : (next p).2 = (next q).2 := congrArg Prod.snd h
  exact Prod.ext ((finRotate (m + 1)).injective (congrArg Prod.fst h)) h₂

private theorem cycle_constant {m : ℕ} (a : Fin (m + 1) → Bool)
    (h : ∀ i, a (finRotate (m + 1) i) = true → a i = true) (i : Fin (m + 1)) :
    a i = a 0 := by
  have back (j k : ℕ) (hk : j + k ≤ m) (ht : a ⟨j + k, by omega⟩ = true) :
      a ⟨j, by omega⟩ = true := by
    induction k with
    | zero => exact ht
    | succ k ih =>
      have hj : j + k < m := by omega
      have step := h (⟨j + k, by omega⟩ : Fin (m + 1))
      rw [finRotate_of_lt hj] at step
      exact ih (by omega) (step ht)
  have hi : i.val ≤ m := by omega
  have hforward : a i = true → a 0 = true := by
    intro he
    exact back 0 i.val (by omega) (by simpa using he)
  have hback : a 0 = true → a i = true := by
    intro he
    have hl := h (Fin.last m)
    rw [finRotate_last] at hl
    exact back i.val (m - i.val) (by omega) (by
      have e : (⟨i.val + (m - i.val), by omega⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by simp; omega)
      rw [e]
      exact hl he)
  exact Bool.eq_iff_iff.mpr ⟨hforward, hback⟩

private def load {J K : Type} [Fintype J] [DecidableEq K]
    (t : J → K → ℕ) (s : J → K) (k : K) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j => s j = k), t j k

private theorem cost_le_load {J K : Type} [Fintype J] [DecidableEq K]
    (t : J → K → ℕ) (s : J → K) (j : J) : t j (s j) ≤ load t s (s j) := by
  unfold load
  have hj : j ∈ Finset.univ.filter (fun l => s l = s j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  exact Finset.single_le_sum (f := fun l => t l (s j)) (fun _ _ => Nat.zero_le _) hj

private theorem cost_pair_le_load {J K : Type} [Fintype J] [DecidableEq K]
    (t : J → K → ℕ) (s : J → K) {j l : J} (hne : j ≠ l) (he : s j = s l) :
    t j (s j) + t l (s j) ≤ load t s (s j) := by
  classical
  calc
    _ = ∑ u ∈ ({j, l} : Finset J), t u (s j) := by simp [hne]
    _ ≤ _ := Finset.sum_le_sum_of_subset (by simp [Finset.insert_subset_iff, he])

private theorem schedule_to_values {m n : ℕ} (lit : Fin m → Fin n → Bool → Bool)
    (s : GadgetJob m n → GadgetMachine m n)
    (h : ∀ k, load (cost lit) s k ≤ 2) :
    ∃ a : Fin n → Bool, ∀ c, ∃ v, lit c v (a v) = true := by
  have fits (j) := (cost_le_load (cost lit) s j).trans (h (s j))
  have heavy (p : Copy m n) : (s (.inl p)).1 = p := by
    have hj := fits (.inl p)
    by_contra hne
    simp [cost, Ne.symm hne] at hj
  let free (p : Copy m n) := !(s (.inl p)).2
  have noShare (p : Copy m n) (j : GadgetJob m n) (hj : j ≠ .inl p) :
      s j ≠ s (.inl p) := by
    intro he
    have hs := (cost_pair_le_load (cost lit) s hj he).trans (h (s j))
    have hpos : 0 < cost lit j (s j) := by
      rcases j with p' | p' | c <;> simp only [cost] <;> split <;> decide
    have ht : cost lit (.inl p) (s (.inl p)) = 2 := by simp [cost, heavy]
    rw [he, ht] at hs
    rw [he] at hpos
    omega
  have free_of (p : Copy m n) (b : Bool) (j : GadgetJob m n)
      (hj : j ≠ .inl p) (he : s j = (p, b)) : free p = b := by
    have hn : b ≠ (s (.inl p)).2 := fun hb =>
      noShare p j hj (he.trans (Prod.ext (heavy p).symm hb))
    cases hb : (s (.inl p)).2 <;> cases b <;> simp_all [free]
  have step (p : Copy m n) : free (next p) = true → free p = true := by
    intro hb
    have hj := fits (.inr (.inl p))
    have he : s (.inr (.inl p)) = (p, true) ∨ s (.inr (.inl p)) = (next p, false) := by
      by_contra hn
      simp [cost, hn] at hj
    rcases he with he | he
    · exact free_of p true _ (by simp) he
    · have := free_of (next p) false _ (by simp) he
      simp_all
  refine ⟨fun v => free (0, v), fun c => ?_⟩
  rcases he : s (.inr (.inr c)) with ⟨⟨d, v⟩, b⟩
  have hj := fits (.inr (.inr c))
  rw [he] at hj
  have hi : d = c.castSucc ∧ lit c v b = true := by
    by_contra hn
    simp [cost, hn] at hj
  have hb := free_of (d, v) b (.inr (.inr c)) (by simp) he
  have hc := cycle_constant (fun i => free (i, v)) (fun i => step (i, v)) d
  exact ⟨v, by simpa [← hc, hb] using hi.2⟩

private theorem injective_load_le {J K : Type} [Fintype J] [DecidableEq K]
    (t : J → K → ℕ) {s : J → K} (hs : Function.Injective s)
    (b : ℕ) (hb : ∀ j, t j (s j) ≤ b) (k : K) : load t s k ≤ b := by
  classical
  by_cases he : ∃ j, s j = k
  · obtain ⟨j, rfl⟩ := he
    have hset : Finset.univ.filter (fun l => s l = s j) = {j} := by
      ext l
      simp [hs.eq_iff]
    simpa [load, hset] using hb j
  · have hset : Finset.univ.filter (fun l => s l = k) = ∅ := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hl => he ⟨l, hl⟩
    simp [load, hset]

private theorem values_to_schedule {m n : ℕ} (lit : Fin m → Fin n → Bool → Bool)
    (a : Fin n → Bool) (ha : ∀ c, ∃ v, lit c v (a v) = true) :
    ∃ s : GadgetJob m n → GadgetMachine m n, ∀ k, load (cost lit) s k ≤ 2 := by
  choose v hv using ha
  let heavy (p : Copy m n) : GadgetMachine m n := (p, !a p.2)
  let link (p : Copy m n) : GadgetMachine m n :=
    if a p.2 then (p, true) else (next p, false)
  let clause (c : Fin m) : GadgetMachine m n := ((c.castSucc, v c), a (v c))
  let s : GadgetJob m n → GadgetMachine m n := Sum.elim heavy (Sum.elim link clause)
  have hlink : Function.Injective link := by
    intro p q he
    by_cases hp : a p.2 <;> by_cases hq : a q.2 <;>
      simp only [link, hp, hq, ite_true, ite_false, Prod.mk.injEq, and_true,
        Bool.true_eq_false, Bool.false_eq_true, and_false] at he
    · exact he
    · exact next_injective he
  have hclause : Function.Injective clause := by
    intro c d he
    exact Fin.ext (congrArg (fun x : GadgetMachine m n => x.1.1.val) he)
  have linkFree (p) : (link p).2 = a (link p).1.2 := by
    by_cases hp : a p.2 <;> simp [link, hp, next]
  have heavyFull (p) : (heavy p).2 = !a (heavy p).1.2 := rfl
  have raw (k) : load (cost lit) s k =
      load (fun j k => cost lit (.inl j) k) heavy k +
      (load (fun j k => cost lit (.inr (.inl j)) k) link k +
       load (fun j k => cost lit (.inr (.inr j)) k) clause k) := by
    simp only [load, Finset.sum_filter, Fintype.sum_sum_type, s, Sum.elim_inl, Sum.elim_inr]
    rfl
  refine ⟨s, fun k => ?_⟩
  rw [raw]
  by_cases hk : k.2 = a k.1.2
  · have hzero : (Finset.univ.filter fun j => heavy j = k) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have he := (Finset.mem_filter.mp hj).2
      have hh := heavyFull j
      rw [he, hk] at hh
      cases hb : a k.1.2 <;> simp [hb] at hh
    have hl := injective_load_le (fun j k => cost lit (.inr (.inl j)) k) hlink 1
      (fun p => by by_cases hp : a p.2 <;> simp [cost, link, hp]) k
    have hc := injective_load_le (fun j k => cost lit (.inr (.inr j)) k) hclause 1
      (fun c => by simp [cost, clause, hv]) k
    simp only [load, hzero, Finset.sum_empty, Nat.zero_add]
    exact Nat.add_le_add hl hc
  · have hl : (Finset.univ.filter fun j => link j = k) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have he := (Finset.mem_filter.mp hj).2
      exact hk (he ▸ linkFree j)
    have hc : (Finset.univ.filter fun j => clause j = k) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have he := (Finset.mem_filter.mp hj).2
      exact hk (he ▸ (rfl : (clause j).2 = a (clause j).1.2))
    have hh := injective_load_le (fun j k => cost lit (.inl j) k)
      (fun _ _ he => congrArg Prod.fst he : Function.Injective heavy) 2
      (fun p => by simp [cost, heavy]) k
    simpa [load, hl, hc] using hh

/-! ### Numbering the jobs and machines -/

private def copies (m n : ℕ) : List (Copy m n) :=
  (List.finRange (m + 1)).product (List.finRange n)

private def gadgetJobs (m n : ℕ) : List (GadgetJob m n) :=
  (copies m n).map Sum.inl ++ (copies m n).map (Sum.inr ∘ Sum.inl) ++
    (List.finRange m).map (Sum.inr ∘ Sum.inr)

private def gadgetMachines (m n : ℕ) : List (GadgetMachine m n) :=
  (copies m n).product [false, true]

private theorem copies_nodup (m n : ℕ) : (copies m n).Nodup :=
  (List.nodup_finRange _).product (List.nodup_finRange _)

private theorem jobs_nodup (m n : ℕ) : (gadgetJobs m n).Nodup := by
  simp [gadgetJobs, List.nodup_append, (copies_nodup m n).map Sum.inl_injective,
    (copies_nodup m n).map (Sum.inr_injective.comp Sum.inl_injective),
    (List.nodup_finRange m).map (Sum.inr_injective.comp Sum.inr_injective)]

private theorem machines_nodup (m n : ℕ) : (gadgetMachines m n).Nodup :=
  (copies_nodup m n).product (by decide)

private theorem machineLength (m n : ℕ) : (gadgetMachines m n).length = (m + 1) * n * 2 := by
  change (((List.finRange (m + 1) ×ˢ List.finRange n) ×ˢ [false, true])).length = _
  simp only [List.length_product, List.length_finRange, List.length_cons, List.length_nil]

private noncomputable def getEquiv {α : Type} (xs : List α) (h : xs.Nodup)
    (hall : ∀ a, a ∈ xs) : Fin xs.length ≃ α :=
  Equiv.ofBijective xs.get ⟨fun _ _ he => h.get_inj_iff.mp he, fun a => by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hall a)
    exact ⟨i, hi⟩⟩

private def literal (φ : List Clause) (n : ℕ) (c : Fin φ.length) (v : Fin n) (b : Bool) : Bool :=
  decide ((φ.get c)[v.val]? = some (some b))

private def instanceFor (φ : List Clause) (n : ℕ) : UnrelatedMachinesMakespanTwoInstance :=
  ((gadgetMachines φ.length n).length,
    (gadgetJobs φ.length n).map fun j =>
      (gadgetMachines φ.length n).map (cost (literal φ n) j))

private theorem good_instance (φ : List Clause) {n : ℕ} (hn : 0 < n) :
    WellFormed (instanceFor φ n) := by
  refine ⟨?_, ?_⟩
  · change 0 < (gadgetMachines φ.length n).length
    rw [machineLength]
    positivity
  · intro r hr
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨List.length_map _, ?_⟩
    intro t ht
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
    rcases j with p | p | c <;> simp only [cost] <;> split <;> decide

private theorem feasible_instance (φ : List Clause) (n : ℕ) :
    UnrelatedMachinesMakespanTwoFeasible (instanceFor φ n) ↔
      ∃ s : GadgetJob φ.length n → GadgetMachine φ.length n,
        ∀ k, load (cost (literal φ n)) s k ≤ 2 := by
  classical
  let js := gadgetJobs φ.length n
  let ks := gadgetMachines φ.length n
  have memCopies (p : Copy φ.length n) : p ∈ copies φ.length n :=
    List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
  have memJobs (j : GadgetJob φ.length n) : j ∈ js := by
    rcases j with p | p | c
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨p, memCopies p, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨p, memCopies p, rfl⟩))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)
  let eJ : Job (instanceFor φ n) ≃ GadgetJob φ.length n :=
    (Fin.castOrderIso (List.length_map ..)).toEquiv.trans
      (getEquiv js (jobs_nodup ..) memJobs)
  let eK : Machine (instanceFor φ n) ≃ GadgetMachine φ.length n :=
    getEquiv ks (machines_nodup ..) (fun ⟨p, b⟩ =>
      List.mem_product.mpr ⟨memCopies p, by cases b <;> simp⟩)
  have times (j : Job (instanceFor φ n)) (k : Machine (instanceFor φ n)) :
      processingTime (instanceFor φ n) j k = cost (literal φ n) (eJ j) (eK k) := by
    change Fin (js.map fun j => ks.map (cost (literal φ n) j)).length at j
    change Fin ks.length at k
    change ((js.map fun j => ks.map (cost (literal φ n) j)).get j).getD k 0 =
      cost (literal φ n) (js.get (j.cast (List.length_map _))) (ks.get k)
    rw [List.get_eq_getElem, List.getElem_map,
      List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    rfl
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun j => eK (s (eJ.symm j)), fun k => ?_⟩
    obtain ⟨k, rfl⟩ := eK.surjective k
    refine le_trans (le_of_eq ?_) (hs k)
    simp only [load, Finset.sum_filter]
    symm
    apply Fintype.sum_equiv eJ
    intro j
    simp [times]
  · rintro ⟨s, hs⟩
    refine ⟨fun j => eK.symm (s (eJ j)), fun k => ?_⟩
    refine le_trans (le_of_eq ?_) (hs (eK k))
    simp only [load, Finset.sum_filter]
    apply Fintype.sum_equiv eJ
    intro j
    simp [times, eK.symm_apply_eq]

private theorem feasible_iff_dense (x : Bits) :
    UnrelatedMachinesMakespanTwoFeasible
      (instanceFor (Cslib.Complexity.DenseSAT.decodeCNF x) (x.length + 1)) ↔
      Cslib.Complexity.DenseSAT.SAT x := by
  classical
  let φ := Cslib.Complexity.DenseSAT.decodeCNF x
  rw [feasible_instance]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨a, ha⟩ := schedule_to_values (literal φ _) s hs
    refine ⟨List.ofFn a, ?_⟩
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    obtain ⟨v, hv⟩ := ha i
    refine ⟨v, a v, of_decide_eq_true hv, ?_⟩
    apply List.getElem?_eq_some_iff.mpr
    exact ⟨by simpa only [List.length_ofFn] using v.isLt, by rw [List.getElem_ofFn]⟩
  · rintro ⟨a, ha⟩
    apply values_to_schedule (literal φ _) (fun v => a.getD v false)
    intro c
    have hm := List.get_mem φ c
    obtain ⟨j, b, hj, hb⟩ := ha _ hm
    have hwidth : (φ.get c).length ≤ x.length := by
      simpa using Cslib.Complexity.DenseSAT.length_le_of_mem_decodeAux x [] _ hm
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    refine ⟨⟨j, by omega⟩, ?_⟩
    simp only [literal, List.getD_eq_getElem?_getD, hb, Option.getD_some, decide_eq_true_eq]
    exact hj

/-! ### Preparing the dense clauses for indexed lookup -/

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private def slotCode (b : Option Bool) : Bits :=
  match b with
  | none => []
  | some false => [false, true]
  | some true => [true]

private def clauseCode (c : Clause) : Bits := c.flatMap (delimit ∘ slotCode)

-- Pair boundaries in the dense input are tracked by an optional first bit.
private def denseStep : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, [true, false])
  | some true, b => (none, (delimit (slotCode (some (!b)))).flatMap fun c => [true, c])

-- Close the last outer frame even if there was no terminating clause delimiter.
-- Only complete clauses are used by the reduction.
private def denseFrames : Bits → Bits := scan denseStep (fun _ => [false]) none

private theorem wrap_close (a : Bits) :
    (a.flatMap fun z => [true, z]) ++ [false] = delimit a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [delimit, ih]

private theorem denseFrames_aux (x : Bits) (c : Clause) :
    ∃ tail : Clause,
      (clauseCode c.reverse).flatMap (fun z => [true, z]) ++ denseFrames x =
        (Cslib.Complexity.DenseSAT.decodeAux x c ++ [tail]).flatMap
          (delimit ∘ clauseCode) := by
  induction x, c using Cslib.Complexity.DenseSAT.decodeAux.induct with
  | case1 r c ih =>
    obtain ⟨tail, ht⟩ := ih
    refine ⟨tail, ?_⟩
    have hr : denseFrames r =
        (Cslib.Complexity.DenseSAT.decodeAux r [] ++ [tail]).flatMap
          (delimit ∘ clauseCode) := by simpa [clauseCode] using ht
    change _ ++ ([false] ++ denseFrames r) = _
    rw [← List.append_assoc]
    have hw : (clauseCode c.reverse).flatMap (fun z => [true, z]) ++ [false] =
        delimit (clauseCode c.reverse) := wrap_close _
    rw [hw, hr]
    rfl
  | case2 r c ih =>
    simpa [denseFrames, scan, denseStep, clauseCode, slotCode, delimit,
      Cslib.Complexity.DenseSAT.decodeAux, List.flatMap_append, List.append_assoc] using ih
  | case3 s r c ih =>
    simpa [denseFrames, scan, denseStep, clauseCode, Cslib.Complexity.DenseSAT.decodeAux,
      List.flatMap_append, List.append_assoc] using ih
  | case4 r c h₁ h₂ h₃ =>
    refine ⟨c.reverse, ?_⟩
    have hw : (clauseCode c.reverse).flatMap (fun z => [true, z]) ++ [false] =
        delimit (clauseCode c.reverse) := wrap_close _
    rw [Cslib.Complexity.DenseSAT.decodeAux.eq_4 r c h₁ h₂ h₃]
    rcases r with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simpa [denseFrames, scan, Function.comp_def] using hw
    · cases a <;> simpa [denseFrames, scan, denseStep, Function.comp_def] using hw
    · cases a <;> cases b <;> simp_all

private theorem denseFrames_eq (x : Bits) :
    ∃ tail : Clause, denseFrames x =
      (((Cslib.Complexity.DenseSAT.decodeCNF x ++ [tail]).map clauseCode).map delimit).flatten :=
  let ⟨tail, ht⟩ := denseFrames_aux x []
  ⟨tail, by simpa [Cslib.Complexity.DenseSAT.decodeCNF, clauseCode, List.flatMap_def,
    List.map_map, Function.comp_def] using ht⟩

private def clauseClock (x : Bits) : Bits := (marks [false] (denseFrames x)).tail

private theorem clauseClock_length (x : Bits) :
    (clauseClock x).length = (Cslib.Complexity.DenseSAT.decodeCNF x).length := by
  obtain ⟨tail, ht⟩ := denseFrames_eq x
  rw [clauseClock, ht, marks_frames]
  simp

private def slotAt (x : Bits) (i j : ℕ) : Bits :=
  frameAt (encodeNat j) (frameAt (encodeNat i) (denseFrames x))

private theorem slotAt_eq (x : Bits) (i : Fin (Cslib.Complexity.DenseSAT.decodeCNF x).length)
    (j : ℕ) :
    slotAt x i j = slotCode (((Cslib.Complexity.DenseSAT.decodeCNF x).get i)[j]?.join) := by
  obtain ⟨tail, ht⟩ := denseFrames_eq x
  have hi := i.isLt
  rw [slotAt, ht]
  simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_append_left hi]
  change (match undelimitBlocks (clauseCode ((Cslib.Complexity.DenseSAT.decodeCNF x).get i)) with
    | some bs => bs.getD j []
    | none => []) = _
  have hf (c : Clause) : clauseCode c = ((c.map slotCode).map delimit).flatten := by
    simp [clauseCode, List.flatMap_def, List.map_map, Function.comp_def]
  simp only [hf, undelimitBlocks_flatten_delimit, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ((Cslib.Complexity.DenseSAT.decodeCNF x).get i)[j]? <;> rfl

private theorem polyClauseClock : IsPolyTime clauseClock :=
  ((polyScan denseStep _ _).comp (polyBlocks [] (fun _ => []) (fun _ => [false]))).comp polyTail

-- Replace each input frame by the code of one. The first field of the PARTITION
-- reduction then holds their sum, the length of the original word written in binary.
open MetaMathlibExt.Complexity.NPComplete.Partition in
private theorem polyEncodeLength {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime fun x => encodeNat (w x).length := by
  let mark := delimit (bitEncode (1 : ℕ))
  have hm : IsPolyTime (marks mark) := polyBlocks [] (fun _ => []) (fun _ => mark)
  have ones (s : Bits) :
      marks mark (bitEncode s) = bitEncode (List.replicate s.length (1 : ℕ)) := by
    change marks mark ((s.map bitEncode).map delimit).flatten =
      (((List.replicate s.length (1 : ℕ)).map bitEncode).map delimit).flatten
    simp only [marks_frames, List.length_map, List.map_replicate, mark]
  have sumTime := MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame
  convert (((hw.comp polyEncode).comp hm).comp sumTime) using 2 with x
  simp [Function.comp_def, ones, reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]

/-! ### Writing the table in polynomial time -/

private def skipStep (s : Bits) : Bits :=
  if (afterFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem skip_run (d c : Bits) (k : ℕ) (hk : c.length ≤ k) :
    firstFrame (skipStep^[k] (delimit d ++ c)) = d.drop c.length := by
  induction c generalizing d k with
  | nil =>
    have he : skipStep (delimit d ++ []) = delimit d ++ [] := by
      rw [skipStep, afterFrame_delimit]
      rfl
    rw [Function.iterate_fixed he, firstFrame_delimit]
    rfl
  | cons b c ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply]
      simpa [skipStep, List.drop_tail] using ih d.tail k (by simpa using hk)

private theorem polySkip {d c : Bits → Bits} (hd : IsPolyTime d) (hc : IsPolyTime c) :
    IsPolyTime fun x => (d x).drop (c x).length := by
  have hs : IsPolyTime skipStep := polyIte (polyAfterFrame.comp polyIsEmpty) isPolyTime_id
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := hs.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have hf := length_frames s
    simp only [skipStep]
    split
    · omega
    · simp only [List.length_append, length_delimit, List.length_tail]
      omega)
  have hp := ((polyPack hd hc).comp hi).comp polyFirstFrame
  convert hp using 2 with x
  exact (skip_run (d x) (c x) _ (by
    rw [length_bitEncode_bits, List.length_append]
    omega)).symm

private def tabulate (f : Bits → Bits → Bits) (c t : Bits) : Bits :=
  (List.range t.length).flatMap fun i => f c (List.replicate i false)

private def state (c t reserve acc : Bits) : Bits :=
  delimit c ++ (delimit t ++ (delimit reserve ++ acc))

-- Each step prepends a chunk and spends the same number of reserve bits.
-- This bounds length growth even for states outside the initialized loop.
private def visit (f : Bits → Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let t := firstFrame (afterFrame s)
  let r := afterFrame (afterFrame s)
  let chunk := f c t.tail
  if t.isEmpty then s
  else if chunk.length ≤ (firstFrame r).length then
    state c t.tail ((firstFrame r).drop chunk.length) (chunk ++ afterFrame r)
  else s

private theorem visit_length (f : Bits → Bits → Bits) (s : Bits) :
    (visit f s).length ≤ s.length + 3 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  unfold visit
  dsimp only
  split
  · omega
  split
  · rename_i ht hr
    have ht' : 0 < (firstFrame (afterFrame s)).length := by
      cases he : firstFrame (afterFrame s) <;> simp_all
    simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private theorem visit_run (f : Bits → Bits → Bits) (c : Bits) (bound : ℕ)
    (t : Bits) (ht : t = List.replicate t.length false)
    (hb : ∀ j < t.length, (f c (List.replicate j false)).length ≤ bound)
    (r a : Bits) (hr : t.length * bound ≤ r.length) (k : ℕ) (hk : t.length ≤ k) :
    afterFrame (afterFrame (afterFrame ((visit f)^[k] (state c t r a)))) =
      tabulate f c t ++ a := by
  induction t generalizing k r a with
  | nil =>
    have he : visit f (state c [] r a) = state c [] r a := by simp [visit, state]
    rw [Function.iterate_fixed he]
    simp [state, tabulate]
  | cons b t ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have ht' : t = List.replicate t.length false := by
        have he : b :: t = false :: List.replicate t.length false := ht
        exact (List.cons.inj he).2
      let chunk := f c t
      have hchunk : chunk.length ≤ bound := by
        have h := hb t.length (by simp)
        rwa [← ht'] at h
      have hr' : t.length * bound + bound ≤ r.length := by
        simpa [Nat.succ_mul] using hr
      have hcr : chunk.length ≤ r.length := by omega
      have he : visit f (state c (b :: t) r a) =
          state c t (r.drop chunk.length) (chunk ++ a) := by simp [visit, state, chunk, hcr]
      rw [Function.iterate_succ_apply, he, ih ht' (fun j hj => hb j (by simp; omega)) _ _
        (by simp only [List.length_drop]; omega) k (by simpa using hk)]
      simp only [tabulate, List.length_cons, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      congr 1
      rw [← ht']

private theorem polyTabulate {f : Bits → Bits → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s))
    {c t : Bits → Bits} (hc : IsPolyTime c) (ht : IsPolyTime t) :
    IsPolyTime fun x => tabulate f (c x) (t x) := by
  let j := polyAfterFrame.comp polyFirstFrame
  let r := polyAfterFrame.comp polyAfterFrame
  have htail := j.comp polyTail
  have hchunk : IsPolyTime fun x => f (firstFrame x) (firstFrame (afterFrame x)).tail := by
    convert (polyPack polyFirstFrame htail).comp hf using 2 with x
    simp [Function.comp_apply]
  have hr := r.comp polyFirstFrame
  have ha := r.comp polyAfterFrame
  have hle := (polyPair hr hchunk).comp polyLengthLe
  have hs : IsPolyTime (visit f) := by
    have hupdate := polyPack polyFirstFrame
      (polyPack htail (polyPack (polySkip hr hchunk) (polyAppend hchunk ha)))
    convert polyIte (j.comp polyIsEmpty) isPolyTime_id
      (polyIte hle hupdate isPolyTime_id) using 2 with x
    simp [visit, state, Function.comp_apply]
  have hiter := hs.iterate 9 (fun x => by
    simp only [length_bitEncode_bits]
    have h := visit_length f x
    omega)
  obtain ⟨q, hq⟩ := hf.length_bound
  let input (x : Bits) := delimit (c x) ++ t x
  let padding (x : Bits) := List.replicate ((Polynomial.X * q).eval (input x).length) false
  let clock (x : Bits) := List.replicate (t x).length false
  have hclock : IsPolyTime clock := by
    have hsize := polySize Polynomial.X
    simp only [Polynomial.eval_X] at hsize
    exact ht.comp hsize
  have hpad : IsPolyTime padding := (polyPack hc ht).comp (polySize (Polynomial.X * q))
  have hinit : IsPolyTime (fun x => state (c x) (clock x) (padding x) []) :=
    polyPack hc (polyPack hclock (polyPack hpad (polyConst [])))
  convert (hinit.comp hiter).comp ha using 2 with x
  simp only [Function.comp_apply]
  have hj : ∀ i < (clock x).length,
      (f (c x) (List.replicate i false)).length ≤ q.eval (input x).length := by
    intro i hi
    have h := hq (delimit (c x) ++ List.replicate i false)
    simp only [firstFrame_delimit, afterFrame_delimit] at h
    refine h.trans (TM2Composition.eval_mono q ?_)
    have hi' : i ≤ (t x).length := by simpa [clock] using hi.le
    simpa [input] using Nat.add_le_add_left hi' (delimit (c x)).length
  have enough : (clock x).length * q.eval (input x).length ≤ (padding x).length := by
    simp only [clock, padding, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ (by simp [input])
  have hsteps : (clock x).length ≤ (bitEncode (state (c x) (clock x) (padding x) [])).length + 1 :=
    by simp [state, length_bitEncode_bits, length_delimit]; omega
  rw [visit_run f (c x) _ _ (by simp [clock]) hj _ [] enough _ hsteps]
  simp [tabulate, clock]

private inductive RowKind | heavy | link | clause

private def variableClock (x : Bits) : Bits := false :: x
private def copyClock (x : Bits) : Bits := false :: clauseClock x

private theorem polyConsFalse {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun x => false :: f x :=
  polyAppend (polyConst [false]) hf

private theorem polySameLength {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => decide ((f x).length = (g x).length) := by
  simpa only [Function.comp_apply, decode_encodeNat] using
    polyNatEq (polyEncodeLength hf) (polyEncodeLength hg)

private def slotTest (x c v : Bits) (b : Bool) : Bool :=
  decide (decodeNat (slotAt x c.length v.length) = decodeNat (slotCode (some b)))

private theorem polySlotTest {x c v : Bits → Bits}
    (hx : IsPolyTime x) (hc : IsPolyTime c) (hv : IsPolyTime v) (b : Bool) :
    IsPolyTime fun s => slotTest (x s) (c s) (v s) b := by
  have hd : IsPolyTime denseFrames := polyScan denseStep (fun _ => [false]) none
  have h := polyFrameAt (polyEncodeLength hv)
    (polyFrameAt (polyEncodeLength hc) (hx.comp hd))
  exact polyNatEq h (polyConst (slotCode (some b)))

private def entry (kind : RowKind) (x c v d w : Bits) (b : Bool) : ℕ :=
  match kind with
  | .heavy => if c.length = d.length ∧ v.length = w.length then 2 else 3
  | .link => if v.length = w.length ∧
      (if b then c.length = d.length else
        c.length + 1 = d.length ∨ c.length = (clauseClock x).length ∧ d.length = 0)
      then 1 else 3
  | .clause => if c.length = d.length ∧ slotTest x c w b = true then 1 else 3

private theorem polyEntry (kind : RowKind) {x c v d w : Bits → Bits}
    (hx : IsPolyTime x) (hc : IsPolyTime c) (hv : IsPolyTime v)
    (hd : IsPolyTime d) (hw : IsPolyTime w) (b : Bool) :
    IsPolyTime fun s => delimit (bitEncode (entry kind (x s) (c s) (v s) (d s) (w s) b)) := by
  have hcd := polySameLength hc hd
  have hvw := polySameLength hv hw
  have hbad := polyConst (delimit (bitEncode (3 : ℕ)))
  have hunit := polyConst (delimit (bitEncode (1 : ℕ)))
  cases kind with
  | heavy =>
    simpa [entry, apply_ite] using polyIte (IsPolyTime.combine (· && ·) hcd hvw)
      (polyConst (delimit (bitEncode (2 : ℕ)))) hbad
  | link =>
    cases b with
    | false =>
      have hs := polySameLength (polyConsFalse hc) hd
      have hlast := polySameLength hc (hx.comp polyClauseClock)
      have hzero := hd.comp polyIsEmpty
      have hwrap := IsPolyTime.combine (· && ·) hlast hzero
      have hgood := IsPolyTime.combine (· && ·) hvw (IsPolyTime.combine (· || ·) hs hwrap)
      simpa [entry, apply_ite, List.isEmpty_iff_length_eq_zero] using polyIte hgood hunit hbad
    | true =>
      simpa [entry, apply_ite] using polyIte (IsPolyTime.combine (· && ·) hvw hcd) hunit hbad
  | clause =>
    simpa [entry, apply_ite] using polyIte (IsPolyTime.combine (· && ·) hcd
      (polySlotTest hx hc hw b)) hunit hbad

-- The context for a cell contains the column clause, the formula, and the two job coordinates.
private def cells (kind : RowKind) (ctx w : Bits) : Bits :=
  let d := firstFrame ctx
  let t := afterFrame ctx
  let x := firstFrame t
  let c := firstFrame (afterFrame t)
  let v := afterFrame (afterFrame t)
  delimit (bitEncode (entry kind x c v d w false)) ++
    delimit (bitEncode (entry kind x c v d w true))

private theorem polyCells (kind : RowKind) :
    IsPolyTime fun s => cells kind (firstFrame s) (afterFrame s) := by
  let t := polyFirstFrame.comp polyAfterFrame
  let h := polyEntry kind (t.comp polyFirstFrame) ((t.comp polyAfterFrame).comp polyFirstFrame)
    ((t.comp polyAfterFrame).comp polyAfterFrame) (polyFirstFrame.comp polyFirstFrame)
    polyAfterFrame
  exact polyAppend (h false) (h true)

private def columns (kind : RowKind) (t d : Bits) : Bits :=
  tabulate (cells kind) (delimit d ++ t) (variableClock (firstFrame t))

private theorem polyColumns (kind : RowKind) :
    IsPolyTime fun s => columns kind (firstFrame s) (afterFrame s) :=
  polyTabulate (polyCells kind) (polyPack polyAfterFrame polyFirstFrame)
    (polyConsFalse (polyFirstFrame.comp polyFirstFrame))

private def rowBits (kind : RowKind) (x c v : Bits) : Bits :=
  delimit (tabulate (columns kind) (delimit x ++ (delimit c ++ v)) (copyClock x))

private theorem polyRow (kind : RowKind) {x c v : Bits → Bits}
    (hx : IsPolyTime x) (hc : IsPolyTime c) (hv : IsPolyTime v) :
    IsPolyTime fun s => rowBits kind (x s) (c s) (v s) :=
  (polyTabulate (polyColumns kind) (polyPack hx (polyPack hc hv))
    (polyConsFalse (hx.comp polyClauseClock))).comp polyDelimit

private def copiesRows (kind : RowKind) (x c : Bits) : Bits :=
  tabulate (fun t v => rowBits kind (firstFrame t) (afterFrame t) v)
    (delimit x ++ c) (variableClock x)

private theorem polyCopiesRows (kind : RowKind) :
    IsPolyTime fun s => copiesRows kind (firstFrame s) (afterFrame s) :=
  polyTabulate (f := fun t v => rowBits kind (firstFrame t) (afterFrame t) v)
    (polyRow kind (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame)
      polyAfterFrame)
    (polyPack polyFirstFrame polyAfterFrame) (polyConsFalse polyFirstFrame)

private theorem tabulate_fin (f : Bits → Bits → Bits) (c t : Bits) {n : ℕ}
    (h : t.length = n) :
    tabulate f c t = (List.finRange n).flatMap (fun i => f c (List.replicate i.val false)) := by
  rw [tabulate, h, ← List.map_coe_finRange_eq_range, List.flatMap_map]

private abbrev formula (x : Bits) := Cslib.Complexity.DenseSAT.decodeCNF x

private theorem slotTest_literal (x : Bits) (c : Fin (formula x).length)
    (v : Fin (x.length + 1)) (b : Bool) :
    slotTest x (List.replicate c.val false) (List.replicate v.val false) b =
      literal (formula x) _ c v b := by
  simp only [slotTest, List.length_replicate, slotAt_eq x c, literal, List.get_eq_getElem]
  cases (formula x)[c.val][v.val]? with
  | none => cases b <;> decide
  | some a => cases a with
    | none => cases b <;> decide
    | some a => cases a <;> cases b <;> decide

private def jobCoord {m n : ℕ} (j : GadgetJob m n) : RowKind × ℕ × ℕ :=
  match j with
  | .inl p => (.heavy, p.1, p.2)
  | .inr (.inl p) => (.link, p.1, p.2)
  | .inr (.inr i) => (.clause, i, 0)

private theorem rotate_iff {m : ℕ} (c d : Fin (m + 1)) :
    d = finRotate (m + 1) c ↔ c.val + 1 = d.val ∨ c.val = m ∧ d.val = 0 := by
  have hc := c.isLt
  have hd := d.isLt
  by_cases h : c.val < m
  · have hs : finRotate (m + 1) c = ⟨c.val + 1, by omega⟩ := finRotate_of_lt h
    rw [hs, Fin.ext_iff]
    change d.val = c.val + 1 ↔ _
    omega
  · have he : c = Fin.last m := Fin.ext (by simp; omega)
    have hs : finRotate (m + 1) c = 0 := he ▸ finRotate_last
    rw [hs, Fin.ext_iff]
    change d.val = 0 ↔ _
    omega

private theorem entry_cost (x : Bits) (j : GadgetJob (formula x).length (x.length + 1))
    (k : GadgetMachine (formula x).length (x.length + 1)) :
    entry (jobCoord j).1 x (List.replicate (jobCoord j).2.1 false)
      (List.replicate (jobCoord j).2.2 false)
      (List.replicate k.1.1.val false) (List.replicate k.1.2.val false) k.2 =
      cost (literal (formula x) _) j k := by
  obtain ⟨⟨d, w⟩, b⟩ := k
  rcases j with ⟨c, v⟩ | ⟨c, v⟩ | c
  · simp only [jobCoord, entry, cost, List.length_replicate, Prod.mk.injEq, Fin.ext_iff]
  · cases b
    · simp only [jobCoord, entry, cost, List.length_replicate, clauseClock_length,
        Bool.false_eq_true, ite_false, Prod.mk.injEq, and_false, false_or, and_true, next]
      apply if_congr ?_ rfl rfl
      rw [rotate_iff]
      simp only [Fin.ext_iff]
      exact ⟨fun ⟨hv, hc⟩ => ⟨hc, hv.symm⟩, fun ⟨hc, hv⟩ => ⟨hv.symm, hc⟩⟩
    · simp only [jobCoord, entry, cost, List.length_replicate, ite_true, Prod.mk.injEq,
        and_true, Bool.true_eq_false, and_false, or_false, Fin.ext_iff]
      congr 1
      exact propext (by tauto)
  · rw [jobCoord, entry, slotTest_literal x c w b]
    simp only [cost, List.length_replicate, Fin.ext_iff, Fin.val_castSucc]
    exact if_congr (by
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁.symm, h₂⟩) rfl rfl

private theorem rowBits_eq (x : Bits) (j : GadgetJob (formula x).length (x.length + 1)) :
    rowBits (jobCoord j).1 x (List.replicate (jobCoord j).2.1 false)
      (List.replicate (jobCoord j).2.2 false) =
      delimit (bitEncode ((gadgetMachines (formula x).length (x.length + 1)).map
        (cost (literal (formula x) _) j))) := by
  rw [rowBits, tabulate_fin _ _ _
    (show (copyClock x).length = (formula x).length + 1 by
      simp [copyClock, clauseClock_length])]
  simp only [gadgetMachines, copies, List.product, bitEncode_eq_flatMap,
    List.flatMap_map, List.flatMap_assoc]
  congr 1
  apply congrArg ((List.finRange ((formula x).length + 1)).flatMap)
  funext d
  simp only [columns, firstFrame_delimit]
  have hv : (variableClock x).length = x.length + 1 := rfl
  rw [tabulate_fin _ _ _ hv]
  apply congrArg ((List.finRange (x.length + 1)).flatMap)
  funext w
  simp only [cells, firstFrame_delimit, afterFrame_delimit, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [entry_cost x j ((d, w), false), entry_cost x j ((d, w), true)]

private theorem encode_instance (x : Bits) :
    bitEncode (instanceFor (formula x) (x.length + 1)) =
      delimit (encodeNat ((copyClock x).length * (variableClock x).length * 2)) ++
        (tabulate (copiesRows .heavy) x (copyClock x) ++
          (tabulate (copiesRows .link) x (copyClock x) ++
            tabulate (fun z c => rowBits .clause z c []) x (clauseClock x))) := by
  have hc : (copyClock x).length = (formula x).length + 1 := by
    simp [copyClock, clauseClock_length]
  have hv : (variableClock x).length = x.length + 1 := rfl
  have rowsEq (kind) (mk : Copy (formula x).length (x.length + 1) →
      GadgetJob (formula x).length (x.length + 1))
      (hm : ∀ p, jobCoord (mk p) = (kind, p.1.val, p.2.val)) :
      tabulate (copiesRows kind) x (copyClock x) =
        (copies (formula x).length (x.length + 1)).flatMap fun p =>
          delimit (bitEncode ((gadgetMachines (formula x).length (x.length + 1)).map
            (cost (literal (formula x) _) (mk p)))) := by
    rw [tabulate_fin _ _ _ hc]
    simp only [copies, List.product, List.flatMap_assoc, List.flatMap_map]
    apply congrArg ((List.finRange ((formula x).length + 1)).flatMap)
    funext c
    rw [copiesRows, tabulate_fin _ _ _ hv]
    apply congrArg ((List.finRange (x.length + 1)).flatMap)
    funext v
    simp only [firstFrame_delimit, afterFrame_delimit]
    simpa only [hm (c, v)] using rowBits_eq x (mk (c, v))
  have clausesEq :
      tabulate (fun z c => rowBits .clause z c []) x (clauseClock x) =
        (List.finRange (formula x).length).flatMap fun c =>
          delimit (bitEncode ((gadgetMachines (formula x).length (x.length + 1)).map
            (cost (literal (formula x) _) (.inr (.inr c))))) := by
    rw [tabulate_fin _ _ _ (clauseClock_length x)]
    apply congrArg ((List.finRange (formula x).length).flatMap)
    funext c
    exact rowBits_eq x (.inr (.inr c))
  rw [rowsEq .heavy Sum.inl (fun _ => rfl), rowsEq .link (Sum.inr ∘ Sum.inl) (fun _ => rfl),
    clausesEq, hc, hv]
  change delimit (encodeNat _) ++ bitEncode ((instanceFor (formula x) (x.length + 1)).2) = _
  simp only [instanceFor, machineLength, bitEncode_eq_flatMap, gadgetJobs, List.flatMap_map,
    List.flatMap_append, Function.comp_def, List.append_assoc]

private theorem polyEncodeInstance :
    IsPolyTime fun x => bitEncode (instanceFor (formula x) (x.length + 1)) := by
  have copiesTime : IsPolyTime copyClock := polyConsFalse polyClauseClock
  have varsTime : IsPolyTime variableClock := polyConsFalse isPolyTime_id
  have pairCount := polyEncodeMul (polyEncodeLength copiesTime) (polyEncodeLength varsTime)
  have machineCount := polyEncodeMul pairCount (polyConst (encodeNat 2))
  have copyRows (kind) := polyTabulate (polyCopiesRows kind) isPolyTime_id copiesTime
  have clauses := polyTabulate (f := fun z c => rowBits .clause z c [])
    (polyRow .clause polyFirstFrame polyAfterFrame (polyConst [])) isPolyTime_id polyClauseClock
  convert polyPack machineCount (polyAppend (copyRows .heavy) (polyAppend (copyRows .link) clauses))
    using 2 with x
  simpa only [decode_encodeNat, id_eq] using encode_instance x

open Cslib.Complexity.DenseSAT (denseSatDec) in
private theorem denseSat_reduction :
    PolyManyOneRed denseSatDec unrelatedMachinesMakespanTwoDec := by
  classical
  refine ⟨_, polyEncodeInstance, fun x => ?_⟩
  rw [unrelatedMachinesMakespanTwoDec, bitDecode_bitEncode, Bool.eq_iff_iff,
    denseSatDec, decide_eq_true_eq, decide_eq_true_eq,
    and_iff_right (good_instance _ (Nat.succ_pos _)), feasible_iff_dense]

/-- **SAT reduces to UNRELATED PARALLEL MACHINES WITH MAKESPAN 2.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Lenstra, Shmoys and Tardos (1990), Theorem 5; Garey and
Johnson (1979), [SS8] (identical machines). -/
public theorem satDec_polyManyOneRed_unrelatedMachinesMakespanTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unrelatedMachinesMakespanTwoDec
    := by
  exact (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans denseSat_reduction

end MetaMathlibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwo
