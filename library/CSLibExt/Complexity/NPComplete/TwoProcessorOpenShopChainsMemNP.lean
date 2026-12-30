/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopChainsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.FinCases

/-!
# OPEN SHOP O2|chains|Cmax belongs to NP

The certificate lists both start and finish times, in job order. The verifier uses binary
addition tests for the durations, checks each job against the deadline and compares each pair
of jobs on each machine. Distinct starts are required even for zero durations. In contrast,
a zero-duration task occupies an empty interval in the within-job test.

The first machine's start time is a strict ranking along every precedence arc: distinct jobs
have distinct starts, and a job finishes no earlier than it starts. Checking the ranking on
arcs thus rules out cycles without computing a transitive closure.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DecodedInputTests
open NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)

private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Arc := ℕ × ℕ
private abbrev Bits := List Bool

private def row (c : List Row) (j : ℕ) : Row := c.getD j ((0, 0), (0, 0))

private def fits (d : ℕ) (job : List ℕ) (r : Row) : Bool :=
  decide (job.length = 2 ∧ r.1.1 + job.getD 0 0 = r.1.2 ∧ r.2.1 + job.getD 1 0 = r.2.2 ∧
    r.1.2 ≤ d ∧ r.2.2 ≤ d ∧
    (r.1.2 ≤ r.1.1 ∨ r.1.2 ≤ r.2.1 ∨ r.2.2 ≤ r.1.1 ∨ r.2.2 ≤ r.2.1))

private def apart (u v : ℕ × ℕ) : Bool :=
  decide ((u.1 < v.1 ∧ u.2 ≤ v.1) ∨ (v.1 < u.1 ∧ v.2 ≤ u.1))

private def separate (r s : Row) : Bool := apart r.1 s.1 && apart r.2 s.2

private def precedes (r s : Row) : Bool :=
  decide (r.1.1 < s.1.1 ∧ r.1.2 ≤ s.1.1 ∧ r.1.2 ≤ s.2.1 ∧ r.2.2 ≤ s.1.1 ∧ r.2.2 ≤ s.2.1)

private def respects (c : List Row) (e : Arc) : Bool :=
  decide (e.1 < c.length ∧ e.2 < c.length) && precedes (row c e.1) (row c e.2)

private def uniqueEnds (a b : Arc) : Bool := decide (a.1 ≠ b.1 ∧ a.2 ≠ b.2)

private def Checks (i : TwoProcessorOpenShopChainsInstance) (c : List Row) : Prop :=
  i.1.1 = 2 ∧ 0 < i.1.2.2 ∧ i.1.2.1.length = c.length ∧
    (∀ j : Fin i.1.2.1.length, fits i.1.2.2 (i.1.2.1.get j) (row c j) = true) ∧
    c.Pairwise (fun r s => separate r s = true) ∧
    i.2.Pairwise (fun a b => uniqueEnds a b = true) ∧ ∀ e ∈ i.2, respects c e = true

private theorem chains {es : List Arc} {c : List Row}
    (hu : es.Pairwise (fun a b => uniqueEnds a b = true))
    (hr : ∀ e ∈ es, respects c e = true) : F3UnitChainsLateJobs.ChainsWellFormed c.length es := by
  simp only [uniqueEnds, decide_eq_true_eq] at hu
  simp only [respects, precedes, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hs : Std.Symm (fun a b : Arc => a.1 ≠ b.1 ∧ a.2 ≠ b.2) :=
    ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  refine ⟨hu.imp (fun h he => h.1 (congrArg Prod.fst he)), fun e he => (hr e he).1,
    fun a ha b hb h => by_contra fun hn => (hu.forall ha hb hn).1 h,
    fun a ha b hb h => by_contra fun hn => (hu.forall ha hb hn).2 h, ?_⟩
  have hlt : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ es) a b →
      (row c a).1.1 < (row c b).1.1 := by
    intro a b h
    induction h with
    | single he => exact (hr _ he).2.1
    | tail _ he ih => exact ih.trans (hr _ he).2.1
  exact fun i hi => lt_irrefl _ (hlt i i hi)

private theorem sound {i : TwoProcessorOpenShopChainsInstance} {c : List Row} (h : Checks i c) :
    WellFormed i ∧ TwoProcessorOpenShopChainsFeasible i := by
  obtain ⟨⟨m, jobs, d⟩, es⟩ := i
  obtain ⟨rfl, hd, hl, hf, hs, hu, hr⟩ := h
  change jobs.length = c.length at hl
  change ∀ j : Fin jobs.length, fits d (jobs.get j) (row c j) = true at hf
  simp only [fits, decide_eq_true_eq, List.get_eq_getElem, List.getD_eq_getElem?_getD] at hf
  have hj : ∀ job ∈ jobs, job.length = 2 := by
    intro job hjob
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hjob
    exact (hf j).1
  have hc := chains hu hr
  rw [← hl] at hc
  let σ (p : Fin 2) (j : Fin jobs.length) :=
    if p = 0 then (row c j).1.1 else (row c j).2.1
  have sep (j k : Fin jobs.length) (hjk : j ≠ k) : separate (row c j) (row c k) = true := by
    have aux (a b : Fin jobs.length) (hab : a < b) : separate (row c a) (row c b) = true := by
      have e := List.pairwise_iff_getElem.mp hs a b (hl ▸ a.isLt) (hl ▸ b.isLt) hab
      rw [List.getElem_eq_getD ((0, 0), (0, 0)), List.getElem_eq_getD ((0, 0), (0, 0))] at e
      exact e
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact aux j k hlt
    · simpa only [separate, apart, or_comm] using aux k j hgt
  simp only [separate, apart, Bool.and_eq_true, decide_eq_true_eq] at sep
  refine ⟨⟨⟨Nat.two_pos, hj, hd⟩, rfl, hc⟩, σ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p j k he
    by_contra hn
    have e := sep j k hn
    change Fin 2 at p
    fin_cases p <;> simp [σ] at he <;> omega
  · intro p j k hlt
    have e := sep k j (fun he => (ne_of_lt hlt) (congrArg (σ p) he))
    have f := hf k
    change Fin 2 at p
    fin_cases p <;> simp [σ, taskLength] at hlt ⊢ <;> omega
  · intro j p q hn
    have f := hf j
    rw [Set.Ico_disjoint_Ico]
    change Fin 2 at p q
    fin_cases p <;> fin_cases q <;> simp [σ, taskLength] at hn ⊢ <;> omega
  · intro p j
    have f := hf j
    change Fin 2 at p
    fin_cases p <;> simp [σ, taskLength] <;> omega
  · intro a b he p q
    have f := hf a
    have e := hr _ he
    simp only [respects, precedes, Bool.and_eq_true, decide_eq_true_eq] at e
    change Fin 2 at p q
    fin_cases p <;> fin_cases q <;> simp [σ, taskLength] <;> omega

private theorem complete {i : TwoProcessorOpenShopChainsInstance} (hw : WellFormed i)
    (hf : TwoProcessorOpenShopChainsFeasible i) : ∃ c, Checks i c := by
  obtain ⟨⟨m, jobs, d⟩, es⟩ := i
  obtain ⟨⟨-, hj, hd⟩, hm, hn, hb, hs, hp, ha⟩ := hw
  change m = 2 at hm
  subst m
  obtain ⟨σ, ⟨hinj, hmach, hjob, hend⟩, harc⟩ := hf
  change Fin 2 → Fin jobs.length → ℕ at σ
  let task (p : Fin 2) (j : Fin jobs.length) :=
    (σ p j, σ p j + (jobs.get j).getD p 0)
  let r (j : Fin jobs.length) : Row := (task 0 j, task 1 j)
  have get (j : Fin jobs.length) : row (List.ofFn r) j = r j := by
    rw [row, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  refine ⟨List.ofFn r, rfl, hd, (List.length_ofFn).symm, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [get]
    have h := Set.Ico_disjoint_Ico.mp (hjob j 0 1 (show (0 : Fin 2) ≠ 1 by decide))
    have h₀ := hend 0 j
    have h₁ := hend 1 j
    have hl : (jobs.get j).length = 2 := hj _ (List.get_mem _ _)
    simp only [fits, r, task, decide_eq_true_eq, taskLength, Fin.val_zero, Fin.val_one]
      at h h₀ h₁ ⊢
    exact ⟨hl, trivial, trivial, h₀, h₁, by omega⟩
  · have pair (p : Fin 2) (a b : Fin jobs.length) (hne : a ≠ b) :
        apart (task p a) (task p b) = true := by
      simp only [apart, task, decide_eq_true_eq]
      rcases lt_or_gt_of_ne ((hinj p).ne hne) with h | h
      · exact .inl ⟨h, hmach p b a h⟩
      · exact .inr ⟨h, hmach p a b h⟩
    apply List.pairwise_iff_getElem.mpr
    intro a b h₁ h₂ hab
    rw [List.getElem_ofFn, List.getElem_ofFn, separate, Bool.and_eq_true]
    exact ⟨pair 0 _ _ (by simp [hab.ne]), pair 1 _ _ (by simp [hab.ne])⟩
  · apply List.Pairwise.imp_of_mem _ hn
    intro a b h₁ h₂ hne
    exact decide_eq_true ⟨fun h => hne (hs a h₁ b h₂ h), fun h => hne (hp a h₁ b h₂ h)⟩
  · rintro ⟨a, b⟩ he
    obtain ⟨h₁, h₂⟩ := hb _ he
    let j : Fin jobs.length := ⟨a, h₁⟩
    let k : Fin jobs.length := ⟨b, h₂⟩
    have hne : j ≠ k := by
      intro h
      have hab : a = b := congrArg Fin.val h
      subst b
      exact ha a (.single he)
    have strict : σ 0 j < σ 0 k := lt_of_le_of_ne
      ((Nat.le_add_right _ _).trans (harc j k he 0 0)) ((hinj 0).ne hne)
    simp only [respects, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn]
    refine ⟨⟨h₁, h₂⟩, ?_⟩
    change precedes (row (List.ofFn r) j) (row (List.ofFn r) k) = true
    rw [get, get, precedes, decide_eq_true_eq]
    exact ⟨strict, harc j k he 0 0, harc j k he 0 1, harc j k he 1 0, harc j k he 1 1⟩

/-! ### Polynomial-time checks on job and arc indices -/

-- Canonicalize before applying the raw range map: list elements can have noncanonical encodings.
private theorem indices {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} (hl : Reads l) (hc : PolyCanonical β) :
    Reads (fun x => List.range (l x).length) := by
  obtain ⟨F, hf, he⟩ := hl
  obtain ⟨C, hc, hC⟩ := polyCanonical_list hc
  obtain ⟨G, hg, hG⟩ := PolyRaw.rangeLength (α := β)
  refine ⟨_, (hf.comp hc).comp hg, fun h => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, hC _ _ (he h), hG, bitDecode_bitEncode]

private theorem pairwisePoly {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : β → β → Prop} (hl : Reads l) (hc : PolyCanonical β) (d : β)
    (hp : ∀ {u v : (α × ℕ) × ℕ → β}, Reads u → Reads v →
      DecodedInputTests.Checks (fun z => p (u z) (v z))) :
    DecodedInputTests.Checks (fun x => (l x).Pairwise p) := by
  have iff (a : List β) : a.Pairwise p ↔ ∀ i ∈ List.range a.length, ∀ j ∈ List.range a.length,
      i < j → p (a.getD i d) (a.getD j d) := by
    simp only [List.pairwise_iff_getElem, List.mem_range]
    constructor
    · intro h i hi j hj hij
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact h i j hi hj hij
    · intro h i j hi hj hij
      rw [List.getElem_eq_getD d, List.getElem_eq_getD d]
      exact h i hi j hj hij
  simp only [iff]
  apply Checks.all (indices hl hc)
  apply Checks.all (indices hl hc).lift
  apply Checks.imp (Checks.lt Reads.self.fst.snd Reads.self.snd)
  exact hp (Decoded.Readable.get hl.lift.lift Reads.self.fst.snd d)
    (Decoded.Readable.get hl.lift.lift Reads.self.snd d)

private theorem apartPoly {α : Type} [BitstringEncoding α] {u v : α → ℕ × ℕ}
    (hu : Reads u) (hv : Reads v) :
    DecodedInputTests.Checks (fun x => apart (u x) (v x) = true) := by
  simp only [apart, decide_eq_true_eq]
  exact ((Checks.lt hu.fst hv.fst).and (Decoded.Test.le hu.snd hv.fst)).or
    ((Checks.lt hv.fst hu.fst).and (Decoded.Test.le hv.snd hu.fst))

private theorem checkPoly :
    DecodedInputTests.Checks (fun z : TwoProcessorOpenShopChainsInstance × List Row =>
      Checks z.1 z.2) := by
  have h : Reads (fun z : TwoProcessorOpenShopChainsInstance × List Row => z) := Reads.self
  have jobs := h.fst.fst.snd.fst
  have d := h.fst.fst.snd.snd
  have c := h.snd
  have arc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  unfold Checks
  apply Checks.and (Checks.eq h.fst.fst.fst (.const 2))
  apply Checks.and (Checks.lt (.const 0) d)
  apply Checks.and (Checks.lengthEq jobs (Decoded.Readable.len c))
  refine Checks.and ?_ (Checks.and ?_ (Checks.and ?_ ?_))
  · have jobs_eq (xs : List (List ℕ)) (t : List Row) (b : ℕ) :
        (∀ j : Fin xs.length, fits b (xs.get j) (row t j) = true) ↔
          ∀ j ∈ List.range xs.length, fits b (xs.getD j []) (row t j) = true := by
      simp only [List.mem_range, Fin.forall_iff, List.get_eq_getElem]
      exact forall_congr' fun j => forall_congr' fun hj => by rw [List.getD_eq_getElem _ _ hj]
    simp only [jobs_eq]
    apply Checks.all (indices jobs (polyCanonical_list polyCanonical_nat))
    simp only [fits, decide_eq_true_eq]
    have j : Reads (fun z : (TwoProcessorOpenShopChainsInstance × List Row) × ℕ => z.2) :=
      Reads.self.snd
    have a := Decoded.Readable.get jobs.lift j []
    have r := Decoded.Readable.get c.lift j ((0, 0), (0, 0))
    apply Checks.and (Checks.lengthEq a (.const 2))
    apply Checks.and (Checks.eq (Decoded.Readable.add r.fst.fst
      (Decoded.Readable.get a (Reads.const 0) 0)) r.fst.snd)
    apply Checks.and (Checks.eq (Decoded.Readable.add r.snd.fst
      (Decoded.Readable.get a (Reads.const 1) 0)) r.snd.snd)
    apply Checks.and (Decoded.Test.le r.fst.snd d.lift)
    apply Checks.and (Decoded.Test.le r.snd.snd d.lift)
    exact Checks.or (Decoded.Test.le r.fst.snd r.fst.fst) (Checks.or
      (Decoded.Test.le r.fst.snd r.snd.fst) (Checks.or (Decoded.Test.le r.snd.snd r.fst.fst)
        (Decoded.Test.le r.snd.snd r.snd.fst)))
  · apply pairwisePoly c (polyCanonical_prod arc arc) ((0, 0), (0, 0))
    intro u v hu hv
    simp only [separate, Bool.and_eq_true]
    exact (apartPoly hu.fst hv.fst).and (apartPoly hu.snd hv.snd)
  · apply pairwisePoly h.fst.snd arc (0, 0)
    intro u v hu hv
    simp only [uniqueEnds, decide_eq_true_eq]
    exact (Checks.eq hu.fst hv.fst).not.and (Checks.eq hu.snd hv.snd).not
  · simp only [respects, precedes, Bool.and_eq_true, decide_eq_true_eq]
    apply Checks.all h.fst.snd
    have e : Reads (fun z : (TwoProcessorOpenShopChainsInstance × List Row) × Arc => z.2) :=
      Reads.self.snd
    have r := Decoded.Readable.get c.lift e.fst ((0, 0), (0, 0))
    have s := Decoded.Readable.get c.lift e.snd ((0, 0), (0, 0))
    have len := Decoded.Readable.len c
    apply Checks.and ((Checks.lt e.fst (Decoded.Readable.lift len)).and
      (Checks.lt e.snd (Decoded.Readable.lift len)))
    apply Checks.and (Checks.lt r.fst.fst s.fst.fst)
    exact Checks.and (Decoded.Test.le r.fst.snd s.fst.fst) (Checks.and
      (Decoded.Test.le r.fst.snd s.snd.fst) (Checks.and (Decoded.Test.le r.snd.snd s.fst.fst)
        (Decoded.Test.le r.snd.snd s.snd.fst)))

-- Run the decoded predicate directly on the examples.
private def verify (z : Bits × Bits) : Bool :=
  match bitDecode (α := TwoProcessorOpenShopChainsInstance) z.1, bitDecode (α := List Row) z.2 with
  | some i, some c => by
    letI : Decidable (Checks i c) := by unfold Checks; infer_instance
    exact decide (Checks i c)
  | _, _ => false

private theorem verify_iff {x w : Bits} {i : TwoProcessorOpenShopChainsInstance} {c : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ Checks i c := by
  simp [verify, hx, hw]

/-! ### Certificate size and NP membership -/

private theorem certLength {x : Bits} {i : TwoProcessorOpenShopChainsInstance} {c : List Row}
    (hx : bitDecode x = some i) (hc : Checks i c) :
    (bitEncode c).length ≤ x.length * (18 * x.length + 9) := by
  obtain ⟨-, -, hl, hf, -⟩ := hc
  have bounds : c.length ≤ x.length ∧ i.1.2.2.size ≤ x.length := by
    obtain ⟨shop, arcs, rfl, hs, -⟩ := decoded_pair_parts hx
    obtain ⟨m, rest, rfl, -, hr⟩ := decoded_pair_parts hs
    obtain ⟨jobs, d, rfl, hj, hd⟩ := decoded_pair_parts hr
    have hn : decodeNat d = i.1.2.2 := Option.some.inj hd
    have hsize := Cslib.Complexity.FramedCNF.length_normalizeNat_le d
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hn,
      BinaryNatEncoding.length_encodeNat] at hsize
    refine ⟨hl.symm.le.trans ((decoded_list_length_le hj).trans ?_), hsize.trans ?_⟩ <;>
      simp only [List.length_append, length_delimit] <;> omega
  refine le_trans (Cslib.Complexity.PolyTimeKit.length_bitEncode_list_le
    (m := 9 * x.length + 4) ?_) ?_
  · intro r h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
    have f := hf ⟨j, by omega⟩
    simp only [fits, row, List.getD_eq_getElem _ _ hj, decide_eq_true_eq] at f
    have hsize (a : ℕ) (ha : a ≤ i.1.2.2) := (Nat.size_le_size ha).trans bounds.2
    have s₀ := hsize c[j].1.1 (by omega)
    have e₀ := hsize c[j].1.2 (by omega)
    have s₁ := hsize c[j].2.1 (by omega)
    have e₁ := hsize c[j].2.2 (by omega)
    rw [Cslib.Complexity.PolyTimeKit.length_bitEncode_prod,
      BinaryNatEncoding.bitEncode_pair_nat_length, BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  · apply Nat.mul_le_mul bounds.1
    omega

/-- **OPEN SHOP `O2|chains|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoProcessorOpenShopChains_mem_NP :
    twoProcessorOpenShopChainsDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hi : PolyDecodable TwoProcessorOpenShopChainsInstance := polyDecodable_prod
    (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn)) hn))
    (polyDecodable_list hp)
  have hw : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod hp hp)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ TwoProcessorOpenShopChainsFeasible i)
    (check := Checks) hi hw (Polynomial.X * (Polynomial.C 18 * Polynomial.X + Polynomial.C 9))
    (fun x => ?_) checkPoly (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := TwoProcessorOpenShopChainsInstance) x <;>
      simp [twoProcessorOpenShopChainsDec, hx]
  · obtain ⟨c, hc⟩ := complete h.1 h.2
    exact ⟨c, hc, by simpa using certLength hx hc⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains
