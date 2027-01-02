/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O2UnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two-machine unit open shop with chains and a bound on the number of late jobs

Replace each start time by its rank among the occupied slots. This preserves strict comparisons
and cannot delay any operation. The certificate lists the two new times of each job and the indices
of the late jobs. It also supplies an increasing list of indices for scanning the two tables
(start times and precedence arcs). The verifier checks that this list covers both tables.
On an input of `b` bits, each input list has length at most `b`, so indices from `0` through `b`
suffice. With this choice the certificate takes at most `50 (b + 1)²` bits (`short_witness`).

In each table distinct rows must differ in both columns: this checks machine capacities for the
start times, and excludes repeated arcs, branching and merging for the chains. Strict increase of
start times along the arcs rules out cycles without a separate reachability computation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsLateJobs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop ListChecks
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le size_le_self)
open DecodedInputTests

private abbrev Table := List (ℕ × ℕ)

private def row (t : Table) (j : ℕ) := t.getD j (0, 0)

private def Separate (t : Table) : Prop :=
  ∀ i < t.length, ∀ j < t.length, i ≠ j →
    (row t i).1 ≠ (row t j).1 ∧ (row t i).2 ≠ (row t j).2

private def Before (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∧ p.1 < q.2 ∧ p.2 < q.1 ∧ p.2 < q.2

private def Valid (d : List ℕ) (e : Table) (k : ℕ) (t : Table) (l : List ℕ) : Prop :=
  t.length = d.length ∧ l.length ≤ k ∧ Separate e ∧ Separate t ∧
    (∀ a ∈ e, a.1 < t.length ∧ a.2 < t.length ∧ Before (row t a.1) (row t a.2)) ∧
    ∀ j < d.length, (row t j).1 ≠ (row t j).2 ∧
      ((row t j).1 < d.getD j 0 ∧ (row t j).2 < d.getD j 0 ∨ j ∈ l)

private theorem row_get {t : Table} {j : ℕ} (h : j < t.length) : row t j = t[j] := by
  simp [row, List.getD_eq_getElem?_getD, h]

private theorem separate_iff (e : Table) : Separate e ↔ e.Nodup ∧
    (∀ a ∈ e, ∀ b ∈ e, a.1 = b.1 → a = b) ∧ (∀ a ∈ e, ∀ b ∈ e, a.2 = b.2 → a = b) := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h
    have h' : ∀ i (hi : i < e.length) j (hj : j < e.length),
        e[i].1 = e[j].1 ∨ e[i].2 = e[j].2 → i = j := by
      intro i hi j hj he
      by_contra hn
      have hs := h i hi j hj hn
      rw [row_get hi, row_get hj] at hs
      exact he.elim hs.1 hs.2
    refine ⟨fun {i j} he => Fin.ext (h' i i.isLt j j.isLt (.inl (congrArg Prod.fst he))), ?_, ?_⟩
    · intro a ha b hb he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      obtain rfl := h' i hi j hj (.inl he)
      rfl
    · intro a ha b hb he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      obtain rfl := h' i hi j hj (.inr he)
      rfl
  · rintro ⟨hn, hf, hs⟩ i hi j hj hij
    rw [row_get hi, row_get hj]
    have hne : e[i] ≠ e[j] := fun he => hij (congrArg Fin.val
      (@hn ⟨i, hi⟩ ⟨j, hj⟩ he))
    exact ⟨fun he => hne (hf _ (List.getElem_mem hi) _ (List.getElem_mem hj) he),
      fun he => hne (hs _ (List.getElem_mem hi) _ (List.getElem_mem hj) he)⟩

private theorem valid_sound {d l : List ℕ} {e t : Table} {k : ℕ} (h : Valid d e k t l) :
    WellFormed (d, e, k) ∧ O2UnitChainsLateJobsFeasible (d, e, k) := by
  obtain ⟨ht, hl, he, hs, ha, hj⟩ := h
  obtain ⟨hn, hf, hg⟩ := (separate_iff e).mp he
  let σ : Fin 2 → Fin d.length → ℕ := fun m j =>
    if m = 0 then (row t j).1 else (row t j).2
  refine ⟨⟨hn, fun a hmem => ht ▸ (show a.1 < t.length ∧ a.2 < t.length from
    ⟨(ha a hmem).1, (ha a hmem).2.1⟩), hf, hg, ?_⟩, σ, ⟨?_, ?_, ?_⟩, ?_⟩
  · have inc : ∀ {a b}, Relation.TransGen (fun i j => (i, j) ∈ e) a b →
        (row t a).1 < (row t b).1 := by
      intro a b hab
      induction hab with
      | single h => exact (ha _ h).2.2.1
      | tail _ h ih => exact ih.trans (ha _ h).2.2.1
    exact fun _ hc => lt_irrefl _ (inc hc)
  · intro m i j hij
    apply Fin.ext
    by_contra hne
    obtain ⟨h₀, h₁⟩ := hs i (ht.symm ▸ i.isLt) j (ht.symm ▸ j.isLt) hne
    by_cases hm : m = 0 <;> simp [σ, hm, h₀, h₁] at hij
  · intro j a b hab
    have hne := (hj j j.isLt).1
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hne hab).elim
    · exact (hne hab.symm).elim
    · rfl
  · intro i j hij a b
    obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := (ha (i, j) hij).2.2
    unfold σ
    split <;> split <;> assumption
  · change (Finset.univ.filter fun j : Fin d.length =>
      d.get j < max (σ 0 j) (σ 1 j) + 1).card ≤ k
    refine le_trans (Finset.card_le_card_of_injOn (t := l.toFinset) Fin.val ?_
      Fin.val_injective.injOn) (l.toFinset_card_le.trans hl)
    intro j hm
    have hlate := (Finset.mem_filter.mp hm).2
    change d[j.val] < max (row t j).1 (row t j).2 + 1 at hlate
    rw [Finset.mem_coe, List.mem_toFinset]
    rcases (hj j j.isLt).2 with htime | hmem
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt,
        Option.getD_some] at htime
      omega
    · exact hmem

/-! ### Eliminating idle slots -/

private theorem compress {n : ℕ} {e : Table} {σ : Fin 2 → Fin n → ℕ}
    (h : IsUnitOpenShopSchedule 2 n e σ) :
    ∃ τ, IsUnitOpenShopSchedule 2 n e τ ∧ ∀ m j, τ m j ≤ σ m j ∧ τ m j < 2 * n := by
  let s := Finset.univ.image (fun p : Fin 2 × Fin n => σ p.1 p.2)
  let rank := fun x => (s.filter fun y => y < x).card
  have mem (m j) : σ m j ∈ s := Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩
  have strict {x y} (hx : x ∈ s) (hxy : x < y) : rank x < rank y := by
    apply Finset.card_lt_card
    exact ⟨Finset.monotone_filter_right _ (fun _ _ hlt => hlt.trans hxy), fun hsub =>
      lt_irrefl x (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hx, hxy⟩))).2⟩
  have inj : Set.InjOn rank s := by
    intro x hx y hy he
    exact le_antisymm (le_of_not_gt fun hlt => (strict hy hlt).ne he.symm)
      (le_of_not_gt fun hlt => (strict hx hlt).ne he)
  refine ⟨fun m j => rank (σ m j), ⟨fun m i j he => h.1 m (inj (mem m i) (mem m j) he),
    fun j a b he => h.2.1 j (inj (mem a j) (mem b j) he),
    fun i j hij a b => strict (mem a i) (h.2.2 i j hij a b)⟩, fun m j => ⟨?_, ?_⟩⟩
  · rw [← Finset.card_range (σ m j)]
    exact Finset.card_le_card fun _ hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  · have hc : s.card ≤ 2 * n := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := fun p : Fin 2 × Fin n =>
        σ p.1 p.2))
    exact lt_of_lt_of_le (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub =>
      lt_irrefl _ (Finset.mem_filter.mp (hsub (mem m j))).2⟩) hc

private theorem valid_complete {d : List ℕ} {e : Table} {k : ℕ} (hw : WellFormed (d, e, k))
    (hf : O2UnitChainsLateJobsFeasible (d, e, k)) :
    ∃ t l, Valid d e k t l ∧ (∀ p ∈ t, p.1 < 2 * d.length ∧ p.2 < 2 * d.length) ∧
      l.length ≤ d.length ∧ ∀ j ∈ l, j < d.length := by
  obtain ⟨σ, hs, hk⟩ := hf
  obtain ⟨τ, ht, hb⟩ := compress hs
  let t := List.ofFn fun j : Fin d.length => (τ 0 j, τ 1 j)
  let late := Finset.univ.filter fun j : Fin d.length => d.get j < max (σ 0 j) (σ 1 j) + 1
  let l := late.toList.map Fin.val
  have hlen : t.length = d.length := List.length_ofFn
  have get (j : ℕ) (hj : j < d.length) : row t j = (τ 0 ⟨j, hj⟩, τ 1 ⟨j, hj⟩) := by
    rw [row_get (hlen.symm ▸ hj)]
    simp [t]
  have hl : l.length = late.card := by simp [l]
  refine ⟨t, l, ⟨hlen, hl.trans_le hk, (separate_iff e).mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩,
    ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    rw [get i (hlen ▸ hi), get j (hlen ▸ hj)]
    exact ⟨fun he => hij (congrArg Fin.val (ht.1 0 he)),
      fun he => hij (congrArg Fin.val (ht.1 1 he))⟩
  · rintro ⟨i, j⟩ hij
    obtain ⟨hi, hj⟩ := hw.2.1 _ hij
    have hprec := ht.2.2 ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < t.length ∧ j < t.length ∧ Before (row t i) (row t j)
    rw [hlen, get i hi, get j hj]
    exact ⟨hi, hj, hprec 0 0, hprec 0 1, hprec 1 0, hprec 1 1⟩
  · intro j hj
    rw [get j hj]
    let u : Fin d.length := ⟨j, hj⟩
    refine ⟨fun he => (by decide : (0 : Fin 2) ≠ 1) (ht.2.1 u he), ?_⟩
    by_cases hm : u ∈ late
    · exact Or.inr (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hm, rfl⟩)
    · have hon : max (σ 0 u) (σ 1 u) + 1 ≤ d.get u :=
        le_of_not_gt fun hlt => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact Or.inl ⟨lt_of_le_of_lt (hb 0 u).1 ((le_max_left _ _).trans_lt hon),
        lt_of_le_of_lt (hb 1 u).1 ((le_max_right _ _).trans_lt hon)⟩
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨(hb 0 j).2, (hb 1 j).2⟩
  · rw [hl]
    simpa using Finset.card_le_univ late
  · intro j hj
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hj
    exact u.isLt

/-! ### Checking the decoded tables -/

private abbrev Word := List Bool
private abbrev Certificate := ℕ × List ℕ × Table × List ℕ

private def scan (js : List ℕ) (m : ℕ) (p : ℕ → Prop) : Prop :=
  ∀ j ∈ js, j < m → p j

private def scanSeparate (js : List ℕ) (t : Table) : Prop :=
  scan js t.length fun i => scan js t.length fun j => i ≠ j →
    (row t i).1 ≠ (row t j).1 ∧ (row t i).2 ≠ (row t j).2

private def check (i : F3UnitChainsLateJobsInstance) (c : Certificate) : Prop :=
  let (d, e, k) := i
  let (n, is, t, l) := c
  let js := 0 :: is
  (js.length = n ∧ js = List.range n) ∧ d.length ≤ n ∧ e.length ≤ n ∧
    t.length = d.length ∧ l.length ≤ k ∧ scanSeparate js e ∧ scanSeparate js t ∧
    (∀ a ∈ e, a.1 < t.length ∧ a.2 < t.length ∧ Before (row t a.1) (row t a.2)) ∧
    scan js d.length fun j => (row t j).1 ≠ (row t j).2 ∧
      ((row t j).1 < d.getD j 0 ∧ (row t j).2 < d.getD j 0 ∨ j ∈ l)

private theorem check_iff {d is l : List ℕ} {e t : Table} {k n : ℕ} :
    check (d, e, k) (n, is, t, l) ↔ 0 :: is = List.range n ∧ d.length ≤ n ∧ e.length ≤ n ∧
      Valid d e k t l := by
  have range : ((0 :: is).length = n ∧ 0 :: is = List.range n) ↔ 0 :: is = List.range n :=
    and_iff_right_of_imp fun he => by rw [he, List.length_range]
  simp only [check, range, Valid]
  refine and_congr_right fun hi => and_congr_right fun hd => and_congr_right fun he =>
    and_congr_right fun ht => ?_
  have rows {m : ℕ} (h : m ≤ n) (p : ℕ → Prop) : scan (0 :: is) m p ↔ ∀ j < m, p j := by
    rw [hi]
    exact ⟨fun hs j hj => hs j (List.mem_range.mpr (hj.trans_le h)) hj, fun hs j _ => hs j⟩
  simp only [scanSeparate, Separate, rows he, rows (ht.trans_le hd), rows hd]

private theorem separatePoly {α : Type} [BitstringEncoding α] {js : α → List ℕ} {t : α → Table}
    (hj : Reads js) (ht : Reads t) : Checks (fun x => scanSeparate (js x) (t x)) := by
  have len := Decoded.Readable.len ht
  unfold scanSeparate scan
  apply Checks.all hj
  apply Checks.imp (Checks.lt Reads.self.snd len.lift)
  apply Checks.all hj.lift
  apply Checks.imp (Checks.lt Reads.self.snd len.lift.lift)
  have i : Reads (fun z : (α × ℕ) × ℕ => z.1.2) := Reads.self.fst.snd
  have j : Reads (fun z : (α × ℕ) × ℕ => z.2) := Reads.self.snd
  have a := Decoded.Readable.get ht.lift.lift i (0, 0)
  have b := Decoded.Readable.get ht.lift.lift j (0, 0)
  exact (Checks.eq i j).not.imp ((Checks.eq a.fst b.fst).not.and (Checks.eq a.snd b.snd).not)

private theorem checkPoly : Checks (fun z : F3UnitChainsLateJobsInstance × Certificate =>
    check z.1 z.2) := by
  have h : Reads (fun z : F3UnitChainsLateJobsInstance × Certificate => z) := Reads.self
  have d := h.fst.fst
  have e := h.fst.snd.fst
  have n := h.snd.fst
  have js : Reads (fun z : F3UnitChainsLateJobsInstance × Certificate => 0 :: z.2.2.1) :=
    Decoded.Reads.cons (Reads.const 0) h.snd.snd.fst
  have t := h.snd.snd.snd.fst
  have l := h.snd.snd.snd.snd
  have len := Decoded.Readable.len t
  simp only [check]
  refine Checks.and ?_ (Checks.and (Checks.lengthLe d n) (Checks.and (Checks.lengthLe e n) ?_))
  · obtain ⟨J, hJ, hj⟩ := js
    obtain ⟨N, hN, hn⟩ := n
    refine ⟨_, polyIsRangeRaw hJ hN, fun hx => ?_⟩
    rw [isRangeRaw_eq (hj hx) (hn hx), isRange_eq_true_iff]
    exact ⟨fun h => ⟨(congrArg List.length h.2).trans List.length_range, h.2⟩,
      fun h => ⟨lt_of_lt_of_eq (Nat.succ_pos _) h.1, h.2⟩⟩
  apply Checks.and (Checks.lengthEq t (Decoded.Readable.len d))
  apply Checks.and (Checks.lengthLe l h.fst.snd.snd)
  apply Checks.and (separatePoly js e)
  apply Checks.and (separatePoly js t)
  apply Checks.and
  · apply Checks.all e
    have a : Reads (fun z : (F3UnitChainsLateJobsInstance × Certificate) × (ℕ × ℕ) => z.2) :=
      Reads.self.snd
    have u := Decoded.Readable.get t.lift a.fst (0, 0)
    have v := Decoded.Readable.get t.lift a.snd (0, 0)
    apply Checks.and (Checks.lt a.fst len.lift)
    apply Checks.and (Checks.lt a.snd len.lift)
    exact (Checks.lt u.fst v.fst).and ((Checks.lt u.fst v.snd).and
      ((Checks.lt u.snd v.fst).and (Checks.lt u.snd v.snd)))
  · unfold scan
    apply Checks.all js
    have j : Reads (fun z : (F3UnitChainsLateJobsInstance × Certificate) × ℕ => z.2) :=
      Reads.self.snd
    have r := Decoded.Readable.get t.lift j (0, 0)
    have due := Decoded.Readable.get d.lift j 0
    apply Checks.imp (Checks.lt j (Decoded.Readable.len d.lift))
    exact (Checks.eq r.fst r.snd).not.and (((Checks.lt r.fst due).and
      (Checks.lt r.snd due)).or (Checks.mem j l.lift))

-- Evaluate the typed check on the examples, rejecting malformed encodings.
private def verify (q : Word × Word) : Bool :=
  match bitDecode (α := F3UnitChainsLateJobsInstance) q.1, bitDecode (α := Certificate) q.2 with
  | some i, some c => by
    letI : Decidable (check i c) := by unfold check scanSeparate scan Before; infer_instance
    exact decide (check i c)
  | _, _ => false

/-! ### Certificate length and NP membership -/

private theorem short_witness {x : Word} {d : List ℕ} {e : Table} {k : ℕ}
    (hx : bitDecode x = some (d, e, k)) (hw : WellFormed (d, e, k))
    (hf : O2UnitChainsLateJobsFeasible (d, e, k)) :
    ∃ c : Certificate, check (d, e, k) c ∧ (bitEncode c).length ≤ 50 * (x.length + 1) ^ 2 := by
  obtain ⟨t, l, hv, hb, hl, hj⟩ := valid_complete hw hf
  have hd := decoded_fst_list_length_le hx
  have he := decoded_middle_list_length_le hx
  let is := (List.range x.length).map Nat.succ
  let c : Certificate := (x.length + 1, is, t, l)
  refine ⟨c, check_iff.mpr ⟨List.range_succ_eq_map.symm, hd.trans (Nat.le_succ _),
    he.trans (Nat.le_succ _), hv⟩, ?_⟩
  have hI := bounded_nat_list_encode_length_le is (x.length + 1) (by simp [is]) (by
    intro j h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact Nat.succ_lt_succ (List.mem_range.mp ha))
  have hL := bounded_nat_list_encode_length_le l x.length (hl.trans hd)
    (fun j hm => (hj j hm).trans_le hd)
  have hT : (bitEncode t).length ≤ x.length * (2 * (6 * x.length + 1) + 1) := by
    refine le_trans (length_bitEncode_list_le (m := 6 * x.length + 1) ?_)
      (Nat.mul_le_mul_right _ (hv.1.trans_le hd))
    intro p hp
    obtain ⟨ha, hb⟩ := hb p hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := size_le_self p.1
    have := size_le_self p.2
    omega
  have hN := size_le_self (x.length + 1)
  change (delimit (bitEncode (x.length + 1)) ++ (delimit (bitEncode is) ++
    (delimit (bitEncode t) ++ bitEncode l))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **OPEN SHOP `O2|p_ij=1;chains|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem o2UnitChainsLateJobs_mem_NP :
    o2UnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have n := polyDecodable_nat
  have nums := polyDecodable_list n
  have table := polyDecodable_list (polyDecodable_prod n n)
  have hi : PolyDecodable F3UnitChainsLateJobsInstance :=
    polyDecodable_prod nums (polyDecodable_prod table n)
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod n (polyDecodable_prod nums (polyDecodable_prod table nums))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ O2UnitChainsLateJobsFeasible i)
    (check := check) hi hc (Polynomial.C 50 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    checkPoly (fun i c h => valid_sound (check_iff.mp h).2.2.2) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := F3UnitChainsLateJobsInstance) x <;>
      simp [o2UnitChainsLateJobsDec, hx]
  · obtain ⟨c, hc, hb⟩ := short_witness hx h.1 h.2
    exact ⟨c, hc, by simpa using hb⟩

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsLateJobs
