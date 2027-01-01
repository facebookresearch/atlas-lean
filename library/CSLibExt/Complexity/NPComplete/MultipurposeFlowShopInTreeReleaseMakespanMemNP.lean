/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import Mathlib.Data.List.Sort
import Mathlib.Order.Fin.Basic

/-!
# NP membership for the unit-time multipurpose flow shop with in-trees and release dates

The certificate supplies the job and stage indices and a table of start times and machines.
The verifier checks each index list by its length and by comparing successive entries, then
uses nested frame loops for all the constraints. In particular, it never iterates up to the
binary machine count or the makespan bound. The table is read with defaults, so even a ragged
table specifies total functions; it is their values that must satisfy every constraint.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MultipurposeFlowShopPrecedenceMakespan (Prec completionTime IsPrecedenceSchedule
  PrecedenceWellFormed StagesWellFormed)

abbrev Bits := List Bool

/-! ### Certifying the lists of indices -/

/-- Compare a list with its shift, using its claimed length as the final upper bound. -/
theorem checks_increasing {A : Type} [BitstringEncoding A] {xs : A → List ℕ} {i : A → ℕ}
    (hl : Reads xs) (hi : Reads i) :
    Checks (fun a => ((xs a) ++ [i a]).IsChain (· < ·)) := by
  obtain ⟨u, hu, su⟩ := hl
  obtain ⟨v, hv, sv⟩ := hi
  refine ⟨_, polyAll2 (P := fun _ p q => decide (decodeNat p < decodeNat q))
    (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (PolyTime.const []) hu ((polyAppend hu (hv.comp polyDelimit)).comp polyAfterFrame), ?_⟩
  intro x a hx
  have e : decodeNat (v x) = i a := Option.some.inj (sv hx)
  have h := su hx
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, he⟩ := Option.map_eq_some_iff.mp h
  have shift : afterFrame (u x ++ delimit (v x)) =
      ((bs ++ [v x]).tail.map delimit).flatten := by
    rw [blocks_decode_sound hb]
    cases bs with
    | nil => simpa using afterFrame_delimit (v x) []
    | cons => simp [afterFrame_delimit]
  have he' : xs a ++ [i a] = (bs ++ [v x]).map decodeNat := by simp [he, e]
  simp only [Function.comp_apply, shift, he', List.isChain_map]
  rw [blocks_decode_sound hb, all2_frames, List.isChain_iff_forall₂, List.dropLast_concat,
    List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Prod.forall]

variable {B : Type}

abbrev Indices := ℕ × List ℕ

def Valid (data : List B) (u : Indices) : Prop :=
  data.length = u.1 ∧ u.2.length = u.1 ∧ (u.2 ++ [u.1]).IsChain (· < ·)

def indices (n : ℕ) : Indices := (n, List.range n)

theorem valid_iff (data : List B) (u : Indices) : Valid data u ↔ u = indices data.length := by
  obtain ⟨n, xs⟩ := u
  constructor
  · rintro ⟨rfl, hl, hc⟩
    obtain ⟨hp, -, hb⟩ := List.pairwise_append.mp (List.isChain_iff_pairwise.mp hc)
    have hs : xs ⊆ List.range data.length := fun a ha =>
      List.mem_range.mpr (hb a ha _ (List.mem_singleton_self _))
    have hperm := (hp.sortedLT.nodup.subperm hs).perm_of_length_le (by simpa using hl.ge)
    exact Prod.ext rfl (hperm.eq_of_pairwise' hp List.pairwise_lt_range)
  · intro h
    rw [h]
    refine ⟨rfl, List.length_range, ?_⟩
    change (List.range data.length ++ [data.length]).IsChain (· < ·)
    rw [← List.range_succ]
    exact List.pairwise_lt_range.isChain

/-! ### Checking the machine environment and the in-tree -/

abbrev Input := MultipurposeFlowShopInTreeReleaseMakespanInstance
abbrev Edges := List (ℕ × ℕ)

def StageCheck (m : ℕ) (μ : List (List ℕ)) (ss : List ℕ) : Prop :=
  (¬μ.length = 0) ∧ (∀ M ∈ μ, ∀ k ∈ M, k < m) ∧
    (∀ s ∈ ss, ∀ t ∈ ss, (μ.getD s []).toFinset = (μ.getD t []).toFinset → s = t) ∧
    ∀ M ∈ μ, ¬M.length = 0

theorem stageCheck_iff (m : ℕ) (μ : List (List ℕ)) :
    StageCheck m μ (List.range μ.length) ↔ StagesWellFormed m μ ∧ ∀ M ∈ μ, M ≠ [] := by
  have h : (μ.map List.toFinset).Nodup ↔
      ∀ s ∈ List.range μ.length, ∀ t ∈ List.range μ.length,
        (μ.getD s []).toFinset = (μ.getD t []).toFinset → s = t := by
    rw [List.nodup_iff_injective_getElem]
    simp only [List.mem_range]
    constructor
    · intro hn s hs t ht he
      rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht] at he
      have hs' : s < (μ.map List.toFinset).length := by simpa using hs
      have ht' : t < (μ.map List.toFinset).length := by simpa using ht
      exact congrArg Fin.val (@hn ⟨s, hs'⟩ ⟨t, ht'⟩ (by simpa only [List.getElem_map] using he))
    · intro hn s t he
      have hs : s.val < μ.length := by simpa using s.isLt
      have ht : t.val < μ.length := by simpa using t.isLt
      apply Fin.ext
      apply hn s hs t ht
      rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht]
      simpa only [List.getElem_map] using he
  simp only [StageCheck, StagesWellFormed, h, List.length_eq_zero_iff, ne_eq, and_assoc]

def Immediate (es : Edges) (js : List ℕ) (j k : ℕ) : Prop :=
  (j, k) ∈ es ∧ ∀ c ∈ js, ¬((j, c) ∈ es ∧ (c, k) ∈ es)

def TreeCheck (es : Edges) (u : Indices) : Prop :=
  (∀ q ∈ es, q.1 < u.1 ∧ q.2 < u.1) ∧ (∀ j ∈ u.2, (j, j) ∉ es) ∧
    (∀ j ∈ u.2, ∀ a ∈ u.2, ∀ b ∈ u.2, (j, a) ∈ es → (a, b) ∈ es → (j, b) ∈ es) ∧
    ∀ j ∈ u.2, ∀ a ∈ u.2, ∀ b ∈ u.2, Immediate es u.2 j a → Immediate es u.2 j b → a = b

theorem treeCheck_iff (i : Input) :
    TreeCheck i.2.2.2.1 (indices i.2.2.1.length) ↔
      PrecedenceWellFormed i.2.2.1.length i.2.2.2.1 ∧
      ∀ j a b, ImmediateSuccessor i j a → ImmediateSuccessor i j b → a = b := by
  have order : IsStrictOrder (Job i) (Prec i.2.2.2.1) ↔
      (∀ j : Job i, ¬Prec i.2.2.2.1 j j) ∧
      ∀ j a b : Job i, Prec i.2.2.2.1 j a → Prec i.2.2.2.1 a b → Prec i.2.2.2.1 j b := by
    constructor
    · intro h
      exact ⟨h.irrefl, h.trans⟩
    · rintro ⟨hr, ht⟩
      exact { irrefl := hr, trans := ht }
  simp only [TreeCheck, indices, PrecedenceWellFormed, order, ImmediateSuccessor, Immediate,
    Prec, Fin.forall_iff, List.mem_range, Fin.mk.injEq, and_assoc]

/-! ### Checking a timetable -/

abbrev Table := List (List (ℕ × ℕ))
abbrev Cert := Indices × Indices × Table

def cell (T : Table) (j s : ℕ) : ℕ × ℕ := (T.getD j []).getD s (0, 0)

/-- The machine belongs to the stage, and the unit interval fits in the time window. -/
def Placed (i : Input) (j s : ℕ) (p : ℕ × ℕ) : Prop :=
  p.2 < i.1 ∧ p.2 ∈ i.2.1.getD s [] ∧ ¬p.1 < i.2.2.1.getD j 0 ∧ p.1 < i.2.2.2.2

/-- Compare two operations for stage order, precedence and machine collisions. -/
def Compatible (es : Edges) (j s k t : ℕ) (p q : ℕ × ℕ) : Prop :=
  (j = k → s < t → p.1 < q.1) ∧ ((j, k) ∈ es → p.1 < q.1) ∧
    (p.2 = q.2 → p.1 = q.1 → j = k ∧ s = t)

def Runs (i : Input) (js ss : List ℕ) (T : Table) : Prop :=
  ∀ j ∈ js, ∀ s ∈ ss, Placed i j s (cell T j s) ∧
    ∀ k ∈ js, ∀ t ∈ ss, Compatible i.2.2.2.1 j s k t (cell T j s) (cell T k t)

def Accept (i : Input) (c : Cert) : Prop :=
  Valid i.2.2.1 c.1 ∧ Valid i.2.1 c.2.1 ∧ StageCheck i.1 i.2.1 c.2.1.2 ∧
    TreeCheck i.2.2.2.1 c.1 ∧ Runs i c.1.2 c.2.1.2 c.2.2

theorem tests_accept : Checks (fun z : Input × Cert => Accept z.1 z.2) := by
  unfold Accept Valid StageCheck TreeCheck Immediate Runs Placed Compatible cell
  simp only [Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset]
  repeat' first
    | apply Checks.and | apply Checks.all | apply Checks.not | apply Checks.imp
    | apply Checks.lengthEq | apply Checks.eq | apply Checks.lt | apply Checks.mem
    | apply Checks.edge | apply checks_increasing
    | apply Reads.self | apply Reads.fst | apply Reads.snd | apply Decoded.Readable.get
    | apply Reads.const

/-! ### Soundness and completeness on decoded instances -/

/-- With the two enumerations checked, the loops visit exactly the operations of the instance. -/
theorem accept_iff (i : Input) (c : Cert) :
    Accept i c ↔ c.1 = indices i.2.2.1.length ∧ c.2.1 = indices i.2.1.length ∧ WellFormed i ∧
      ∀ (j : Job i) (s : Stage i), Placed i j s (cell c.2.2 j s) ∧
        ∀ (k : Job i) (t : Stage i),
          Compatible i.2.2.2.1 j s k t (cell c.2.2 j s) (cell c.2.2 k t) := by
  simp only [Accept, valid_iff]
  refine and_congr_right fun hj => and_congr_right fun hs => ?_
  rw [hj, hs, treeCheck_iff]
  simp only [indices, stageCheck_iff, WellFormed, Runs, List.mem_range, Fin.forall_iff, and_assoc]

theorem sound {i : Input} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ MultipurposeFlowShopInTreeReleaseMakespanFeasible i := by
  obtain ⟨-, -, hw, hc⟩ := (accept_iff i c).mp h
  let σ (j : Job i) (s : Stage i) := (cell c.2.2 j s).1
  let a (j : Job i) (s : Stage i) : Fin i.1 := ⟨(cell c.2.2 j s).2, (hc j s).1.1⟩
  refine ⟨hw, σ, a, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro j s
    have hm := (hc j s).1.2.1
    rw [List.getD_eq_getElem _ _ s.isLt] at hm
    exact hm
  · intro j s hs
    exact ((hc j s).2 j ⟨s.val + 1, hs⟩).1 rfl (Nat.lt_succ_self _)
  · intro j s k t hne ha
    rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
    intro ht
    obtain ⟨hj, hs⟩ := ((hc j s).2 k t).2.2 (congrArg Fin.val ha) ht
    exact hne (Prod.ext (Fin.ext hj) (Fin.ext hs))
  · intro j k hjk t
    exact Finset.sup_le_iff.mpr fun s _ => ((hc j s).2 k t).2.1 hjk
  · intro j s
    have hr := le_of_not_gt (hc j s).1.2.2.1
    rw [List.getD_eq_getElem _ _ j.isLt] at hr
    exact hr
  · intro j
    exact Finset.sup_le_iff.mpr fun s _ => (hc j s).1.2.2.2

theorem stage_order {r : ℕ} {f : Fin r → ℕ}
    (h : ∀ (s : Fin r) (hs : s.val + 1 < r), f s + 1 ≤ f ⟨s.val + 1, hs⟩) : StrictMono f := by
  cases r with
  | zero => exact fun s => Fin.elim0 s
  | succ r => exact Fin.strictMono_iff_lt_succ.mpr fun s => h s.castSucc s.succ.isLt

def certificate (i : Input) (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1) : Cert :=
  (indices i.2.2.1.length, indices i.2.1.length,
    List.ofFn fun j => List.ofFn fun s => (σ j s, (a j s).val))

theorem complete {i : Input} {σ : Job i → Stage i → ℕ} {a : Job i → Stage i → Fin i.1}
    (hw : WellFormed i) (hs : IsPrecedenceSchedule i.1 i.2.1 i.2.2.2.1 σ a)
    (hr : ∀ j s, releaseDate i j ≤ σ j s)
    (hd : ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2) :
    Accept i (certificate i σ a) := by
  have lookup (j : Job i) (s : Stage i) :
      cell (certificate i σ a).2.2 j s = (σ j s, (a j s).val) := by
    simp [cell, certificate, List.getD]
  refine (accept_iff _ _).mpr ⟨rfl, rfl, hw, fun j s => ?_⟩
  rw [lookup]
  constructor
  · unfold Placed
    rw [List.getD_eq_getElem _ _ s.isLt, List.getD_eq_getElem _ _ j.isLt]
    exact ⟨(a j s).isLt, hs.1.1 j s, not_lt.mpr (hr j s),
      Finset.sup_le_iff.mp (hd j) s (Finset.mem_univ _)⟩
  · intro k t
    rw [lookup]
    refine ⟨?_, fun hjk => Finset.sup_le_iff.mp (hs.2 j k hjk t) s (Finset.mem_univ _), ?_⟩
    · intro hj hst
      obtain rfl := Fin.ext hj
      exact stage_order (hs.1.2.1 j) hst
    · intro hm ht
      by_contra hne
      have hdis := hs.1.2.2 j s k t (fun e => hne ⟨congrArg (fun p => p.1.val) e,
        congrArg (fun p => p.2.val) e⟩) (Fin.ext hm)
      rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton] at hdis
      exact hdis ht

/-! ### A cubic bound on the canonical witness -/

theorem input_bounds {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.2.2.1.length ≤ x.length + 1 ∧ i.2.1.length ≤ x.length + 1 ∧
      i.1.size ≤ x.length + 1 ∧ i.2.2.2.2.size ≤ x.length + 1 := by
  have size {b : Bits} {n : ℕ} (h : bitDecode b = some n) : n.size ≤ b.length + 1 := by
    have e : decodeNat b = n := Option.some.inj h
    rw [← e, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le b
  obtain ⟨m, μ, rs, es, K⟩ := i
  obtain ⟨w, a, rfl, hm, ha⟩ := decoded_pair_parts hx
  obtain ⟨u, b, rfl, hu, hb⟩ := decoded_pair_parts ha
  obtain ⟨r, c, rfl, hr, hc⟩ := decoded_pair_parts hb
  obtain ⟨e, d, rfl, -, hd⟩ := decoded_pair_parts hc
  have := size hm
  have := size hd
  have := decoded_list_length_le hu
  have := decoded_list_length_le hr
  simp only [List.length_append, length_delimit]
  omega

theorem indices_size {n y : ℕ} (hn : n ≤ y) :
    (bitEncode (indices n)).length ≤ 2 * y + 1 + y * (2 * y + 1) := by
  have hl := bounded_nat_list_encode_length_le (List.range n) y
    (by simpa using hn) fun _ ha => (List.mem_range.mp ha).trans_le hn
  have hs : n.size ≤ y := Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  change (delimit (bitEncode n) ++ bitEncode (List.range n)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

theorem table_axis_size {A : Type} [BitstringEncoding A] {n y b : ℕ} (f : Fin n → A)
    (hn : n ≤ y) (hf : ∀ j, (bitEncode (f j)).length ≤ b) :
    (bitEncode (List.ofFn f)).length ≤ y * (2 * b + 1) := by
  refine Decoded.list_bound (by simpa using hn) ?_
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  exact hf j

theorem certificate_size {x : Bits} {i : Input} (hx : bitDecode x = some i)
    {σ : Job i → Stage i → ℕ} (a : Job i → Stage i → Fin i.1)
    (hd : ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2) :
    (bitEncode (certificate i σ a)).length ≤ 45 * (x.length + 1) ^ 3 := by
  obtain ⟨hj, hs, hm, hk⟩ := input_bounds hx
  set y := x.length + 1
  have ht : (bitEncode (certificate i σ a).2.2).length ≤
      y * (2 * (y * (2 * (3 * y + 1) + 1)) + 1) := by
    refine table_axis_size _ hj fun j => table_axis_size _ hs fun s => ?_
    have ht : σ j s < i.2.2.2.2 := Finset.sup_le_iff.mp (hd j) s (Finset.mem_univ _)
    have h₁ : (σ j s).size ≤ y := (Nat.size_le_size ht.le).trans hk
    have h₂ : (a j s).val.size ≤ y := (Nat.size_le_size (a j s).isLt.le).trans hm
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    dsimp only
    omega
  have h₁ := indices_size hj
  have h₂ := indices_size hs
  change (delimit (bitEncode (indices i.2.2.1.length)) ++
    (delimit (bitEncode (indices i.2.1.length)) ++ (bitEncode (certificate i σ a).2.2))).length ≤ _
  simp only [List.length_append, length_delimit]
  have hy : 1 ≤ y := Nat.succ_pos _
  have hy₂ := Nat.le_mul_of_pos_right y hy
  have hy₃ := Nat.le_mul_of_pos_right (y * y) hy
  nlinarith

/-! ### The verifier on arbitrary strings -/

theorem decodable : PolyDecodable Input ∧ PolyDecodable Cert := by
  constructor <;>
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat

theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ (i : Input) (c : Cert),
      bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  exact Decoded.Test.verifier (R := Accept) tests_accept decodable.1 decodable.2

/-- **`FMPM|intree; r_i; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem multipurposeFlowShopInTreeReleaseMakespan_mem_NP :
    multipurposeFlowShopInTreeReleaseMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ MultipurposeFlowShopInTreeReleaseMakespanFeasible i)
    (check := Accept) decodable.1 decodable.2 (Polynomial.C 45 * (Polynomial.X + 1) ^ 3)
    (fun x => ?_) tests_accept (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Input) x <;> simp [multipurposeFlowShopInTreeReleaseMakespanDec, hx]
  · obtain ⟨hw, σ, a, hs, hr, hd⟩ := hg
    refine ⟨certificate i σ a, complete hw hs hr hd, ?_⟩
    simpa using certificate_size hx a hd

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan
