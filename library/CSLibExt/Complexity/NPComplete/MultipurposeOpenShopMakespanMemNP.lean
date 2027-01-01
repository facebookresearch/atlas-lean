/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Membership of multipurpose open shop makespan in NP

The certificate gives a table of (machine, start, finish) triples. An auxiliary list of
indices, checked to contain zero and to be closed under successor up to both dimensions,
lets the verifier run nested loops over the table using only framed list scans. Neither the
number of machines nor the makespan bound is used as a loop bound. The verifier checks the
finish times by binary addition and compares intervals by endpoints, including empty intervals.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (completionTime StagesWellFormed)

/-! ### Tests on decoded data

A reader may return any representation that decodes to the desired value. In particular,
indexing a list need not canonicalize the number stored there. A test must run in polynomial
time even on malformed words, but its specification only concerns successful decodes.
-/

section

variable {A : Type} [BitstringEncoding A]

private theorem testSet {f g : A → List ℕ} (hf : Readable f) (hg : Readable g) :
    Test (fun a => (f a).toFinset = (g a).toFinset) := by
  have sub {u v : A → List ℕ} (hu : Readable u) (hv : Readable v) :
      Test (fun a => (u a).toFinset ⊆ (v a).toFinset) := by
    simpa only [Finset.subset_iff, List.mem_toFinset] using
      Test.all (R := fun a b => b ∈ v a) hu (Test.mem Readable.input.snd hv.lift)
  simpa only [le_antisymm_iff] using (sub hf hg).and (sub hg hf)

private theorem testDisjoint {a b c d : A → ℕ} (ha : Readable a) (hb : Readable b)
    (hc : Readable c) (hd : Readable d) :
    Test (fun x => Disjoint (Finset.Ico (a x) (b x)) (Finset.Ico (c x) (d x))) := by
  simp only [← Finset.disjoint_coe, Finset.coe_Ico, Set.Ico_disjoint_Ico, ← not_lt,
    max_lt_iff, lt_min_iff]
  exact (((Test.lt ha hb).and (Test.lt hc hb)).and ((Test.lt ha hd).and (Test.lt hc hd))).not

end

/-! ### The schedule checks -/

private abbrev Shop := MultipurposeOpenShopMakespanInstance
private abbrev Table := List (List (ℕ × ℕ × ℕ))
private abbrev Certificate := List ℕ × Table

-- A total interpretation of the table. Even a short row gives a candidate schedule,
-- with missing triples interpreted as zero; all its operations still have to pass the tests.
private def cell (t : Table) (j s : ℕ) := (t.getD j []).getD s (0, 0, 0)

private def Covers (l : List ℕ) (n : ℕ) : Prop :=
  0 ∈ l ∧ ∀ k ∈ l, k < n → ∃ b ∈ l, k + 1 = b

private def On (l : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop := ∀ k ∈ l, k < n → P k

private def Each (i : Shop) (l : List ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  On l i.2.2.1.length fun j => On l i.2.1.length (P j)

private def Shape (i : Shop) (l : List ℕ) : Prop :=
  (0 < i.2.1.length ∧ (∀ M ∈ i.2.1, ∀ k ∈ M, k < i.1) ∧
    On l i.2.1.length fun s => On l i.2.1.length fun u =>
      (i.2.1.getD s []).toFinset = (i.2.1.getD u []).toFinset → s = u) ∧
  (∀ M ∈ i.2.1, 0 < M.length) ∧ ∀ job ∈ i.2.2.1, job.length = i.2.1.length

private def Fits (i : Shop) (t : Table) (j s : ℕ) : Prop :=
  (cell t j s).1 ∈ i.2.1.getD s [] ∧
  (cell t j s).2.1 + (i.2.2.1.getD j []).getD s 0 = (cell t j s).2.2 ∧
  (cell t j s).2.2 ≤ i.2.2.2

private def Compatible (t : Table) (j s k u : ℕ) : Prop :=
  (j = k → ¬s = u → Disjoint (Finset.Ico (cell t j s).2.1 (cell t j s).2.2)
    (Finset.Ico (cell t k u).2.1 (cell t k u).2.2)) ∧
  (¬(j = k ∧ s = u) → (cell t j s).1 = (cell t k u).1 →
    Disjoint (Finset.Ico (cell t j s).2.1 (cell t j s).2.2)
      (Finset.Ico (cell t k u).2.1 (cell t k u).2.2))

private def Accept (i : Shop) (c : Certificate) : Prop :=
  Covers c.1 i.2.2.1.length ∧ Covers c.1 i.2.1.length ∧ Shape i c.1 ∧
  Each i c.1 (Fits i c.2) ∧ Each i c.1 fun j s => Each i c.1 (Compatible c.2 j s)

section

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
  {l : A → List ℕ} {f : A → List B} {i : A → Shop} {t : A → Table} {j s k u : A → ℕ}

private theorem testCovers (hl : Readable l) (hf : Readable f) :
    Test (fun a => Covers (l a) (f a).length) := by
  unfold Covers
  apply Test.and (Test.mem (Readable.const 0) hl)
  apply Test.all hl
  apply Test.imp (Test.lt Readable.input.snd hf.lift.len)
  apply Test.ex hl.lift
  exact Test.eq (Readable.input.fst.snd.add (.const 1)) Readable.input.snd

private theorem testOn {P : A → ℕ → Prop} (hl : Readable l) (hf : Readable f)
    (hp : Test (fun z : A × ℕ => P z.1 z.2)) :
    Test (fun a => On (l a) (f a).length (P a)) := by
  unfold On
  apply Test.all hl
  exact (Test.lt Readable.input.snd hf.lift.len).imp hp

private theorem testEach {P : A → ℕ → ℕ → Prop} (hi : Readable i) (hl : Readable l)
    (hp : Test (fun z : (A × ℕ) × ℕ => P z.1.1 z.1.2 z.2)) :
    Test (fun a => Each (i a) (l a) (P a)) := by
  unfold Each
  apply testOn hl hi.snd.snd.fst
  apply testOn hl.lift hi.snd.fst.lift
  exact hp

private theorem testShape (hi : Readable i) (hl : Readable l) :
    Test (fun a => Shape (i a) (l a)) := by
  have stages := hi.snd.fst
  unfold Shape
  refine Test.and (.and (Test.lt (.const 0) stages.len) (.and ?_ ?_)) (.and ?_ ?_)
  · apply Test.all stages
    apply Test.all Readable.input.snd
    exact Test.lt Readable.input.snd hi.fst.lift.lift
  · apply testOn hl stages
    apply testOn hl.lift stages.lift
    exact (testSet (stages.lift.lift.get Readable.input.fst.snd [])
      (stages.lift.lift.get Readable.input.snd [])).imp
        (Test.eq Readable.input.fst.snd Readable.input.snd)
  · apply Test.all stages
    exact Test.lt (.const 0) Readable.input.snd.len
  · apply Test.all hi.snd.snd.fst
    exact Test.eq Readable.input.snd.len stages.lift.len

private theorem readCell (ht : Readable t) (hj : Readable j) (hs : Readable s) :
    Readable (fun a => cell (t a) (j a) (s a)) :=
  (ht.get hj []).get hs (0, 0, 0)

private theorem testFits (hi : Readable i) (ht : Readable t) (hj : Readable j) (hs : Readable s) :
    Test (fun a => Fits (i a) (t a) (j a) (s a)) := by
  have v := readCell ht hj hs
  exact (Test.mem v.fst (hi.snd.fst.get hs [])).and
    ((Test.eq (v.snd.fst.add ((hi.snd.snd.fst.get hj []).get hs 0)) v.snd.snd).and
      (Test.le v.snd.snd hi.snd.snd.snd))

private theorem testCompatible (ht : Readable t) (hj : Readable j) (hs : Readable s)
    (hk : Readable k) (hu : Readable u) :
    Test (fun a => Compatible (t a) (j a) (s a) (k a) (u a)) := by
  have v := readCell ht hj hs
  have w := readCell ht hk hu
  have sep := testDisjoint v.snd.fst v.snd.snd w.snd.fst w.snd.snd
  have jobs := Test.eq hj hk
  have stages := Test.eq hs hu
  exact (jobs.imp (stages.not.imp sep)).and
    ((jobs.and stages).not.imp ((Test.eq v.fst w.fst).imp sep))

end

private theorem testAccept : Test (fun z : Shop × Certificate => Accept z.1 z.2) := by
  have r : Readable (fun z : Shop × Certificate => z) := Readable.input
  have l := r.snd.fst
  unfold Accept
  refine Test.and (testCovers l r.fst.snd.snd.fst)
    (.and (testCovers l r.fst.snd.fst) (.and (testShape r.fst l) (.and ?_ ?_)))
  · apply testEach r.fst l
    exact testFits r.fst.lift.lift r.snd.snd.lift.lift Readable.input.fst.snd Readable.input.snd
  · apply testEach r.fst l
    apply testEach r.fst.lift.lift l.lift.lift
    exact testCompatible r.snd.snd.lift.lift.lift.lift Readable.input.fst.fst.fst.snd
      Readable.input.fst.fst.snd Readable.input.fst.snd Readable.input.snd

/-! ### Correctness -/

private theorem on_iff {l : List ℕ} {n : ℕ} (h : Covers l n) {P : ℕ → Prop} :
    On l n P ↔ ∀ k : Fin n, P k := by
  have mem : ∀ k : ℕ, k < n → k ∈ l := by
    intro k
    induction k with
    | zero => exact fun _ => h.1
    | succ k ih =>
      intro hk
      have lt : k < n := Nat.lt_of_succ_lt hk
      obtain ⟨b, hb, e⟩ := h.2 k (ih lt) lt
      exact e.symm ▸ hb
  exact ⟨fun p k => p k (mem k k.isLt) k.isLt, fun p k _ hk => p ⟨k, hk⟩⟩

private theorem each_iff {i : Shop} {l : List ℕ} (hj : Covers l i.2.2.1.length)
    (hs : Covers l i.2.1.length) {P : ℕ → ℕ → Prop} :
    Each i l P ↔ ∀ (j : Job i) (s : Stage i), P j s := by
  simp only [Each, on_iff hj, on_iff hs]

private theorem shape_iff {i : Shop} {l : List ℕ} (hs : Covers l i.2.1.length) :
    Shape i l ↔ WellFormed i := by
  have nodup (ms : List (List ℕ)) :
      (∀ s u : Fin ms.length, (ms.getD s []).toFinset = (ms.getD u []).toFinset → s.val = u.val) ↔
        (ms.map List.toFinset).Nodup := by
    simp only [List.nodup_iff_injective_getElem, Function.Injective, List.getElem_map,
      List.getD_eq_getElem _ _ (Fin.isLt _), Fin.ext_iff]
    constructor
    · intro h s u
      exact h ⟨s, by simpa using s.isLt⟩ ⟨u, by simpa using u.isLt⟩
    · intro h s u
      exact @h ⟨s, by simp⟩ ⟨u, by simp⟩
  simp only [Shape, on_iff hs, nodup, List.length_pos_iff, WellFormed, StagesWellFormed]

private theorem sound {i : Shop} {c : Certificate} (h : Accept i c) :
    WellFormed i ∧ MultipurposeOpenShopMakespanFeasible i := by
  obtain ⟨hj, hs, shape, fit, pairs⟩ := h
  have hw := (shape_iff hs).mp shape
  simp only [each_iff hj hs] at fit pairs
  let σ (j : Job i) (s : Stage i) := (cell c.2 j s).2.1
  have mem (j : Job i) (s : Stage i) : (cell c.2 j s).1 ∈ i.2.1.get s := by
    simpa only [List.getD_eq_getElem _ _ s.isLt, List.get_eq_getElem] using (fit j s).1
  let a (j : Job i) (s : Stage i) : Fin i.1 :=
    ⟨_, hw.1.2.1 _ (List.get_mem _ s) _ (mem j s)⟩
  have finish (j : Job i) (s : Stage i) : σ j s + processingTime i j s = (cell c.2 j s).2.2 := by
    simpa only [σ, processingTime, List.getD_eq_getElem _ _ j.isLt, List.get_eq_getElem] using
      (fit j s).2.1
  refine ⟨hw, σ, a, ⟨mem, ?_, ?_⟩, ?_⟩
  · intro j s u hsu
    rw [finish, finish]
    exact (pairs j s j u).1 rfl (fun e => hsu (Fin.ext e))
  · intro j s k u hne he
    rw [finish, finish]
    exact (pairs j s k u).2 (fun e => hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2)))
      (congrArg Fin.val he)
  · intro j
    apply Finset.sup_le
    intro s _
    rw [finish]
    exact (fit j s).2.2

private def schedule (i : Shop) (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1) :
    Table := List.ofFn fun j => List.ofFn fun s => (a j s, σ j s, σ j s + processingTime i j s)

private theorem cell_schedule (i : Shop) (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1)
    (j : Job i) (s : Stage i) : cell (schedule i σ a) j s =
      ((a j s).val, σ j s, σ j s + processingTime i j s) := by
  simp [cell, schedule, List.getD_eq_getElem?_getD, j.isLt, s.isLt]

private theorem complete {i : Shop} (hw : WellFormed i) {σ : Job i → Stage i → ℕ}
    {a : Job i → Stage i → Fin i.1}
    (ha : MultipurposeOpenShopPrecedenceMakespan.IsMPMOpenShopSchedule i.1 i.2.1
      (processingTime i) σ a) (hk : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2)
    {n : ℕ} (hn : i.2.2.1.length ≤ n) (hr : i.2.1.length ≤ n) :
    Accept i (List.range (n + 1), schedule i σ a) := by
  have cover (m : ℕ) (hm : m ≤ n) : Covers (List.range (n + 1)) m := by
    refine ⟨List.mem_range.mpr (by omega), fun k _ h => ⟨k + 1, List.mem_range.mpr ?_, rfl⟩⟩
    omega
  have hj := cover _ hn
  have hs := cover _ hr
  simp only [Accept, each_iff hj hs, shape_iff hs]
  refine ⟨hj, hs, hw, ?_, ?_⟩
  · intro j s
    simp only [Fits, cell_schedule, List.getD_eq_getElem _ _ s.isLt,
      List.getD_eq_getElem _ _ j.isLt]
    exact ⟨ha.1 j s, rfl, (Finset.sup_le_iff.mp (hk j)) s (Finset.mem_univ s)⟩
  · intro j s k u
    simp only [Compatible, cell_schedule]
    constructor
    · intro e hsu
      obtain rfl := Fin.ext e
      exact ha.2.1 _ _ _ (fun h => hsu (congrArg Fin.val h))
    · intro hne he
      exact ha.2.2 j s k u (by simpa only [Ne, Prod.mk.injEq, Fin.ext_iff] using hne) (Fin.ext he)

/-! ### Certificate length and the bitstring verifier -/

-- The two list dimensions count frames, but the bounds on machines and times count bits.
private theorem input_bounds {x : List Bool} {i : Shop} (hx : bitDecode x = some i) :
    i.2.2.1.length ≤ x.length ∧ i.2.1.length ≤ x.length ∧
    i.1.size ≤ x.length + 1 ∧ i.2.2.2.size ≤ x.length + 1 := by
  have size (p : List Bool) (n : ℕ) (h : bitDecode p = some n) : n.size ≤ p.length + 1 := by
    rw [← show decodeNat p = n from Option.some.inj h, ← BinaryNatEncoding.length_encodeNat,
      ← normalizeNat_eq_encode_decode]
    exact length_normalizeNat_le p
  obtain ⟨m, ms, jobs, K⟩ := i
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, s, rfl, hq, hs⟩ := decoded_pair_parts hr
  obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts hs
  have := decoded_list_length_le hq
  have := decoded_list_length_le hu
  have := size _ _ hp
  have := size _ _ hv
  simp only [List.length_append, length_delimit]
  omega

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  let indices := (X + 1) * (2 * (X + 1) + 1)
  let triple := 5 * (X + 1) + 2
  let row := X * (2 * triple + 1)
  2 * indices + 1 + X * (2 * row + 1)

private theorem short {x : List Bool} {i : Shop} (hx : bitDecode x = some i)
    (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1)
    (hk : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    (bitEncode (List.range (x.length + 1), schedule i σ a)).length ≤ budget.eval x.length := by
  obtain ⟨hj, hs, hm, ht⟩ := input_bounds hx
  have hl := bounded_nat_list_encode_length_le (List.range (x.length + 1)) (x.length + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat, schedule]
  refine pair_bound hl (list_bound (by simpa using hj) ?_)
  intro row hrow
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
  refine list_bound (by simpa using hs) ?_
  intro triple htriple
  obtain ⟨s, rfl⟩ := List.mem_ofFn.mp htriple
  have he : σ j s + processingTime i j s ≤ i.2.2.2 :=
    Finset.sup_le_iff.mp (hk j) s (Finset.mem_univ s)
  have := (Nat.size_le_size (a j s).isLt.le).trans hm
  have := (Nat.size_le_size he).trans ht
  have := (Nat.size_le_size (Nat.le_add_right (σ j s) (processingTime i j s))).trans this
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-- **`OMPM||C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeOpenShopMakespan_mem_NP :
    multipurposeOpenShopMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have nums := polyDecodable_list (polyDecodable_list hn)
  have hi : PolyDecodable Shop := polyDecodable_prod hn (polyDecodable_prod nums
    (polyDecodable_prod nums hn))
  have hc : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn))))
  refine DecodedInputTests.mem_NP_of_checks (check := Accept)
    (good := fun i => WellFormed i ∧ MultipurposeOpenShopMakespanFeasible i)
    hi hc budget (fun x => ?_) testAccept (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := Shop) x <;> simp [multipurposeOpenShopMakespanDec, hx]
  · rintro x i hx ⟨hw, σ, a, ha, hk⟩
    obtain ⟨hj, hs, -⟩ := input_bounds hx
    exact ⟨_, complete hw ha hk hj hs, short hx σ a hk⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan
