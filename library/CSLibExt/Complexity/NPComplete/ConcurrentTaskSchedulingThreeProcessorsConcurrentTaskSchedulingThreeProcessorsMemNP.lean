/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessorsDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Concurrent task scheduling on three processors belongs to NP

`concurrentTaskSchedulingThreeProcessors_mem_NP` checks a list of binary start times.
A supplementary list of indices, with unary witnesses for consecutive indices, lets
the verifier scan all tasks. At each start time it checks the remaining capacity by
removing a running task and charging its degree. This takes at most three removals.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessors

open MetaMathlibExt BitstringEncoding
open ResourceConstrainedScheduling (Task req running bound)
open ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance PrecedenceWellFormed PrecedenceFeasible Prec)

open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le)
open DecodedInputTests (Checks mem_NP_of_checks)

section Helpers

open Computability (decodeNat)

private abbrev Bits := List Bool
private abbrev Input := PrecedenceResourceSchedulingInstance
private abbrev Indices := List ℕ × List (List ℕ)
private abbrev Table := List ℕ
private abbrev Cert := Indices × Table

variable {E A : Type} [BitstringEncoding E] [BitstringEncoding A]

private def Covers (u : Indices) (xs : List A) : Prop :=
  xs.length ∈ u.1 ∧ ∀ n ∈ u.1, n ≠ 0 → ∃ m ∈ u.1, ∃ l ∈ u.2,
    l.length = m ∧ (0 :: l).length = n

private theorem coversTest {f : E → Indices} {g : E → List A} (h : Reads f) (k : Reads g) :
    Tests (fun e => Covers (f e) (g e)) := by
  unfold Covers
  refine Tests.both ?_ (h.left.all ?_)
  · simpa using h.left.ex (R := fun e n => (g e).length = n) (k.up.lenEq source.right)
  · refine (source.right.eq (fixed 0)).neg.imp (h.left.up.ex (h.right.up.up.ex ?_))
    exact (source.right.lenEq source.left.right).both
      (((fixed 0).cons source.right).lenEq source.left.left.right)

private def Loop (u : Indices) (xs : List A) (p : ℕ → Prop) : Prop :=
  ∀ n ∈ u.1, n < xs.length → p n

private theorem loopTest {f : E → Indices} {g : E → List A} {p : E × ℕ → Prop}
    (h : Reads f) (k : Reads g) (a : Tests p) :
    Tests (fun e => Loop (f e) (g e) (fun n => p (e, n))) :=
  h.left.all (R := fun e n => n < (g e).length → p (e, n)) ((source.right.ltLen k.up).imp a)

omit [BitstringEncoding A] in
private theorem loop_iff {u : Indices} {xs : List A} (h : Covers u xs) (p : ℕ → Prop) :
    Loop u xs p ↔ ∀ i : Fin xs.length, p i.val := by
  have mem (n : ℕ) (hn : n ≤ xs.length) : n ∈ u.1 := by
    induction hn using Nat.decreasingInduction with
    | self => exact h.1
    | of_succ n _ ih =>
      obtain ⟨m, hm, l, _, hl, he⟩ := h.2 _ ih (Nat.succ_ne_zero _)
      rw [List.length_cons, hl] at he
      exact Nat.succ.inj he ▸ hm
  exact ⟨fun a i => a _ (mem _ i.isLt.le) i.isLt, fun a n _ hn => a ⟨n, hn⟩⟩

private def OrderCheck (u : Indices) (xs : List A) (es : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ es, p.1 < xs.length ∧ p.2 < xs.length) ∧
    (Loop u xs fun i => (i, i) ∉ es) ∧
    Loop u xs fun i => Loop u xs fun j => Loop u xs fun k =>
      (i, j) ∈ es → (j, k) ∈ es → (i, k) ∈ es

private theorem orderTest {f : E → Indices} {g : E → List A} {l : E → List (ℕ × ℕ)}
    (h : Reads f) (k : Reads g) (t : Reads l) :
    Tests (fun e => OrderCheck (f e) (g e) (l e)) := by
  unfold OrderCheck
  have i := (source (α := E × ℕ)).right
  have j := (source (α := (E × ℕ) × ℕ)).right
  have r := (source (α := ((E × ℕ) × ℕ) × ℕ)).right
  have irr := loopTest h k (Checks.edge t.up i i).not
  have tr := (Checks.edge t.up.up.up i.up.up j.up).imp ((Checks.edge t.up.up.up j.up r).imp
    (Checks.edge t.up.up.up i.up.up r))
  refine Tests.both (t.all ?_) (irr.both (loopTest h k (loopTest h.up k.up
    (loopTest h.up.up k.up.up tr))))
  exact (source.right.left.ltLen k.up).both (source.right.right.ltLen k.up)

private abbrev Rows := List (List ℕ)

private def degree (r : Rows) (i : ℕ) := (r.getD i []).getD 0 0

private theorem degreeAt {f : E → Rows} {g : E → ℕ} (r : Reads f) (i : Reads g) :
    Reads (fun e => degree (f e) (g e)) :=
  (r.getD i []).getD (fixed 0) 0

private def Shape (x : Input) : Prop :=
  x.1.1 = 3 ∧ x.1.2.1 = 1 ∧ x.1.2.2.1.length = 1 ∧ bound x.1 0 = 3 ∧
    0 < x.1.2.2.2.2 ∧ ∀ row ∈ x.1.2.2.2.1, row.length = 1 ∧
      (row.getD 0 0 = 1 ∨ row.getD 0 0 = 2)

private theorem shapeTest {f : E → Input} (x : Reads f) : Tests (fun e => Shape (f e)) := by
  have b := x.left.right.right.left
  have r := x.left.right.right.right
  have v := (source (α := E × List ℕ)).right
  have d := v.getD (fixed 0) 0
  unfold Shape
  refine (x.left.left.eq (fixed 3)).both ((x.left.right.left.eq (fixed 1)).both
    ((b.lenEq (fixed 1)).both (((b.getD (fixed 0) 0).eq (fixed 3)).both
      (((fixed 0).lt r.right).both (r.left.all ?_)))))
  exact (v.lenEq (fixed 1)).both (Checks.or (d.eq (fixed 1)) (d.eq (fixed 2)))

private theorem wf_iff (x : Input) {u : Indices} (h : Covers u x.1.2.2.2.1) :
    Shape x ∧ OrderCheck u x.1.2.2.2.1 x.2 ↔ WellFormed x := by
  simp only [Shape, OrderCheck, loop_iff h, WellFormed, PrecedenceWellFormed,
    ResourceConstrainedScheduling.WellFormed, bound, req]
  constructor
  · rintro ⟨⟨hm, hr, hl, hb, hd, rows⟩, pairs, irr, tr⟩
    refine ⟨⟨⟨by omega, by omega, by omega, ?_, ?_, hd⟩, pairs,
      { irrefl := irr, trans := tr }⟩, hm, hr, hb, ?_⟩
    · intro b hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hi0 : i = 0 := by omega
      subst i
      rw [List.getD_eq_getElem _ _ hi] at hb
      omega
    · intro row hrow
      obtain ⟨hlen, hdeg⟩ := rows row hrow
      refine ⟨by omega, fun k hk => ?_⟩
      have : k = 0 := by omega
      subst k
      omega
    · intro t
      rw [List.getD_eq_getElem _ _ t.isLt]
      exact (rows _ (List.getElem_mem _)).2
  · rintro ⟨⟨⟨-, -, hl, -, rows, hd⟩, pairs, ord⟩, hm, hr, hb, deg⟩
    refine ⟨⟨hm, hr, hl.trans hr, hb, hd, fun row hrow => ?_⟩, pairs, ord.irrefl, ord.trans⟩
    refine ⟨(rows row hrow).1.trans hr, ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    simpa only [List.getD_eq_getElem _ _ hi] using deg ⟨i, hi⟩

private def Limit (u : Indices) (r : Rows) : ℕ → (ℕ → Prop) → Prop
  | 0, p => Loop u r fun i => ¬ p i
  | n + 1, p => Loop u r fun i => p i →
      (degree r i = 1 → Limit u r n (fun j => p j ∧ j ≠ i)) ∧
      (degree r i = 2 → 0 < n ∧ Limit u r (n - 1) (fun j => p j ∧ j ≠ i))

private theorem limitTest (n : ℕ) {f : E → Indices} {g : E → Rows} {p : E × ℕ → Prop}
    (u : Reads f) (r : Reads g) (h : Tests p) :
    Tests (fun e => Limit (f e) (g e) n (fun i => p (e, i))) := by
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    cases n with
    | zero => simp only [Limit]; exact loopTest u r h.neg
    | succ n =>
      have i := (source (α := E × ℕ)).right
      have j := (source (α := (E × ℕ) × ℕ)).right
      have hp : Tests (fun e : (E × ℕ) × ℕ => p (e.1.1, e.2)) := by
        obtain ⟨s, hs, hv⟩ := h.pair
        exact ⟨_, (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame).comp hs,
          fun _ _ he => hv (decode_pair_fields (decode_pair_fields he).1).1
            (decode_pair_fields he).2⟩
      have rest := hp.both (j.eq i.up).neg
      have d := degreeAt r.up i
      have a := ih n (by omega) u.up r.up rest
      have b := ih (n - 1) (by omega) u.up r.up rest
      simp only [Limit]
      exact loopTest u r (h.imp (((d.eq (fixed 1)).imp a).both
        ((d.eq (fixed 2)).imp (((fixed 0).lt (fixed n)).both b))))

private theorem limit_iff {u : Indices} {r : Rows} (hc : Covers u r)
    (hd : ∀ i : Fin r.length, degree r i = 1 ∨ degree r i = 2)
    (n : ℕ) (p : ℕ → Prop) (s : Finset (Fin r.length))
    (hs : ∀ i, i ∈ s ↔ p i.val) :
    Limit u r n p ↔ ∑ i ∈ s, degree r i ≤ n := by
  induction n using Nat.strong_induction_on generalizing p s with
  | ind n ih =>
    have split (i) (hi : i ∈ s) := Finset.add_sum_erase s (fun j => degree r j.val) hi
    cases n with
    | zero =>
      rw [Limit, loop_iff hc]
      constructor
      · intro h
        have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => h i ((hs i).mp hi)
        simp [he]
      · intro h i hi
        have := split i ((hs i).mpr hi)
        have := hd i
        omega
    | succ n =>
      rw [Limit, loop_iff hc]
      have step (i : Fin r.length) (hi : p i.val) :
          ((degree r i = 1 → Limit u r n (fun j => p j ∧ j ≠ i.val)) ∧
            (degree r i = 2 → 0 < n ∧ Limit u r (n - 1) (fun j => p j ∧ j ≠ i.val))) ↔
            ∑ j ∈ s, degree r j ≤ n + 1 := by
        have he (j : Fin r.length) : j ∈ s.erase i ↔ p j.val ∧ j.val ≠ i.val := by
          simp only [Finset.mem_erase, hs, ne_eq, Fin.ext_iff, and_comm]
        rw [ih n (by omega) _ _ he, ih (n - 1) (by omega) _ _ he]
        have := split i ((hs i).mpr hi)
        have := hd i
        omega
      constructor
      · intro h
        rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
        · simp [he]
        · exact (step i ((hs i).mp hi)).mp (h i ((hs i).mp hi))
      · exact fun h i hi => (step i hi).mpr h

private def Schedule (x : Input) (u : Indices) (z : Table) : Prop :=
  Loop u x.1.2.2.2.1 fun i =>
    z.getD i 0 < x.1.2.2.2.2 ∧
    (Loop u x.1.2.2.2.1 fun j => (i, j) ∈ x.2 → z.getD i 0 < z.getD j 0) ∧
    Limit u x.1.2.2.2.1 3 (fun j => z.getD j 0 = z.getD i 0)

private def Accept (x : Input) (w : Cert) : Prop :=
  Covers w.1 x.1.2.2.2.1 ∧ (Shape x ∧ OrderCheck w.1 x.1.2.2.2.1 x.2) ∧ Schedule x w.1 w.2

private theorem acceptTest : Tests (fun e : Input × Cert => Accept e.1 e.2) := by
  have x := (source (α := Input × Cert)).left
  have w := (source (α := Input × Cert)).right
  have u := w.left
  have z := w.right
  have r := x.left.right.right.right.left
  have i := (source (α := (Input × Cert) × ℕ)).right
  have j := (source (α := ((Input × Cert) × ℕ) × ℕ)).right
  have a := z.up.getD i 0
  have b := z.up.up.getD j 0
  have prec := loopTest u.up r.up ((Checks.edge x.right.up.up i.up j).imp (a.up.lt b))
  have cap := limitTest 3 u.up r.up (b.eq a.up)
  exact (coversTest u r).both (((shapeTest x).both (orderTest u r x.right)).both
    (loopTest u r ((a.lt x.left.right.right.right.right.up).both (prec.both cap))))

private theorem schedule_iff {x : Input} {u : Indices} (hc : Covers u x.1.2.2.2.1)
    (hw : WellFormed x) (z : Table) (σ : Task x.1 → ℕ) (hz : ∀ i, z.getD i.val 0 = σ i) :
    Schedule x u z ↔ (∀ t, σ t + 1 ≤ x.1.2.2.2.2) ∧
      (∀ a, (running x.1 σ a).card ≤ x.1.1) ∧
      (∀ i j, Prec x i j → σ i + 1 ≤ σ j) ∧
      ∀ a, ∀ k < x.1.2.1, ∑ t ∈ running x.1 σ a, req x.1 t k ≤ bound x.1 k := by
  obtain ⟨-, hm, hr, hb, hd⟩ := hw
  have cap (i : Task x.1) :
      Limit u x.1.2.2.2.1 3 (fun j => z.getD j 0 = z.getD i.val 0) ↔
        ∑ j ∈ running x.1 σ (σ i), req x.1 j 0 ≤ 3 := by
    apply limit_iff hc hd
    intro j
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, hz]
    omega
  unfold Schedule
  simp only [loop_iff hc]
  constructor
  · intro h
    have load (a : ℕ) : ∑ t ∈ running x.1 σ a, req x.1 t 0 ≤ 3 := by
      rcases (running x.1 σ a).eq_empty_or_nonempty with he | ⟨i, hi⟩
      · simp [he]
      · obtain ⟨hl, hu⟩ := (Finset.mem_filter.mp hi).2
        have ha : a = σ i := by omega
        rw [ha]
        exact (cap i).mp (h i).2.2
    refine ⟨fun i => ?_, fun a => ?_, fun i j hij => ?_, fun a k hk => ?_⟩
    · rw [← hz i]
      exact (h i).1
    · rw [hm]
      calc
        _ = ∑ _t ∈ running x.1 σ a, (1 : ℕ) := by simp
        _ ≤ ∑ t ∈ running x.1 σ a, req x.1 t 0 := by
          exact Finset.sum_le_sum fun t _ => by have := hd t; omega
        _ ≤ 3 := load a
    · rw [← hz i, ← hz j]
      exact (h i).2.1 j hij
    · have : k = 0 := by omega
      rw [this, hb]
      exact load a
  · rintro ⟨dl, -, pr, res⟩ i
    refine ⟨?_, fun j hij => ?_, (cap i).mpr ?_⟩
    · rw [hz]
      exact dl i
    · rw [hz, hz]
      exact pr i j hij
    · rw [← hb]
      exact res _ _ (by omega)

private def indicesOf (N : ℕ) : Indices :=
  (List.range (N + 1), (List.range N).map fun k => List.replicate k 0)

omit [BitstringEncoding A] in
private theorem covers_indicesOf {xs : List A} {N : ℕ} (h : xs.length ≤ N) :
    Covers (indicesOf N) xs := by
  refine ⟨List.mem_range.mpr (by omega), fun n hn h0 => ?_⟩
  have hn' := List.mem_range.mp hn
  refine ⟨n - 1, List.mem_range.mpr (by omega), List.replicate (n - 1) 0,
    List.mem_map.mpr ⟨n - 1, List.mem_range.mpr (by omega), rfl⟩, by simp, ?_⟩
  simp only [List.length_cons, List.length_replicate]
  omega

private theorem size_decodeNat_le (p : Bits) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem input_bounds {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.1.2.2.2.1.length ≤ x.length ∧ i.1.2.2.2.2.size ≤ x.length := by
  obtain ⟨⟨m, r, b, rows, D⟩, edges⟩ := i
  obtain ⟨s, _, rfl, hs, -⟩ := decoded_pair_parts hx
  obtain ⟨_, s₁, rfl, -, h₁⟩ := decoded_pair_parts hs
  obtain ⟨_, s₂, rfl, -, h₂⟩ := decoded_pair_parts h₁
  obtain ⟨_, s₃, rfl, -, h₃⟩ := decoded_pair_parts h₂
  obtain ⟨_, d, rfl, hrows, hd⟩ := decoded_pair_parts h₃
  have := decoded_list_length_le hrows
  have h := size_decodeNat_le d
  rw [show Computability.decodeNat d = D from Option.some.inj hd] at h
  simp only [List.length_append, length_delimit]
  omega

private theorem cert_length_le {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (σ : Task i.1 → ℕ) (hk : ∀ j, σ j + 1 ≤ i.1.2.2.2.2) :
    (bitEncode ((indicesOf i.1.2.2.2.1.length, List.ofFn σ) : Cert)).length ≤
      40 * (x.length + 1) ^ 2 := by
  obtain ⟨hn, hD⟩ := input_bounds hx
  have htab : (bitEncode (List.ofFn σ)).length ≤ (x.length + 1) * (3 * (x.length + 1)) := by
    refine (list_nat_encode_length_le _ x.length fun a ha => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact (Nat.size_le_size (Nat.le_of_succ_le (hk j))).trans hD
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul (by omega) (by omega)
  have hu₁ := bounded_nat_list_encode_length_le (List.range (i.1.2.2.2.1.length + 1))
    (x.length + 1) (by simpa using hn) (fun _ hk' => (List.mem_range.mp hk').trans_le
      (Nat.succ_le_succ hn))
  have hu₂ : (bitEncode ((List.range (i.1.2.2.2.1.length)).map
      fun k => List.replicate k 0)).length ≤ (x.length + 1) * (5 * (x.length + 1)) := by
    refine (length_bitEncode_list_le (m := x.length) fun l hl => ?_).trans ?_
    · obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hl
      refine (list_nat_encode_length_le _ 0 fun z hz => ?_).trans ?_
      · rw [List.eq_of_mem_replicate hz, Nat.size_zero]
      · simpa using (List.mem_range.mp hk').le.trans hn
    · rw [List.length_map, List.length_range]
      exact Nat.mul_le_mul (by omega) (by omega)
  simp only [indicesOf, length_bitEncode_prod]
  nlinarith

end Helpers

/-- **CONCURRENT TASK SCHEDULING ON THREE PROCESSORS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem concurrentTaskSchedulingThreeProcessors_mem_NP :
    concurrentTaskSchedulingThreeProcessorsDec ∈ Cslib.Complexity.NP
    := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have ht := polyDecodable_list hl
  have hi : PolyDecodable Input := polyDecodable_prod (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hl (polyDecodable_prod ht hn))))
    (polyDecodable_list (polyDecodable_prod hn hn))
  have hw : PolyDecodable Cert := polyDecodable_prod (polyDecodable_prod hl ht) hl
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ PrecedenceFeasible i)
    (check := Accept) hi hw (Polynomial.C 40 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    acceptTest ?_ ?_
  · cases hx : bitDecode (α := Input) x <;> simp [concurrentTaskSchedulingThreeProcessorsDec, hx]
  · rintro i c ⟨hc, hv, hs⟩
    have h := (wf_iff i hc).mp hv
    exact ⟨h, fun j => c.2.getD j.val 0, (schedule_iff hc h _ _ (fun _ => rfl)).mp hs⟩
  · rintro x i hx ⟨hv, σ, dl, card, pr, res⟩
    have hc : Covers (indicesOf i.1.2.2.2.1.length) i.1.2.2.2.1 := covers_indicesOf le_rfl
    refine ⟨(indicesOf i.1.2.2.2.1.length, List.ofFn σ),
      ⟨hc, (wf_iff i hc).mpr hv, (schedule_iff hc hv _ σ ?_).mpr ⟨dl, card, pr, res⟩⟩, ?_⟩
    · intro j
      simp
    · simpa using cert_length_le hx σ dl

end MetaMathlibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessors
