/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricTravelingSalespersonDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBoundMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.ProdSigma

/-!
# Metric traveling salesperson belongs to NP

The certificate consists of a tour, its prefix costs and a table of sums for the triangle
inequalities. The tour doubles as the list of indices for all loops. The verifier checks that
it contains zero, has the right length and contains each successor up to the last city.
Consequently it is a permutation, and the verifier never has to iterate up to a possibly
exponential city count on a malformed input.

Each sum used in a comparison is witnessed explicitly and checked by binary addition. The
polynomial-time proof composes frame operations on the original bit strings, including
noncanonical encodings, keeping track of their decoded meanings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricTravelingSalesperson

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MaximumWeightConnectedSubgraph (size_decodeNat_le)
open CodeGenerationUnfixedVariableLocationsFixedBound (Reads Tests readsId readsConst)
open Tsp (TspInstance TspFeasible TourLength)

/-! ### The certificate check

The tests below use the decoded-data combinators `Reads` and `Tests` of
`CodeGenerationUnfixedVariableLocationsFixedBoundMemNP`.
-/

private abbrev Input := TspInstance × List ℕ × List ℕ × List ℕ

private def dist (w : List (List ℕ)) (a b : ℕ) := (w.getD a []).getD b 0

private def leg (w : List (List ℕ)) (t : List ℕ) (j k : ℕ) :=
  dist w (t.getD j 0) (t.getD k 0)

-- The last index checks the return to city `t[0]`. All other indices must have a successor
-- in the tour. A missing cost is interpreted as zero, just as for an explicit zero entry.
private def Steps (i : TspInstance) (t p : List ℕ) : Prop :=
  p.getD 0 0 = 0 ∧ p.getD i.1 0 ≤ i.2.2 ∧
    ∀ j ∈ t, j < i.1 ∧
      ((j + 1 = i.1 ∧ p.getD j 0 + leg i.2.1 t j 0 = p.getD i.1 0) ∨
        ∃ k ∈ t, j + 1 = k ∧ p.getD j 0 + leg i.2.1 t j k = p.getD k 0)

private def Matrix (w : List (List ℕ)) (t sums : List ℕ) : Prop :=
  ∀ a ∈ t, dist w a a = 0 ∧ ∀ b ∈ t,
    dist w a b = dist w b a ∧ (a = b ∨ 0 < dist w a b) ∧
      ∀ c ∈ t, ∃ s ∈ sums, dist w a b + dist w b c = s ∧ dist w a c ≤ s

private def Check (i : TspInstance) (t p sums : List ℕ) : Prop :=
  0 < i.1 ∧ 0 < i.2.2 ∧ i.2.1.length = i.1 ∧ (∀ row ∈ i.2.1, row.length = i.1) ∧
    t.length = i.1 ∧ (∃ a ∈ t, a = 0) ∧ Steps i t p ∧ Matrix i.2.1 t sums

private theorem readsDist {A : Type} [BitstringEncoding A] {w : A → List (List ℕ)}
    {j k : A → ℕ} (hw : Reads w) (hj : Reads j) (hk : Reads k) :
    Reads (fun a => dist (w a) (j a) (k a)) :=
  (hw.atD hj []).atD hk 0

private theorem testSteps : Tests (fun x : Input => Steps x.1 x.2.1 x.2.2.1) := by
  have x := readsId (α := Input)
  have n := x.fst.fst
  have w := x.fst.snd.fst
  have t := x.snd.fst
  have p := x.snd.snd.fst
  unfold Steps
  refine ((p.atD (readsConst 0) 0).eq (readsConst 0)).and
    (((p.atD n 0).le x.fst.snd.snd).and (t.all ?_))
  have j := (readsId (α := Input × ℕ)).snd
  have v := t.up.atD j 0
  have cost := p.up.atD j 0
  refine (j.lt n.up).and (((j.addEq (readsConst 1) n.up).and
    (cost.addEq (readsDist w.up v (t.up.atD (readsConst 0) 0)) (p.up.atD n.up 0))).or
      ((t.up (γ := ℕ)).ex ?_))
  have k := (readsId (α := (Input × ℕ) × ℕ)).snd
  exact (j.up.addEq (readsConst 1) k).and
    (cost.up.addEq (readsDist w.up.up v.up (t.up.up.atD k 0)) (p.up.up.atD k 0))

private theorem testMatrix : Tests (fun x : Input => Matrix x.1.2.1 x.2.1 x.2.2.2) := by
  have x := readsId (α := Input)
  have t := x.snd.fst
  have w := x.fst.snd.fst
  unfold Matrix
  refine t.all ?_
  have a := (readsId (α := Input × ℕ)).snd
  refine ((readsDist w.up a a).eq (readsConst 0)).and (t.up.all ?_)
  have b := (readsId (α := (Input × ℕ) × ℕ)).snd
  have ab := readsDist w.up.up a.up b
  refine (ab.eq (readsDist w.up.up b a.up)).and
    (((a.up.eq b).or ((readsConst 0).lt ab)).and (t.up.up.all ?_))
  have c := (readsId (α := ((Input × ℕ) × ℕ) × ℕ)).snd
  have bc := readsDist w.up.up.up b.up c
  have ac := readsDist w.up.up.up a.up.up c
  refine x.snd.snd.snd.up.up.up.ex ?_
  have s := (readsId (α := (((Input × ℕ) × ℕ) × ℕ) × ℕ)).snd
  exact (ab.up.up.addEq bc.up s).and (ac.up.le s)

private theorem testCheck : Tests (fun x : Input => Check x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have x := readsId (α := Input)
  have n := x.fst.fst
  have w := x.fst.snd.fst
  have t := x.snd.fst
  unfold Check
  refine ((readsConst 0).lt n).and (((readsConst 0).lt x.fst.snd.snd).and ((w.count n).and
    ((w.all ?_).and ((t.count n).and ((t.ex ?_).and (testSteps.and testMatrix))))))
  · exact (readsId (α := Input × List ℕ)).snd.count n.up
  · exact (readsId (α := Input × ℕ)).snd.eq (readsConst 0)

private noncomputable def verify (q : Bits × Bits) : Bool := by
  classical
  exact match bitDecode (α := TspInstance) q.1,
      bitDecode (α := List ℕ × List ℕ × List ℕ) q.2 with
  | some i, some z => decide (Check i z.1 z.2.1 z.2.2)
  | _, _ => false

private theorem isPolyTime_verify : IsPolyTime verify := by
  classical
  obtain ⟨r, hr, er⟩ := testCheck
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hz := polyAfterFrame.comp hu
  have hl := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable TspInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hl) polyDecodable_nat)
  have hc : PolyDecodable (List ℕ × List ℕ × List ℕ) :=
    polyDecodable_prod hl (polyDecodable_prod hl hl)
  have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hx) (hc _ hz))
    ((polyPack hx hz).comp hr)
  refine polyFromRaw h ?_
  rintro ⟨x, z⟩
  have e : bitEncode (x, z) = delimit (bitEncode x) ++ bitEncode z := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]
  cases hi' : bitDecode (α := TspInstance) x with
  | none => simp
  | some i =>
    cases hz' : bitDecode (α := List ℕ × List ℕ × List ℕ) z with
    | none => simp
    | some c =>
      simp only [Option.isSome_some, Bool.true_and]
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact er _ (i, c) (by rw [bitDecode_prod_eq, undelimit_delimit]; simp [hi', hz'])

/-! ### Correctness -/

private def cost (w : List (List ℕ)) (t : List ℕ) (k : ℕ) : ℕ :=
  ((List.range k).map fun j => leg w t j ((j + 1) % t.length)).sum

private theorem cost_succ (w : List (List ℕ)) (t : List ℕ) (k : ℕ) :
    cost w t (k + 1) = cost w t k + leg w t k ((k + 1) % t.length) :=
  List.sum_range_succ _ _

private theorem tour_perm {n : ℕ} {t : List ℕ} (hlen : t.length = n)
    (hall : ∀ v < n, v ∈ t) : (List.range n).Perm t :=
  (List.subperm_of_subset List.nodup_range fun v hv => hall v (List.mem_range.mp hv))
    |>.perm_of_length_le (by simp [hlen])

private theorem sound {i : TspInstance} {t p sums : List ℕ} (h : Check i t p sums) :
    WellFormed i ∧ TspFeasible i := by
  obtain ⟨hn, hb, hw, hr, ht, ⟨_, hzero, rfl⟩, ⟨hp, hbound, step⟩, mat⟩ := h
  have hall : ∀ j < i.1, j ∈ t := by
    intro j
    induction j with
    | zero => exact fun _ => hzero
    | succ j ih =>
      intro hj
      rcases (step j (ih (by omega))).2 with ⟨he, -⟩ | ⟨k, hk, rfl, -⟩
      · omega
      · exact hk
  have pairs := fun a ha b hb => (mat a (hall a ha)).2 b (hall b hb)
  have cost_eq : ∀ j ≤ i.1, cost i.2.1 t j = p.getD j 0 := by
    intro j
    induction j with
    | zero => exact fun _ => hp.symm
    | succ j ih =>
      intro hj
      rw [cost_succ, ih (by omega)]
      rcases (step j (hall j hj)).2 with ⟨he, hlast⟩ | ⟨k, hk, rfl, hnext⟩
      · rw [he, ht, Nat.mod_self]
        exact hlast
      · have hlt := (step (j + 1) hk).1
        rw [Nat.mod_eq_of_lt (by omega)]
        exact hnext
  refine ⟨⟨⟨hn, hw, hr, fun a ha b hb => (pairs a ha b hb).1,
    fun a ha => (mat a (hall a ha)).1⟩, fun a ha b hb hne =>
      (pairs a ha b hb).2.1.resolve_left hne, ?_, hb⟩,
    t, (tour_perm ht hall).nodup_iff.mp List.nodup_range, ht, hall, ?_⟩
  · intro a ha b hb c hc
    obtain ⟨s, -, e, hle⟩ := (pairs a ha b hb).2.2 c (hall c hc)
    exact hle.trans_eq e.symm
  · change cost i.2.1 t t.length ≤ i.2.2
    rw [ht, cost_eq _ le_rfl]
    exact hbound

private def costs (w : List (List ℕ)) (t : List ℕ) :=
  (List.range (t.length + 1)).map (cost w t)

private def sums (w : List (List ℕ)) :=
  (w.flatten ×ˢ w.flatten).map fun ab => ab.1 + ab.2

private theorem complete {i : TspInstance} {t : List ℕ} (hw : WellFormed i)
    (ht : t.length = i.1) (hall : ∀ j < i.1, j ∈ t) (hb : TourLength i.2.1 t ≤ i.2.2) :
    Check i t (costs i.2.1 t) (sums i.2.1) := by
  obtain ⟨⟨hn, hrows, hcols, hsymm, hdiag⟩, hpos, htri, hB⟩ := hw
  have hlt : ∀ j ∈ t, j < i.1 := fun j hj =>
    List.mem_range.mp ((tour_perm ht hall).mem_iff.mpr hj)
  have getCost (j : ℕ) (hj : j ≤ i.1) : (costs i.2.1 t).getD j 0 = cost i.2.1 t j := by
    rw [List.getD_eq_getElem _ _ (by simp [costs, ht, hj])]
    simp [costs]
  have mem (a b : ℕ) (ha : a < i.1) (hb : b < i.1) : dist i.2.1 a b ∈ i.2.1.flatten := by
    have hrow : i.2.1.getD a [] ∈ i.2.1 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    refine List.mem_flatten.mpr ⟨_, hrow, ?_⟩
    unfold dist
    rw [List.getD_eq_getElem (i.2.1.getD a []) 0 (n := b) (by rw [hcols _ hrow]; exact hb)]
    exact List.getElem_mem _
  refine ⟨hn, hB, hrows, hcols, ht, ⟨0, hall 0 hn, rfl⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [getCost 0 (Nat.zero_le _)]
    rfl
  · rw [getCost _ le_rfl, ← ht]
    exact hb
  · intro j hj
    have hj' := hlt j hj
    refine ⟨hj', ?_⟩
    rw [getCost j hj'.le]
    by_cases he : j + 1 = i.1
    · left
      refine ⟨he, ?_⟩
      rw [getCost _ le_rfl, ← he, cost_succ, ht, he, Nat.mod_self]
    · have hk : j + 1 < i.1 := by omega
      right
      refine ⟨j + 1, hall _ hk, rfl, ?_⟩
      rw [getCost _ hk.le, cost_succ, ht, Nat.mod_eq_of_lt hk]
  · intro a ha
    have ha' := hlt a ha
    refine ⟨hdiag a ha', ?_⟩
    intro b hb
    have hb' := hlt b hb
    refine ⟨hsymm a ha' b hb', or_iff_not_imp_left.mpr (hpos a ha' b hb'), ?_⟩
    intro c hc
    have hc' := hlt c hc
    refine ⟨_, ?_, rfl, htri a ha' b hb' c hc'⟩
    exact List.mem_map.mpr ⟨(_, _), List.mem_product.mpr
      ⟨mem a b ha' hb', mem b c hb' hc'⟩, rfl⟩

/-! ### Certificate length -/

-- Even with noncanonical payloads, each entry has at most one bit more than its raw length.
private theorem sums_length {w : List (List ℕ)} {r : Bits} (hw : bitDecode r = some w) :
    (bitEncode (sums w)).length ≤ r.length ^ 2 * (2 * (r.length + 2) + 1) := by
  have hlen : w.flatten.length ≤ r.length := by
    rw [List.length_flatten]
    exact sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hw
  have hsize (a : ℕ) (ha : a ∈ w.flatten) : a < 2 ^ (r.length + 1) := by
    obtain ⟨row, hrow, ha⟩ := List.mem_flatten.mp ha
    let f := fun n : ℕ => n.size - 1
    have h : (w.map (fun l => (l.map f).sum)).sum ≤ r.length := by
      refine sum_le_of_decode _ (fun _ _ h => sum_le_of_decode f ?_ h) hw
      intro b n hn
      have he : decodeNat b = n := Option.some.inj hn
      rw [← he]
      exact Nat.sub_le_iff_le_add.mpr (size_decodeNat_le b)
    have hrow' := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun l : List ℕ => (l.map f).sum) hrow)
    have ha' := List.le_sum_of_mem (List.mem_map_of_mem (f := f) ha)
    exact Nat.size_le.mp (Nat.sub_le_iff_le_add.mp (ha'.trans (hrow'.trans h)))
  refine (list_nat_encode_length_le _ (r.length + 2) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro s hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hs
    obtain ⟨ha, hb⟩ := List.mem_product.mp hab
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := hsize a ha
    have := hsize b hb
    dsimp only
    omega
  · rw [sums, List.length_map, List.length_product, sq]
    exact Nat.mul_le_mul hlen hlen

private theorem certificate_length {x : Bits} {i : TspInstance} {t : List ℕ}
    (hx : bitDecode x = some i) (hw : WellFormed i) (ht : t.length = i.1)
    (hall : ∀ j < i.1, j ∈ t) (hb : TourLength i.2.1 t ≤ i.2.2) :
    (bitEncode (t, costs i.2.1 t, sums i.2.1)).length ≤ 20 * (x.length + 1) ^ 3 := by
  have hn : i.1 ≤ x.length := hw.1.2.1 ▸ decoded_middle_list_length_le hx
  have ht' := bounded_nat_list_encode_length_le t x.length (ht.le.trans hn) fun j hj =>
    (List.mem_range.mp ((tour_perm ht hall).mem_iff.mpr hj)).trans_le hn
  obtain ⟨u, v, h₁, -, hv⟩ := decoded_pair_parts hx
  obtain ⟨r, b, h₂, hr, hB⟩ := decoded_pair_parts hv
  have hlen : r.length ≤ x.length ∧ b.length ≤ x.length := by
    simp only [h₁, h₂, List.length_append, length_delimit]
    omega
  have hsize : i.2.2.size ≤ x.length + 1 := by
    have e : decodeNat b = i.2.2 := Option.some.inj hB
    rw [← e]
    exact (size_decodeNat_le b).trans (Nat.succ_le_succ hlen.2)
  have hmono : Monotone (cost i.2.1 t) :=
    monotone_nat_of_le_succ fun j => by rw [cost_succ]; exact Nat.le_add_right _ _
  have hp : (bitEncode (costs i.2.1 t)).length ≤ (x.length + 1) * (2 * (x.length + 1) + 1) := by
    refine (list_nat_encode_length_le _ (x.length + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      have hj' : j ≤ t.length := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
      exact (Nat.size_le_size ((hmono hj').trans hb)).trans hsize
    · simpa only [costs, List.length_map, List.length_range, ht] using Nat.succ_le_succ hn
  have hs : (bitEncode (sums i.2.1)).length ≤ x.length ^ 2 * (2 * (x.length + 2) + 1) :=
    (sums_length hr).trans (Nat.mul_le_mul (Nat.pow_le_pow_left hlen.1 _) (by omega))
  change (delimit (bitEncode t) ++ (delimit (bitEncode (costs i.2.1 t)) ++
    bitEncode (sums i.2.1))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **METRIC TRAVELING SALESPERSON belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem metricTravelingSalesperson_mem_NP :
    metricTravelingSalespersonDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 3, verify, isPolyTime_verify, fun x => ?_⟩
  cases hx : bitDecode (α := TspInstance) x with
  | none => simp [metricTravelingSalespersonDec, hx, verify]
  | some i =>
    simp only [metricTravelingSalespersonDec, hx, decide_eq_true_iff]
    constructor
    · rintro ⟨hw, t, -, ht, hall, hb⟩
      refine ⟨bitEncode (t, costs i.2.1 t, sums i.2.1), ?_, ?_⟩
      · simpa using certificate_length hx hw ht hall hb
      · simp [verify, hx, bitDecode_bitEncode, complete hw ht hall hb]
    · rintro ⟨w, -, h⟩
      cases hz : bitDecode (α := List ℕ × List ℕ × List ℕ) w with
      | none => simp [verify, hx, hz] at h
      | some z =>
        simp only [verify, hx, hz, decide_eq_true_iff] at h
        exact sound h

end MetaMathlibExt.Complexity.NPComplete.MetricTravelingSalesperson
