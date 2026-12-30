/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricTravelingSalespersonDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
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
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod size_add_le)
open Tsp (TspInstance TspFeasible TourLength)

/-! ### The certificate check -/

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

private theorem readsDist {A : Type} [inst : BitstringEncoding A] {w : A → List (List ℕ)}
    {j k : A → ℕ} (hw : Readable w) (hj : Readable j) (hk : Readable k) :
    Readable (fun a => dist (w a) (j a) (k a)) :=
  (hw.get hj []).get hk 0

private theorem testSteps : Test (fun x : Input => Steps x.1 x.2.1 x.2.2.1) := by
  have x := Readable.input (Γ := Input)
  have n := x.fst.fst
  have w := x.fst.snd.fst
  have t := x.snd.fst
  have p := x.snd.snd.fst
  unfold Steps
  apply Test.and (Test.eq (p.get (.const 0) 0) (.const 0))
  apply Test.and (Test.le (p.get n 0) x.fst.snd.snd)
  apply Test.all t
  have j := (Readable.input (Γ := Input × ℕ)).snd
  have v := t.lift.get j 0
  have cost := p.lift.get j 0
  have next := j.add (.const 1)
  apply Test.and (Test.lt j n.lift)
  apply Test.or ((Test.eq next n.lift).and (Test.eq
    (cost.add (readsDist w.lift v (t.lift.get (.const 0) 0))) (p.lift.get n.lift 0)))
  apply Test.ex t.lift
  have k := (Readable.input (Γ := (Input × ℕ) × ℕ)).snd
  exact (Test.eq next.lift k).and (Test.eq
    (cost.lift.add (readsDist w.lift.lift v.lift (t.lift.lift.get k 0))) (p.lift.lift.get k 0))

private theorem testMatrix : Test (fun x : Input => Matrix x.1.2.1 x.2.1 x.2.2.2) := by
  have x := Readable.input (Γ := Input)
  have t := x.snd.fst
  have w := x.fst.snd.fst
  unfold Matrix
  apply Test.all t
  have a := (Readable.input (Γ := Input × ℕ)).snd
  apply Test.and (Test.eq (readsDist w.lift a a) (.const 0))
  apply Test.all t.lift
  have b := (Readable.input (Γ := (Input × ℕ) × ℕ)).snd
  have ab := readsDist w.lift.lift a.lift b
  apply Test.and (Test.eq ab (readsDist w.lift.lift b a.lift))
  apply Test.and ((Test.eq a.lift b).or (Test.lt (.const 0) ab))
  apply Test.all t.lift.lift
  have c := (Readable.input (Γ := ((Input × ℕ) × ℕ) × ℕ)).snd
  have bc := readsDist w.lift.lift.lift b.lift c
  have ac := readsDist w.lift.lift.lift a.lift.lift c
  apply Test.ex x.snd.snd.snd.lift.lift.lift
  exact (Test.eq (ab.lift.add bc).lift Readable.input.snd).and (Test.le ac.lift Readable.input.snd)

open DecodedInputTests in
private theorem testCheck : Checks (fun x : Input => Check x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have x := Reads.self (α := Input)
  have n := x.fst.fst
  have w := x.fst.snd.fst
  have t := x.snd.fst
  unfold Check
  apply Checks.and (Checks.lt (.const 0) n)
  apply Checks.and (Checks.lt (.const 0) x.fst.snd.snd)
  apply Checks.and (Checks.lengthEq w n)
  apply Checks.and (Checks.all w (Checks.lengthEq Reads.self.snd n.lift))
  apply Checks.and (Checks.lengthEq t n)
  exact (Checks.any t (Checks.eq Reads.self.snd (.const 0))).and (testSteps.and testMatrix)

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

/-- For every bit string `p`, the natural number that `p` decodes to has binary size at most
`p.length + 1`. -/
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Even with noncanonical payloads, each entry has at most one bit more than its raw length.
private theorem sums_length {w : List (List ℕ)} {r : List Bool} (hw : bitDecode r = some w) :
    (bitEncode (sums w)).length ≤ r.length ^ 2 * (2 * (r.length + 2) + 1) := by
  have hlen : w.flatten.length ≤ r.length := by
    rw [List.length_flatten]
    exact sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hw
  have hsize (a : ℕ) (ha : a ∈ w.flatten) : a.size ≤ r.length + 1 := by
    have h := sum_le_of_decode (fun row : List ℕ => (row.map fun a => a.size - 1).sum)
      (fun _ _ => sum_le_of_decode (fun a : ℕ => a.size - 1) fun p a hp => by
        have hs := size_decodeNat_le p
        rw [show decodeNat p = a from Option.some.inj hp] at hs
        omega) hw
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ => a.size - 1) ha)
    rw [List.map_flatten, List.sum_flatten, List.map_map] at hle
    exact Nat.sub_le_iff_le_add.mp (hle.trans h)
  refine (list_nat_encode_length_le _ (r.length + 2) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro s hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hs
    obtain ⟨ha, hb⟩ := List.mem_product.mp hab
    exact (size_add_le a b).trans (Nat.succ_le_succ (max_le (hsize a ha) (hsize b hb)))
  · rw [sums, List.length_map, List.length_product, sq]
    exact Nat.mul_le_mul hlen hlen

private theorem certificate_length {x : List Bool} {i : TspInstance} {t : List ℕ}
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
  simp only [length_bitEncode_prod]
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **METRIC TRAVELING SALESPERSON belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem metricTravelingSalesperson_mem_NP :
    metricTravelingSalespersonDec ∈ Cslib.Complexity.NP := by
  have hl := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable TspInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hl) polyDecodable_nat)
  have hc := polyDecodable_prod hl (polyDecodable_prod hl hl)
  refine DecodedInputTests.mem_NP_of_checks (good := fun i => WellFormed i ∧ TspFeasible i)
    (check := fun i c => Check i c.1 c.2.1 c.2.2) hi hc (Polynomial.C 20 * (Polynomial.X + 1) ^ 3)
    (fun x => ?_) testCheck (fun _ _ => sound) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := TspInstance) x <;> simp [metricTravelingSalespersonDec, hx]
  · obtain ⟨hw, t, -, ht, hall, hb⟩ := h
    exact ⟨(t, costs i.2.1 t, sums i.2.1), complete hw ht hall hb,
      by simpa using certificate_length hx hw ht hall hb⟩

end MetaMathlibExt.Complexity.NPComplete.MetricTravelingSalesperson
