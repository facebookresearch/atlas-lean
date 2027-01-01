/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CenterStringEditDistanceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Infix
import Mathlib.Data.List.ProdSigma

/-!
# CENTER STRING under the edit distance belongs to NP

The certificate gives a centre and a dynamic programming table for all pairs of suffixes of
that centre and the input strings. The verifier recomputes the minimum in each cell by scanning
for neighbours. It needs neither a prescribed order nor uniqueness: induction on the sum of
the suffix lengths forces every accepted cell to have the correct distance.

If the binary radius covers every input length, the empty centre works. Otherwise a string longer
than the radius bounds the centre length by twice the input length. The verifier compares the
radius in binary and only uses unary counters for distances inside the table.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CenterStringEditDistance

open Cslib.Algorithms.Lean
open Cslib.Complexity.PolynomialEncoding FrameLoop
open BitstringEncoding

private abbrev Word := List ℕ
private abbrev Bits := List Bool
private abbrev dist (x y : Word) := (editDistance x y).ret.distance

/-! ### The recurrence at the first letters -/

private theorem recurrence (a b : ℕ) (x y : Word) :
    dist (a :: x) (b :: y) = min (dist x (b :: y) + 1)
      (min (dist (a :: x) y + 1) (dist x y + (decide (a ≠ b)).toNat)) := by
  apply le_antisymm
  · refine le_min ?_ (le_min ?_ ?_)
    · have h := editDistance_append_le [a] x [] (b :: y)
      simpa [dist, editDistance_nil_right, Nat.add_comm] using h
    · have h := editDistance_append_le [] (a :: x) [b] y
      simpa [dist, editDistance_nil_left, Nat.add_comm] using h
    · have h : dist [a] [b] ≤ (decide (a ≠ b)).toNat := by
        by_cases e : a = b
        · simp [dist, e, editDistance_self]
        · exact (editDistance_minimal [a] [b] [.substitute a b] (by
            simp [EditScript.Transforms, EditScript.apply?])).trans (by simp [e, EditScript.cost,
              EditStep.cost])
      exact (editDistance_append_le [a] x [b] y).trans (by rw [Nat.add_comm]; gcongr)
  · have hs := editDistance_script_applies (a :: x) (b :: y)
    unfold dist
    rw [← editDistance_script_cost (a :: x) (b :: y)]
    generalize (editDistance (a :: x) (b :: y)).ret.script = p at hs ⊢
    cases p with
    | nil => simp [EditScript.Transforms, EditScript.apply?] at hs
    | cons op p =>
      cases op <;> simp only [EditScript.Transforms, EditScript.apply?, beq_iff_eq,
        ite_eq_iff, Option.map_eq_some_iff, List.cons.injEq, reduceCtorEq, and_false,
        or_false] at hs
      · obtain ⟨rfl, z, hz, rfl, rfl⟩ := hs
        have := editDistance_minimal x z p hz
        simp only [EditScript.cost, EditStep.cost, ne_eq, not_true_eq_false, decide_false,
          Bool.toNat_false]
        omega
      · obtain ⟨rfl, hp⟩ := hs
        have := editDistance_minimal x (b :: y) p hp
        simp only [EditScript.cost, EditStep.cost]
        omega
      · obtain ⟨z, hz, rfl, rfl⟩ := hs
        have := editDistance_minimal (a :: x) z p hz
        simp only [EditScript.cost, EditStep.cost]
        omega
      · obtain ⟨rfl, z, hz, rfl, rfl⟩ := hs
        have := editDistance_minimal x z p hz
        simp only [EditScript.cost, EditStep.cost]
        rename_i a b
        cases decide (a ≠ b) <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-! ### Local checks on the distance table -/

-- A cell stores two suffixes, a binary value and a list whose length is that same value.
private abbrev Cell := Word × Word × ℕ × Bits
private abbrev Certificate := Word × List Cell

-- With `upper` set, the proposed number `d` bounds the cost of this alternative from above.
private def query (tab : List Cell) (x y : Word) (d : ℕ) (pay upper : Bool) : Bool :=
  tab.any fun c => decide (c.1 = x) && decide (c.2.1 = y) &&
    (if upper then decide (c.2.2.2.length + pay.toNat ≤ d)
     else decide (d ≤ c.2.2.2.length + pay.toNat))

-- The proposed value is at most all three costs, and at least one of them.
private def minimumOK (del ins diag : Bool → Bool) : Bool :=
  del false && ins false && diag false && (del true || ins true || diag true)

private def cellOK (tab : List Cell) (c : Cell) : Bool :=
  let x := c.1
  let y := c.2.1
  let d := c.2.2.1
  decide (c.2.2.2.length = d) &&
    (if x.isEmpty then decide (y.length = d)
     else if y.isEmpty then decide (x.length = d)
     else minimumOK (query tab x.tail y d true) (query tab x y.tail d true)
       (query tab x.tail y.tail d (decide (x.headD 0 ≠ y.headD 0))))

private theorem query_sound {tab : List Cell} {x y : Word} {d : ℕ} {pay upper : Bool}
    (h : query tab x y d pay upper)
    (ih : ∀ c ∈ tab, c.1 = x → c.2.1 = y → c.2.2.2.length = dist x y) :
    if upper then dist x y + pay.toNat ≤ d else d ≤ dist x y + pay.toNat := by
  obtain ⟨c, hc, hv⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rw [← ih c hc hv.1.1 hv.1.2]
  split <;> rename_i he <;> simpa [he] using hv.2

private theorem table_sound {tab : List Cell} (ht : tab.all (cellOK tab))
    (x y : Word) (d : ℕ) (u : Bits) (hc : (x, y, d, u) ∈ tab) : u.length = dist x y := by
  have hv := List.all_eq_true.mp ht _ hc
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hv
  rw [hv.1]
  cases x with
  | nil => simpa [dist, editDistance_nil_left, eq_comm] using hv.2
  | cons a x =>
    cases y with
    | nil => simpa [dist, editDistance_nil_right, eq_comm] using hv.2
    | cons b y =>
      have child (s t : Word) (hlt : s.length + t.length < (a :: x).length + (b :: y).length)
          (c : Cell) (hm : c ∈ tab) (hx : c.1 = s) (hy : c.2.1 = t) :
          c.2.2.2.length = dist s t := by
        obtain ⟨s', t', k, w⟩ := c
        change s' = s at hx
        change t' = t at hy
        subst s' t'
        exact table_sound ht s t k w hm
      have hd := child x (b :: y) (by simp)
      have hi := child (a :: x) y (by simp)
      have hm := child x y (by simp; omega)
      have h := hv.2
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        List.headD_cons, minimumOK, Bool.and_eq_true, Bool.or_eq_true] at h
      have hl₁ := query_sound h.1.1.1 hd
      have hl₂ := query_sound h.1.1.2 hi
      have hl₃ := query_sound h.1.2 hm
      rw [recurrence]
      refine le_antisymm (le_min hl₁ (le_min hl₂ hl₃)) ?_
      rw [min_le_iff, min_le_iff]
      rcases h.2 with (h | h) | h
      · exact .inl (query_sound h hd)
      · exact .inr (.inl (query_sound h hi))
      · exact .inr (.inr (query_sound h hm))
termination_by x.length + y.length

private def entry (q : Word × Word) : Cell :=
  let d := dist q.1 q.2
  (q.1, q.2, d, List.replicate d false)

private def table (t : Word) (ss : List Word) : List Cell :=
  (t.tails.product (ss.flatMap List.tails)).map entry

private theorem query_complete {t x y : Word} {ss : List Word} (hx : x <:+ t)
    (hy : y ∈ ss.flatMap List.tails) (d : ℕ) (pay upper : Bool)
    (h : if upper then dist x y + pay.toNat ≤ d else d ≤ dist x y + pay.toNat) :
    query (table t ss) x y d pay upper := by
  refine List.any_eq_true.mpr ⟨entry (x, y), List.mem_map_of_mem
    (List.mem_product.mpr ⟨(List.mem_tails _ _).mpr hx, hy⟩), ?_⟩
  cases upper <;> simpa [entry] using h

private theorem table_complete (t : Word) (ss : List Word) :
    (table t ss).all (cellOK (table t ss)) := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hx, hy⟩ := List.mem_product.mp hxy
  rw [List.mem_tails] at hx
  simp only [cellOK, entry, List.length_replicate, decide_true, Bool.true_and]
  cases x with
  | nil => simp [dist, editDistance_nil_left]
  | cons a x =>
    cases y with
    | nil => simp [dist, editDistance_nil_right]
    | cons b y =>
      have hx' := (List.suffix_cons a x).trans hx
      have hy' : y ∈ ss.flatMap List.tails := by
        obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp hy
        exact List.mem_flatMap.mpr ⟨s, hs, (List.mem_tails _ _).mpr
          ((List.suffix_cons b y).trans ((List.mem_tails _ _).mp h))⟩
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        List.headD_cons, minimumOK, Bool.and_eq_true, Bool.or_eq_true, recurrence a b x y]
      refine ⟨⟨⟨query_complete hx' hy _ _ _ (min_le_left _ _),
        query_complete hx hy' _ _ _ (le_trans (min_le_right _ _) (min_le_left _ _))⟩,
        query_complete hx' hy' _ _ _ (le_trans (min_le_right _ _) (min_le_right _ _))⟩, ?_⟩
      rcases le_total (dist x (b :: y) + 1)
          (min (dist (a :: x) y + 1) (dist x y + (decide (a ≠ b)).toNat)) with h | h
      · exact .inl (.inl (query_complete hx' hy _ _ _ (le_min le_rfl h)))
      · rcases le_total (dist (a :: x) y + 1) (dist x y + (decide (a ≠ b)).toNat) with e | e
        · rw [min_eq_left e] at h ⊢
          exact .inl (.inr (query_complete hx hy' _ _ _ (le_min h le_rfl)))
        · rw [min_eq_right e] at h ⊢
          exact .inr (query_complete hx' hy' _ _ _ (le_min h le_rfl))

private def check (i : CenterStringEditDistanceInstance) (c : Certificate) : Bool :=
  decide (0 < i.1) && !i.2.1.isEmpty && c.1.all (fun a => decide (a < i.1)) &&
    c.2.all (cellOK c.2) && i.2.1.all fun s =>
      s.all (fun a => decide (a < i.1)) && query c.2 c.1 s i.2.2 false true

private theorem sound {i : CenterStringEditDistanceInstance} {c : Certificate} (h : check i c) :
    WellFormed i ∧ CenterStringEditDistanceFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hn⟩, ht⟩, hc⟩, hs⟩ := h
  refine ⟨⟨ha, fun he => by simp [he] at hn, fun s h => (hs s h).1⟩, c.1, ht, ?_⟩
  intro s h
  have hu := query_sound (hs s h).2 (by
    rintro ⟨x, y, d, u⟩ hm rfl rfl
    exact table_sound (List.all_eq_true.mpr hc) _ _ d u hm)
  exact hu

private theorem complete {i : CenterStringEditDistanceInstance} (hw : WellFormed i)
    {t : Word} (ht : ∀ a ∈ t, a < i.1) (hd : ∀ s ∈ i.2.1, dist t s ≤ i.2.2) :
    check i (t, table t i.2.1) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, table_complete, and_true,
    List.all_eq_true]
  refine ⟨⟨⟨hw.1, by simp [hw.2.1]⟩, ht⟩, fun s hs => ⟨hw.2.2 s hs, ?_⟩⟩
  exact query_complete List.suffix_rfl
    (List.mem_flatMap.mpr ⟨s, hs, (List.mem_tails _ _).mpr List.suffix_rfl⟩) _ _ _ (hd s hs)

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck :
    PolyRaw (fun z : CenterStringEditDistanceInstance × Certificate => check z.1 z.2) := by
  unfold check cellOK minimumOK query
  simp only [← List.drop_one, ne_eq, decide_not, Bool.toNat, cond_eq_ite, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero]
  fun_prop

/-! ### Bounding the witness for a yes-instance -/

private theorem shortCentre {i : CenterStringEditDistanceInstance}
    (hf : CenterStringEditDistanceFeasible i) {n : ℕ} (hs : ∀ s ∈ i.2.1, s.length ≤ n) :
    ∃ t : Word, t.length ≤ 2 * n ∧ (∀ a ∈ t, a < i.1) ∧ ∀ s ∈ i.2.1, dist t s ≤ i.2.2 := by
  by_cases h : ∀ s ∈ i.2.1, s.length ≤ i.2.2
  · exact ⟨[], by simp, by simp, fun s hm => by simpa [dist, editDistance_nil_left] using h s hm⟩
  push Not at h
  obtain ⟨s, hm, hk⟩ := h
  obtain ⟨t, ht, hd⟩ := hf
  have hlen := length_le_length_add_editDistance s t
  rw [editDistance_comm] at hlen
  have := hd s hm
  have := hs s hm
  exact ⟨t, by omega, ht, hd⟩

open Cslib.Complexity.PolyTimeKit (length_bitEncode_sublist size_le_self)

private def wordBudget (n : ℕ) := 2 * n * (2 * n + 1)

-- With a centre of length at most 2n and inputs encoded in at most n bits, each input suffix
-- uses at most n bits and each distance is at most 3n. The two copies of the distance cost
-- at most 5 bits per unit plus one delimiter.
private def cellBudget (n : ℕ) := 2 * wordBudget n + 17 * n + 3

private theorem table_bound {n : ℕ} {t : Word} {ss : List Word} (ht : t.length ≤ 2 * n)
    (hw : (bitEncode t).length ≤ wordBudget n) (hs : (bitEncode ss).length ≤ n) :
    (bitEncode (table t ss)).length ≤ (2 * n + 1) * n * (2 * cellBudget n + 1) := by
  -- Each word contributes one suffix per letter plus one for the empty suffix.
  have cols (words : List Word) : (words.flatMap List.tails).length ≤ (bitEncode words).length := by
    induction words with
    | nil => simp
    | cons s ss ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_tails, PolyRaw.encode_cons,
        length_delimit]
      have := PolyRaw.length_le_encode_list s
      omega
  refine (PolyRaw.length_encode_list_le _ (cellBudget n) ?_).trans ?_
  · intro c hc
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hx, hy⟩ := List.mem_product.mp hxy
    obtain ⟨s, h, hy⟩ := List.mem_flatMap.mp hy
    rw [List.mem_tails] at hx hy
    have ex := (length_bitEncode_sublist hx.sublist).trans hw
    have ey := (length_bitEncode_sublist hy.sublist).trans
      ((PolyRaw.length_encode_mem_le h).trans hs)
    have lx := hx.length_le.trans ht
    have ly := (PolyRaw.length_le_encode_list y).trans ey
    have hd : dist x y ≤ x.length + y.length := editDistance_le_length_add_length x y
    have sz := size_le_self (dist x y)
    simp only [entry, cellBudget, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
      length_bitEncode_bits, List.length_replicate]
    omega
  · rw [table, List.length_map]
    change (t.tails ×ˢ ss.flatMap List.tails).length * _ ≤ _
    rw [List.length_product, List.length_tails]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.succ_le_succ ht) ((cols ss).trans hs))

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  let w := C 2 * X * (C 2 * X + 1)
  let c := C 2 * w + C 17 * X + C 3
  C 2 * w + 1 + (C 2 * X + 1) * X * (C 2 * c + 1)

private theorem shortCertificate {i : CenterStringEditDistanceInstance}
    (hw : WellFormed i) (hf : CenterStringEditDistanceFeasible i) :
    ∃ c : Certificate, check i c ∧ (bitEncode c).length ≤ budget.eval (bitEncode i).length := by
  let n := (bitEncode i).length
  have hs : (bitEncode i.2.1).length ≤ n :=
    (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  obtain ⟨t, ht, lt, hd⟩ := shortCentre hf (n := n) fun s h =>
    (PolyRaw.length_le_encode_list s).trans ((PolyRaw.length_encode_mem_le h).trans hs)
  have hword : (bitEncode t).length ≤ wordBudget n :=
    (PolyRaw.length_encode_list_le t n fun a h =>
      (PolyRaw.length_encode_nat_mono (lt a h).le).trans (PolyRaw.length_encode_fst_le i)).trans
      (Nat.mul_le_mul_right _ ht)
  refine ⟨(t, table t i.2.1), complete hw lt hd, ?_⟩
  rw [PolyRaw.length_encode_prod]
  simpa [budget, cellBudget, wordBudget, n] using
    Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hword) 1) (table_bound ht hword hs)

/-- **CENTER STRING under the edit distance belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem centerStringEditDistance_mem_NP :
    centerStringEditDistanceDec ∈ Cslib.Complexity.NP := by
  have canWord := polyCanonical_list polyCanonical_nat
  have decWord := polyDecodable_list polyDecodable_nat
  have canCell := polyCanonical_prod canWord (polyCanonical_prod canWord
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list polyCanonical_bool)))
  have decCell := polyDecodable_prod decWord (polyDecodable_prod decWord
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_bool)))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CenterStringEditDistanceFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list canWord) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list decWord) polyDecodable_nat))
    (polyCanonical_prod canWord (polyCanonical_list canCell))
    (polyDecodable_prod decWord (polyDecodable_list decCell))
    ?_ polyCheck (fun _ _ => sound) budget (fun _ h => shortCertificate h.1 h.2)
  intro x
  cases h : bitDecode (α := CenterStringEditDistanceInstance) x <;>
    simp [centerStringEditDistanceDec, h]

end MetaMathlibExt.Complexity.NPComplete.CenterStringEditDistance
