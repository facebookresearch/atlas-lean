/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VectorBinPackingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Cast.Field

/-!
# VECTOR BIN PACKING belongs to NP

`vectorBinPacking_mem_NP` states that `vectorBinPackingDec` belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.VectorBinPacking

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The certificate and what the verifier checks -/

-- A certificate: the bin of each item, the list of item indices, the list of coordinate indices,
-- and for each item `j` and coordinate `c` a denominator with one numerator per item, so that the
-- verifier compares natural numbers only.
private abbrev Cert := List ℕ × List ℕ × List ℕ × List (List (ℕ × List ℕ))

private abbrev Input := VectorBinPackingInstance × Cert

-- The bin of item `l`.
private def binOf (z : Input) (l : ℕ) : ℕ := z.2.1.getD l 0

-- Coordinate `c` of item `l`, as the pair `(p, q)` that denotes `p / q`.
private def entry (z : Input) (l c : ℕ) : ℕ × ℕ := (z.1.2.1.getD l []).getD c (0, 1)

-- The denominator and the numerators that the certificate gives for item `j` and coordinate `c`.
private def wit (z : Input) (j c : ℕ) : ℕ × List ℕ := (z.2.2.2.2.getD j []).getD c (0, [])

-- The bin of item `l` either differs from that of item `j`, or the numerator of item `l` over the
-- denominator for `(j, c)` is at least coordinate `c` of item `l`.
private def okPair (z : Input) (j c l : ℕ) : Bool :=
  !decide (binOf z l = binOf z j) ||
    decide ((entry z l c).1 * (wit z j c).1 ≤ (wit z j c).2.getD l 0 * (entry z l c).2)

-- For item `j` and coordinate `c`: a positive denominator, numerators summing to at most it, and
-- `okPair` for every listed item.
private def okCoord (z : Input) (j c : ℕ) : Bool :=
  decide (0 < (wit z j c).1) && decide ((wit z j c).2.sum ≤ (wit z j c).1) &&
    z.2.2.1.all fun l => okPair z j c l

-- `okCoord` for item `j` and every listed coordinate.
private def okItem (z : Input) (j : ℕ) : Bool := z.2.2.2.1.all fun c => okCoord z j c

-- The listed item indices cover `0, …, n - 1` and the coordinate indices `0, …, d - 1`, and every
-- item goes to a bin below `K`.
private def okIndices (z : Input) : Bool :=
  (z.2.2.1.all fun l => decide (l < z.1.2.1.length)) &&
  (!decide (0 < z.1.2.1.length) || z.2.2.1.any fun l => decide (l = 0)) &&
  (z.2.2.1.all fun l => !decide (l + 1 < z.1.2.1.length) ||
    z.2.2.1.any fun l' => decide (l' = l + 1)) &&
  (z.2.2.2.1.all fun c => decide (c < z.1.1)) &&
  (!decide (0 < z.1.2.1.length) || z.2.2.2.1.any fun c => decide (c = 0)) &&
  (z.2.2.2.1.all fun c => !decide (c + 1 < z.1.1) ||
    z.2.2.2.1.any fun c' => decide (c' = c + 1)) &&
  (z.2.2.1.all fun l => decide (binOf z l < z.1.2.2))

-- The instance is well formed (`WellFormed`).
private def okShape (z : Input) : Bool :=
  decide (2 ≤ z.1.1) &&
  (z.1.2.1.all fun v => decide (v.length = z.1.1) &&
    v.all fun e => decide (0 < e.2) && decide (e.1 ≤ e.2)) &&
  decide (0 < z.1.2.2)

-- Everything the verifier checks on a decoded instance and certificate.
private def accepts (z : Input) : Bool :=
  okShape z && okIndices z && z.2.2.1.all fun j => okItem z j

/-! ### The verifier is polynomial-time -/

attribute [local fun_prop] PolyRaw.listSum BinaryNatGcd.le2 in
private theorem rawAccepts : PolyRaw accepts := by
  unfold accepts okShape okIndices okItem okCoord okPair binOf wit entry
  fun_prop

-- The verifier on an instance string and a certificate string: the framed pair must decode, and
-- `accepts` must hold of it.
private def verify (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := Input) (delimit p.1 ++ p.2)).elim false accepts

-- What the verifier checks, as a proposition.
private def Accepts (z : Input) : Prop :=
  WellFormed z.1 ∧
  ((∀ l ∈ z.2.2.1, l < z.1.2.1.length) ∧ (0 < z.1.2.1.length → 0 ∈ z.2.2.1) ∧
    (∀ l ∈ z.2.2.1, l + 1 < z.1.2.1.length → l + 1 ∈ z.2.2.1) ∧
    (∀ c ∈ z.2.2.2.1, c < z.1.1) ∧ (0 < z.1.2.1.length → 0 ∈ z.2.2.2.1) ∧
    (∀ c ∈ z.2.2.2.1, c + 1 < z.1.1 → c + 1 ∈ z.2.2.2.1) ∧
    ∀ l ∈ z.2.2.1, binOf z l < z.1.2.2) ∧
  ∀ j ∈ z.2.2.1, ∀ c ∈ z.2.2.2.1, 0 < (wit z j c).1 ∧ (wit z j c).2.sum ≤ (wit z j c).1 ∧
    ∀ l ∈ z.2.2.1, binOf z l = binOf z j →
      (entry z l c).1 * (wit z j c).1 ≤ (wit z j c).2.getD l 0 * (entry z l c).2

private theorem accepts_iff (z : Input) : accepts z = true ↔ Accepts z := by
  simp [accepts, okShape, okIndices, okItem, okCoord, okPair, Accepts, WellFormed,
    imp_iff_not_or, and_assoc]

/-! ### Soundness -/

private theorem mem_of_cover {ls : List ℕ} {n : ℕ} (h0 : 0 < n → 0 ∈ ls)
    (hs : ∀ l ∈ ls, l + 1 < n → l + 1 ∈ ls) {l : ℕ} (hl : l < n) : l ∈ ls := by
  induction l with
  | zero => exact h0 hl
  | succ k ih => exact hs k (ih (by omega)) hl

private theorem sum_getD_le : ∀ (as : List ℕ) (n : ℕ), ∑ l : Fin n, as.getD l 0 ≤ as.sum
  | [], n => by simp
  | _ :: _, 0 => by simp
  | a :: t, n + 1 => by
    rw [Fin.sum_univ_succ]
    simpa using Nat.add_le_add_left (sum_getD_le t n) a

-- Coordinate `k` of item `l` of a well-formed instance is the listed pair, with a positive
-- denominator.
private theorem entry_spec {i : VectorBinPackingInstance} {c : Cert} (hwf : WellFormed i)
    (l : Item i) (k : Fin i.1) :
    0 < (entry (i, c) l k).2 ∧ (entry (i, c) l k).1 ≤ (entry (i, c) l k).2 ∧
      entry (i, c) l k ∈ i.2.1[(l : ℕ)] ∧
      coord i l k = ((entry (i, c) l k).1 : ℚ) / (entry (i, c) l k).2 := by
  have hv := hwf.2.1 i.2.1[(l : ℕ)] (List.getElem_mem l.2)
  have hk : (k : ℕ) < i.2.1[(l : ℕ)].length := by rw [hv.1]; exact k.2
  have he : entry (i, c) l k = i.2.1[(l : ℕ)][(k : ℕ)] := by
    simp [entry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hm := List.getElem_mem hk
  refine ⟨he ▸ (hv.2 _ hm).1, he ▸ (hv.2 _ hm).2, he ▸ hm, ?_⟩
  simp [coord, he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private theorem sound {i : VectorBinPackingInstance} {c : Cert} (h : Accepts (i, c)) :
    WellFormed i ∧ VectorBinPackingFeasible i := by
  obtain ⟨hwf, ⟨-, h0, hs, -, hc0, hcs, hbin⟩, hsum⟩ := h
  refine ⟨hwf, ?_⟩
  have hmem : ∀ l : Item i, (l : ℕ) ∈ c.2.1 := fun l => mem_of_cover h0 hs l.2
  let σ : Item i → Fin i.2.2 := fun l => ⟨binOf (i, c) l, hbin _ (hmem l)⟩
  refine ⟨σ, fun b k => ?_⟩
  by_cases hb : ∃ j, σ j = b
  · obtain ⟨j, hj⟩ := hb
    have hk : (k : ℕ) ∈ c.2.2.1 := mem_of_cover (fun _ => hc0 j.pos) hcs k.2
    obtain ⟨hD, hsum', hle⟩ := hsum j (hmem j) k hk
    have hDq : (0 : ℚ) < (wit (i, c) j k).1 := by exact_mod_cast hD
    calc ∑ l ∈ Finset.univ.filter (fun l => σ l = b), coord i l k
        ≤ ∑ l ∈ Finset.univ.filter (fun l => σ l = b),
            (((wit (i, c) j k).2.getD l 0 : ℕ) : ℚ) / (wit (i, c) j k).1 := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hσ : binOf (i, c) l = binOf (i, c) j :=
            congrArg Fin.val ((Finset.mem_filter.mp hl).2.trans hj.symm)
          obtain ⟨hq, -, -, hcoord⟩ := entry_spec (c := c) hwf l k
          rw [hcoord, div_le_div_iff₀ (by exact_mod_cast hq) hDq]
          exact_mod_cast hle l (hmem l) hσ
      _ ≤ ∑ l : Item i, (((wit (i, c) j k).2.getD l 0 : ℕ) : ℚ) / (wit (i, c) j k).1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = ((∑ l : Item i, (wit (i, c) j k).2.getD l 0 : ℕ) : ℚ) / (wit (i, c) j k).1 := by
          rw [← Finset.sum_div]
          push_cast
          rfl
      _ ≤ ((wit (i, c) j k).2.sum : ℚ) / (wit (i, c) j k).1 := by
          gcongr
          exact_mod_cast sum_getD_le _ _
      _ ≤ 1 := (div_le_one hDq).mpr (by exact_mod_cast hsum')
  · rw [Finset.filter_false_of_mem fun j _ hj => hb ⟨j, hj⟩, Finset.sum_empty]
    exact zero_le_one

/-! ### Completeness -/

private theorem sum_length_bitEncode_le {β : Type} [BitstringEncoding β] : ∀ l : List β,
    ∑ j : Fin l.length, (bitEncode l[j]).length ≤ (bitEncode l).length
  | [] => by simp
  | a :: t => by
    have ih := sum_length_bitEncode_le t
    rw [PolyRaw.encode_cons, List.length_append, length_delimit]
    calc ∑ j : Fin (a :: t).length, (bitEncode (a :: t)[j]).length
        = (bitEncode a).length + ∑ j : Fin t.length, (bitEncode t[j]).length :=
          Fin.sum_univ_succ _
      _ ≤ _ := by omega

-- For an encoded instance of length `X`, the first three lists in the certificate constructed
-- below each cost at most `X * (2 * X + 1)` bits before framing. The last term bounds the table.
open Polynomial in
private noncomputable def certPoly : Polynomial ℕ :=
  6 * (X * (2 * X + 1)) + 3 + X * (2 * (X * (2 * ((X + 1) * (2 * X + 1)) + 1)) + 1)

-- A certificate of the shape that `complete` builds has length at most `certPoly`.
private theorem cert_length_le {i : VectorBinPackingInstance}
    (hwf : WellFormed i) {σs : List ℕ}
    (hσl : σs.length = i.2.1.length) (hσ : ∀ a ∈ σs, a < i.2.2)
    {W : List (List (ℕ × List ℕ))} (hWl : W.length = i.2.1.length)
    (hrow : ∀ r ∈ W, r.length = i.1)
    (hent : ∀ r ∈ W, ∀ e ∈ r, e.1.size ≤ (bitEncode i.2.1).length + 1 ∧
      e.2.length = i.2.1.length ∧ ∀ a ∈ e.2, a ≤ e.1) :
    (bitEncode ((σs, List.range i.2.1.length,
      if 0 < i.2.1.length then List.range i.1 else [], W) : Cert)).length ≤
      certPoly.eval (bitEncode i).length := by
  obtain ⟨d, items, K⟩ := i
  simp only at hσl hσ hWl hrow hent ⊢
  generalize hN : (bitEncode (d, items, K)).length = N
  simp only [PolyRaw.length_encode_prod] at hN
  have hn := PolyRaw.length_le_encode_list items
  have hK : K.size = (bitEncode K).length := (BinaryNatEncoding.length_bitEncode K).symm
  have hd : 0 < items.length → d ≤ (bitEncode items).length := fun h => by
    have hv : items[0].length = d := (hwf.2.1 items[0] (List.getElem_mem h)).1
    exact hv ▸ (PolyRaw.length_le_encode_list items[0]).trans
      (PolyRaw.length_encode_mem_le (List.getElem_mem h))
  -- The parts of the certificate.
  have hS : (bitEncode σs).length ≤ N * (2 * N + 1) := by
    refine (list_nat_encode_length_le σs N fun a ha => ?_).trans ?_
    · have := Nat.size_le_size (hσ a ha).le
      omega
    · exact Nat.mul_le_mul_right _ (by omega)
  have hL : (bitEncode (List.range items.length)).length ≤ N * (2 * N + 1) := by
    refine (bounded_nat_list_encode_length_le _ items.length (by simp)
      fun a ha => List.mem_range.mp ha).trans ?_
    exact Nat.mul_le_mul (by omega) (by omega)
  have hC : (bitEncode (if 0 < items.length then List.range d else [])).length ≤
      N * (2 * N + 1) := by
    split_ifs with h
    · have := hd h
      refine (bounded_nat_list_encode_length_le _ d (by simp)
        fun a ha => List.mem_range.mp ha).trans ?_
      exact Nat.mul_le_mul (by omega) (by omega)
    · exact Nat.zero_le _
  have hW : (bitEncode W).length ≤ N * (2 * (N * (2 * ((N + 1) * (2 * N + 1)) + 1)) + 1) := by
    refine (PolyRaw.length_encode_list_le W _ fun r hr => ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    have hpos : 0 < items.length := hWl ▸ List.length_pos_of_mem hr
    refine (PolyRaw.length_encode_list_le r _ fun e he => ?_).trans
      (Nat.mul_le_mul_right _ (by have := hd hpos; have := hrow r hr; omega))
    obtain ⟨hs, hl, ha⟩ := hent r hr e he
    rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    have h₁ := list_nat_encode_length_le e.2 N fun a h => by
      have := Nat.size_le_size (ha a h)
      omega
    have h₂ : e.2.length * (2 * N + 1) ≤ N * (2 * N + 1) := Nat.mul_le_mul_right _ (by omega)
    have h₃ : (N + 1) * (2 * N + 1) = 2 * N + 1 + N * (2 * N + 1) := by ring
    omega
  simp [certPoly, PolyRaw.length_encode_prod]
  omega

private theorem complete {i : VectorBinPackingInstance}
    (hwf : WellFormed i) (hf : VectorBinPackingFeasible i) :
    ∃ c : Cert, Accepts (i, c) ∧ (bitEncode c).length ≤ certPoly.eval (bitEncode i).length := by
  classical
  obtain ⟨σ, hσ⟩ := hf
  -- Coordinate `k` of item `l`, its properties, and the denominators.
  let e : ℕ → ℕ → ℕ × ℕ := fun l k => (i.2.1.getD l []).getD k (0, 1)
  have hq : ∀ (l : Item i) (k : Fin i.1), 0 < (e l k).2 ∧ (e l k).1 ≤ (e l k).2 ∧
      e l k ∈ i.2.1[(l : ℕ)] ∧ coord i l k = ((e l k).1 : ℚ) / (e l k).2 :=
    fun l k => entry_spec (c := ([], [], [], [])) hwf l k
  let D : Fin i.1 → ℕ := fun k => ∏ l : Item i, (e l k).2
  have hdvd : ∀ (l : Item i) (k : Fin i.1), (e l k).2 ∣ D k :=
    fun l k => Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
  have hDpos : ∀ k, 0 < D k := fun k => Finset.prod_pos fun l _ => (hq l k).1
  -- The numerator of item `l` for the bin of item `j` and coordinate `k`.
  let num : Item i → Fin i.1 → Item i → ℕ := fun j k l =>
    if σ l = σ j then (e l k).1 * (D k / (e l k).2) else 0
  have hnum : ∀ j k l, num j k l ≤ D k := fun j k l => by
    simp only [num]
    split_ifs
    · calc (e l k).1 * (D k / (e l k).2) ≤ (e l k).2 * (D k / (e l k).2) :=
            Nat.mul_le_mul_right _ (hq l k).2.1
        _ = D k := Nat.mul_div_cancel' (hdvd l k)
    · exact Nat.zero_le _
  let W : List (List (ℕ × List ℕ)) :=
    List.ofFn fun j : Item i => List.ofFn fun k : Fin i.1 => (D k, List.ofFn (num j k))
  let c : Cert := (List.ofFn fun l : Item i => (σ l : ℕ), List.range i.2.1.length,
    if 0 < i.2.1.length then List.range i.1 else [], W)
  have hcs : ∀ k ∈ c.2.2.1, 0 < i.2.1.length ∧ k < i.1 := fun k hk => by
    by_cases h : 0 < i.2.1.length
    · simp only [c, h, ↓reduceIte, List.mem_range] at hk
      exact ⟨h, hk⟩
    · simp [c, h] at hk
  have hbin : ∀ l (hl : l < i.2.1.length), binOf (i, c) l = σ ⟨l, hl⟩ := fun l hl => by
    simp [binOf, c, List.getD_eq_getElem?_getD, hl]
  have hwit : ∀ j (hj : j < i.2.1.length) k (hk : k < i.1),
      wit (i, c) j k = (D ⟨k, hk⟩, List.ofFn (num ⟨j, hj⟩ ⟨k, hk⟩)) := fun j hj k hk => by
    simp [wit, c, W, List.getD_eq_getElem?_getD, hj, hk]
  refine ⟨c, ?_, ?_⟩
  · refine ⟨hwf, ⟨fun l hl => List.mem_range.mp hl, fun h => List.mem_range.mpr h,
      fun l _ h => List.mem_range.mpr h, fun k hk => (hcs k hk).2, fun h => ?_,
      fun k hk h => ?_, fun l hl => ?_⟩, fun j hj k hk => ?_⟩
    · simp only [c, h, ↓reduceIte, List.mem_range]
      exact lt_of_lt_of_le two_pos hwf.1
    · simp only [c, (hcs k hk).1, ↓reduceIte, List.mem_range]
      exact h
    · rw [hbin l (List.mem_range.mp hl)]
      exact (σ _).2
    · have hj' : j < i.2.1.length := List.mem_range.mp hj
      have hk' : k < i.1 := (hcs k hk).2
      rw [hwit j hj' k hk']
      refine ⟨hDpos _, ?_, fun l hl hσl => ?_⟩
      · rw [List.sum_ofFn]
        have hQ : ((∑ l, num ⟨j, hj'⟩ ⟨k, hk'⟩ l : ℕ) : ℚ) ≤ D ⟨k, hk'⟩ := by
          push_cast
          calc ∑ l, (num ⟨j, hj'⟩ ⟨k, hk'⟩ l : ℚ)
              = ∑ l ∈ Finset.univ.filter (fun l => σ l = σ ⟨j, hj'⟩),
                  (D ⟨k, hk'⟩ : ℚ) * coord i l ⟨k, hk'⟩ := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun l _ => ?_
                simp only [num]
                split_ifs with h
                · have hq0 : ((e l k).2 : ℚ) ≠ 0 := by
                    exact_mod_cast (hq l ⟨k, hk'⟩).1.ne'
                  rw [(hq l ⟨k, hk'⟩).2.2.2, Nat.cast_mul, Nat.cast_div (hdvd l _) hq0]
                  ring
                · simp
            _ = (D ⟨k, hk'⟩ : ℚ) * ∑ l ∈ Finset.univ.filter (fun l => σ l = σ ⟨j, hj'⟩),
                  coord i l ⟨k, hk'⟩ := by rw [Finset.mul_sum]
            _ ≤ (D ⟨k, hk'⟩ : ℚ) * 1 := by
                gcongr
                exact hσ (σ ⟨j, hj'⟩) ⟨k, hk'⟩
            _ = D ⟨k, hk'⟩ := mul_one _
        exact_mod_cast hQ
      · have hl' : l < i.2.1.length := List.mem_range.mp hl
        rw [hbin l hl', hbin j hj'] at hσl
        have hσ' : σ ⟨l, hl'⟩ = σ ⟨j, hj'⟩ := Fin.ext hσl
        have hg : (List.ofFn (num ⟨j, hj'⟩ ⟨k, hk'⟩)).getD l 0 =
            num ⟨j, hj'⟩ ⟨k, hk'⟩ ⟨l, hl'⟩ := by
          simp [List.getD_eq_getElem?_getD, hl']
        rw [hg]
        simp only [num, hσ', ↓reduceIte]
        change (e l k).1 * D ⟨k, hk'⟩ ≤ (e l k).1 * (D ⟨k, hk'⟩ / (e l k).2) * (e l k).2
        rw [Nat.mul_assoc, Nat.div_mul_cancel (hdvd ⟨l, hl'⟩ ⟨k, hk'⟩)]
  · refine cert_length_le hwf (by simp) (fun a ha => ?_) (by simp [W]) (fun r hr => ?_)
      fun r hr p hp => ?_
    · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
      exact (σ l).2
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      simp
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
      refine ⟨?_, by simp, fun a ha => ?_⟩
      · -- The denominator is at most `2 ^ (bitEncode i.2.1).length`.
        refine Nat.size_le.mpr (lt_of_le_of_lt (b := 2 ^ (bitEncode i.2.1).length) ?_
          (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
        calc D k = ∏ l : Item i, (e l k).2 := rfl
          _ ≤ ∏ l : Item i, 2 ^ (bitEncode i.2.1[(l : ℕ)]).length := by
            refine Finset.prod_le_prod fun l _ => ?_
            have h₁ := PolyRaw.length_encode_mem_le (hq l k).2.2.1
            rw [BinaryNatEncoding.bitEncode_pair_nat_length] at h₁
            exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ = 2 ^ ∑ l : Item i, (bitEncode i.2.1[(l : ℕ)]).length :=
            Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ 2 ^ (bitEncode i.2.1).length :=
            Nat.pow_le_pow_right (by norm_num) (sum_length_bitEncode_le _)
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
        exact hnum j k l

/-! ### Membership in NP -/

/-- **VECTOR BIN PACKING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem vectorBinPacking_mem_NP :
    vectorBinPackingDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := VectorBinPackingInstance) (β := Cert) ?_ ?_ ?_ ?_
    (P := fun i => WellFormed i ∧ VectorBinPackingFeasible i) (fun x => ?_) rawAccepts
    (fun _ _ h => sound ((accepts_iff _).mp h)) certPoly ?_
  iterate 2
    · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
    · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := VectorBinPackingInstance) x <;> simp [vectorBinPackingDec, h]
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hl⟩ := complete hw hf
    exact ⟨c, (accepts_iff _).mpr hc, hl⟩

end MetaMathlibExt.Complexity.NPComplete.VectorBinPacking
