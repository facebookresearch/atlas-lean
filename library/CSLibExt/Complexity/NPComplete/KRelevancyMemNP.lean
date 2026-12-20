/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KRelevancyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# K-RELEVANCY belongs to NP

For each target inequality we combine the selected inequalities with nonnegative integer
weights. The result is a multiple of the target, with slack on the right. Requiring the
multiple and slack not both to vanish lets the same test certify an inconsistent selection.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KRelevancy

open IntegerProgramming (toInt)
open MathlibExt.Analysis.Convex.LPBasic
open Matrix

/-! ### Short nonnegative combinations -/

-- A rational system with unrestricted variables: split each variable into two parts.
private theorem rationalPoint {ι κ : Type} [Fintype ι] [Finite κ]
    (A : Matrix κ ι ℚ) (b : κ → ℚ) (x : ι → ℝ)
    (h : (A.map (↑) : Matrix κ ι ℝ) *ᵥ x ≤ fun i => (b i : ℝ)) :
    ∃ y : ι → ℚ, A *ᵥ y ≤ b := by
  let u i := max (x i) 0
  let v i := max (-x i) 0
  have huv : 0 ≤ Sum.elim u v := by
    rintro (i | i) <;> exact le_max_right _ _
  have he : u - v = x := by
    ext i
    rcases le_total 0 (x i) with hi | hi <;> simp [u, v, hi]
  have hn : (-A).map ((↑) : ℚ → ℝ) = -(A.map (↑)) := by ext; simp
  obtain ⟨z, -, hz⟩ := exists_rat_nonneg_mulVec_le (fromCols A (-A)) b huv (by
    rw [fromCols_map, hn, fromCols_mulVec_sumElim, neg_mulVec, ← sub_eq_add_neg,
      ← mulVec_sub, he]
    exact h)
  rw [fromCols_mulVec, neg_mulVec, ← sub_eq_add_neg, ← mulVec_sub] at hz
  exact ⟨_, hz⟩

-- The distinguished first coordinate is the normalisation equation. To descend a real
-- separator to the rationals, rescale its negative first coordinate to -1 before splitting.
private theorem normalFeasible {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (h : ∀ y : Fin (m + 1) → ℚ, (∀ j, 0 ≤ ((A.map (↑))ᵀ *ᵥ y) j) → 0 ≤ y 0) :
    ∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ (A.map (↑)) *ᵥ x =
      fun i => ((if i = 0 then 1 else 0 : ℤ) : ℝ) := by
  rw [Matrix.exists_nonneg_mulVec_eq_iff]
  intro y hy
  simp only [dotProduct, apply_ite Int.cast, Int.cast_one, Int.cast_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_contra! hneg
  let C : Matrix (Option (Fin n)) (Fin (m + 1)) ℚ := Matrix.of fun j i =>
    match j with
    | none => if i = 0 then 1 else 0
    | some k => -(A i k : ℚ)
  let b : Option (Fin n) → ℚ := fun j => if j = none then -1 else 0
  obtain ⟨z, hz⟩ := rationalPoint C b (fun i => y i / -y 0) (by
    rintro (_ | j)
    · simp [C, b, mulVec, dotProduct, apply_ite Rat.cast, div_neg, div_self hneg.ne, ite_mul]
    · simpa [C, b, mulVec, dotProduct, neg_mul, ← mul_div_assoc, Finset.sum_neg_distrib,
        ← Finset.sum_div, div_neg, neg_div] using div_nonpos_of_nonneg_of_nonpos (hy j) hneg.le)
  have h₀ := hz none
  simp [C, b, mulVec, dotProduct] at h₀
  have hpos := h z fun j => by
    simpa [C, b, mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] using hz (some j)
  linarith

private theorem clearWeights {n L : ℕ} (q : Fin n → ℚ) (hq : 0 ≤ q)
    (hs : ∀ i, (q i).num.natAbs.size ≤ L ∧ (q i).den.size ≤ L) :
    ∃ D : ℕ, 0 < D ∧ ∃ w : Fin n → ℕ,
      (fun i => (w i : ℚ)) = (D : ℚ) • q ∧ ∀ i, (w i).size ≤ L * (n + 1) := by
  let d i := (q i).den
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => (q i).den_pos,
    fun i => (q i).num.natAbs * ∏ j ∈ Finset.univ.erase i, d j, ?_, ?_⟩
  · funext i
    rw [Pi.smul_apply, smul_eq_mul, ← Finset.prod_erase_mul _ d (Finset.mem_univ i),
      Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_comm (_ : ℚ) (q i)]
    have he : ((q i).num.natAbs : ℚ) = ((q i).num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hq i))]
    rw [he, show q i * (d i : ℚ) = _ from Rat.mul_den_eq_num (q i), mul_comm]
  · intro i
    have h := Finset.prod_le_pow_card (Finset.univ.erase i) d (2 ^ L)
      fun j _ => (Nat.size_le.mp (hs j).2).le
    have hc : (Finset.univ.erase i).card ≤ n := by simp
    rw [Nat.size_le, pow_mul, pow_succ', ← pow_mul]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.size_le.mp (hs i).1)
      (h.trans (by rw [pow_mul]; exact Nat.pow_le_pow_right (by positivity) hc)) (by positivity)

private abbrev Pair := ℕ × ℕ
private abbrev Row := List Pair × Pair
private abbrev Weights := Pair × List ℕ
private abbrev Cert := List ℕ × List Weights

private def coeff (r : Row) (j : ℕ) := toInt (r.1.getD j (0, 0))

-- Columns: the target multiplier, the slack, then one multiplier per selected row.
private def system {m n : ℕ} (r : Fin n → Row) (t : Row) :
    Matrix (Fin (m + 2)) (Fin (n + 2)) ℤ := Matrix.of <|
  Fin.cons (Fin.cons 1 (Fin.cons 1 (fun _ => 0))) <|
  Fin.cons (Fin.cons (-toInt t.2) (Fin.cons 1 fun i => toInt (r i).2)) fun j =>
    Fin.cons (-coeff t j) (Fin.cons 0 fun i => coeff (r i) j)

private theorem noSeparator {m n : ℕ} (r : Fin n → Row) (t : Row)
    (h : ∀ x : Fin m → ℚ, (∀ i, Satisfies (r i) x) → Satisfies t x)
    (y : Fin (m + 2) → ℚ)
    (hy : ∀ k, 0 ≤ (((system (m := m) r t).map (↑))ᵀ *ᵥ y) k) : 0 ≤ y 0 := by
  by_contra! hn
  have hs : 0 ≤ y 0 + y 1 := by
    simpa [system, mulVec, dotProduct, Fin.sum_univ_succ] using hy (Fin.succ 0)
  have hp : 0 < y 1 := by linarith
  let x := fun j : Fin m => -y j.succ.succ / y 1
  have sat (u : Row) : Satisfies u x ↔
      -(∑ j : Fin m, (coeff u j : ℚ) * y j.succ.succ) ≤
        (toInt u.2 : ℚ) * y 1 := by
    simp only [Satisfies, x, ← mul_div_assoc, mul_neg, ← Finset.sum_div,
      Finset.sum_neg_distrib, div_le_iff₀ hp, coeff]
  have ht := (sat t).mp (h x fun i => (sat (r i)).mpr (by
    have hi := hy i.succ.succ
    simp [system, mulVec, dotProduct, Fin.sum_univ_succ] at hi
    linarith))
  have h₀ := hy 0
  simp [system, mulVec, dotProduct, Fin.sum_univ_succ, neg_mul, Finset.sum_neg_distrib] at h₀
  linarith

private def verifies {n : ℕ} (r : Fin n → Row) (t : Row) (w : Weights) : Prop :=
  0 < w.1.1 + w.1.2 ∧
    (∑ i, toInt (r i).2 * (w.2.getD i 0 : ℤ)) + w.1.2 = toInt t.2 * w.1.1 ∧
    ∀ j : Fin t.1.length,
      ∑ i, coeff (r i) j * (w.2.getD i 0 : ℤ) = coeff t j * w.1.1

private def smallRow (B : ℕ) (t : Row) : Prop :=
  |toInt t.2| ≤ 2 ^ B ∧ ∀ j : Fin t.1.length, |coeff t j| ≤ 2 ^ B

private def width (N : ℕ) := (N + N + N + 7) ^ 2 * (N + 3)

private theorem shortWeights {m n N : ℕ} (r : Fin n → Row) (t : Row)
    (hm : m ≤ N) (hn : n ≤ N) (hr : ∀ i, (r i).1.length = m) (ht : t.1.length = m)
    (hR : ∀ i, smallRow (N + 1) (r i)) (hT : smallRow (N + 1) t)
    (h : ∀ x : Fin m → ℚ, (∀ i, Satisfies (r i) x) → Satisfies t x) :
    ∃ w : Weights, verifies r t w ∧ w.1.1.size ≤ width N ∧ w.1.2.size ≤ width N ∧
      w.2.length ≤ N ∧ ∀ a ∈ w.2, a.size ≤ width N := by
  let A := system (m := m) r t
  have h1 : (1 : ℤ) ≤ 2 ^ (N + 1) := one_le_pow₀ (by decide)
  have ha : ∀ i j, |A i j| ≤ 2 ^ (N + 1) := by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simpa [A, system] using h1
      | succ k => induction k using Fin.cases <;> simp [A, system, h1]
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simpa [A, system] using hT.1
        | succ k =>
          induction k using Fin.cases with
          | zero => simpa [A, system] using h1
          | succ k => simpa [A, system] using (hR k).1
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa [A, system] using hT.2 (i.cast ht.symm)
        | succ k =>
          induction k using Fin.cases with
          | zero => simp [A, system]
          | succ k => simpa [A, system] using (hR k).2 (i.cast (hr k).symm)
  obtain ⟨x, hx, hAx⟩ := normalFeasible A (noSeparator r t h)
  obtain ⟨q, hq, hAq, hs⟩ := exists_rat_nonneg_mulVec_eq_size_le A
    (fun i => if i = 0 then 1 else 0) (N + 1) ha (by intro i; split <;> simp [h1]) hx hAx
  obtain ⟨D, hD, w, hw, hsize⟩ := clearWeights q hq hs
  have hW (i) : (w i).size ≤ width N := by
    refine (hsize i).trans ?_
    simp only [Fintype.card_fin, width]
    gcongr ?_ ^ 2 * ?_ <;> omega
  have he (i) : ∑ j, A i j * (w j : ℤ) = (D : ℤ) * (if i = 0 then 1 else 0) := by
    have heq : ((A.map (↑)) *ᵥ fun j => (w j : ℚ)) i =
        (D : ℚ) * ((if i = 0 then 1 else 0 : ℤ) : ℚ) := by
      rw [hw, mulVec_smul, hAq]; rfl
    simp only [mulVec, dotProduct, map_apply] at heq
    exact_mod_cast heq
  let l := List.ofFn fun i : Fin n => w i.succ.succ
  have hl (i : Fin n) : l.getD i 0 = w i.succ.succ := by
    simp [l, List.getD_eq_getElem?_getD, i.isLt]
  refine ⟨((w 0, w 1), l), ⟨?_, ?_, ?_⟩, hW _, hW _, by simpa [l], ?_⟩
  · have h₀ := he 0
    simp [A, system, Fin.sum_univ_succ] at h₀
    dsimp; omega
  · have h₁ := he (Fin.succ 0)
    simp [A, system, Fin.sum_univ_succ, neg_mul] at h₁
    simp only [hl]; linarith
  · intro j
    have hj := he (j.cast ht).succ.succ
    simp [A, system, Fin.sum_univ_succ, neg_mul] at hj
    simp only [hl]; linarith
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hW _

/-! ### The decoded certificate -/

private def selected (xs : List Row) (s : List ℕ) (i : Fin s.length) : Row :=
  xs.getD (s.get i) ([], (0, 0))

private def valid (I : KRelevancyInstance) (c : Cert) : Prop :=
  WellFormed I ∧ c.1.length ≤ I.2.2 ∧ (∀ i : Fin c.1.length, c.1.get i < I.2.1.length) ∧
    ∀ k : Fin I.2.1.length, ∃ a : Fin c.2.length,
      verifies (selected I.2.1 c.1) (I.2.1.get k) (c.2.get a)

private theorem soundWeights {m n : ℕ} {r : Fin n → Row} {t : Row} {w : Weights}
    (ht : t.1.length = m) (hw : verifies r t w) (x : Fin m → ℚ)
    (hx : ∀ i, Satisfies (r i) x) : Satisfies t x := by
  obtain ⟨hp, hb, ha⟩ := hw
  let u := fun i : Fin n => (w.2.getD i 0 : ℚ)
  have hb' : (∑ i, (toInt (r i).2 : ℚ) * u i) + w.1.2 = (toInt t.2 : ℚ) * w.1.1 := by
    unfold u; exact_mod_cast hb
  have ha' (j : Fin m) : ∑ i, (coeff (r i) j : ℚ) * u i = (coeff t j : ℚ) * w.1.1 := by
    unfold u; exact_mod_cast ha (j.cast ht.symm)
  have hs : (∑ j : Fin m, (coeff t j : ℚ) * x j) * w.1.1 + w.1.2 ≤
      (toInt t.2 : ℚ) * w.1.1 := by
    rw [← hb']
    apply add_le_add_left
    calc
      _ = ∑ i, (∑ j : Fin m, (coeff (r i) j : ℚ) * x j) * u i := by
        simp_rw [Finset.sum_mul, mul_right_comm _ (x _) _, ← ha']
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx i) (by
        unfold u; positivity)
  by_cases hd : w.1.1 = 0
  · simp [hd] at hp hs
    omega
  · exact (mul_le_mul_iff_left₀ (show (0 : ℚ) < w.1.1 by positivity)).mp
      ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hs)

private theorem sound {I : KRelevancyInstance} {c : Cert} (h : valid I c) :
    WellFormed I ∧ KRelevancyFeasible I := by
  obtain ⟨hw, hl, hi, hv⟩ := h
  let f : Fin c.1.length → Fin I.2.1.length := fun i => ⟨_, hi i⟩
  refine ⟨hw, Finset.univ.image f, Finset.card_image_le.trans (by simpa), fun x hx k => ?_⟩
  obtain ⟨a, ha⟩ := hv k
  apply soundWeights (hw.1 _ (List.get_mem _ k)) ha x
  intro i
  have he : selected I.2.1 c.1 i = I.2.1.get (f i) := by
    exact List.getD_eq_get I.2.1 _ (f i)
  rw [he]
  exact hx _ (Finset.mem_image_of_mem f (Finset.mem_univ i))

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap

-- Each entry has a payload no longer than the input, even for noncanonical encodings.
private theorem payload {α : Type} [BitstringEncoding α] {xs : List α} {x : List Bool}
    (hx : bitDecode x = some xs) {a : α} (ha : a ∈ xs) :
    ∃ p : List Bool, bitDecode p = some a ∧ p.length ≤ x.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = _ at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hb]
  have hr := List.mapM_eq_some_iff_forall₂.mp hm
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
  let p := bs.get (i.cast hr.length_eq.symm)
  have hp : p ∈ bs := List.get_mem _ _
  refine ⟨p, hr.get (by rw [hr.length_eq]; exact i.isLt) i.isLt, ?_⟩
  have hh := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length)
    (List.mem_map_of_mem (f := delimit) hp))
  rw [List.length_flatten]
  rw [length_delimit] at hh
  omega

private theorem entryBound {p : Pair} {x : List Bool} {N : ℕ}
    (hx : bitDecode x = some p) (hl : x.length ≤ N) : |toInt p| ≤ 2 ^ (N + 1) := by
  have h (b : List Bool) (hb : b.length ≤ N) : (decodeNat b : ℤ) < 2 ^ (N + 1) := by
    have ht := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] at ht
    exact_mod_cast Nat.size_le.mp (ht.trans (Nat.succ_le_succ hb))
  obtain ⟨ha, hb⟩ := decode_pair_fields hx
  have := length_frames x
  rw [toInt, ← Option.some.inj ha, ← Option.some.inj hb, abs_le]
  have := h (firstFrame x) (by omega)
  have := h (afterFrame x) (by omega)
  omega

private theorem inputBounds {I : KRelevancyInstance} {x : List Bool}
    (hx : bitDecode x = some I) {t : Row} (ht : t ∈ I.2.1) :
    t.1.length ≤ x.length ∧ smallRow (x.length + 1) t := by
  obtain ⟨b, hb, hl⟩ := payload (decode_pair_fields (decode_pair_fields hx).2).1 ht
  have := length_frames (afterFrame x)
  have := length_frames x
  have := length_frames b
  obtain ⟨hc, hd⟩ := decode_pair_fields hb
  refine ⟨(decoded_fst_list_length_le hb).trans (by omega), entryBound hd (by omega), fun j => ?_⟩
  obtain ⟨a, ha, hl'⟩ := payload hc (List.get_mem _ j)
  rw [coeff, List.getD_eq_get]
  exact entryBound ha (by omega)

private def budget (N : ℕ) :=
  2 * (N * (2 * N + 1)) + 1 + N * (2 * (2 * (3 * width N + 1) + 1 + N * (2 * width N + 1)) + 1)

private theorem certBound {N : ℕ} {s : List ℕ} {ws : List Weights}
    (hs : s.length ≤ N) (hi : ∀ i ∈ s, i < N) (hl : ws.length ≤ N)
    (hw : ∀ w ∈ ws, w.1.1.size ≤ width N ∧ w.1.2.size ≤ width N ∧
      w.2.length ≤ N ∧ ∀ a ∈ w.2, a.size ≤ width N) :
    (bitEncode (s, ws)).length ≤ budget N := by
  let b := 2 * (3 * width N + 1) + 1 + N * (2 * width N + 1)
  have he (w : Weights) (h : w ∈ ws) : (bitEncode w).length ≤ b := by
    obtain ⟨h₁, h₂, hn, ha⟩ := hw w h
    change (delimit (bitEncode w.1) ++ bitEncode w.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
    exact Nat.add_le_add (by omega)
      ((list_nat_encode_length_le _ _ ha).trans (Nat.mul_le_mul_right _ hn))
  have hu : (bitEncode ws).length ≤ ws.length * (2 * b + 1) := by
    clear hl hw
    induction ws with
    | nil => exact Nat.zero_le _
    | cons w ws ih =>
      have h := he w (by simp)
      have ht := ih (fun v hv => he v (by simp [hv]))
      change (delimit (bitEncode w) ++ bitEncode ws).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul ws.length]
      omega
  change (delimit (bitEncode s) ++ bitEncode ws).length ≤ _
  rw [List.length_append, length_delimit]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (bounded_nat_list_encode_length_le s N hs hi)) _) (hu.trans (Nat.mul_le_mul_right _ hl))

private theorem complete {I : KRelevancyInstance} {x : List Bool}
    (hx : bitDecode x = some I) (ho : WellFormed I) (hf : KRelevancyFeasible I) :
    ∃ c : Cert, valid I c ∧ (bitEncode c).length ≤ budget x.length := by
  obtain ⟨S, hS, h⟩ := hf
  let s := S.toList.map Fin.val
  have hs : s.length ≤ I.2.2 := by simpa [s]
  have hi (i) (h : i ∈ s) : i < I.2.1.length := by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
    exact j.isLt
  have hl := decoded_middle_list_length_le hx
  have hn := hs.trans (ho.2.2.2.trans hl)
  have hr (i : Fin s.length) : selected I.2.1 s i ∈ I.2.1 := by
    let j : Fin I.2.1.length := ⟨_, hi _ (List.get_mem s i)⟩
    rw [show selected I.2.1 s i = I.2.1.get j from List.getD_eq_get _ _ j]
    exact List.get_mem _ _
  have himp (y : Fin I.1 → ℚ) (hy : ∀ i, Satisfies (selected I.2.1 s i) y) :
      ∀ k, Satisfies (I.2.1.get k) y := by
    refine h y fun k hk => ?_
    obtain ⟨i, he⟩ := List.mem_iff_get.mp (show k.val ∈ s from
      List.mem_map_of_mem (Finset.mem_toList.mpr hk))
    simpa only [selected, he, List.getD_eq_get] using hy i
  have targets (k : Fin I.2.1.length) := shortWeights (selected I.2.1 s) (I.2.1.get k)
    (N := x.length) (m := I.1) (by
      rw [← ho.1 _ (List.get_mem _ k)]; exact (inputBounds hx (List.get_mem _ k)).1) hn
    (fun i => ho.1 _ (hr i)) (ho.1 _ (List.get_mem _ k))
    (fun i => (inputBounds hx (hr i)).2) (inputBounds hx (List.get_mem _ k)).2
    (fun y hy => himp y hy k)
  choose w hw using targets
  refine ⟨(s, List.ofFn w), ⟨ho, hs, fun i => hi _ (List.get_mem _ i), fun k => ?_⟩,
    certBound hn (fun i h => (hi i h).trans_le hl) (by simpa) ?_⟩
  · exact ⟨k.cast (List.length_ofFn.symm), by simpa using (hw k).1⟩
  · intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact (hw k).2

/-! ### Polynomial-time computations on indexed fields

A context `c` supplies the raw bits for each valuation of the variables in scope. The
machines run on *all* bit strings; their interpretation is only required at `c v`. A loop
extends the context by a framed unary index. Its bound comes from a decoded list, never
from expanding a binary number in unary.
-/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool

section Computations

variable {V α β : Type} [BitstringEncoding α] [BitstringEncoding β] {c : V → Bits}

private def Reads (c : V → Bits) (x : V → α) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ v, bitDecode (f (c v)) = some (x v)

private def Tests (c : V → Bits) (P : V → Prop) : Prop :=
  ∃ f : Bits → Bool, IsPolyTime f ∧ ∀ v, f (c v) = true ↔ P v

private theorem Reads.fst {x : V → α × β} (h : Reads c x) : Reads c fun v => (x v).1 := by
  obtain ⟨_, hf, he⟩ := h
  exact ⟨_, hf.comp polyFirstFrame, fun v => (decode_pair_fields (he v)).1⟩

private theorem Reads.snd {x : V → α × β} (h : Reads c x) : Reads c fun v => (x v).2 := by
  obtain ⟨_, hf, he⟩ := h
  exact ⟨_, hf.comp polyAfterFrame, fun v => (decode_pair_fields (he v)).2⟩

private theorem constant (x : α) : Reads c fun _ => x :=
  ⟨_, polyConst (bitEncode x), fun _ => bitDecode_bitEncode _⟩

variable {P Q : V → Prop} {a b : V → ℕ} {xs : V → List α}

private theorem Tests.congr (h : Tests c P) (e : ∀ v, P v ↔ Q v) : Tests c Q :=
  (show P = Q from funext fun v => propext (e v)) ▸ h

private theorem Tests.both (h : Tests c P) (k : Tests c Q) : Tests c fun v => P v ∧ Q v := by
  obtain ⟨_, hf, he⟩ := h
  obtain ⟨_, hg, hd⟩ := k
  exact ⟨_, IsPolyTime.combine Bool.and hf hg, fun v => by simp [he, hd]⟩

private theorem Tests.neg (h : Tests c P) : Tests c fun v => ¬P v := by
  obtain ⟨_, hf, he⟩ := h
  exact ⟨_, polyNotB hf, fun v => by simp [← he]⟩

private theorem Tests.imp (h : Tests c P) (k : Tests c Q) : Tests c fun v => P v → Q v :=
  (h.both k.neg).neg.congr fun _ => by simp

private theorem Reads.nat (h : Reads c a) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ v, decodeNat (f (c v)) = a v := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨f, hf, fun v => Option.some.inj (he v)⟩

private theorem Reads.lt (h : Reads c a) (k : Reads c b) : Tests c fun v => a v < b v := by
  obtain ⟨_, hf, he⟩ := h.nat
  obtain ⟨_, hg, hd⟩ := k.nat
  exact ⟨_, polyNatLt hf hg, fun v => by simp [he, hd]⟩

private theorem Reads.le (h : Reads c a) (k : Reads c b) : Tests c fun v => a v ≤ b v :=
  (k.lt h).neg.congr fun _ => not_lt

private theorem Reads.eq (h : Reads c a) (k : Reads c b) : Tests c fun v => a v = b v :=
  ((h.le k).both (k.le h)).congr fun _ => le_antisymm_iff.symm

private theorem Reads.add (h : Reads c a) (k : Reads c b) : Reads c fun v => a v + b v := by
  obtain ⟨_, hf, he⟩ := h.nat
  obtain ⟨_, hg, hd⟩ := k.nat
  exact ⟨_, polyEncodeAdd hf hg, fun v => by rw [he, hd]; exact bitDecode_bitEncode _⟩

private theorem Reads.mul (h : Reads c a) (k : Reads c b) : Reads c fun v => a v * b v := by
  obtain ⟨_, hf, he⟩ := h.nat
  obtain ⟨_, hg, hd⟩ := k.nat
  exact ⟨_, polyEncodeMul hf hg, fun v => by rw [he, hd]; exact bitDecode_bitEncode _⟩

private theorem Reads.atD (h : Reads c xs) (k : Reads c a) (d : α) :
    Reads c fun v => (xs v).getD (a v) d := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hd⟩ := k.nat
  refine ⟨_, polyIte (polyFrameLt hg hf) (polyFrameAt hg hf) (polyConst (bitEncode d)), fun v => ?_⟩
  dsimp only
  rw [frameLt_decode (he v), ← hd v]
  split
  · rename_i h
    have hi := of_decide_eq_true h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact frameAt_decode (he v) hi
  · rename_i h
    rw [List.getD_eq_default _ _ (by simpa using h)]
    exact bitDecode_bitEncode _

private theorem Reads.count (h : Reads c xs) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ v, (f (c v)).length = (xs v).length := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨_, hf.comp (show IsPolyTime frameMarks from polyScan _ _ _), fun v => ?_⟩
  have hv := he v
  change (undelimitBlocks (f (c v))).bind (List.mapM bitDecode) = _ at hv
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hv
  rw [Function.comp_apply, blocks_decode_sound hb, frameMarks_frames, List.length_replicate]
  exact (List.mapM_eq_some_iff_forall₂.mp hm).length_eq

private theorem readLength {f : Bits → Bits} (hf : IsPolyTime f) :
    Reads c fun v => (f (c v)).length := by
  refine ⟨_, (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame, fun v => ?_⟩
  simp only [Function.comp_apply]
  rw [← List.append_nil (delimit _), firstFrame_delimit]
  exact bitDecode_bitEncode _

private theorem Reads.len (h : Reads c xs) : Reads c fun v => (xs v).length := by
  obtain ⟨_, hf, he⟩ := h.count
  rw [← funext he]
  exact readLength hf

private def pushIndex (c : V → Bits) (xs : V → List α)
    (p : Σ v, Fin (xs v).length) : Bits := delimit (List.replicate p.2.val false) ++ c p.1

omit [BitstringEncoding α] in
private theorem Reads.outer {y : V → β} (h : Reads c y) (xs : V → List α) :
    Reads (pushIndex c xs) fun p => y p.1 := by
  obtain ⟨_, hf, he⟩ := h
  exact ⟨_, polyAfterFrame.comp hf, fun p => by simp [pushIndex, he]⟩

omit [BitstringEncoding α] in
private theorem index (c : V → Bits) (xs : V → List α) :
    Reads (pushIndex c xs) fun p => p.2.val := by
  simpa [pushIndex] using (readLength (c := pushIndex c xs) polyFirstFrame)

private theorem Reads.item (h : Reads c xs) :
    Reads (pushIndex c xs) fun p => (xs p.1).get p.2 := by
  obtain ⟨_, hf, he⟩ := h.outer xs
  obtain ⟨g, hg, hd⟩ := (index c xs).nat
  refine ⟨_, polyFrameAt hg hf, fun p => ?_⟩
  have hi : decodeNat (g (pushIndex c xs p)) < (xs p.1).length := by rw [hd]; exact p.2.isLt
  simpa [hd] using frameAt_decode (he p) hi

-- Tabulate a binary summand at every index, then use the total field of the PARTITION
-- reduction. This is a sum of binary integers, not a loop up to their sum.
private theorem Reads.total (h : Reads c xs) {f : (v : V) → Fin (xs v).length → ℕ}
    (t : Reads (pushIndex c xs) fun p => f p.1 p.2) : Reads c fun v => ∑ i, f v i := by
  obtain ⟨n, hn, en⟩ := h.count
  obtain ⟨g, hg, eg⟩ := t.nat
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  have ht := polyTabulate hn hid (f := fun i s => delimit (g (delimit i ++ s)))
    (((polyPack polyFirstFrame polyAfterFrame).comp hg).comp polyDelimit)
  refine ⟨_, (ht.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame,
    fun v => ?_⟩
  let bs := fun i : ℕ => g (delimit (List.replicate i false) ++ c v)
  have e : bitDecode (α := List ℕ)
      ((List.range (xs v).length).flatMap fun i => delimit (bs i)) = some (List.ofFn (f v)) := by
    rw [decode_list_nat, List.flatMap_def, show (fun i => delimit (bs i)) = delimit ∘ bs from rfl,
      ← List.map_map, undelimitBlocks_flatten_delimit, Option.map_some]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi _
    have hi' : i < (xs v).length := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact eg ⟨v, ⟨i, hi'⟩⟩
  dsimp [bs] at e
  simp only [Function.comp_apply, en, id_eq, Partition.reduceToSubsetSum, e,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, List.sum_ofFn]
  exact bitDecode_bitEncode (∑ i, f v i)

private theorem Reads.all (h : Reads c xs) {R : (v : V) → Fin (xs v).length → Prop}
    (t : Tests (pushIndex c xs) fun p => R p.1 p.2) : Tests c fun v => ∀ i, R v i := by
  classical
  obtain ⟨g, hg, eg⟩ := t
  have ht : Reads (pushIndex c xs) (fun p => if R p.1 p.2 then 0 else (1 : ℕ)) := by
    refine ⟨_, polyIte hg (polyConst (bitEncode (0 : ℕ))) (polyConst (bitEncode (1 : ℕ))),
      fun p => ?_⟩
    simp only [eg]; split <;> exact bitDecode_bitEncode _
  exact ((h.total (f := fun v i => if R v i then 0 else 1) ht).eq (constant 0)).congr
    fun v => by simp [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

private theorem Reads.any (h : Reads c xs) {R : (v : V) → Fin (xs v).length → Prop}
    (t : Tests (pushIndex c xs) fun p => R p.1 p.2) : Tests c fun v => ∃ i, R v i :=
  (h.all (R := fun v i => ¬R v i) t.neg).neg.congr fun _ => by simp

-- Signed expressions need no additional encoding: keep two natural-valued computations
-- and compare cross sums. A sum of differences is a difference of two sums.
private def Signed (c : V → Bits) (z : V → ℤ) : Prop :=
  ∃ a b : V → ℕ, Reads c a ∧ Reads c b ∧ ∀ v, z v = (a v : ℤ) - b v

private theorem Reads.signed {x : V → Pair} (h : Reads c x) : Signed c fun v => toInt (x v) :=
  ⟨_, _, h.fst, h.snd, fun _ => rfl⟩

variable {z y : V → ℤ}

private theorem Signed.mul (h : Signed c z) (k : Reads c a) :
    Signed c fun v => z v * (a v : ℤ) := by
  obtain ⟨_, _, hp, hn, he⟩ := h
  exact ⟨_, _, hp.mul k, hn.mul k, fun v => by simp [he, sub_mul]⟩

private theorem Signed.add (h : Signed c z) (k : Reads c a) :
    Signed c fun v => z v + (a v : ℤ) := by
  obtain ⟨_, _, hp, hn, he⟩ := h
  exact ⟨_, _, hp.add k, hn, fun v => by simp only [he, Nat.cast_add]; omega⟩

private theorem Signed.eq (h : Signed c z) (k : Signed c y) : Tests c fun v => z v = y v := by
  obtain ⟨_, _, hp, hn, he⟩ := h
  obtain ⟨_, _, kp, kn, ke⟩ := k
  exact ((hp.add kn).eq (kp.add hn)).congr fun v => by rw [he, ke]; omega

private theorem Reads.sum (h : Reads c xs) {f : (v : V) → Fin (xs v).length → ℤ}
    (t : Signed (pushIndex c xs) fun p => f p.1 p.2) : Signed c fun v => ∑ i, f v i := by
  obtain ⟨a, b, hp, hn, he⟩ := t
  refine ⟨_, _, h.total (f := fun v i => a ⟨v, i⟩) hp, h.total (f := fun v i => b ⟨v, i⟩) hn,
    fun v => ?_⟩
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => he ⟨v, i⟩

end Computations

/-! ### Compiling the certificate checks -/

section Checks

variable {V : Type} {c : V → Bits}

private theorem Reads.rowEq {r t : V → Row} (hr : Reads c r) (ht : Reads c t) :
    Tests c fun v => ((r v).1.map toInt, toInt (r v).2) =
      ((t v).1.map toInt, toInt (t v).2) := by
  have ha := hr.fst.all (R := fun v i => coeff (r v) i = coeff (t v) i)
    (((hr.fst.outer _).atD (index c _) (0, 0)).signed.eq
      ((ht.fst.outer _).atD (index c _) (0, 0)).signed)
  refine ((hr.fst.len.eq ht.fst.len).both (ha.both (hr.snd.signed.eq ht.snd.signed))).congr ?_
  intro v
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨hl, he, hb⟩
    refine ⟨List.ext_getElem (by simp [hl]) (fun i hi _ => ?_), hb⟩
    have h := he ⟨i, by simpa using hi⟩
    simp only [List.getElem_map]
    simpa [coeff, List.getD_eq_getElem?_getD, show i < (r v).1.length by simpa using hi,
      show i < (t v).1.length by simpa [← hl] using hi] using h
  · rintro ⟨he, hb⟩
    have hl : (r v).1.length = (t v).1.length := by simpa using congrArg List.length he
    refine ⟨hl, fun i => ?_, hb⟩
    have hi := congrArg (fun l : List ℤ => l[i.val]?) he
    simpa [coeff, List.getD_eq_getElem?_getD, i.isLt, show i.val < (t v).1.length by omega]
      using hi

private theorem Reads.wellFormed {I : V → KRelevancyInstance} (h : Reads c I) :
    Tests c fun v => WellFormed (I v) := by
  let xs := fun v => (I v).2.1
  have hx : Reads c xs := h.snd.fst
  have hl := hx.all (R := fun v i => ((xs v).get i).1.length = (I v).1)
    (hx.item.fst.len.eq (h.fst.outer xs))
  let f := fun r : Row => (r.1.map toInt, toInt r.2)
  have hi := hx.all (R := fun v i => ∀ j, f ((xs v).get i) = f ((xs v).get j) → i.val = j.val)
    ((hx.outer xs).all (R := fun p j => f ((xs p.1).get p.2) = f ((xs p.1).get j) →
      p.2.val = j.val) (((hx.item.outer _).rowEq (hx.outer xs).item).imp
        (((index c xs).outer _).eq (index _ _))))
  refine (hl.both (hi.both (((constant 0).lt h.snd.snd).both (h.snd.snd.le hx.len)))).congr ?_
  intro v
  rw [WellFormed, List.forall_mem_iff_get]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  change _ ↔ ((xs v).map f).Nodup
  rw [List.nodup_iff_injective_get]
  constructor
  · intro he i j hij
    exact Fin.ext (he (i.cast (List.length_map ..)) (j.cast (List.length_map ..))
      (by simpa using hij))
  · intro he i j hij
    have eq := @he (i.cast (List.length_map f).symm) (j.cast (List.length_map f).symm)
      (by simpa using hij)
    have hval := congrArg Fin.val eq
    exact hval

private theorem checkWeights {xs : V → List Row} {s : V → List ℕ} {t : V → Row}
    {w : V → Weights} (hx : Reads c xs) (hs : Reads c s) (ht : Reads c t) (hw : Reads c w) :
    Tests c fun v => verifies (selected (xs v) (s v)) (t v) (w v) := by
  have hr := (hx.outer s).atD hs.item ([], (0, 0))
  have hu := (hw.snd.outer s).atD (index c s) 0
  refine Tests.both ((constant 0).lt (hw.fst.fst.add hw.fst.snd)) (Tests.both ?_ ?_)
  · apply Signed.eq _ (ht.snd.signed.mul hw.fst.fst)
    apply Signed.add _ hw.fst.snd
    apply hs.sum
    exact hr.snd.signed.mul hu
  · apply ht.fst.all
    have hj := index c (fun v => (t v).1)
    have hh := hs.outer (fun v => (t v).1)
    apply Signed.eq _ (((ht.fst.outer _).atD hj (0, 0)).signed.mul (hw.fst.fst.outer _))
    apply hh.sum
    have hrow := ((hx.outer _).outer _).atD hh.item ([], (0, 0))
    exact (hrow.fst.atD (hj.outer _) (0, 0)).signed.mul
      (((hw.snd.outer _).outer _).atD (index _ _) 0)

private theorem checkValid {I : V → KRelevancyInstance} {w : V → Cert} (hi : Reads c I)
    (hw : Reads c w) : Tests c fun v => valid (I v) (w v) := by
  refine hi.wellFormed.both ((hw.fst.len.le hi.snd.snd).both (Tests.both ?_ ?_))
  · apply hw.fst.all
    exact hw.fst.item.lt (hi.snd.fst.len.outer _)
  · apply hi.snd.fst.all
    have h := hw.snd.outer (fun v => (I v).2.1)
    apply h.any
    exact checkWeights ((hi.snd.fst.outer _).outer _) ((hw.fst.outer _).outer _)
      (hi.snd.fst.item.outer _) h.item

end Checks

-- Interpret the raw machine only on pairs with both decodes. The two guards below reject
-- every other pair before its result can be used.
private theorem verifier : ∃ R : Bits × Bits → Bool, IsPolyTime R ∧ ∀ x w,
    R (x, w) = true ↔ ∃ I c, bitDecode x = some I ∧ bitDecode w = some c ∧ valid I c := by
  let V := {p : (Bits × Bits) × KRelevancyInstance × Cert //
    bitDecode p.1.1 = some p.2.1 ∧ bitDecode p.1.2 = some p.2.2}
  let ctx : V → Bits := fun p => bitEncode p.val.1
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have pair (x w : Bits) : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  have hi : Reads ctx (fun p => p.val.2.1) := by
    refine ⟨_, hx, fun p => ?_⟩
    simpa only [ctx, Function.comp_apply, pair, firstFrame_delimit, unframeBits_encode]
      using p.property.1
  have hc : Reads ctx (fun p => p.val.2.2) := by
    refine ⟨_, hw, fun p => ?_⟩
    simpa only [ctx, Function.comp_apply, pair, afterFrame_delimit, unframeBits_encode]
      using p.property.2
  obtain ⟨g, hg, he⟩ := checkValid hi hc
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hns := polyDecodable_list polyDecodable_nat
  have hI : PolyDecodable KRelevancyInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod (polyDecodable_list hp) hp))
      polyDecodable_nat)
  have hC : PolyDecodable Cert := polyDecodable_prod hns
    (polyDecodable_list (polyDecodable_prod hp hns))
  refine ⟨fun p => (bitDecode (α := KRelevancyInstance) p.1).isSome &&
    (bitDecode (α := Cert) p.2).isSome && g (bitEncode p), ?_, fun x w => ?_⟩
  · apply polyFromRaw (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (hI _ hx) (hC _ hw)) hg)
    rintro ⟨x, w⟩
    simp only [Function.comp_apply, pair, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  · dsimp only
    cases h₁ : bitDecode (α := KRelevancyInstance) x with
    | none => simp
    | some I =>
      cases h₂ : bitDecode (α := Cert) w with
      | none => simp
      | some c =>
        have h : g (bitEncode (x, w)) = true ↔ valid I c := he ⟨((x, w), I, c), h₁, h₂⟩
        simp [h]

/-- **K-RELEVANCY belongs to NP.** A certificate is the chosen set $S$ of at most $K$
constraints together with, for each constraint $(x, b)$ of $X$, nonnegative Farkas multipliers
$\lambda$ over $S$ with $\sum_k \lambda_k x_k = x$ and $\sum_k \lambda_k b_k \le b$, or a single
multiplier vector showing that $S$ has no rational solution. The multipliers can be taken basic,
so Cramer's rule bounds their size polynomially. -/
public theorem kRelevancy_mem_NP : kRelevancyDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨R, hR, he⟩ := verifier
  let X := (Polynomial.X : Polynomial ℕ)
  let W := (X + X + X + 7) ^ 2 * (X + 3)
  let p := 2 * (X * (2 * X + 1)) + 1 + X * (2 * (2 * (3 * W + 1) + 1 + X * (2 * W + 1)) + 1)
  have eval (n : ℕ) : p.eval n = budget n := by simp [p, W, X, budget, width]
  refine ⟨p, R, hR, fun x => ?_⟩
  cases hx : bitDecode (α := KRelevancyInstance) x with
  | none => simp [kRelevancyDec, hx, he]
  | some I =>
    simp only [kRelevancyDec, hx, decide_eq_true_eq, eval]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, hl, (he _ _).mpr ⟨I, c, hx, bitDecode_bitEncode c, hc⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨J, c, hj, -, hc⟩ := (he _ _).mp h
      cases Option.some.inj (hj.symm.trans hx)
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.KRelevancy
