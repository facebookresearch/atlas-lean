/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KRelevancyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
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

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private theorem entryBound {p : Pair} {N : ℕ} (h : (bitEncode p).length ≤ N) :
    |toInt p| ≤ 2 ^ (N + 1) := by
  rw [BinaryNatEncoding.bitEncode_pair_nat_length] at h
  have ha : (p.1 : ℤ) < 2 ^ (N + 1) := by
    exact_mod_cast Nat.size_le.mp (show p.1.size ≤ N + 1 by omega)
  have hb : (p.2 : ℤ) < 2 ^ (N + 1) := by
    exact_mod_cast Nat.size_le.mp (show p.2.size ≤ N + 1 by omega)
  rw [toInt, abs_le]
  omega

private theorem inputBounds {xs : List Row} {N : ℕ} (hxs : (bitEncode xs).length ≤ N)
    {t : Row} (ht : t ∈ xs) : t.1.length ≤ N ∧ smallRow (N + 1) t := by
  have h := (PolyRaw.length_encode_mem_le ht).trans hxs
  have hl := (PolyRaw.length_encode_fst_le t).trans h
  refine ⟨(PolyRaw.length_le_encode_list t.1).trans hl,
    entryBound ((PolyRaw.length_encode_snd_le t).trans h), fun j => ?_⟩
  rw [coeff, List.getD_eq_get]
  exact entryBound ((PolyRaw.length_encode_mem_le (List.get_mem _ j)).trans hl)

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
    rw [PolyRaw.length_encode_prod, BinaryNatEncoding.bitEncode_pair_nat_length]
    exact Nat.add_le_add (by omega)
      ((list_nat_encode_length_le _ _ ha).trans (Nat.mul_le_mul_right _ hn))
  have hu := PolyRaw.length_encode_list_le ws b he
  rw [PolyRaw.length_encode_prod]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (bounded_nat_list_encode_length_le s N hs hi)) _) (hu.trans (Nat.mul_le_mul_right _ hl))

private theorem complete {I : KRelevancyInstance} (ho : WellFormed I) (hf : KRelevancyFeasible I) :
    ∃ c : Cert, valid I c ∧ (bitEncode c).length ≤ budget (bitEncode I).length := by
  obtain ⟨S, hS, h⟩ := hf
  let s := S.toList.map Fin.val
  have hs : s.length ≤ I.2.2 := by simpa [s]
  have hi (i) (h : i ∈ s) : i < I.2.1.length := by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
    exact j.isLt
  have hx := (PolyRaw.length_encode_fst_le I.2).trans (PolyRaw.length_encode_snd_le I)
  have hl := (PolyRaw.length_le_encode_list I.2.1).trans hx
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
    (N := (bitEncode I).length) (m := I.1) (by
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

/-! ### Checking the decoded instance and certificate -/

-- Move negative terms across the equality so that both sums use natural numbers.
-- Only the right-hand sides of the inequalities need a slack term.
private def weightedEq (s : List ℕ) (w : Weights) (a : ℕ → Pair) (b : Pair) (slack : ℕ) : Bool :=
  decide ((s.mapIdx fun i k => (a k).1 * w.2.getD i 0).sum + slack + b.2 * w.1.1 =
    (s.mapIdx fun i k => (a k).2 * w.2.getD i 0).sum + b.1 * w.1.1)

private theorem weightedEq_iff (s : List ℕ) (w : Weights) (a : ℕ → Pair) (b : Pair) (slack : ℕ) :
    weightedEq s w a b slack = true ↔
      (∑ i : Fin s.length, toInt (a (s.get i)) * (w.2.getD i 0 : ℤ)) + slack =
        toInt b * w.1.1 := by
  rw [weightedEq, decide_eq_true_eq, ← Int.natCast_inj]
  simp only [List.mapIdx_eq_ofFn, List.sum_ofFn, Nat.cast_add, Nat.cast_sum, Nat.cast_mul,
    toInt, sub_mul, Finset.sum_sub_distrib]
  omega

private def checkWeights (xs : List Row) (s : List ℕ) (t : Row) (w : Weights) : Bool :=
  let row := fun k => xs.getD k ([], (0, 0))
  decide (0 < w.1.1 + w.1.2) && weightedEq s w (fun k => (row k).2) t.2 w.1.2 &&
    (List.range t.1.length).all fun j =>
      weightedEq s w (fun k => (row k).1.getD j (0, 0)) (t.1.getD j (0, 0)) 0

private theorem checkWeights_iff (xs : List Row) (s : List ℕ) (t : Row) (w : Weights) :
    checkWeights xs s t w = true ↔ verifies (selected xs s) t w := by
  simp only [checkWeights, Bool.and_eq_true, decide_eq_true_eq, weightedEq_iff, List.all_eq_true,
    List.mem_range, Nat.cast_zero, add_zero, and_assoc, verifies, selected, coeff, Fin.forall_iff]

-- Distinctness concerns the integers, not their possibly nonunique representations.
private def normalPair (p : Pair) : Pair := (p.1 - p.2, p.2 - p.1)

private theorem nodup_normalRows (xs : List Row) :
    (xs.map fun r => (r.1.map normalPair, normalPair r.2)).Nodup ↔
      (xs.map fun r => (r.1.map toInt, toInt r.2)).Nodup := by
  let f := fun z : ℤ => (z.toNat, (-z).toNat)
  have hf : Function.Injective f := Function.LeftInverse.injective
    (show Function.LeftInverse toInt f from Int.toNat_sub_toNat_neg)
  rw [← List.nodup_map_iff ((List.map_injective_iff.mpr hf).prodMap hf)]
  unfold normalPair
  simp only [List.map_map, Function.comp_def, Prod.map, f, toInt, neg_sub, Int.toNat_sub]

private def check (z : KRelevancyInstance × Cert) : Bool :=
  let I := z.1
  let c := z.2
  let xs := I.2.1
  let rows : List Row := xs.map fun r => (r.1.map normalPair, normalPair r.2)
  xs.all (fun r => decide (r.1.length = I.1)) && decide (rows.dedup = rows) &&
    decide (0 < I.2.2) && decide (I.2.2 ≤ xs.length) && decide (c.1.length ≤ I.2.2) &&
    c.1.all (fun k => decide (k < xs.length)) &&
    xs.all fun t => c.2.any fun w => checkWeights xs c.1 t w

private theorem check_iff (I : KRelevancyInstance) (c : Cert) :
    check (I, c) = true ↔ valid I c := by
  simp only [check, valid, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self,
    nodup_normalRows, List.all_eq_true, List.any_eq_true, checkWeights_iff,
    List.forall_mem_iff_get, List.exists_mem_iff_get, and_assoc]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check normalPair
  simp only [checkWeights, weightedEq, List.mapIdx_eq_zipIdx_map]
  fun_prop

/-- **K-RELEVANCY belongs to NP.** A certificate is the chosen set $S$ of at most $K$
constraints together with, for each constraint $(x, b)$ of $X$, nonnegative Farkas multipliers
$\lambda$ over $S$ with $\sum_k \lambda_k x_k = x$ and $\sum_k \lambda_k b_k \le b$, or a single
multiplier vector showing that $S$ has no rational solution. The multipliers can be taken basic,
so Cramer's rule bounds their size polynomially. -/
public theorem kRelevancy_mem_NP : kRelevancyDec ∈ Cslib.Complexity.NP := by
  let X := (Polynomial.X : Polynomial ℕ)
  let W := (X + X + X + 7) ^ 2 * (X + 3)
  let p := 2 * (X * (2 * X + 1)) + 1 + X * (2 * (2 * (3 * W + 1) + 1 + X * (2 * W + 1)) + 1)
  have eval (n : ℕ) : p.eval n = budget n := by simp [p, W, X, budget, width]
  have hp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hns := polyCanonical_list polyCanonical_nat
  have hI : PolyCanonical KRelevancyInstance := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod (polyCanonical_list hp) hp))
      polyCanonical_nat)
  have hC : PolyCanonical Cert := polyCanonical_prod hns
    (polyCanonical_list (polyCanonical_prod hp hns))
  have hp' := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hns' := polyDecodable_list polyDecodable_nat
  have hI' : PolyDecodable KRelevancyInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod (polyDecodable_list hp') hp'))
      polyDecodable_nat)
  have hC' : PolyDecodable Cert := polyDecodable_prod hns'
    (polyDecodable_list (polyDecodable_prod hp' hns'))
  refine mem_NP_of_polyRaw (P := fun I => WellFormed I ∧ KRelevancyFeasible I)
    hI hI' hC hC' ?_ polyCheck (fun I c h => sound ((check_iff I c).mp h)) p ?_
  · intro x
    cases hx : bitDecode (α := KRelevancyInstance) x <;> simp [kRelevancyDec, hx]
  · rintro I ⟨hw, hf⟩
    obtain ⟨c, hc, hl⟩ := complete hw hf
    exact ⟨c, (check_iff I c).mpr hc, by rwa [eval]⟩

end MetaMathlibExt.Complexity.NPComplete.KRelevancy
