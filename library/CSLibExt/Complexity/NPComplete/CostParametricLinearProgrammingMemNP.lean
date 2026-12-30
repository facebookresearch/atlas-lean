/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CostParametricLinearProgrammingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import MathlibExt.Analysis.Convex.RationalLinearFeasibility
import MathlibExt.Analysis.Convex.RationalLPOptimality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost-parametric linear programming belongs to NP

The certificate fields are a positive denominator, a list of primal numerators, sign
flags, cost magnitudes and dual multipliers. All five fields use the instance encoding
of natural numbers and lists.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CostParametricLinearProgramming

open IntegerProgramming (toInt)
open MathlibExt.Analysis.Convex LPBasic RationalLPCertificate
open scoped Matrix

private abbrev Inst := CostParametricLinearProgrammingInstance
private abbrev Row (i : Inst) := Fin i.2.1.length
private abbrev Col (i : Inst) := Fin i.1

private def coeff (i : Inst) (r : Row i) (j : Col i) : ℤ :=
  toInt ((i.2.1.get r).1.getD j (0, 0))

private def rhs (i : Inst) (r : Row i) : ℤ := toInt (i.2.1.get r).2

private def cost (i : Inst) (c : Col i → ℚ) (j : Col i) : ℚ :=
  if j.val ∈ i.2.2.1 then c j else 0

private def val (i : Inst) (z : Row i → ℚ) := ∑ r, (rhs i r : ℚ) * z r

private def Dual (i : Inst) (c : Col i → ℚ) (z : Row i → ℚ) : Prop :=
  0 ≤ z ∧ ∀ j, ∑ r, (coeff i r j : ℚ) * z r ≤ cost i c j

private theorem primal_iff {i : Inst} {x : Col i → ℚ} :
    x ∈ feasibleSet i ↔ 0 ≤ x ∧ ∀ r : Row i, (rhs i r : ℚ) ≤ ∑ j, (coeff i r j : ℚ) * x j := by
  refine and_congr_right fun _ => ⟨fun h r => h _ (List.get_mem _ r), ?_⟩
  intro h a ha
  obtain ⟨r, rfl⟩ := List.mem_iff_get.mp ha
  exact h r

private theorem obj_eq (i : Inst) (c x : Col i → ℚ) :
    ∑ j ∈ coords i, c j * x j = ∑ j, cost i c j * x j := by
  simp [coords, cost, Finset.sum_filter, ite_mul]

private theorem min_eq (i : Inst) (c : Col i → ℚ) :
    ∑ j ∈ coords i, min 0 (c j) = ∑ j, min 0 (cost i c j) := by
  rw [coords, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by unfold cost; split <;> simp_all only [min_self]

private theorem weak {i : Inst} {c x : Col i → ℚ} {z : Row i → ℚ}
    (hx : x ∈ feasibleSet i) (hz : Dual i c z) : val i z ≤ ∑ j ∈ coords i, c j * x j := by
  obtain ⟨hx, hp⟩ := primal_iff.mp hx
  rw [obj_eq]
  calc
    _ ≤ ∑ r, (∑ j, (coeff i r j : ℚ) * x j) * z r :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hp r) (hz.1 r)
    _ = ∑ j, (∑ r, (coeff i r j : ℚ) * z r) * x j := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => mul_right_comm ..
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hz.2 j) (hx j)

private theorem optimal_pair {i : Inst} (c : Col i → ℚ) {x : Col i → ℚ}
    (hx : x ∈ feasibleSet i) (L : ℚ)
    (hl : ∀ y ∈ feasibleSet i, L ≤ ∑ j ∈ coords i, c j * y j) :
    ∃ y ∈ feasibleSet i, ∃ z, Dual i c z ∧ ∑ j ∈ coords i, c j * y j = val i z := by
  let A : Matrix (Row i) (Col i) ℚ := Matrix.of fun r j => -(coeff i r j : ℚ)
  let b : Row i → ℚ := fun r => -(rhs i r : ℚ)
  let w : Col i → ℚ := fun j => -cost i c j
  have feas (y : Col i → ℚ) : y ∈ feasibleSet i ↔ 0 ≤ y ∧ A *ᵥ y ≤ b := by
    rw [primal_iff]
    simp only [A, b, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.le_def, neg_mul,
      Finset.sum_neg_distrib, neg_le_neg_iff]
  obtain ⟨hx0, hAx⟩ := (feas x).mp hx
  have hf : ∃ y : Col i → ℝ, 0 ≤ y ∧ (A.map (↑)) *ᵥ y ≤ fun r => (b r : ℝ) := by
    refine ⟨fun j => (x j : ℝ), fun j => Rat.cast_nonneg.mpr (hx0 j), fun r => ?_⟩
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul] using
      (Rat.cast_le (K := ℝ)).mpr (hAx r)
  have hb : ∃ B : ℝ, ∀ y : Col i → ℝ, 0 ≤ y →
      (A.map (↑)) *ᵥ y ≤ (fun r => (b r : ℝ)) → (fun j => (w j : ℝ)) ⬝ᵥ y ≤ B := by
    refine ⟨((1 - L : ℚ) : ℝ), fun y hy hp => ?_⟩
    by_contra! h
    let D : Matrix (Option (Row i)) (Col i) ℚ := Matrix.of fun r =>
      r.elim (fun j => -w j) (fun r => A r)
    let d : Option (Row i) → ℚ := fun r => r.elim (-(1 - L)) b
    have he : (D.map (↑)) *ᵥ y ≤ fun r => (d r : ℝ) := by
      rintro (_ | r)
      · simpa [D, d, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, add_comm] using h.le
      · exact hp r
    obtain ⟨v, hv, hDv⟩ := exists_rat_nonneg_mulVec_le D d hy he
    have hle := hl v ((feas v).mpr ⟨hv, fun r => hDv (some r)⟩)
    have hge := hDv none
    rw [obj_eq] at hle
    simp [D, d, w, Matrix.mulVec, dotProduct] at hge
    linarith
  obtain ⟨y, z, h⟩ := exists_checksLPGap_zero A b w hf hb
  obtain ⟨hy, hp, hz, hd, h₁, h₂⟩ := (checksLPGap_eq_true_iff ..).mp h
  refine ⟨y, (feas y).mpr ⟨hy, hp⟩, z, ⟨hz, ?_⟩, ?_⟩
  · simpa only [w, A, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] using hd
  · rw [obj_eq]
    simpa only [w, b, dotProduct, neg_mul, Finset.sum_neg_distrib, neg_inj, val] using
      (sub_eq_zero.mp (le_antisymm h₂ h₁)).symm

private theorem feasible_iff {i : Inst} (hw : WellFormed i) :
    CostParametricLinearProgrammingFeasible i ↔
      (feasibleSet i).Nonempty ∧ ∃ c z, Dual i c z ∧ threshold i c < val i z := by
  constructor
  · rintro ⟨c, -, μ, ⟨⟨x, hx, he⟩, hl⟩, ht⟩
    obtain ⟨y, hy, z, hz, h⟩ := optimal_pair c hx μ (fun y hy => hl ⟨y, hy, rfl⟩)
    exact ⟨⟨x, hx⟩, c, z, hz, ht.trans_le (h ▸ hl ⟨y, hy, rfl⟩)⟩
  · rintro ⟨⟨x, hx⟩, c, z, hz, ht⟩
    obtain ⟨y, hy, v, hv, he⟩ := optimal_pair c hx (val i z) (fun _ h => weak h hz)
    let S := ∑ j, c j * c j
    have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hq : 0 < qVal i := div_pos (by exact_mod_cast hw.2.2.2.1) (by exact_mod_cast hw.2.2.2.2)
    let a := qVal i / (S + 1)
    have ha : 0 < a := div_pos hq (by positivity)
    refine ⟨fun j => a * c j, ?_, a * (∑ j ∈ coords i, c j * y j), ⟨⟨y, hy, ?_⟩, ?_⟩, ?_⟩
    · have hn : a ^ 2 * S ≤ qVal i ^ 2 := by
        unfold a
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      simpa only [S, Finset.mul_sum, sq, mul_mul_mul_comm a a] using hn
    · simp only [mul_assoc, Finset.mul_sum]
    · rintro _ ⟨u, hu, rfl⟩
      rw [he]
      simpa only [mul_assoc, Finset.mul_sum] using mul_le_mul_of_nonneg_left (weak hu hv) ha.le
    · have hmax (s : Finset (Col i)) : s.fold max 0 (fun j => |a * c j|) =
          a * s.fold max 0 (fun j => |c j|) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s h ih =>
          rw [Finset.fold_insert h, Finset.fold_insert h, ih, abs_mul, abs_of_pos ha,
            mul_max_of_nonneg _ _ ha.le]
      have hmin (j : Col i) : min 0 (a * c j) = a * min 0 (c j) := by
        rw [mul_min_of_nonneg _ _ ha.le, mul_zero]
      have ht' := mul_lt_mul_of_pos_left (ht.trans_le (weak hy hz)) ha
      simpa only [threshold, hmax, hmin, ← Finset.mul_sum, mul_add, mul_div_assoc] using ht'

/-! ### Small nonnegative solutions, in a common scale -/

private def budget (N : ℕ) := (8 * N + 4) ^ 2 * (2 * N + 1) + 1

private theorem clearDen {ι : Type} [Fintype ι] {N : ℕ} (hn : Fintype.card ι ≤ 2 * N)
    (q : ι → ℚ) (hq : 0 ≤ q) (hs : ∀ j, (q j).num.natAbs.size ≤ (8 * N + 4) ^ 2 ∧
      (q j).den.size ≤ (8 * N + 4) ^ 2) :
    ∃ d : ℕ, ∃ y : ι → ℕ, 0 < d ∧ d.size ≤ budget N ∧
      (∀ j, (y j).size ≤ budget N) ∧ ∀ j, (y j : ℚ) = q j * d := by
  let B := (8 * N + 4) ^ 2
  let d := ∏ j, (q j).den
  have hd : 0 < d := Finset.prod_pos fun j _ => (q j).den_pos
  have hbound : d ≤ 2 ^ (B * (2 * N)) := calc
    d ≤ ∏ _j : ι, 2 ^ B := Finset.prod_le_prod fun j _ => (Nat.size_le.mp (hs j).2).le
    _ = 2 ^ (B * Fintype.card ι) := by rw [Finset.prod_const, Finset.card_univ, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hn)
  have hb : 2 ^ B * d < 2 ^ budget N := by
    rw [budget, Nat.mul_add, Nat.mul_one, pow_succ, pow_add, mul_comm (2 ^ (B * (2 * N)))]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hbound) (by
      change 2 ^ B * 2 ^ (B * (2 * N)) < 2 ^ B * 2 ^ (B * (2 * N)) * 2
      have : 0 < 2 ^ B * 2 ^ (B * (2 * N)) := by positivity
      omega)
  refine ⟨d, fun j => (q j).num.natAbs * (d / (q j).den), hd, Nat.size_le.mpr
    (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hb), fun j => ?_, fun j => ?_⟩
  · exact Nat.size_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.size_le.mp (hs j).1).le
      (Nat.div_le_self _ _)) hb)
  · have hdvd : (q j).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have he : ((q j).num : ℚ) = q j * (q j).den := by
      exact (div_eq_iff (by exact_mod_cast (q j).den_ne_zero : ((q j).den : ℚ) ≠ 0)).mp
        (Rat.num_div_den _)
    have hp : 0 ≤ (q j).num := by
      have : (0 : ℚ) ≤ (q j).num := he.symm ▸ mul_nonneg (hq j) (Nat.cast_nonneg _)
      exact_mod_cast this
    have ha : ((q j).num.natAbs : ℚ) = (q j).num := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp]
    rw [Nat.cast_mul, ha, he, mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]

private theorem small {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ}
    (hn : Fintype.card ι ≤ 2 * N) (hm : Fintype.card κ ≤ 2 * N)
    (A : Matrix κ ι ℤ) (b : κ → ℤ) (hA : ∀ r j, |A r j| ≤ 2 ^ (N + 2))
    (hb : ∀ r, |b r| ≤ 2 ^ (N + 2)) {x : ι → ℚ} (hx : 0 ≤ x)
    (hp : ∀ r, (b r : ℚ) ≤ ∑ j, (A r j : ℚ) * x j) :
    ∃ d : ℕ, ∃ y : ι → ℕ, 0 < d ∧ d.size ≤ budget N ∧ (∀ j, (y j).size ≤ budget N) ∧
      ∀ r, b r * (d : ℤ) ≤ ∑ j, A r j * (y j : ℤ) := by
  classical
  let D : Matrix κ (ι ⊕ κ) ℤ := Matrix.of fun r =>
    Sum.elim (A r) (fun k => if k = r then -1 else 0)
  let s : κ → ℚ := fun r => (∑ j, (A r j : ℚ) * x j) - b r
  let v := Sum.elim x s
  have hD : ∀ r j, |D r j| ≤ 2 ^ (N + 2) := by
    rintro r (j | k)
    · exact hA r j
    · have h : (1 : ℤ) ≤ 2 ^ (N + 2) := one_le_pow₀ (by decide)
      by_cases e : k = r <;> simp [D, e]
      omega
  have h0 : 0 ≤ fun j => (v j : ℝ) := by
    have hv : 0 ≤ v := by
      rintro (j | k)
      · exact hx j
      · exact sub_nonneg.mpr (hp k)
    intro j
    exact Rat.cast_nonneg.mpr (hv j)
  have he : (D.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j => (v j : ℝ)) = fun r => (b r : ℝ) := by
    funext r
    simp [Matrix.mulVec, dotProduct, D, v, Fintype.sum_sum_type, ite_mul, s]
  obtain ⟨q, hq, heq, hs⟩ := exists_rat_nonneg_mulVec_eq_size_le D b (N + 2) hD hb h0 he
  have hsize : (Fintype.card (ι ⊕ κ) + Fintype.card κ + (N + 2) + 2) ^ 2 ≤
      (8 * N + 4) ^ 2 := Nat.pow_le_pow_left (by rw [Fintype.card_sum]; omega) _
  obtain ⟨d, y, hd, hd', hy, hy'⟩ := clearDen hn (fun j => q (.inl j)) (fun j => hq (.inl j))
    (fun j => ⟨(hs (.inl j)).1.trans hsize, (hs (.inl j)).2.trans hsize⟩)
  refine ⟨d, y, hd, hd', hy, fun r => ?_⟩
  have er : (∑ j, (A r j : ℚ) * q (.inl j)) + -q (.inr r) = (b r : ℚ) := by
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, D, ite_mul] using congrFun heq r
  have h : (b r : ℚ) ≤ ∑ j, (A r j : ℚ) * q (.inl j) := by
    have hn' : 0 ≤ q (.inr r) := hq _
    linarith
  have ht : (b r : ℚ) * d ≤ ∑ j, (A r j : ℚ) * y j := by
    simp only [hy', ← mul_assoc, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  exact_mod_cast ht

/-! ### Linear inequalities for a chosen sign pattern -/

-- Only coordinates in J contribute. A nonzero flag selects the negative sign.
private def signAt (i : Inst) (f : Col i → ℕ) (j : Col i) : ℤ :=
  if j.val ∈ i.2.2.1 then (if f j = 0 then 1 else -1) else 0

private def system (i : Inst) (e : Col i → ℤ) :
    Matrix (Col i ⊕ Col i) (Row i ⊕ Col i) ℤ :=
  Matrix.of (Sum.elim
    (fun j => Sum.elim (fun r => -coeff i r j) (fun k => if k = j then e j else 0))
    (fun j => Sum.elim (fun r => 2 * rhs i r)
      (fun k => -2 * min 0 (e k) - if k = j then 1 else 0)))

private def target (i : Inst) : Col i ⊕ Col i → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)

private theorem system_iff (i : Inst) (e : Col i → ℤ) (z : Row i → ℚ) (t : Col i → ℚ)
    (d : ℚ) :
    (∀ r, (target i r : ℚ) * d ≤ ∑ k, (system i e r k : ℚ) * Sum.elim z t k) ↔
    (∀ j, ∑ r, (coeff i r j : ℚ) * z r ≤ (e j : ℚ) * t j) ∧
    ∀ j, t j + 2 * (∑ k, (min 0 (e k) : ℤ) * t k) + d ≤ 2 * val i z := by
  simp only [Sum.forall, target, Sum.elim_inl, Sum.elim_inr, system, Matrix.of_apply,
    Fintype.sum_sum_type, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_zero,
    Int.cast_one, Int.cast_sub, Int.cast_ite, ite_mul, zero_mul, one_mul, neg_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_neg_distrib, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, val]
  exact and_congr (forall_congr' fun _ => by constructor <;> intro <;> linarith)
    (forall_congr' fun _ => by constructor <;> intro <;> linarith)

private theorem unitMargin {i : Inst} {c : Col i → ℚ} {z : Row i → ℚ} (hz : Dual i c z)
    (ht : threshold i c < val i z) :
    ∃ f : Col i → ℕ, (∀ j, f j ≤ 1) ∧ ∃ v : Row i ⊕ Col i → ℚ, 0 ≤ v ∧
      ∀ r, (target i r : ℚ) ≤ ∑ k, (system i (signAt i f) r k : ℚ) * v k := by
  let M := (coords i).fold max 0 fun j => |c j|
  let S := ∑ j, min 0 (cost i c j)
  have hm : 0 ≤ M ∧ ∀ j ∈ coords i, |c j| ≤ M := by
    rw [← Finset.fold_max_le]
  have hgap : 0 < 2 * val i z - M - 2 * S := by
    rw [threshold, min_eq] at ht
    change M / 2 + S < val i z at ht
    linarith
  let a := (2 * val i z - M - 2 * S)⁻¹
  have ha : 0 < a := inv_pos.mpr hgap
  let f : Col i → ℕ := fun j => if c j < 0 then 1 else 0
  let t : Col i → ℚ := fun j => |cost i c j|
  have htM (j : Col i) : t j ≤ M := by
    by_cases h : j.val ∈ i.2.2.1
    · simpa [t, cost, h] using hm.2 j (by simp [coords, h])
    · simpa [t, cost, h] using hm.1
  have hsign (j : Col i) : (signAt i f j : ℚ) * t j = cost i c j ∧
      ((min 0 (signAt i f j) : ℤ) : ℚ) * t j = min 0 (cost i c j) := by
    by_cases h : j.val ∈ i.2.2.1
    · rcases lt_or_ge (c j) 0 with h' | h'
      · norm_num [signAt, cost, f, t, h, h', abs_of_neg h', min_eq_right h'.le]
      · norm_num [signAt, cost, f, t, h, not_lt.mpr h', abs_of_nonneg h', min_eq_left h']
    · simp [signAt, cost, t, h]
  refine ⟨f, fun j => by unfold f; split <;> decide, Sum.elim (fun r => z r * a)
    (fun j => t j * a), ?_, ?_⟩
  · rintro (r | j)
    · exact mul_nonneg (hz.1 r) ha.le
    · exact mul_nonneg (abs_nonneg _) ha.le
  · suffices ∀ r, (target i r : ℚ) * 1 ≤
        ∑ k, (system i (signAt i f) r k : ℚ) * Sum.elim (fun r => z r * a) (fun j => t j * a) k by
      simpa only [mul_one] using this
    rw [system_iff]
    constructor
    · intro j
      simp only [← mul_assoc, ← Finset.sum_mul, (hsign j).1]
      exact mul_le_mul_of_nonneg_right (hz.2 j) ha.le
    · intro j
      have hs : (∑ k, ((min 0 (signAt i f k) : ℤ) : ℚ) * t k) = S :=
        Finset.sum_congr rfl fun k _ => (hsign k).2
      have he : (2 * val i z - M - 2 * S) * a = 1 := mul_inv_cancel₀ hgap.ne'
      simp only [val, ← mul_assoc, ← Finset.sum_mul, hs] at he ⊢
      linarith [mul_le_mul_of_nonneg_right (htM j) ha.le]

private theorem of_margin {i : Inst} (hw : WellFormed i) (f : Col i → ℕ)
    (z : Row i → ℚ) (t : Col i → ℚ) (hz : 0 ≤ z) (ht : 0 ≤ t) {d : ℚ} (hd : 0 < d)
    (h : ∀ r, (target i r : ℚ) * d ≤ ∑ k, (system i (signAt i f) r k : ℚ) * Sum.elim z t k) :
    ∃ c v, Dual i c v ∧ threshold i c < val i v := by
  obtain ⟨hp, hg⟩ := (system_iff ..).mp h
  let c : Col i → ℚ := fun j => signAt i f j * t j
  have hc (j : Col i) : cost i c j = c j := by
    by_cases h : j.val ∈ i.2.2.1 <;> simp [cost, h, c, signAt]
  refine ⟨c, z, ⟨hz, fun j => (hc j).symm ▸ hp j⟩, ?_⟩
  have hs : ∑ j ∈ coords i, min 0 (c j) =
      ∑ j, ((min 0 (signAt i f j) : ℤ) : ℚ) * t j := by
    rw [min_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc, Int.cast_min, Int.cast_zero, min_mul_of_nonneg _ _ (ht j), zero_mul]
  have hlt (j : Col i) : |c j| < 2 * val i z - 2 * (∑ k ∈ coords i, min 0 (c k)) := by
    have hj : |c j| ≤ t j := by
      unfold c
      rw [abs_mul, abs_of_nonneg (ht j)]
      unfold signAt
      split_ifs
      · simp
      · simp
      · simpa only [Int.cast_zero, abs_zero, zero_mul] using (show (0 : ℚ) ≤ t j from ht j)
    rw [hs]
    linarith [hg j]
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hw.2.1
  let j : Col i := ⟨k, hw.2.2.1 k hk⟩
  have hm : (coords i).fold max 0 (fun k => |c k|) <
      2 * val i z - 2 * (∑ k ∈ coords i, min 0 (c k)) := by
    rw [Finset.fold_max_lt]
    exact ⟨(abs_nonneg _).trans_lt (hlt j), fun k _ => hlt k⟩
  unfold threshold
  linarith

/-! ### Certificates -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

private abbrev Bits := List Bool
private abbrev Cert := ℕ × List ℕ × List ℕ × List ℕ × List ℕ

private def entry {n : ℕ} (l : List ℕ) (j : Fin n) := l.getD j 0

private def checkDual (i : Inst) (f t : Col i → ℕ) (z : Row i → ℕ) : Prop :=
  (∀ j, ∑ r, coeff i r j * (z r : ℤ) ≤ signAt i f j * (t j : ℤ)) ∧
  ∀ j, (t j : ℤ) + 2 * (∑ k, min 0 (signAt i f k) * (t k : ℤ)) + 1 ≤
    2 * ∑ r, rhs i r * (z r : ℤ)

private theorem checkDual_iff (i : Inst) (f t : Col i → ℕ) (z : Row i → ℕ) :
    checkDual i f t z ↔ ∀ r, target i r ≤
      ∑ k, system i (signAt i f) r k * (↑(Sum.elim z t k) : ℤ) := by
  have h := system_iff i (signAt i f) (fun r => z r) (fun j => t j) 1
  have e : (Sum.elim (fun r => (z r : ℚ)) (fun j => (t j : ℚ))) =
      fun k => (↑(Sum.elim z t k) : ℚ) := by funext k; cases k <;> rfl
  rw [e] at h
  simp only [mul_one, val] at h
  simp only [checkDual, ← Int.cast_le (R := ℚ), Int.cast_sum, Int.cast_mul, Int.cast_ofNat,
    Int.cast_add, Int.cast_natCast, Int.cast_one]
  exact h.symm

private def Valid (i : Inst) (w : Cert) : Prop :=
  w.2.1.length = i.1 ∧ WellFormed i ∧ 0 < w.1 ∧
    (∀ r : Row i, rhs i r * (w.1 : ℤ) ≤ ∑ j, coeff i r j * (entry w.2.1 j : ℤ)) ∧
    checkDual i (entry w.2.2.1) (entry w.2.2.2.1) (entry w.2.2.2.2)

private theorem sound {i : Inst} {w : Cert} (h : Valid i w) :
    WellFormed i ∧ CostParametricLinearProgrammingFeasible i := by
  obtain ⟨-, hw, hd, hp, hc⟩ := h
  refine ⟨hw, (feasible_iff hw).mpr ⟨⟨fun j => (entry w.2.1 j : ℚ) / w.1,
    primal_iff.mpr ⟨fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩⟩, ?_⟩⟩
  · intro r
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [le_div_iff₀ (by exact_mod_cast hd : (0 : ℚ) < w.1)]
    exact_mod_cast hp r
  · refine of_margin hw (entry w.2.2.1) (fun r => entry w.2.2.2.2 r)
      (fun j => entry w.2.2.2.1 j) (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
      zero_lt_one ((system_iff ..).mpr ?_)
    simp only [checkDual, ← Int.cast_le (R := ℚ), Int.cast_sum, Int.cast_mul, Int.cast_ofNat,
      Int.cast_add, Int.cast_natCast, Int.cast_one] at hc
    exact hc

private theorem rows_ne {i : Inst} {c : Col i → ℚ} {z : Row i → ℚ} (hz : Dual i c z)
    (ht : threshold i c < val i z) : i.2.1 ≠ [] := by
  intro h
  have : IsEmpty (Row i) := ⟨fun r => by have := r.isLt; simp [h] at this⟩
  have hc (j : Col i) : 0 ≤ cost i c j := by simpa using hz.2 j
  have hm : 0 ≤ (coords i).fold max 0 (fun j => |c j|) := by
    rw [Finset.le_fold_max]
    exact .inl le_rfl
  rw [threshold, min_eq] at ht
  simp only [min_eq_left (hc _), Finset.sum_const_zero, add_zero, val,
    Finset.sum_of_isEmpty] at ht
  linarith

private theorem memberWord {α : Type} [BitstringEncoding α] {s : Bits} {xs : List α}
    (h : bitDecode s = some xs) {a : α} (ha : a ∈ xs) :
    ∃ b : Bits, bitDecode b = some a ∧ b.length ≤ s.length := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have he := blocks_decode_sound hb
  clear h hb
  subst s
  induction bs generalizing xs with
  | nil => simp at hm; subst xs; simp at ha
  | cons b bs ih =>
    rw [List.mapM_cons] at hm
    obtain ⟨u, hu, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨us, hus, he⟩ := Option.bind_eq_some_iff.mp hm
    change some (u :: us) = some xs at he
    cases Option.some.inj he
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | h
    · exact ⟨b, hu, by omega⟩
    · obtain ⟨v, hv, hl⟩ := ih h hus
      exact ⟨v, hv, by omega⟩

private theorem intBound {s : Bits} {a : ℕ × ℕ} (h : bitDecode s = some a) {N : ℕ}
    (hs : s.length ≤ N) : |toInt a| ≤ 2 ^ (N + 1) := by
  have bound (b : Bits) (n : ℕ) (e : bitDecode b = some n) (hl : b.length ≤ N) :
      (n : ℤ) ≤ 2 ^ (N + 1) := by
    have hu := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj e] at hu
    exact_mod_cast (Nat.size_le.mp (hu.trans (Nat.succ_le_succ hl))).le
  have := length_frames s
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  have h₃ := bound _ _ h₁ (by omega)
  have h₄ := bound _ _ h₂ (by omega)
  rw [abs_le, toInt]
  omega

private theorem inputBounds {s : Bits} {i : Inst} (h : bitDecode s = some i)
    (hw : WellFormed i) (hne : i.2.1 ≠ []) :
    i.1 ≤ s.length ∧ i.2.1.length ≤ s.length ∧
    (∀ r j, |coeff i r j| ≤ 2 ^ (s.length + 1)) ∧ ∀ r, |rhs i r| ≤ 2 ^ (s.length + 1) := by
  have hx := (decode_pair_fields (decode_pair_fields h).2).1
  have hlen := length_frames (afterFrame s)
  have hl := length_afterFrame_le s
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨b, hb, hb'⟩ := memberWord hx ha
  have h₁ := decoded_fst_list_length_le hb
  rw [hw.1 a ha] at h₁
  refine ⟨by omega, decoded_middle_list_length_le h, ?_, ?_⟩
  · intro r j
    obtain ⟨v, hv, hv'⟩ := memberWord hx (List.get_mem _ r)
    have hlt : j.val < (i.2.1.get r).1.length := by rw [hw.1 _ (List.get_mem _ r)]; exact j.isLt
    unfold coeff
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    obtain ⟨u, hu, hu'⟩ := memberWord (decode_pair_fields hv).1 (List.getElem_mem hlt)
    have := length_frames v
    exact intBound hu (by omega)
  · intro r
    obtain ⟨v, hv, hv'⟩ := memberWord hx (List.get_mem _ r)
    have := length_frames v
    exact intBound (decode_pair_fields hv).2 (by omega)

private theorem systemBound {i : Inst} {N : ℕ}
    (ha : ∀ r j, |coeff i r j| ≤ 2 ^ (N + 1)) (hb : ∀ r, |rhs i r| ≤ 2 ^ (N + 1))
    (f : Col i → ℕ) : ∀ r k, |system i (signAt i f) r k| ≤ 2 ^ (N + 2) := by
  have h : (1 : ℤ) ≤ 2 ^ (N + 1) := one_le_pow₀ (by decide)
  rintro (j | j) (r | k)
  · simp only [system, Matrix.of_apply, Sum.elim_inl, abs_neg, pow_succ _ (N+1)]
    have := ha r j
    omega
  · simp only [system, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, signAt, pow_succ _ (N+1)]
    rw [abs_le]
    split_ifs <;> omega
  · simp only [system, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, abs_mul, pow_succ _ (N+1)]
    rw [abs_of_pos (by decide : (0 : ℤ) < 2)]
    have := hb r
    omega
  · simp only [system, Matrix.of_apply, Sum.elim_inr, signAt, pow_succ _ (N+1)]
    rw [abs_le]
    split_ifs <;> omega

private theorem entries {n : ℕ} (v : Fin n → ℕ) : entry (List.ofFn v) = v := by
  funext j
  simp [entry, List.getD_eq_getElem?_getD, j.isLt]

private theorem listBound {n N : ℕ} (hn : n ≤ N) (v : Fin n → ℕ)
    (h : ∀ j, (v j).size ≤ budget N) :
    (bitEncode (List.ofFn v)).length ≤ N * (2 * budget N + 1) := by
  refine (list_nat_encode_length_le _ (budget N) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hn))
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  exact h j

private theorem complete {s : Bits} {i : Inst} (hs : bitDecode s = some i)
    (hw : WellFormed i) (hf : CostParametricLinearProgrammingFeasible i) :
    ∃ w : Cert, Valid i w ∧ (bitEncode w).length ≤
      2 * budget s.length + 7 * (s.length * (2 * budget s.length + 1)) + 4 := by
  obtain ⟨⟨x, hx⟩, c, z, hz, ht⟩ := (feasible_iff hw).mp hf
  obtain ⟨hn, hm, ha, hb⟩ := inputBounds hs hw (rows_ne hz ht)
  obtain ⟨hx, hp⟩ := primal_iff.mp hx
  have hpow : (2 : ℤ) ^ (s.length + 1) ≤ 2 ^ (s.length + 2) :=
    pow_le_pow_right₀ (by decide) (by omega)
  obtain ⟨d, y, hd, hd', hy, hy'⟩ := small (N := s.length) (ι := Col i) (κ := Row i)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (Matrix.of (coeff i)) (rhs i) (fun r j => (ha r j).trans hpow)
    (fun r => (hb r).trans hpow) hx hp
  obtain ⟨f, hf, u, hu, hu'⟩ := unitMargin hz ht
  have htgt : ∀ r, |target i r| ≤ 2 ^ (s.length + 2) := by
    have h : (1 : ℤ) ≤ 2 ^ (s.length + 2) := one_le_pow₀ (by decide)
    rintro (j | j) <;> simp [target]
    omega
  obtain ⟨a, v, ha', -, hv, hv'⟩ := small (N := s.length)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (system i (signAt i f)) (target i) (systemBound ha hb f) htgt hu hu'
  let t := fun j => v (.inr j)
  let l := fun r => v (.inl r)
  refine ⟨(d, List.ofFn y, List.ofFn f, List.ofFn t, List.ofFn l), ?_, ?_⟩
  · simp only [Valid, List.length_ofFn, entries]
    refine ⟨trivial, hw, hd, hy', (checkDual_iff ..).mpr (fun r => ?_)⟩
    have he : Sum.elim l t = v := by funext k; cases k <;> rfl
    rw [he]
    apply le_trans _ (hv' r)
    cases r <;> simp [target]
    omega
  · have hyb := listBound hn y hy
    have hfb := listBound hn f (fun j => by
      have h : (f j).size ≤ 1 := Nat.size_le.mpr (by have := hf j; omega)
      exact h.trans (Nat.le_add_left ..))
    have htb := listBound hn t (fun j => hv (.inr j))
    have hlb := listBound hm l (fun r => hv (.inl r))
    change (delimit (encodeNat d) ++ (delimit (bitEncode (List.ofFn y)) ++
      (delimit (bitEncode (List.ofFn f)) ++ (delimit (bitEncode (List.ofFn t)) ++
        bitEncode (List.ofFn l))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    omega

/-! ### Polynomial-time calculations on decoded data

Here `D` indexes successful decodings, and `w` gives the corresponding machine inputs.
The payloads need not be canonical. `Reads`, `Tests` and `Unary` require polynomial time
on all bit strings, including those outside the range of `w`. `indexed` prepends a
framed unary index to the input.
-/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private def Reads {D α : Type} [BitstringEncoding α] (w : D → Bits) (a : D → α) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ u, bitDecode (g (w u)) = some (a u)

private def Tests {D : Type} (w : D → Bits) (p : D → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ u, g (w u) = true ↔ p u

private def Unary {D : Type} (w : D → Bits) (n : D → ℕ) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ u, (g (w u)).length = n u

private def indexed {D : Type} (w : D → Bits) (n : D → ℕ) (u : Σ x, Fin (n x)) : Bits :=
  delimit (List.replicate u.2.val false) ++ w u.1

section Calculations

variable {D α β : Type} [BitstringEncoding α] [BitstringEncoding β]
  {w : D → Bits} {n m : D → ℕ} {p q : D → Prop}

private theorem Reads.fst {a : D → α × β} (h : Reads w a) : Reads w fun u => (a u).1 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun u => (decode_pair_fields (he u)).1⟩

private theorem Reads.snd {a : D → α × β} (h : Reads w a) : Reads w fun u => (a u).2 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun u => (decode_pair_fields (he u)).2⟩

private theorem Reads.lift {a : D → α} (h : Reads w a) (n : D → ℕ) :
    Reads (indexed w n) fun u => a u.1 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, polyAfterFrame.comp hg, fun u => by simp [indexed, he]⟩

private theorem Reads.const (a : α) : Reads w fun _ => a :=
  ⟨_, polyConst (bitEncode a), fun _ => bitDecode_bitEncode _⟩

private theorem Reads.nat (h : Reads w n) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ u, decodeNat (g (w u)) = n u := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hg, fun u => Option.some.inj (he u)⟩

private theorem Reads.add (h : Reads w n) (k : Reads w m) : Reads w fun u => n u + m u := by
  obtain ⟨g, hg, he⟩ := h.nat
  obtain ⟨f, hf, ha⟩ := k.nat
  exact ⟨_, polyEncodeAdd hg hf, fun u => congrArg some (by rw [decode_encodeNat, he, ha])⟩

private theorem Reads.mul (h : Reads w n) (k : Reads w m) : Reads w fun u => n u * m u := by
  obtain ⟨g, hg, he⟩ := h.nat
  obtain ⟨f, hf, ha⟩ := k.nat
  exact ⟨_, polyEncodeMul hg hf, fun u => congrArg some (by rw [decode_encodeNat, he, ha])⟩

private theorem Reads.eq (h : Reads w n) (k : Reads w m) : Tests w fun u => n u = m u := by
  obtain ⟨g, hg, he⟩ := h.nat
  obtain ⟨f, hf, ha⟩ := k.nat
  exact ⟨_, polyNatEq hg hf, fun u => by simp [he, ha]⟩

private theorem Reads.lt (h : Reads w n) (k : Reads w m) : Tests w fun u => n u < m u := by
  obtain ⟨g, hg, he⟩ := h.nat
  obtain ⟨f, hf, ha⟩ := k.nat
  exact ⟨_, polyNatLt hg hf, fun u => by simp [he, ha]⟩

private theorem Tests.and (h : Tests w p) (k : Tests w q) : Tests w fun u => p u ∧ q u := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨f, hf, ha⟩ := k
  exact ⟨_, combine Bool.and hg hf, fun u => by simp [he, ha]⟩

private theorem Tests.not (h : Tests w p) : Tests w fun u => ¬p u := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, polyNotB hg, fun u => by simp [← he]⟩

private theorem Tests.ite [DecidablePred p] {a b : D → α} (h : Tests w p)
    (ha : Reads w a) (hb : Reads w b) : Reads w fun u => if p u then a u else b u := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨f, hf, h₁⟩ := ha
  obtain ⟨l, hl, h₂⟩ := hb
  refine ⟨_, polyIte hg hf hl, fun u => ?_⟩
  simp only [he]
  split <;> [exact h₁ u; exact h₂ u]

private theorem Reads.getD {xs : D → List α} (h : Reads w xs) (k : Reads w n) (d : α) :
    Reads w fun u => (xs u).getD (n u) d := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨f, hf, ha⟩ := k.nat
  refine ⟨_, polyIte (polyFrameLt hf hg) (polyFrameAt hf hg) (polyConst (bitEncode d)),
    fun u => ?_⟩
  simp only [frameLt_decode (he u), decide_eq_true_eq, ← ha u, List.getD_eq_getElem?_getD]
  split
  · rename_i hlt
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    exact frameAt_decode (he u) hlt
  · rename_i hlt
    rw [List.getElem?_eq_none (not_lt.mp hlt)]
    exact bitDecode_bitEncode _

private theorem Reads.get {xs : D → List α} (h : Reads w xs)
    {j : (u : D) → Fin (xs u).length} (hj : Reads w fun u => (j u).val) :
    Reads w fun u => (xs u).get (j u) := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨f, hf, ha⟩ := hj.nat
  refine ⟨_, polyFrameAt hf hg, fun u => ?_⟩
  have hlt : decodeNat (f (w u)) < (xs u).length := (ha u).trans_lt (j u).isLt
  simpa only [ha, List.get_eq_getElem] using frameAt_decode (he u) hlt

private theorem Reads.length {xs : D → List α} (h : Reads w xs) :
    Unary w fun u => (xs u).length := by
  obtain ⟨g, hg, he⟩ := h
  let count := blocks [] (fun _ => []) (fun _ => [false])
  have hc (bs : List Bits) : (count (bs.map delimit).flatten).length = bs.length := by
    induction bs with
    | nil => simp [count]
    | cons b bs ih =>
      unfold count at *
      simp [blocks_frame, ih]
  refine ⟨count ∘ g, hg.comp (polyBlocks _ _ _), fun u => ?_⟩
  have h := he u
  change (undelimitBlocks (g (w u))).bind (List.mapM bitDecode) = some (xs u) at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Function.comp_apply, blocks_decode_sound hb, hc]
  exact (length_eq_of_mapM_eq_some _ hm).symm

private theorem Unary.binary (h : Unary w n) : Reads w n := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨_, (hg.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame, fun u => ?_⟩
  simp only [Function.comp_apply, he]
  rw [← List.append_nil (delimit _), firstFrame_delimit]
  exact bitDecode_bitEncode _

private theorem indexReads (w : D → Bits) (n : D → ℕ) :
    Reads (indexed w n) fun u => u.2.val := by
  apply Unary.binary
  exact ⟨_, polyFirstFrame, fun u => by simp [indexed]⟩

-- Tabulate the addends as frames and take the sum from the first field of the
-- PARTITION reduction. This works for noncanonical encodings of the addends too.
private theorem Unary.sum (h : Unary w n) {a : (u : D) → Fin (n u) → ℕ}
    (ha : Reads (indexed w n) fun u => a u.1 u.2) : Reads w fun u => ∑ j, a u j := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨f, hf, hval⟩ := ha.nat
  let payload (v i : Bits) := f (delimit i ++ v)
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime _⟩
  have hp := polyTabulate hg hid (f := fun i v => delimit (payload v i))
    (((polyPack polyFirstFrame polyAfterFrame).comp hf).comp polyDelimit)
  refine ⟨_, (hp.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame, fun u => ?_⟩
  let bs := (List.range (n u)).map fun j => payload (w u) (List.replicate j false)
  have hmap : bs.map decodeNat = List.ofFn (a u) := by
    apply List.ext_getElem
    · simp [bs]
    · intro j _ hj
      have hj' : j < n u := by simpa using hj
      simp only [bs, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact hval ⟨u, ⟨j, hj'⟩⟩
  have hd : bitDecode (α := List ℕ) (bs.map delimit).flatten = some (List.ofFn (a u)) := by
    rw [decode_list_nat, undelimitBlocks_flatten_delimit, Option.map_some, hmap]
  have eq : (List.range (g (w u)).length).flatMap (fun j =>
      delimit (payload (w u) (List.replicate j false))) = (bs.map delimit).flatten := by
    simp [bs, he, List.flatMap_def, Function.comp_def]
  simp only [Function.comp_apply, eq, Partition.reduceToSubsetSum, hd,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, Fin.sum_ofFn]
  exact bitDecode_bitEncode _

private theorem Unary.all (h : Unary w n) {P : (u : D) → Fin (n u) → Prop}
    (hp : Tests (indexed w n) fun u => P u.1 u.2) : Tests w fun u => ∀ j, P u j := by
  classical
  have hs := h.sum (a := fun u j => if P u j then 0 else 1)
    (hp.ite (.const 0) (.const 1))
  simpa [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] using hs.eq (.const 0)

private theorem Reads.mem {xs : D → List ℕ} (hn : Reads w n) (h : Reads w xs) :
    Tests w fun u => n u ∈ xs u := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨f, hf, ha⟩ := hn.nat
  let P (x y : Bits) := decide (decodeNat y = decodeNat x)
  refine ⟨_, polyAnyF (P := P) (polyNatEq polyAfterFrame polyFirstFrame) hf hg, fun u => ?_⟩
  have htest : anyF P (f (w u)) (g (w u)) = (xs u).any (fun a => decide (a = n u)) := by
    exact anyF_decode (he u) fun b a h => by simp [P, ha, Option.some.inj h]
  simp [htest]

private theorem Reads.all {xs : D → List α} (h : Reads w xs) {P : D → α → Prop}
    (hp : Tests (indexed w fun u => (xs u).length) fun u => P u.1 ((xs u.1).get u.2)) :
    Tests w fun u => ∀ a ∈ xs u, P u a := by
  have he (u : D) : (∀ a ∈ xs u, P u a) ↔ ∀ j, P u ((xs u).get j) := by
    constructor
    · exact fun v j => v _ (List.get_mem _ j)
    · intro v a ha
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      exact v j
  simp only [he]
  exact h.length.all hp

private theorem Unary.lift (h : Unary w n) (m : D → ℕ) : Unary (indexed w m) fun u => n u.1 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, polyAfterFrame.comp hg, fun u => by simp [indexed, he]⟩

-- Rather than normalising signed numbers, keep a difference of two unsigned sums.
private def Signed (w : D → Bits) (a : D → ℤ) : Prop :=
  ∃ x y : D → ℕ, Reads w x ∧ Reads w y ∧ ∀ u, a u = (x u : ℤ) - y u

variable {a b : D → ℤ}

private theorem Reads.int (h : Reads w n) : Signed w fun u => n u :=
  ⟨n, _, h, .const 0, fun u => by simp⟩

private theorem Reads.pairInt {x : D → ℕ × ℕ} (h : Reads w x) : Signed w fun u => toInt (x u) :=
  ⟨_, _, h.fst, h.snd, fun _ => rfl⟩

private theorem Signed.const (x : ℤ) : Signed w fun _ => x :=
  ⟨_, _, .const x.toNat, .const (-x).toNat, fun _ => by dsimp only; omega⟩

private theorem Signed.add (ha : Signed w a) (hb : Signed w b) :
    Signed w fun u => a u + b u := by
  obtain ⟨x, y, hx, hy, he⟩ := ha
  obtain ⟨z, t, hz, ht, hf⟩ := hb
  exact ⟨_, _, hx.add hz, hy.add ht, fun u => by simp only [he, hf]; omega⟩

private theorem Signed.mul (ha : Signed w a) (hb : Signed w b) :
    Signed w fun u => a u * b u := by
  obtain ⟨x, y, hx, hy, he⟩ := ha
  obtain ⟨z, t, hz, ht, hf⟩ := hb
  refine ⟨_, _, (hx.mul hz).add (hy.mul ht), (hy.mul hz).add (hx.mul ht), fun u => ?_⟩
  simp only [he, hf, Nat.cast_add, Nat.cast_mul]
  ring

private theorem Signed.le (ha : Signed w a) (hb : Signed w b) :
    Tests w fun u => a u ≤ b u := by
  obtain ⟨x, y, hx, hy, he⟩ := ha
  obtain ⟨z, t, hz, ht, hf⟩ := hb
  obtain ⟨g, hg, h⟩ := ((hz.add hy).lt (hx.add ht)).not
  exact ⟨g, hg, fun u => by simp only [h, he, hf]; omega⟩

private theorem Tests.branch [DecidablePred p] (h : Tests w p) (ha : Signed w a) (hb : Signed w b) :
    Signed w fun u => if p u then a u else b u := by
  obtain ⟨x, y, hx, hy, he⟩ := ha
  obtain ⟨z, t, hz, ht, hf⟩ := hb
  refine ⟨_, _, h.ite hx hz, h.ite hy ht, fun u => ?_⟩
  dsimp only
  split <;> [exact he u; exact hf u]

private theorem Signed.min (ha : Signed w a) (hb : Signed w b) :
    Signed w fun u => min (a u) (b u) := by
  simp only [min_def]
  exact (ha.le hb).branch ha hb

private theorem Unary.total (h : Unary w n) {v : (u : D) → Fin (n u) → ℤ}
    (hv : Signed (indexed w n) fun u => v u.1 u.2) : Signed w fun u => ∑ j, v u j := by
  obtain ⟨x, y, hx, hy, he⟩ := hv
  refine ⟨_, _, h.sum (a := fun u j => x ⟨u, j⟩) hx, h.sum (a := fun u j => y ⟨u, j⟩) hy,
    fun u => ?_⟩
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => he ⟨u, j⟩

end Calculations

/-! ### Assembling the verifier -/

section Verifier

variable {D : Type} {w : D → Bits} {i : D → Inst} {c : D → Cert}

private theorem readRow (hi : Reads w i) :
    Reads (indexed w fun u => (i u).2.1.length) fun u => (i u.1).2.1.get u.2 :=
  (hi.snd.fst.lift fun u => (i u).2.1.length).get (j := fun u => u.2) (indexReads ..)

private theorem wellFormedTest (hi : Reads w i) : Tests w fun u => WellFormed (i u) := by
  have hj := hi.snd.snd.fst
  have hne : Tests w fun u => (i u).2.2.1 ≠ [] := by
    simpa only [List.length_eq_zero_iff, ne_eq] using (hj.length.binary.eq (.const 0)).not
  refine Tests.and ?_ (hne.and (Tests.and ?_ (Tests.and ?_ ?_)))
  · apply hi.snd.fst.all
    exact (readRow hi).fst.length.binary.eq (hi.fst.lift _)
  · apply hj.all
    let n := fun u => (i u).2.2.1.length
    exact ((hj.lift n).get (j := fun u => u.2) (indexReads w n)).lt (hi.fst.lift n)
  · exact (Reads.const 0).lt hi.snd.snd.snd.fst
  · exact (Reads.const 0).lt hi.snd.snd.snd.snd

private theorem primalTest (hi : Reads w i) (hc : Reads w c) (hn : Unary w fun u => (i u).1) :
    Tests w fun u => ∀ r : Row (i u), rhs (i u) r * ((c u).1 : ℤ) ≤
      ∑ j, coeff (i u) r j * (entry (c u).2.1 j : ℤ) := by
  apply hi.snd.fst.length.all
  apply Signed.le ((readRow hi).snd.pairInt.mul (hc.fst.lift _).int)
  apply (hn.lift _).total
  exact (((readRow hi).fst.lift _).getD (indexReads ..) (0, 0)).pairInt.mul
    (((hc.snd.fst.lift _).lift _).getD (indexReads ..) 0).int

private theorem signRead (hi : Reads w i) (hc : Reads w c) :
    Signed (indexed w fun u => (i u).1) fun u => signAt (i u.1) (entry (c u.1).2.2.1) u.2 := by
  have hj := indexReads w (fun u => (i u).1)
  have hf := ((hc.snd.snd.fst.lift _).getD hj 0).eq (.const 0)
  exact (hj.mem (hi.snd.snd.fst.lift _)).branch (hf.branch (.const 1) (.const (-1))) (.const 0)

private theorem dualTest (hi : Reads w i) (hc : Reads w c) (hn : Unary w fun u => (i u).1) :
    Tests w fun u => checkDual (i u) (entry (c u).2.2.1) (entry (c u).2.2.2.1)
      (entry (c u).2.2.2.2) := by
  let n := fun u => (i u).1
  let m := fun u => (i u).2.1.length
  have hj := indexReads w n
  have he := signRead hi hc
  have ht := ((hc.snd.snd.snd.fst.lift n).getD hj 0).int
  have hl := hc.snd.snd.snd.snd
  have hm := hi.snd.fst.length
  apply Tests.and
  · apply hn.all
    refine Signed.le ?_ (he.mul ht)
    apply (hm.lift n).total
    exact ((readRow (hi.lift n)).fst.getD (hj.lift _) (0, 0)).pairInt.mul
      (((hl.lift n).lift _).getD (indexReads ..) 0).int
  · have hs := hn.total (v := fun u j => min 0 (signAt (i u) (entry (c u).2.2.1) j) *
        (entry (c u).2.2.2.1 j : ℤ)) (((Signed.const 0).min he).mul ht)
    have hb := hm.total (v := fun u r => rhs (i u) r * (entry (c u).2.2.2.2 r : ℤ))
      ((readRow hi).snd.pairInt.mul ((hl.lift m).getD (indexReads ..) 0).int)
    have lift {a : D → ℤ} (h : Signed w a) : Signed (indexed w n) fun u => a u.1 := by
      obtain ⟨x, y, hx, hy, hxy⟩ := h
      exact ⟨_, _, hx.lift n, hy.lift n, fun u => hxy u.1⟩
    exact hn.all (((ht.add ((Signed.const 2).mul (lift hs))).add (.const 1)).le
      ((Signed.const 2).mul (lift hb)))

-- The binary dimension cannot be used directly as a loop bound on arbitrary inputs.
-- Check it against the length of the supplied list before using that list as a unary clock.
private theorem validTest (hi : Reads w i) (hc : Reads w c) :
    Tests w fun u => Valid (i u) (c u) := by
  let ok (u : D) := (c u).2.1.length = (i u).1
  obtain ⟨g, hg, h⟩ := hc.snd.fst.length.binary.eq hi.fst
  have hi' : Reads (fun u : Subtype ok => w u.val) (fun u => i u.val) := by
    obtain ⟨p, hp, he⟩ := hi
    exact ⟨p, hp, fun u => he u.val⟩
  have hc' : Reads (fun u : Subtype ok => w u.val) (fun u => c u.val) := by
    obtain ⟨p, hp, he⟩ := hc
    exact ⟨p, hp, fun u => he u.val⟩
  have hn : Unary (fun u : Subtype ok => w u.val) (fun u => (i u.val).1) := by
    obtain ⟨p, hp, he⟩ := hc'.snd.fst.length
    exact ⟨p, hp, fun u => (he u).trans u.property⟩
  obtain ⟨v, hv, hv'⟩ := (wellFormedTest hi').and (((Reads.const 0).lt hc'.fst).and
    ((primalTest hi' hc' hn).and (dualTest hi' hc' hn)))
  refine ⟨_, combine Bool.and hg hv, fun u => ?_⟩
  simp only [Bool.and_eq_true, h, Valid]
  exact and_congr_right fun h => hv' ⟨u, h⟩

end Verifier

private def verify (v : Bits → Bool) (p : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) p.1).isSome && (bitDecode (α := Cert) p.2).isSome && v (bitEncode p)

private theorem polyVerify {v : Bits → Bool} (hv : IsPolyTime v) : IsPolyTime (verify v) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hl := polyDecodable_list polyDecodable_nat
  have hr := polyDecodable_prod (polyDecodable_list hp) hp
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hr)
    (polyDecodable_prod hl hp))
  have hc := polyDecodable_prod polyDecodable_nat (polyDecodable_prod hl
    (polyDecodable_prod hl (polyDecodable_prod hl hl)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) hv)
    (fun ⟨x, y⟩ => ?_)
  have he : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [verify, he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

private abbrev Decoded := {p : (Bits × Bits) × Inst × Cert //
  bitDecode p.1.1 = some p.2.1 ∧ bitDecode p.1.2 = some p.2.2}

@[expose] public section

/-- **COST-PARAMETRIC LINEAR PROGRAMMING belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem costParametricLinearProgramming_mem_NP :
    costParametricLinearProgrammingDec ∈ Cslib.Complexity.NP := by
  classical
  let w (p : Decoded) := bitEncode p.val.1
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hi : Reads w (fun p => p.val.2.1) := by
    refine ⟨_, polyFirstFrame.comp hu, fun p => ?_⟩
    have he : w p = delimit (bitEncode p.val.1.1) ++ bitEncode p.val.1.2 := rfl
    simpa only [he, Function.comp_apply, firstFrame_delimit, unframeBits_encode] using p.property.1
  have hc : Reads w (fun p => p.val.2.2) := by
    refine ⟨_, polyAfterFrame.comp hu, fun p => ?_⟩
    have he : w p = delimit (bitEncode p.val.1.1) ++ bitEncode p.val.1.2 := rfl
    simpa only [he, Function.comp_apply, afterFrame_delimit, unframeBits_encode] using p.property.2
  obtain ⟨v, hv, he⟩ := validTest hi hc
  let B : Polynomial ℕ := (Polynomial.C 8 * Polynomial.X + Polynomial.C 4) ^ 2 *
    (Polynomial.C 2 * Polynomial.X + 1) + 1
  refine ⟨Polynomial.C 2 * B + Polynomial.C 7 * (Polynomial.X * (Polynomial.C 2 * B + 1)) +
    Polynomial.C 4, verify v, polyVerify hv, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [costParametricLinearProgrammingDec, hx, verify]
  | some i =>
    simp only [costParametricLinearProgrammingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, h, hl⟩ := complete hx hw hf
      have hy := bitDecode_bitEncode c
      have hv' := (he ⟨((x, bitEncode c), i, c), hx, hy⟩).mpr h
      refine ⟨bitEncode c, by simpa [B, budget] using hl, ?_⟩
      simpa only [verify, hx, hy, Option.isSome_some, Bool.true_and] using hv'
    · rintro ⟨y, -, h⟩
      cases hy : bitDecode (α := Cert) y with
      | none => simp [verify, hy] at h
      | some c =>
        apply sound (w := c)
        apply (he ⟨((x, y), i, c), hx, hy⟩).mp
        simpa only [verify, hx, hy, Option.isSome_some, Bool.true_and] using h

end

end MetaMathlibExt.Complexity.NPComplete.CostParametricLinearProgramming
