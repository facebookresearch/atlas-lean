/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CostParametricLinearProgrammingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import MathlibExt.Analysis.Convex.RationalLinearFeasibility
import MathlibExt.Analysis.Convex.RationalLPOptimality
import Mathlib.Algebra.BigOperators.Field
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

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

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

private theorem intBound {a : ℕ × ℕ} {N : ℕ} (h : (bitEncode a).length ≤ N) :
    |toInt a| ≤ 2 ^ (N + 1) := by
  rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
    BinaryNatEncoding.length_bitEncode] at h
  have bound (n : ℕ) (hn : n.size ≤ N) : (n : ℤ) ≤ 2 ^ (N + 1) := by
    exact_mod_cast (Nat.size_le.mp (hn.trans (Nat.le_succ N))).le
  have h₁ := bound a.1 (by omega)
  have h₂ := bound a.2 (by omega)
  rw [abs_le, toInt]
  omega

private theorem inputBounds {i : Inst} {N : ℕ} (hN : (bitEncode i).length = N)
    (hw : WellFormed i) (hne : i.2.1 ≠ []) :
    i.1 ≤ N ∧ i.2.1.length ≤ N ∧ (∀ r j, |coeff i r j| ≤ 2 ^ (N + 1)) ∧
      ∀ r, |rhs i r| ≤ 2 ^ (N + 1) := by
  have hx : (bitEncode i.2.1).length ≤ N :=
    ((PolyRaw.length_encode_fst_le _).trans (PolyRaw.length_encode_snd_le i)).trans hN.le
  have hr {a : List (ℕ × ℕ) × ℕ × ℕ} (ha : a ∈ i.2.1) := (PolyRaw.length_encode_mem_le ha).trans hx
  refine ⟨?_, (PolyRaw.length_le_encode_list _).trans hx, fun r j => intBound ?_,
    fun r => intBound ?_⟩
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    rw [← hw.1 a ha]
    exact ((PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_fst_le _)).trans (hr ha)
  · rw [List.getD_eq_getElem _ _ (by rw [hw.1 _ (List.get_mem _ r)]; exact j.isLt)]
    exact ((PolyRaw.length_encode_mem_le (List.getElem_mem _)).trans
      (PolyRaw.length_encode_fst_le _)).trans (hr (List.get_mem _ r))
  · exact (PolyRaw.length_encode_snd_le _).trans (hr (List.get_mem _ r))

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
  refine (PolyRaw.length_encode_list_le _ (budget N) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hn))
  simpa [List.forall_mem_ofFn_iff, BinaryNatEncoding.length_bitEncode] using h

private theorem complete {i : Inst} {N : ℕ} (hN : (bitEncode i).length = N)
    (hw : WellFormed i) (hf : CostParametricLinearProgrammingFeasible i) :
    ∃ w : Cert, Valid i w ∧ (bitEncode w).length ≤
      2 * budget N + 7 * (N * (2 * budget N + 1)) + 4 := by
  obtain ⟨⟨x, hx⟩, c, z, hz, ht⟩ := (feasible_iff hw).mp hf
  obtain ⟨hn, hm, ha, hb⟩ := inputBounds hN hw (rows_ne hz ht)
  obtain ⟨hx, hp⟩ := primal_iff.mp hx
  have hpow : (2 : ℤ) ^ (N + 1) ≤ 2 ^ (N + 2) := pow_le_pow_right₀ (by decide) (by omega)
  obtain ⟨d, y, hd, hd', hy, hy'⟩ := small (N := N) (ι := Col i) (κ := Row i)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (Matrix.of (coeff i)) (rhs i) (fun r j => (ha r j).trans hpow)
    (fun r => (hb r).trans hpow) hx hp
  obtain ⟨f, hf, u, hu, hu'⟩ := unitMargin hz ht
  have htgt : ∀ r, |target i r| ≤ 2 ^ (N + 2) := by
    have h : (1 : ℤ) ≤ 2 ^ (N + 2) := one_le_pow₀ (by decide)
    rintro (j | j) <;> simp [target]
    omega
  obtain ⟨a, v, ha', -, hv, hv'⟩ := small (N := N)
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
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega

/-! ### Polynomial-time evaluation of the check

An integer-valued map counts as polynomial-time when it is the difference, as read by `toInt`, of
two raw polynomial-time maps to the natural numbers.
-/

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

@[fun_prop] private def Signed (a : α → ℤ) : Prop :=
  ∃ x : α → ℕ × ℕ, PolyRaw x ∧ ∀ u, toInt (x u) = a u

namespace Signed

variable {a b : α → ℤ}

@[fun_prop] private theorem const (c : ℤ) : Signed fun _ : α => c :=
  ⟨fun _ => (c.toNat, (-c).toNat), .const _, fun _ => by dsimp only [toInt]; omega⟩

@[fun_prop] private theorem pair {x : α → ℕ × ℕ} (h : PolyRaw x) : Signed fun u => toInt (x u) :=
  ⟨x, h, fun _ => rfl⟩

@[fun_prop] private theorem nat {n : α → ℕ} (h : PolyRaw n) : Signed fun u => (n u : ℤ) :=
  ⟨fun u => (n u, 0), by fun_prop, fun _ => by simp [toInt]⟩

@[fun_prop] private theorem add (ha : Signed a) (hb : Signed b) : Signed fun u => a u + b u := by
  obtain ⟨x, hx, he⟩ := ha
  obtain ⟨y, hy, hf⟩ := hb
  refine ⟨fun u => ((x u).1 + (y u).1, (x u).2 + (y u).2), by fun_prop, fun u => ?_⟩
  simp only [← he, ← hf, toInt]
  omega

@[fun_prop] private theorem mul (ha : Signed a) (hb : Signed b) : Signed fun u => a u * b u := by
  obtain ⟨x, hx, he⟩ := ha
  obtain ⟨y, hy, hf⟩ := hb
  refine ⟨fun u => ((x u).1 * (y u).1 + (x u).2 * (y u).2,
    (x u).1 * (y u).2 + (x u).2 * (y u).1), by fun_prop, fun u => ?_⟩
  simp only [← he, ← hf, toInt, Nat.cast_add, Nat.cast_mul]
  ring

@[fun_prop] private theorem le (ha : Signed a) (hb : Signed b) :
    PolyRaw fun u => decide (a u ≤ b u) := by
  obtain ⟨x, hx, he⟩ := ha
  obtain ⟨y, hy, hf⟩ := hb
  have h : PolyRaw fun u => !decide ((y u).1 + (x u).2 < (x u).1 + (y u).2) := by fun_prop
  refine h.congr fun u => ?_
  rw [← he, ← hf, toInt, toInt, ← decide_not, decide_eq_decide]
  omega

@[fun_prop] private theorem ite {p : α → Prop} [DecidablePred p]
    (hp : PolyRaw fun u => decide (p u)) (ha : Signed a) (hb : Signed b) :
    Signed fun u => if p u then a u else b u := by
  obtain ⟨x, hx, he⟩ := ha
  obtain ⟨y, hy, hf⟩ := hb
  exact ⟨fun u => if p u then x u else y u, by fun_prop, fun u => by
    dsimp only
    split <;> simp only [he, hf]⟩

@[fun_prop] private theorem sum {l : α → List β} {v : α → β → ℤ} (hl : PolyRaw l)
    (hv : Signed fun p : α × β => v p.1 p.2) : Signed fun u => ((l u).map (v u)).sum := by
  obtain ⟨x, hx, he⟩ := hv
  refine ⟨fun u => (((l u).map fun j => (x (u, j)).1).sum, ((l u).map fun j => (x (u, j)).2).sum),
    (PolyRaw.listSum (by fun_prop)).pair (PolyRaw.listSum (by fun_prop)), fun u => ?_⟩
  have he' (j : β) : v u j = (x (u, j)).1 - (x (u, j)).2 := (he (u, j)).symm
  simp only [toInt]
  induction l u with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih, he', Nat.cast_add]
    ring

end Signed

private theorem finSum (n : ℕ) (v : ℕ → ℤ) :
    ((List.range n).map v).sum = ∑ j : Fin n, v j :=
  (Finset.sum_range v).symm ▸ rfl

-- An instance writes its dimension in binary, so the dimension cannot bound a loop directly. The
-- program compares it with the length of the list of primal numerators, and its loops over the
-- coordinates have that length.
open Classical in
private theorem polyRaw_valid : PolyRaw fun z : Inst × Cert => decide (Valid z.1 z.2) := by
  have h : PolyRaw fun z : Inst × Cert =>
      let C := List.range z.2.2.1.length
      let R := List.range z.1.2.1.length
      let e (j : ℕ) : ℤ := if j ∈ z.1.2.2.1 then (if z.2.2.2.1.getD j 0 = 0 then 1 else -1) else 0
      let t (j : ℕ) : ℤ := (z.2.2.2.2.1.getD j 0 : ℕ)
      let a (r j : ℕ) : ℤ := toInt ((z.1.2.1.getD r ([], 0, 0)).1.getD j (0, 0))
      let b (r : ℕ) : ℤ := toInt (z.1.2.1.getD r ([], 0, 0)).2
      let l (r : ℕ) : ℤ := (z.2.2.2.2.2.getD r 0 : ℕ)
      decide (z.2.2.1.length = z.1.1) &&
      (z.1.2.1.all (fun x => decide (x.1.length = z.1.1)) && (!z.1.2.2.1.isEmpty &&
        (z.1.2.2.1.all (fun j => decide (j < z.1.1)) &&
          (decide (0 < z.1.2.2.2.1) && decide (0 < z.1.2.2.2.2))))) &&
      decide (0 < z.2.1) &&
      z.1.2.1.all (fun x => decide (toInt x.2 * (z.2.1 : ℤ) ≤
        (C.map fun j => toInt (x.1.getD j (0, 0)) * (z.2.2.1.getD j 0 : ℕ)).sum)) &&
      C.all (fun j => decide ((R.map fun r => a r j * l r).sum ≤ e j * t j)) &&
      C.all (fun j => decide (t j + 2 * (C.map fun k =>
        (if 0 ≤ e k then 0 else e k) * t k).sum + 1 ≤ 2 * (R.map fun r => b r * l r).sum)) := by
    dsimp only
    fun_prop
  refine h.congr fun ⟨⟨m, X, J, p, q⟩, d, y, f, t, l⟩ => ?_
  rw [Bool.eq_iff_iff]
  by_cases hm : y.length = m
  · subst hm
    simp [Valid, WellFormed, checkDual, finSum, Fin.forall_iff, List.forall_mem_iff_getElem,
      entry, signAt, coeff, rhs, min_def, and_assoc, -Prod.forall]
  · simp [Valid, hm]

@[expose] public section

/-- **COST-PARAMETRIC LINEAR PROGRAMMING belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem costParametricLinearProgramming_mem_NP :
    costParametricLinearProgrammingDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  let B : Polynomial ℕ := (Polynomial.C 8 * Polynomial.X + Polynomial.C 4) ^ 2 *
    (Polynomial.C 2 * Polynomial.X + 1) + 1
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod (polyCanonical_list cp) cp)) (polyCanonical_prod cl cp)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod (polyDecodable_list dp) dp)) (polyDecodable_prod dl dp)))
    (polyCanonical_prod cn (polyCanonical_prod cl (polyCanonical_prod cl
      (polyCanonical_prod cl cl))))
    (polyDecodable_prod dn (polyDecodable_prod dl (polyDecodable_prod dl
      (polyDecodable_prod dl dl))))
    (P := fun i => WellFormed i ∧ CostParametricLinearProgrammingFeasible i) (fun x => ?_)
    polyRaw_valid (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 2 * B + Polynomial.C 7 * (Polynomial.X * (Polynomial.C 2 * B + 1)) +
      Polynomial.C 4) fun i h => ?_
  · cases hx : bitDecode (α := Inst) x <;> simp [costParametricLinearProgrammingDec, hx]
  · obtain ⟨w, hw, hl⟩ := complete rfl h.1 h.2
    exact ⟨w, decide_eq_true hw, by simpa [B, budget] using hl⟩

end

end MetaMathlibExt.Complexity.NPComplete.CostParametricLinearProgramming
