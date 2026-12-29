/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresGenusZero
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.PartitionGenusPairingGF
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import MathlibExt.Data.Nat.Choose.AlternatingShiftedSum

/-!
# The shape polynomial of a fixed genus

This file proves that, for `g ≥ 1`, the generating function `𝐒_g` of shapes of genus `g` by number
of arcs is the Huang–Reidys polynomial `∑_{n=2g}^{3g-1} κ_g(n) xⁿ (1 + x)^{n+1}`: the theorem
`shapeSeries_eq_shapeFormula` of the namespace
`WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted`. The other declarations of
the file are private.

## References

* T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
  arXiv:1606.06956 (2016), Theorem 4, attributed there to F. Huang and C. M. Reidys, *Shapes of
  topological RNA structures*, Math. Biosci. 270 (2015).
-/

open Finset Equiv MetaMathlibExt MetaMathlibExt.HarerZagier

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures

/-! ### The numbers `c_g(k)` in terms of the coefficients `κ_g(n)` -/

section Weights

open PowerSeries

-- The coefficients of the powers of `tailH`, from its first-order differential equation.
private theorem coeff_tailH_pow (p j : ℕ) :
    (2 * (j + 1) + 3 * (p + 1) : ℚ) * coeff (j + 1) (tailH ^ (p + 1)) =
      (p + 1) * coeff (j + 1) (tailH ^ p) + (2 * j + 3 * (p + 1)) * coeff j (tailH ^ (p + 1)) := by
  have h1 : (1 - X) * (C (2 : ℚ) * (X * derivative tailH) + C (3 : ℚ) * tailH) = 1 := by
    ext n
    rcases n with _ | _ | n
    · simp [tailH]
    · simp [sub_mul, coeff_succ_X_mul, coeff_derivative, coeff_one, tailH]
      norm_num
    · simp only [sub_mul, one_mul, map_sub, map_add, coeff_succ_X_mul, coeff_C_mul,
        coeff_derivative, coeff_one, tailH, coeff_mk]
      push_cast
      have h : (2 * ((n : ℚ) + 1 + 1) + 3) ≠ 0 := by positivity
      field_simp
      simp
  have h2 : (1 - X) * (C (2 : ℚ) * (X * derivative (tailH ^ (p + 1)))) =
      C ((p : ℚ) + 1) * tailH ^ p - C (3 * ((p : ℚ) + 1)) * ((1 - X) * tailH ^ (p + 1)) := by
    rw [derivative_pow, Nat.add_sub_cancel, show ((p + 1 : ℕ) : PowerSeries ℚ) =
      C ((p : ℚ) + 1) by simp, map_mul, pow_succ]
    linear_combination (C ((p : ℚ) + 1) * tailH ^ p) * h1
  have h3 := congrArg (coeff (j + 1)) h2
  simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_derivative] at h3
  rcases j with _ | j
  · simp only [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, mul_zero, sub_zero,
      Nat.cast_zero, zero_add] at h3 ⊢
    linear_combination h3
  · simp only [coeff_succ_X_mul, coeff_derivative] at h3
    push_cast at h3 ⊢
    linear_combination h3

-- The weights of `pairing_closed_coeff` are the coefficients `κ_g(n)`.
private theorem weightQ_eq_kappa (s : ℕ) :
    ∀ i ≤ s, weightQ s i = kappa (s + 1) (2 * (s + 1) + i) := by
  induction s with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [weightQ_formula 0 0 le_rfl]
    simp [kappa, tailH, Nat.doubleFactorial]
  | succ s ih =>
    intro i hi
    set n := 2 * (s + 1 + 1) + i with hn
    obtain ⟨l, hl⟩ : ∃ l, n = l + 3 := ⟨n - 3, by omega⟩
    -- the two terms of the recursion, in the range and at its two ends
    have t1 : kappa (s + 1) (l + 1) = (2 * (l + 1) - 1).doubleFactorial * 2 ^ i *
        (if i ≤ s then coeff (s - i) (tailH ^ (i + 1)) else 0) / ((i + 1).factorial : ℚ) := by
      split_ifs with h
      · rw [show l + 1 = 2 * (s + 1) + i by omega, ← ih i h, weightQ_formula s i h]
      · rw [kappa_eq_zero_of_le (by omega), mul_zero, zero_div]
    have t2 : 2 * kappa (s + 1) l = (2 * l - 1).doubleFactorial * 2 ^ i *
        coeff (s + 1 - i) (tailH ^ i) /
        (i.factorial : ℚ) := by
      rcases i with _ | i
      · rw [kappa_eq_zero_of_lt (by omega), pow_zero, pow_zero, coeff_one]
        simp
      · rw [show l = 2 * (s + 1) + i by omega, ← ih i (by omega), weightQ_formula s i (by omega),
          show s + 1 - (i + 1) = s - i by omega, pow_succ]
        ring
    have hrec : ((l : ℚ) + 4) * coeff (s + 1 - i) (tailH ^ (i + 1)) =
        (i + 1) * coeff (s + 1 - i) (tailH ^ i) + (l + 2) *
          (if i ≤ s then coeff (s - i) (tailH ^ (i + 1)) else 0) := by
      split_ifs with h
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
        have := coeff_tailH_pow i j
        rw [show i + j + 1 - i = j + 1 by omega, show i + j - i = j by omega,
          show (l : ℚ) = 3 * i + 2 * j + 1 by exact_mod_cast (by omega : l = 3 * i + 2 * j + 1)]
        linear_combination this
      · obtain rfl : i = s + 1 := by omega
        have h0 : constantCoeff tailH = 1 / 3 := by simp [tailH]
        rw [Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow, map_pow, h0, pow_succ,
          show (l : ℚ) = 3 * s + 2 by exact_mod_cast (by omega : l = 3 * s + 2)]
        push_cast
        ring
    rw [weightQ_formula (s + 1) i hi, ← hn, kappa, ite_eq_left (by omega), ite_eq_left (by omega),
      hl, show l + 3 - 2 = l + 1 by omega, Nat.add_sub_cancel, eq_div_iff (by positivity), t1,
      Nat.doubleFactorial_two_mul_succ_sub_one, Nat.doubleFactorial_two_mul_succ_sub_one,
      Nat.doubleFactorial_two_mul_succ_sub_one, Nat.factorial_succ]
    field_simp at t2 ⊢
    push_cast
    linear_combination (2 * l + 5 : ℚ) * (2 * l + 3) * (2 * l + 1) * (2 * l - 1).doubleFactorial *
      2 ^ i * hrec -
      (2 * l + 5 : ℚ) * (2 * l + 3) * (2 * l + 1) * (i + 1) * t2

end Weights

private theorem doubleFactorial_mul_two_pow (n : ℕ) :
    ((2 * n - 1).doubleFactorial : ℚ) * 2 ^ n = n.centralBinom * n.factorial := by
  induction n with
  | zero => simp [Nat.doubleFactorial]
  | succ n ih =>
    have h : ((n : ℚ) + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [Nat.doubleFactorial_two_mul_succ_sub_one, Nat.factorial_succ, pow_succ]
    push_cast
    linear_combination (2 * (2 * n + 1) : ℚ) * ih - (n.factorial : ℚ) * h

-- The numbers `c_g(k)` in terms of the coefficients `κ_g(n)`.
private theorem chordCount_eq_sum {g : ℕ} (hg : 1 ≤ g) (k : ℕ) :
    (chordCount g k : ℚ) = ∑ n ∈ Ico (2 * g) (3 * g),
      kappa g n * (k.centralBinom * k.choose n / n.centralBinom) := by
  obtain ⟨s, rfl⟩ : ∃ s, g = s + 1 := ⟨g - 1, by omega⟩
  rw [chordCount_eq_partitionGenusCount, pairing_closed_coeff, closedCoeff, sum_Ico_eq_sum_range,
    show 3 * (s + 1) - 2 * (s + 1) = s + 1 by omega]
  refine sum_congr rfl fun i hi => ?_
  rw [weightQ_eq_kappa s i (Nat.lt_succ_iff.1 (mem_range.1 hi))]
  dsimp only
  generalize 2 * (s + 1) + i = n
  split_ifs with h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := doubleFactorial_mul_two_pow (n + j)
    have h2 := doubleFactorial_mul_two_pow n
    have h3 : (n.centralBinom : ℚ) ≠ 0 := by exact_mod_cast n.centralBinom_ne_zero
    have h4 : ((2 * n - 1).doubleFactorial : ℚ) ≠ 0 :=
      left_ne_zero_of_mul (h2.trans_ne (mul_ne_zero h3 (by positivity)))
    rw [Nat.cast_choose ℚ h, Nat.add_sub_cancel_left]
    congr 1
    rw [div_eq_iff (mul_ne_zero h4 (by positivity))]
    field_simp
    apply mul_left_cancel₀ (pow_ne_zero n (two_ne_zero (α := ℚ)))
    rw [pow_add] at h1
    linear_combination (n.centralBinom : ℚ) * n.factorial * h1 -
      ((n + j).centralBinom : ℚ) * (n + j).factorial * h2
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-! ### Inserting a chord -/

-- The increasing embedding of the old vertices that skips the two new positions `P < Q`.
private def skip {n : ℕ} {P Q : Fin (n + 2)} (_h : P < Q) : Fin n ↪ Fin (n + 2) where
  toFun z := if h : (z : ℕ) < P then ⟨z, by omega⟩
    else if h : (z : ℕ) + 1 < Q then ⟨z + 1, by omega⟩ else ⟨z + 2, by omega⟩
  inj' z w h := by
    simp only [Fin.ext_iff] at h ⊢
    split_ifs at h <;> simp only at h <;> omega

section Insert

variable {n : ℕ} {P Q : Fin (n + 2)} (hPQ : P < Q)

private theorem skip_val (z : Fin n) : (skip hPQ z : ℕ) =
    if (z : ℕ) < P then (z : ℕ) else if (z : ℕ) + 1 < Q then (z : ℕ) + 1 else (z : ℕ) + 2 := by
  change ((if h : (z : ℕ) < P then _ else _ : Fin (n + 2)) : ℕ) = _
  split_ifs <;> rfl

private theorem skip_ne (z : Fin n) : skip hPQ z ≠ P ∧ skip hPQ z ≠ Q := by
  have h := Fin.lt_def.1 hPQ
  simp only [ne_eq, Fin.ext_iff, skip_val]
  constructor <;> split_ifs <;> omega

private theorem skip_cases (w : Fin (n + 2)) : w = P ∨ w = Q ∨ ∃ z, skip hPQ z = w := by
  have h := Fin.lt_def.1 hPQ
  by_cases h1 : (w : ℕ) = P
  · exact Or.inl (Fin.ext h1)
  by_cases h2 : (w : ℕ) = Q
  · exact Or.inr (Or.inl (Fin.ext h2))
  refine Or.inr (Or.inr ⟨⟨if (w : ℕ) < P then w else if (w : ℕ) < Q then w - 1 else w - 2, ?_⟩,
    Fin.ext ?_⟩)
  · split_ifs <;> omega
  · rw [skip_val]
    dsimp only
    split_ifs <;> omega

-- `τ` is the diagram `σ` with the chord `(P, Q)` inserted.
private structure Inserts (σ : PartialChordDiagram n) (τ : PartialChordDiagram (n + 2)) : Prop where
  left : τ.1 P = Q
  right : τ.1 Q = P
  old (z : Fin n) : τ.1 (skip hPQ z) = skip hPQ (σ.1 z)

private theorem exists_inserts (σ : PartialChordDiagram n) : ∃ τ, Inserts hPQ σ τ := by
  have hP : P ∉ Set.range (skip hPQ) := fun ⟨z, hz⟩ => (skip_ne hPQ z).1 hz
  have hQ : Q ∉ Set.range (skip hPQ) := fun ⟨z, hz⟩ => (skip_ne hPQ z).2 hz
  let e := swap P Q * σ.1.viaFintypeEmbedding (skip hPQ)
  have h1 : e P = Q := by simp [e, Perm.viaFintypeEmbedding_apply_notMem_range _ _ hP]
  have h2 : e Q = P := by simp [e, Perm.viaFintypeEmbedding_apply_notMem_range _ _ hQ]
  have h3 (z : Fin n) : e (skip hPQ z) = skip hPQ (σ.1 z) := by
    rw [Perm.mul_apply, Perm.viaFintypeEmbedding_apply_image,
      swap_apply_of_ne_of_ne (skip_ne hPQ _).1 (skip_ne hPQ _).2]
  refine ⟨⟨e, Equiv.ext fun w => ?_⟩, h1, h2, h3⟩
  rw [Perm.mul_apply, Perm.one_apply]
  rcases skip_cases hPQ w with rfl | rfl | ⟨z, rfl⟩
  · rw [h1, h2]
  · rw [h2, h1]
  · rw [h3, h3, GenusZero.sigma_sigma]

private theorem exists_inserts_of_apply (τ : PartialChordDiagram (n + 2)) (hτ : τ.1 P = Q) :
    ∃ σ, Inserts hPQ σ τ := by
  have hQ : τ.1 Q = P := by rw [← hτ, GenusZero.sigma_sigma]
  have h (z : Fin n) : ∃ w, skip hPQ w = τ.1 (skip hPQ z) := by
    rcases skip_cases hPQ (τ.1 (skip hPQ z)) with h | h | h
    · exact absurd (τ.1.injective (h.trans hQ.symm)) (skip_ne hPQ z).2
    · exact absurd (τ.1.injective (h.trans hτ.symm)) (skip_ne hPQ z).1
    · exact h
  choose s hs using h
  have hss : Function.Involutive s := fun z =>
    (skip hPQ).injective (by rw [hs, hs, GenusZero.sigma_sigma])
  exact ⟨⟨hss.toPerm, Equiv.ext fun z => hss z⟩, hτ, hQ, fun z => (hs z).symm⟩

private theorem Inserts.unique {σ : PartialChordDiagram n}
    {τ τ' : PartialChordDiagram (n + 2)} (h : Inserts hPQ σ τ) (h' : Inserts hPQ σ τ') :
    τ = τ' := by
  refine Subtype.ext (Equiv.ext fun w => ?_)
  rcases skip_cases hPQ w with rfl | rfl | ⟨z, rfl⟩
  · rw [h.left, h'.left]
  · rw [h.right, h'.right]
  · rw [h.old, h'.old]

-- Counting along the insertion of a chord.
private theorem card_eq_of_inserts (A : Finset (PartialChordDiagram n))
    (B : Finset (PartialChordDiagram (n + 2))) (hB : ∀ τ ∈ B, τ.1 P = Q)
    (hAB : ∀ σ τ, Inserts hPQ σ τ → (σ ∈ A ↔ τ ∈ B)) : #A = #B := by
  choose F hF using exists_inserts hPQ
  refine card_bij (fun σ _ => F σ) (fun σ hσ => (hAB σ _ (hF σ)).1 hσ) (fun σ _ σ' _ h => ?_)
    fun τ hτ => ?_
  · refine Subtype.ext (Equiv.ext fun z => (skip hPQ).injective ?_)
    rw [← (hF σ).old, ← (hF σ').old, h]
  · obtain ⟨σ, hσ⟩ := exists_inserts_of_apply hPQ τ (hB τ hτ)
    exact ⟨σ, (hAB σ τ hσ).2 hτ, (hF σ).unique hPQ hσ⟩

private theorem val_finRotate {k : ℕ} (v : Fin k) :
    (finRotate k v : ℕ) = if (v : ℕ) + 1 = k then 0 else (v : ℕ) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := v.isLt; omega⟩
  rw [coe_finRotate]
  simp only [Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]

-- The new boundary permutation is the old one, extended by two fixed points, followed by a
-- transposition that moves one of them.
private theorem boundaryCount_of_boundaryPerm {σ : PartialChordDiagram n}
    {τ : PartialChordDiagram (n + 2)} {y : Fin (n + 2)} (hy : P ≠ y)
    (h : τ.boundaryPerm = swap P y * σ.boundaryPerm.viaFintypeEmbedding (skip hPQ)) :
    τ.boundaryCount = σ.boundaryCount + 1 := by
  set e := σ.boundaryPerm.viaFintypeEmbedding (skip hPQ) with he
  have h1 : cycleQuotientCount e = σ.boundaryCount + 2 := by
    have hc : e.cycleType = σ.boundaryPerm.cycleType := Perm.cycleType_extendDomain _
    have hle := σ.boundaryPerm.sum_cycleType_le
    rw [σ.boundaryCount_eq_cycleQuotientCount, cycleQuotientCount_eq, cycleQuotientCount_eq,
      Perm.card_fixedPoints, Perm.card_fixedPoints, hc]
    simp only [Fintype.card_fin] at hle ⊢
    omega
  have h2 : ¬ e.SameCycle P y := fun h => hy (h.eq_of_left
    (Perm.viaFintypeEmbedding_apply_notMem_range _ _ fun ⟨z, hz⟩ => (skip_ne hPQ z).1 hz))
  have := cycleQuotientCount_swap_mul_of_not_sameCycle h2
  rw [τ.boundaryCount_eq_cycleQuotientCount, h]
  omega

variable {hPQ}

-- A chord `(P, P + 1)` adds one boundary component.
private theorem Inserts.boundaryCount_arc {σ : PartialChordDiagram n}
    {τ : PartialChordDiagram (n + 2)} (h : Inserts hPQ σ τ) (hn : 0 < n) (hQ : (Q : ℕ) = P + 1) :
    τ.boundaryCount = σ.boundaryCount + 1 := by
  have hlt := Q.isLt
  have e5 := val_finRotate Q
  refine boundaryCount_of_boundaryPerm hPQ (y := finRotate (n + 2) Q) ?_ ?_
  · rw [ne_eq, Fin.ext_iff, e5]
    split_ifs <;> omega
  ext w : 1
  rw [PartialChordDiagram.boundaryPerm, Perm.mul_apply, Perm.mul_apply]
  have hout (x : Fin (n + 2)) (hx : ∀ z, skip hPQ z ≠ x) :
      σ.boundaryPerm.viaFintypeEmbedding (skip hPQ) x = x :=
    Perm.viaFintypeEmbedding_apply_notMem_range _ _ fun ⟨z, hz⟩ => hx z hz
  rcases skip_cases hPQ w with rfl | rfl | ⟨z, rfl⟩
  · rw [hout _ fun z => (skip_ne hPQ z).1, h.left, swap_apply_left]
  · rw [hout _ fun z => (skip_ne hPQ z).2, h.right, swap_apply_of_ne_of_ne hPQ.ne']
    · rw [Fin.ext_iff, val_finRotate]
      split_ifs <;> omega
    · rw [ne_eq, Fin.ext_iff, e5]
      split_ifs <;> omega
  · rw [Perm.viaFintypeEmbedding_apply_image, h.old, PartialChordDiagram.boundaryPerm,
      Perm.mul_apply]
    generalize σ.1 z = v
    have e1 := val_finRotate v
    have e2 := skip_val hPQ v
    have e3 := skip_val hPQ (finRotate n v)
    have e4 := val_finRotate (skip hPQ v)
    rw [swap_apply_def]
    split_ifs with c1 c2 <;> simp only [Fin.ext_iff] at * <;>
      split_ifs at e1 e2 e3 e4 e5 <;> omega

-- A chord just inside the chord `(t, u)` adds one boundary component.
private theorem Inserts.boundaryCount_parallel {σ : PartialChordDiagram n}
    {τ : PartialChordDiagram (n + 2)} (h : Inserts hPQ σ τ) {t u : Fin n} (htu : σ.1 t = u)
    (ht : (P : ℕ) = t + 1) (hu : (Q : ℕ) = u + 1) : τ.boundaryCount = σ.boundaryCount + 1 := by
  have hlt := Fin.lt_def.1 hPQ
  have hult := u.isLt
  have hut : σ.1 u = t := by rw [← htu, GenusZero.sigma_sigma]
  -- the new boundary component is `{P, U}`, where `U` is the new position of `u`
  have hU : (skip hPQ u : ℕ) = u + 2 := by
    rw [skip_val, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hT : (skip hPQ t : ℕ) = t := by rw [skip_val, ite_eq_left (by omega)]
  have hPU : P < skip hPQ u := Fin.lt_def.2 (by omega)
  have hout (x : Fin (n + 2)) (hx : ∀ z, skip hPU z ≠ x) :
      σ.boundaryPerm.viaFintypeEmbedding (skip hPU) x = x :=
    Perm.viaFintypeEmbedding_apply_notMem_range _ _ fun ⟨z, hz⟩ => hx z hz
  refine boundaryCount_of_boundaryPerm hPU hPU.ne ?_
  ext w : 1
  rw [PartialChordDiagram.boundaryPerm, Perm.mul_apply, Perm.mul_apply]
  rcases skip_cases hPU w with rfl | rfl | ⟨z, rfl⟩
  · rw [hout _ fun z => (skip_ne hPU z).1, h.left, swap_apply_left, Fin.ext_iff, val_finRotate,
      ite_eq_right (by omega)]
    omega
  · rw [hout _ fun z => (skip_ne hPU z).2, h.old, hut, swap_apply_right, Fin.ext_iff,
      val_finRotate, ite_eq_right (by omega)]
    omega
  · rw [Perm.viaFintypeEmbedding_apply_image, swap_apply_of_ne_of_ne (skip_ne hPU _).1
      (skip_ne hPU _).2, PartialChordDiagram.boundaryPerm, Perm.mul_apply, Fin.ext_iff,
      val_finRotate]
    have e1 := val_finRotate (σ.1 z)
    have e2 := skip_val hPU (finRotate n (σ.1 z))
    by_cases hzu : z = u
    · have : skip hPU z = Q := Fin.ext (by
        rw [skip_val, hzu, ite_eq_right (by omega), ite_eq_left (by omega), hu])
      rw [this, h.right]
      rw [hzu, hut] at e1 e2 ⊢
      split_ifs at e1 e2 ⊢ <;> omega
    · have hz : skip hPU z = skip hPQ z := Fin.ext (by
        have : (z : ℕ) ≠ u := fun h => hzu (Fin.ext h)
        simp only [skip_val, hU, hu, ht]
        split_ifs <;> omega)
      have e3 := skip_val hPQ (σ.1 z)
      have e4 : (σ.1 z : ℕ) ≠ t := fun h => hzu (σ.1.injective ((Fin.ext h).trans hut.symm))
      rw [hz, h.old]
      split_ifs at e1 e2 e3 ⊢ <;> omega

end Insert

/-! ### Diagrams without `1`-arcs, and stacked pairs -/

-- The outer arcs of the stacked pairs.
private def stacked {n : ℕ} (σ : PartialChordDiagram n) : Finset (Fin n) :=
  univ.filter fun x => x < σ.1 x ∧ IsArcAt σ (x + 1) (σ.1 x - 1)

private theorem mem_stacked {n : ℕ} {σ : PartialChordDiagram n} {x : Fin n} :
    x ∈ stacked σ ↔ ∃ y : Fin n, (y : ℕ) = x + 1 ∧ (y : ℕ) < σ.1 y ∧ (σ.1 y : ℕ) + 1 = σ.1 x := by
  simp only [stacked, mem_filter, mem_univ, true_and, Fin.lt_def]
  constructor
  · rintro ⟨h0, hi, hj, h1, h2⟩
    exact ⟨⟨x + 1, hi⟩, rfl, by rw [h2]; exact h1, by rw [h2]; simp only; omega⟩
  · rintro ⟨y, h1, h2, h3⟩
    have := (σ.1 x).isLt
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [show (⟨x + 1, by omega⟩ : Fin n) = y from Fin.ext h1.symm]
    exact Fin.ext (by simp only; omega)

-- A chord just inside the chord `(t, u)` adds one stacked pair.
private theorem Inserts.card_stacked {n : ℕ} {P Q : Fin (n + 2)} {hPQ : P < Q}
    {σ : PartialChordDiagram n} {τ : PartialChordDiagram (n + 2)} (h : Inserts hPQ σ τ)
    {t u : Fin n} (htu : σ.1 t = u) (ht : (P : ℕ) = t + 1) (hu : (Q : ℕ) = u + 1) :
    #(stacked τ) = #(stacked σ) + 1 := by
  have hlt := Fin.lt_def.1 hPQ
  have hut : σ.1 u = t := by rw [← htu, GenusZero.sigma_sigma]
  have hT : (skip hPQ t : ℕ) = t := by rw [skip_val, ite_eq_left (by omega)]
  have hU : (skip hPQ u : ℕ) = u + 2 := by
    rw [skip_val, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hmem : skip hPQ t ∈ stacked τ :=
    mem_stacked.2 ⟨P, by omega, by rw [h.left]; exact hlt, by rw [h.left, h.old, htu]; omega⟩
  rw [← card_erase_add_one hmem]
  congr 1
  symm
  -- the other stacked pairs of `τ` are those of `σ`, the one of `t` moving to the new chord
  have key (z y : Fin n) (hz : z ≠ t) :
      (y : ℕ) = z + 1 ∧ (y : ℕ) < σ.1 y ∧ (σ.1 y : ℕ) + 1 = σ.1 z ↔
        (skip hPQ y : ℕ) = skip hPQ z + 1 ∧ (skip hPQ y : ℕ) < τ.1 (skip hPQ y) ∧
          (τ.1 (skip hPQ y) : ℕ) + 1 = τ.1 (skip hPQ z) := by
    have a0 : (z : ℕ) ≠ t := fun h => hz (Fin.ext h)
    have a1 : (σ.1 z : ℕ) ≠ u := fun h => hz (σ.1.injective ((Fin.ext h).trans htu.symm))
    have a2 : (σ.1 y : ℕ) = t → (y : ℕ) = u := fun h =>
      congrArg Fin.val (σ.1.injective ((Fin.ext h).trans hut.symm))
    have a3 : (y : ℕ) = u → (σ.1 y : ℕ) = t := fun h => by rw [Fin.ext h, hut]
    have e1 := skip_val hPQ z
    have e2 := skip_val hPQ y
    have e3 := skip_val hPQ (σ.1 z)
    have e4 := skip_val hPQ (σ.1 y)
    rw [h.old, h.old]
    split_ifs at e1 e2 e3 e4 <;> omega
  have keyP (y : Fin n) : (y : ℕ) = t + 1 ∧ (y : ℕ) < σ.1 y ∧ (σ.1 y : ℕ) + 1 = u ↔
      (skip hPQ y : ℕ) = P + 1 ∧ (skip hPQ y : ℕ) < τ.1 (skip hPQ y) ∧
        (τ.1 (skip hPQ y) : ℕ) + 1 = Q := by
    have e2 := skip_val hPQ y
    have e4 := skip_val hPQ (σ.1 y)
    rw [h.old]
    split_ifs at e2 e4 <;> omega
  refine card_bij (fun z _ => if z = t then P else skip hPQ z) (fun z hz => ?_)
    (fun z _ w _ hzw => ?_) fun x hx => ?_
  · obtain ⟨y, hy⟩ := mem_stacked.1 hz
    split_ifs with hzt
    · rw [hzt, htu] at hy
      exact mem_erase.2 ⟨(skip_ne hPQ t).1.symm,
        mem_stacked.2 ⟨skip hPQ y, by rw [h.left]; exact (keyP y).1 hy⟩⟩
    · exact mem_erase.2 ⟨fun h' => hzt ((skip hPQ).injective h'),
        mem_stacked.2 ⟨skip hPQ y, (key z y hzt).1 hy⟩⟩
  · split_ifs at hzw with h1 h2 h2
    · rw [h1, h2]
    · exact absurd hzw.symm (skip_ne hPQ w).1
    · exact absurd hzw (skip_ne hPQ z).1
    · exact (skip hPQ).injective hzw
  · obtain ⟨hxt, hx⟩ := mem_erase.1 hx
    obtain ⟨w, hw⟩ := mem_stacked.1 hx
    rcases skip_cases hPQ w with rfl | rfl | ⟨y, rfl⟩
    · exact absurd (Fin.ext (by omega)) hxt
    · rw [h.right] at hw
      omega
    · rcases skip_cases hPQ x with rfl | rfl | ⟨z, rfl⟩
      · rw [h.left] at hw
        exact ⟨t, mem_stacked.2 ⟨y, by rw [htu]; exact (keyP y).2 hw⟩, ite_eq_left rfl⟩
      · rw [h.right] at hw
        omega
      · have hzt : z ≠ t := fun h' => hxt (by rw [h'])
        exact ⟨z, mem_stacked.2 ⟨y, (key z y hzt).2 hw⟩, ite_eq_right hzt⟩

/-! ### Counting linear chord diagrams of a fixed genus -/

-- The linear chord diagrams of genus `g` with `m` chords.
private def chordSet (g m : ℕ) : Finset (PartialChordDiagram (2 * m)) :=
  univ.filter fun σ => IsLinearChordDiagram m σ.1 ∧ σ.genus = g

private theorem arcCount_of_linear {m : ℕ} {σ : PartialChordDiagram (2 * m)}
    (h : IsLinearChordDiagram m σ.1) : σ.arcCount = m := by
  have h2 := GenusZero.two_mul_arcCount σ
  rw [filter_true_of_mem fun x _ => (h x).1, card_univ, Fintype.card_fin] at h2
  omega

private theorem Inserts.mem_chordSet_iff {g m : ℕ} {P Q : Fin (2 * m + 2)} {hPQ : P < Q}
    {σ : PartialChordDiagram (2 * m)} {τ : PartialChordDiagram (2 * m + 2)} (h : Inserts hPQ σ τ)
    (hb : τ.boundaryCount = σ.boundaryCount + 1) :
    σ ∈ chordSet g m ↔ τ ∈ chordSet g (m + 1) := by
  have hlin : IsLinearChordDiagram m σ.1 ↔ IsLinearChordDiagram (m + 1) τ.1 := by
    refine ⟨fun hσ (w : Fin (2 * m + 2)) => ⟨?_, GenusZero.sigma_sigma τ w⟩, fun hτ z =>
      ⟨fun hz => (hτ (skip hPQ z)).1 ((h.old z).trans (by rw [hz])), GenusZero.sigma_sigma σ z⟩⟩
    rcases skip_cases hPQ w with rfl | rfl | ⟨z, rfl⟩
    · exact h.left.trans_ne hPQ.ne'
    · exact h.right.trans_ne hPQ.ne
    · exact fun hz => (hσ z).1 ((skip hPQ).injective ((h.old z).symm.trans hz))
  simp only [chordSet, mem_filter, mem_univ, true_and]
  rw [hlin]
  refine and_congr_right fun hτ => ?_
  have h1 : σ.arcCount = m := arcCount_of_linear (hlin.2 hτ)
  have h2 : τ.arcCount = m + 1 := arcCount_of_linear (m := m + 1) hτ
  rw [PartialChordDiagram.genus, h1, show PartialChordDiagram.genus (n := 2 * (m + 1)) τ =
    (τ.arcCount + 1 - τ.boundaryCount) / 2 from rfl, h2, hb, Nat.add_sub_add_right]

-- Those with no `1`-arc `(i, i + 1)` for `i < t`; for `t = 2 * m` they have no `1`-arc.
private def noArcSet (g m t : ℕ) : Finset (PartialChordDiagram (2 * m)) :=
  (chordSet g m).filter fun σ => ∀ i : Fin (2 * m), (i : ℕ) < t → (σ.1 i : ℕ) ≠ i + 1

-- A diagram whose first `1`-arc is at `t` comes from inserting that arc.
private theorem card_noArcSet_step (g : ℕ) {m t : ℕ} (hm : 0 < m) (ht : t ≤ 2 * m) :
    #(noArcSet g (m + 1) t) = #(noArcSet g (m + 1) (t + 1)) + #(noArcSet g m (t - 1)) := by
  let P : Fin (2 * m + 2) := ⟨t, by omega⟩
  let Q : Fin (2 * m + 2) := ⟨t + 1, by omega⟩
  have hP : (P : ℕ) = t := rfl
  have hQ : (Q : ℕ) = t + 1 := rfl
  have hPQ : P < Q := Fin.lt_def.2 (by omega)
  rw [← card_filter_add_card_filter_not (s := noArcSet g (m + 1) t)
    (fun τ : PartialChordDiagram (2 * m + 2) => τ.1 P ≠ Q)]
  refine congrArg₂ (· + ·) (congrArg card (Finset.ext fun τ => ?_)) ?_
  · simp only [noArcSet, mem_filter, and_assoc]
    refine and_congr_right fun _ => ⟨fun h i hi hi' => ?_, fun h => ⟨fun i hi => h i (by omega),
      fun h' => h P (Nat.lt_succ_self t) (congrArg Fin.val h')⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact h.1 i hi hi'
    · obtain rfl : i = P := Fin.ext hi
      exact h.2 (Fin.ext hi')
  · symm
    refine card_eq_of_inserts hPQ _ _ (fun τ hτ => not_not.1 (mem_filter.1 hτ).2) fun σ τ h => ?_
    simp only [noArcSet, mem_filter, not_not]
    rw [← h.mem_chordSet_iff (h.boundaryCount_arc (by omega) (by omega)), h.left]
    simp only [and_true]
    refine and_congr_right fun _ => ⟨fun hσ i hi => ?_, fun hτ i hi => ?_⟩
    · obtain ⟨z, hz⟩ : ∃ z, skip hPQ z = i :=
        ((skip_cases hPQ i).resolve_left fun h => by rw [h] at hi; omega).resolve_left
          fun h => by rw [h] at hi; omega
      have e1 := skip_val hPQ z
      have e2 := skip_val hPQ (σ.1 z)
      have := hσ z
      rw [← hz] at hi ⊢
      rw [show τ.1 (skip hPQ z) = _ from h.old z]
      split_ifs at e1 e2 <;> omega
    · have e1 := skip_val hPQ i
      have e2 := skip_val hPQ (σ.1 i)
      have : (τ.1 (skip hPQ i) : ℕ) ≠ skip hPQ i + 1 := hτ (skip hPQ i) (by
        rw [e1, ite_eq_left (by omega)]; omega)
      rw [h.old] at this
      split_ifs at e1 e2 <;> omega

private theorem mem_noArcSet_iff {g m : ℕ} {σ : PartialChordDiagram (2 * m)} :
    σ ∈ noArcSet g m (2 * m) ↔ σ ∈ chordSet g m ∧ ∀ i, (σ.1 i : ℕ) ≠ i + 1 := by
  simp only [noArcSet, mem_filter]
  exact and_congr_right fun _ => ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

-- The diagrams without `1`-arcs that have `k` stacked pairs.
private def stackedSet (g m k : ℕ) : Finset (PartialChordDiagram (2 * m)) :=
  (noArcSet g m (2 * m)).filter fun σ => #(stacked σ) = k

private theorem card_stackedSet_zero (g m : ℕ) : #(stackedSet g m 0) = shapeCount g m := by
  refine congrArg card (Finset.ext fun σ => ?_)
  have h : HasMinArcLength 2 σ ↔ ∀ i, (σ.1 i : ℕ) ≠ i + 1 := by
    simp only [HasMinArcLength, Fin.lt_def]
    exact ⟨fun h i hi => by have := h i (by omega); omega, fun h i hi => by have := h i; omega⟩
  simp only [stackedSet, mem_filter, mem_noArcSet_iff, chordSet, mem_univ, true_and,
    card_eq_zero, IsShape, h, stacked, filter_eq_empty_iff, true_implies, not_and]
  tauto

-- `(t, u)` is a chord of `σ`; and the stacked pair of `τ` that a chord inserted just inside
-- `(t, u)` makes with it.
private abbrev IsChord {n : ℕ} (σ : PartialChordDiagram n) (p : Fin n × Fin n) : Prop :=
  p.1 < p.2 ∧ σ.1 p.1 = p.2

private abbrev IsDouble {n : ℕ} (τ : PartialChordDiagram (n + 2)) (p : Fin n × Fin n) : Prop :=
  p.1 < p.2 ∧ τ.1 p.1.succ.castSucc = p.2.succ.castSucc ∧ τ.1 p.1.castSucc.castSucc = p.2.succ.succ

private theorem card_isChord {n : ℕ} (σ : PartialChordDiagram n) :
    #{p | IsChord σ p} = σ.arcCount := by
  refine card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp q hq h => ?_) fun i hi =>
    ⟨(i, σ.1 i), mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2, rfl⟩, rfl⟩
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hp).2
    exact mem_filter.2 ⟨mem_univ _, by rwa [h2]⟩
  · exact Prod.ext h (by rw [← (mem_filter.1 hp).2.2, ← (mem_filter.1 hq).2.2, h])

private theorem card_isDouble {n : ℕ} (τ : PartialChordDiagram (n + 2))
    (hτ : ∀ x, (τ.1 x : ℕ) ≠ x + 1) : #{p | IsDouble τ p} = #(stacked τ) := by
  refine card_bij (fun p _ => p.1.castSucc.castSucc) (fun p hp => ?_) (fun p hp q hq h => ?_)
    fun x hx => ?_
  · obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hp).2
    refine mem_stacked.2 ⟨p.1.succ.castSucc, by simp, ?_, by rw [h2, h3]; simp⟩
    rw [h2]
    simpa using h1
  · have h1 := (mem_filter.1 hp).2.2.2
    rw [h, (mem_filter.1 hq).2.2.2] at h1
    exact Prod.ext (by simpa using h) (by simpa using h1.symm)
  · obtain ⟨y, h1, h2, h3⟩ := mem_stacked.1 hx
    have := (τ.1 x).isLt
    have := hτ y
    refine ⟨(⟨x, by omega⟩, ⟨τ.1 x - 2, by omega⟩), mem_filter.2 ⟨mem_univ _,
      Fin.lt_def.2 (by simp only; omega), ?_, ?_⟩, Fin.ext rfl⟩
    · rw [show (Fin.castSucc (Fin.succ ⟨(x : ℕ), _⟩) : Fin (n + 2)) = y from Fin.ext h1.symm]
      exact Fin.ext (by simp; omega)
    · exact Fin.ext (by simp; omega)

-- Double counting over the chords of the smaller diagrams.
private theorem card_stackedSet_step (g m k : ℕ) :
    (k + 1) * #(stackedSet g (m + 1) (k + 1)) = m * #(stackedSet g m k) := by
  let B : Finset (PartialChordDiagram (2 * m + 2)) := stackedSet g (m + 1) (k + 1)
  have hfib (p : Fin (2 * m) × Fin (2 * m)) :
      #{σ ∈ stackedSet g m k | IsChord σ p} = #{τ ∈ B | IsDouble τ p} := by
    obtain ⟨t, u⟩ := p
    by_cases htu : t < u
    swap
    · rw [filter_false_of_mem fun σ _ h => htu h.1, filter_false_of_mem fun τ _ h => htu h.1]
      rfl
    have ht : (t.succ.castSucc : ℕ) = t + 1 := rfl
    have hu : (u.succ.castSucc : ℕ) = u + 1 := rfl
    have hPQ : t.succ.castSucc < u.succ.castSucc := by simpa using htu
    refine card_eq_of_inserts hPQ _ _ (fun τ hτ => (mem_filter.1 hτ).2.2.1) fun σ τ h => ?_
    have hchord : IsChord σ (t, u) ↔ IsDouble τ (t, u) := by
      have e1 := skip_val hPQ t
      have e2 := skip_val hPQ (σ.1 t)
      dsimp only [IsChord, IsDouble]
      rw [show t.castSucc.castSucc = skip hPQ t from Fin.ext (by
        rw [e1, ite_eq_left (by omega)]; rfl), h.old, Fin.ext_iff, Fin.ext_iff (a := skip hPQ _),
        e2, Fin.val_succ, Fin.val_succ, Fin.lt_def]
      refine and_congr_right fun hlt => ⟨fun h' => ⟨h.left, ?_⟩, fun h' => ?_⟩
      · split_ifs <;> omega
      · have := h'.2
        split_ifs at this <;> omega
    rw [mem_filter, mem_filter, ← hchord]
    refine and_congr_left fun hσ => ?_
    have htu' : σ.1 t = u := hσ.2
    simp only [B, stackedSet, mem_filter]
    rw [mem_noArcSet_iff, mem_noArcSet_iff, ← h.mem_chordSet_iff
      (h.boundaryCount_parallel htu' ht hu), show #(stacked (n := 2 * (m + 1)) τ) = _ from
      h.card_stacked htu' ht hu, Nat.add_right_cancel_iff]
    refine and_congr_left fun _ => and_congr_right fun _ => ⟨fun h0 (w : Fin (2 * m + 2)) => ?_,
      fun h0 z hz => ?_⟩
    · have h1 := h0 t
      rw [htu'] at h1
      rcases skip_cases hPQ w with rfl | rfl | ⟨z, rfl⟩
      · rw [h.left]; omega
      · rw [h.right]; omega
      · have h2 := h0 z
        have e1 := skip_val hPQ z
        have e2 := skip_val hPQ (σ.1 z)
        rw [h.old]
        split_ifs at e1 e2 <;> omega
    · have h1 : (τ.1 (skip hPQ z) : ℕ) ≠ skip hPQ z + 1 := h0 (skip hPQ z)
      have h2 : (τ.1 t.succ.castSucc : ℕ) ≠ t.succ.castSucc + 1 := h0 t.succ.castSucc
      have h3 : (z : ℕ) = t → (σ.1 z : ℕ) = u := fun h => by rw [Fin.ext h, htu']
      have h4 : (σ.1 z : ℕ) = u → (z : ℕ) = t := fun h =>
        congrArg Fin.val (σ.1.injective ((Fin.ext h).trans htu'.symm))
      have e1 := skip_val hPQ z
      have e2 := skip_val hPQ (σ.1 z)
      rw [h.old] at h1
      rw [h.left] at h2
      split_ifs at e1 e2 <;> omega
  have h1 : ∑ σ ∈ stackedSet g m k, #{p | IsChord σ p} = ∑ τ ∈ B, #{p | IsDouble τ p} := by
    simp only [card_filter _ univ]
    rw [sum_comm, sum_comm (s := B)]
    simp only [← card_filter]
    exact sum_congr rfl fun p _ => hfib p
  have h2 : ∑ σ ∈ stackedSet g m k, #{p | IsChord σ p} = #(stackedSet g m k) * m :=
    sum_const_nat fun σ hσ => by
      have := (mem_filter.1 (mem_noArcSet_iff.1 (mem_filter.1 hσ).1).1).2.1
      rw [card_isChord, arcCount_of_linear this]
  have h3 : ∑ τ ∈ B, #{p | IsDouble τ p} = #B * (k + 1) := sum_const_nat fun τ hτ => by
    rw [card_isDouble τ (mem_noArcSet_iff.1 (mem_filter.1 hτ).1).2, (mem_filter.1 hτ).2]
  rw [mul_comm, mul_comm m]
  exact h3.symm.trans (h1.symm.trans h2)

/-! ### Binomial sums -/

-- The contribution of one `κ_g(n)` to the number of diagrams without `1`-arcs.
private theorem sum_chord_transform (m n : ℕ) :
    ∑ k ∈ range (m + 1), (-1 : ℚ) ^ k * (2 * m - k).choose k *
      ((m - k).centralBinom * (m - k).choose n / n.centralBinom) = (m + n).choose (2 * n) := by
  rcases Nat.lt_or_ge m n with hmn | hmn
  · rw [Nat.choose_eq_zero_of_lt (by omega), sum_eq_zero fun k _ => by
      rw [Nat.choose_eq_zero_of_lt (by omega : m - k < n)]; simp]
    simp
  have hterm (k : ℕ) (hk : k ≤ m) : (2 * m - k).choose k * ((m - k).centralBinom *
      (m - k).choose n) = m.choose n * ((m - n).choose k * (2 * m - k).choose m) := by
    have h1 := Nat.choose_mul (n := 2 * m - k) hk
    rw [show 2 * m - k - k = 2 * (m - k) by omega, ← Nat.centralBinom_eq_two_mul_choose] at h1
    have h2 : m.choose k * (m - k).choose n = m.choose n * (m - n).choose k := by
      have e1 := Nat.choose_mul (n := m) (Nat.le_add_left k n)
      have e2 := Nat.choose_mul (n := m) (Nat.le_add_right n k)
      rw [Nat.add_sub_cancel] at e1
      rw [Nat.add_sub_cancel_left] at e2
      rw [← e1, ← e2, Nat.choose_symm_add]
    rw [← mul_assoc, ← h1, mul_assoc, h2]
    ring
  have hsum : ∑ k ∈ range (m + 1), ((m - n).choose k : ℤ) * (-1) ^ k * (2 * m - k).choose m =
      (m + n).choose n := by
    have h := alternating_sum_choose_mul_choose_sub_of_le_of_pos (ℓ := m - n) (n := 2 * m) (s := n)
      (by omega) le_rfl
    rw [mul_one, Nat.sub_add_cancel hmn, Nat.sub_self, mul_zero, zero_add,
      show 2 * m - (m - n) = m + n by omega] at h
    rw [← h]
    exact (sum_subset (range_mono (by omega)) fun k _ hk => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]; simp).symm
  have hfin : (m.choose n : ℚ) * (m + n).choose n = (m + n).choose (2 * n) * n.centralBinom := by
    have := Nat.choose_mul (n := m + n) (show n ≤ 2 * n by omega)
    rw [Nat.add_sub_cancel, show 2 * n - n = n by omega,
      ← Nat.centralBinom_eq_two_mul_choose] at this
    rw [mul_comm]
    exact_mod_cast this.symm
  have hn : (n.centralBinom : ℚ) ≠ 0 := by exact_mod_cast n.centralBinom_ne_zero
  rw [← mul_div_cancel_right₀ (((m + n).choose (2 * n) : ℕ) : ℚ) hn, ← hfin,
    ← Int.cast_natCast ((m + n).choose n), ← hsum, Int.cast_sum, mul_sum, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have : ((2 * m - k).choose k : ℚ) * ((m - k).centralBinom * (m - k).choose n) =
      m.choose n * ((m - n).choose k * (2 * m - k).choose m) := by
    exact_mod_cast hterm k (Nat.lt_succ_iff.1 (mem_range.1 hk))
  rw [mul_div_assoc', mul_assoc, this]
  push_cast
  ring

-- The contribution of one `κ_g(n)` to the numbers of shapes, summed over the stacked pairs.
private theorem sum_shape_transform {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∑ k ∈ range m, (m - 1).choose k * (if n ≤ m - k then (n + 1).choose (m - k - n) else 0) =
      (m + n).choose (2 * n) := by
  rcases Nat.lt_or_ge m n with hmn | hmn
  · rw [Nat.choose_eq_zero_of_lt (by omega), sum_eq_zero fun k _ => by
      rw [ite_eq_right (by omega), mul_zero]]
  · rw [Nat.choose_symm_of_eq_add (show m + n = 2 * n + (m - n) by omega),
      show m + n = m - 1 + (n + 1) by omega, Nat.add_choose_eq,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← sum_subset (range_mono (by omega : m - n + 1 ≤ m)) fun k _ hk => by
        rw [ite_eq_right (by simp at hk; omega), mul_zero]]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [ite_eq_left (by omega), show m - k - n = m - n - k by omega]

/-! ### The numbers of diagrams without `1`-arcs and of shapes -/

private theorem chordCount_eq_zero {g k : ℕ} (hg : 1 ≤ g) (hk : k < 2 * g) :
    chordCount g k = 0 := by
  have h := chordCount_eq_sum hg k
  rw [sum_eq_zero fun n hn => by
    rw [Nat.choose_eq_zero_of_lt (hk.trans_le (mem_Ico.1 hn).1)]; simp] at h
  exact_mod_cast h

private theorem card_noArcSet {g : ℕ} (hg : 1 ≤ g) (t : ℕ) : ∀ m : ℕ, t + 1 ≤ 2 * m →
    (#(noArcSet g m t) : ℚ) =
      ∑ k ∈ range (m + 1), (-1 : ℚ) ^ k * (t + 1 - k).choose k * chordCount g (m - k) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro m ht
  rcases t with _ | t
  · rw [sum_range_succ', sum_eq_zero fun k _ => by
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 + 1 - (k + 1) < k + 1)]; simp]
    simp [noArcSet, chordCount, chordSet]
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h (k : ℕ) : chordCount g (0 + 1 - k) = 0 := chordCount_eq_zero hg (by omega)
    have h0 : chordSet g (0 + 1) = ∅ := card_eq_zero.1 (h 0)
    simp [h, noArcSet, h0]
  have h1 := ih t (by omega) (m + 1) (by omega)
  have h2 := ih (t - 1) (by omega) m (by omega)
  have h3 := congrArg (Nat.cast (R := ℚ)) (card_noArcSet_step g hm (by omega : t ≤ 2 * m))
  rw [Nat.cast_add] at h3
  rw [eq_sub_of_add_eq h3.symm, h1, h2, sum_range_succ' _ (m + 1), sum_range_succ' _ (m + 1),
    add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have h4 : (t + 1 - k).choose (k + 1) = (t - k).choose k + (t - k).choose (k + 1) := by
    rcases Nat.lt_or_ge t k with h | h
    · simp [Nat.choose_eq_zero_of_lt, show t + 1 - k < k + 1 by omega, show t - k < k by omega,
        show t - k < k + 1 by omega]
    · rw [show t + 1 - k = t - k + 1 by omega, Nat.choose_succ_succ]
  have h5 : (t - 1 + 1 - k).choose k = (t - k).choose k := by
    rcases k with _ | k
    · simp
    · rcases t with _ | t
      · simp [Nat.choose_eq_zero_of_lt]
      · rfl
  rw [Nat.add_sub_add_right, Nat.add_sub_add_right, Nat.add_sub_add_right, h4, h5]
  push_cast
  ring

private theorem card_noArcSet_eq_sum {g m : ℕ} (hg : 1 ≤ g) (hm : 0 < m) :
    (#(noArcSet g m (2 * m)) : ℚ) =
      ∑ n ∈ Ico (2 * g) (3 * g), kappa g n * (m + n).choose (2 * n) := by
  have h : noArcSet g m (2 * m) = noArcSet g m (2 * m - 1) :=
    filter_congr fun σ _ => ⟨fun h i hi => h i (by omega), fun h i hi => by
      have := h i
      have := (σ.1 i).isLt
      omega⟩
  rw [h, card_noArcSet hg _ m (by omega), Nat.sub_add_cancel (by omega)]
  simp only [chordCount_eq_sum hg, mul_sum, ← sum_chord_transform]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun k _ => by ring

private theorem card_stackedSet (g k : ℕ) : ∀ m : ℕ, 0 < m →
    #(stackedSet g m k) = (m - 1).choose k * shapeCount g (m - k) := by
  induction k with
  | zero => intro m _; simp [card_stackedSet_zero]
  | succ k ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h := card_stackedSet_step g m k
    refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) (h.trans ?_)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h2 := Nat.add_one_mul_choose_eq (m - 1) k
      rw [Nat.sub_add_cancel hm] at h2
      rw [ih m hm, Nat.add_sub_cancel, Nat.add_sub_add_right, ← mul_assoc, h2]
      ring

private theorem card_noArcSet_eq_sum_shapeCount (g : ℕ) {m : ℕ} (hm : 0 < m) :
    #(noArcSet g m (2 * m)) = ∑ k ∈ range m, (m - 1).choose k * shapeCount g (m - k) := by
  rw [card_eq_sum_card_fiberwise (f := fun σ => #(stacked σ)) (t := range (2 * m + 1))
      fun σ _ => mem_coe.2 (mem_range.2 (Nat.lt_succ_iff.2 ((card_le_univ _).trans (by simp)))),
    ← sum_subset (range_mono (by omega : m ≤ 2 * m + 1)) fun k _ hk => ?_]
  · exact sum_congr rfl fun k _ => card_stackedSet g k m hm
  · refine (card_stackedSet g k m hm).trans ?_
    rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega), zero_mul]

private theorem shapeCount_eq_sum {g : ℕ} (hg : 1 ≤ g) (m : ℕ) :
    (shapeCount g m : ℚ) = ∑ n ∈ Ico (2 * g) (3 * g),
      kappa g n * ((if n ≤ m then (n + 1).choose (m - n) else 0 : ℕ) : ℚ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : chordSet g 0 = ∅ := card_eq_zero.1 (chordCount_eq_zero hg (by omega))
    rw [← card_stackedSet_zero, stackedSet, noArcSet, h0, sum_eq_zero fun n hn => by
      rw [ite_eq_right (by have := (mem_Ico.1 hn).1; omega)]; simp]
    rfl
  let F (j : ℕ) : ℚ := ∑ n ∈ Ico (2 * g) (3 * g),
    kappa g n * ((if n ≤ j then (n + 1).choose (j - n) else 0 : ℕ) : ℚ)
  have h : ∑ k ∈ range m, ((m - 1).choose k : ℚ) * shapeCount g (m - k) =
      ∑ k ∈ range m, ((m - 1).choose k : ℚ) * F (m - k) := by
    have h1 := card_noArcSet_eq_sum hg hm
    rw [card_noArcSet_eq_sum_shapeCount g hm] at h1
    push_cast at h1
    rw [h1]
    simp only [F, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [← sum_shape_transform hm (by have := (mem_Ico.1 hn).1; omega : 0 < n), Nat.cast_sum,
      mul_sum]
    exact sum_congr rfl fun k _ => by rw [Nat.cast_mul]; ring
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [sum_range_succ', sum_range_succ', sum_congr rfl fun k _ => by
    rw [ih (m + 1 - (k + 1)) (by omega)]] at h
  simpa only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] using add_left_cancel h

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures

namespace WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures

/-- **Shapes are counted by the Huang–Reidys polynomial** (Li–Reidys 2016, Theorem 4): for
`g ≥ 1`, the
generating function of shapes of genus `g` is
`𝐒_g(x) = ∑_{n=2g}^{3g-1} κ_g(n) xⁿ (1 + x)^{n+1}`, that is
`shapeSeries g = shapeFormula g`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 4, attributed there to F. Huang and C. M. Reidys, *Shapes of
topological RNA structures*, Math. Biosci. 270 (2015). -/
public theorem shapeSeries_eq_shapeFormula {g : ℕ} (hg : 1 ≤ g) :
    shapeSeries g = (shapeFormula g : PowerSeries ℚ) := by
  ext m
  rw [shapeSeries, PowerSeries.coeff_mk, shapeCount_eq_sum hg, Polynomial.coeff_coe, shapeFormula,
    Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', add_comm 1,
    Polynomial.coeff_X_add_one_pow]
  split_ifs <;> simp

end WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted
