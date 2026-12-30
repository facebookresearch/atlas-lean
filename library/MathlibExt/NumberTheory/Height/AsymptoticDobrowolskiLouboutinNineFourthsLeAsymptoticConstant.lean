/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.AsymptoticDobrowolski
public import MathlibExt.NumberTheory.Height.StewartDegreeBound
import MathlibExt.LinearAlgebra.Matrix.HadamardDeterminant
import MathlibExt.NumberTheory.PrimeCounting.PrimePrimeRatio
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Taylor
import MathlibExt.FieldTheory.IsAlgClosed.ExtendAutomorphism
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.PrimeCounting

/-!
# Louboutin's asymptotic lower bound for Mahler measure

We prove `louboutin_nine_fourths_le_asymptoticConstant` with a confluent Vandermonde
determinant at powers of the conjugates. Linear weights on the primes give the coefficient
`9/4` via the prime number theorem.
-/

namespace MathlibExt.NumberTheory.AsymptoticDobrowolski

open Polynomial Finset Matrix

/-- The polynomials of the Newton interpolation basis are monic of the expected degree. -/
private theorem monic_natDegree_newton {n : ℕ} (v : Fin n → ℂ) (s : Finset (Fin n)) :
    (∏ j ∈ s, (X - C (v j))).Monic ∧ (∏ j ∈ s, (X - C (v j))).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hm := monic_X_sub_C (v j)
    exact ⟨hm.mul ih.1, by rw [hm.natDegree_mul ih.1, natDegree_X_sub_C, ih.2, Nat.add_comm]⟩

/-- Changing from monomial columns to a monic polynomial basis preserves the determinant. -/
private theorem det_taylor_basis {n : ℕ} (v : Fin n → ℂ) (k : Fin n → ℕ)
    (f : Fin n → ℂ[X]) (hf : ∀ j, (f j).Monic) (hd : ∀ j, (f j).natDegree = j) :
    (Matrix.of fun i j => (taylor (v i) (f j)).coeff (k i)).det =
      (Matrix.of fun i (j : Fin n) => (taylor (v i) (X ^ (j : ℕ))).coeff (k i)).det := by
  let A : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i (j : Fin n) => (taylor (v i) (X ^ (j : ℕ))).coeff (k i)
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (f j).coeff i
  have hB : B.IsUpperTriangular := fun i j h =>
    coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact h)
  have hdetB : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hB]
    refine Finset.prod_eq_one fun j _ => ?_
    change (f j).coeff (j : ℕ) = 1
    rw [← hd j, (hf j).coeff_natDegree]
  have hprod : A * B = Matrix.of fun i j => (taylor (v i) (f j)).coeff (k i) := by
    ext i j
    have hsum : f j = ∑ l : Fin n, C ((f j).coeff l) * X ^ (l : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (fun l => C ((f j).coeff l) * X ^ l)]
      conv_lhs => rw [(f j).as_sum_range_C_mul_X_pow, hd j]
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro l hl hlj
      rw [mem_range, not_lt] at hlj
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hd j]; omega), C_0, zero_mul]
    rw [Matrix.mul_apply]
    change (∑ l : Fin n, (taylor (v i) (X ^ (l : ℕ))).coeff (k i) * (f j).coeff l) =
      (taylor (v i) (f j)).coeff (k i)
    conv_rhs => rw [hsum]
    simp only [map_sum, taylor_mul, taylor_C]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_C_mul, mul_comm]
  rw [← hprod, Matrix.det_mul, hdetB, mul_one]

/-- A translated Newton polynomial factors into the zero-node power and the other factors. -/
private theorem taylor_newton {n : ℕ} (v : Fin n → ℂ) (z : ℂ) (s : Finset (Fin n)) :
    taylor z (∏ j ∈ s, (X - C (v j))) =
      X ^ (s.filter fun j => v j = z).card *
        ∏ j ∈ s with v j ≠ z, (X + C (z - v j)) := by
  classical
  have hfactor (j : Fin n) : taylor z (X - C (v j)) = X + C (z - v j) := by
    rw [map_sub, taylor_X, taylor_C, map_sub, add_sub_assoc]
  have hprod : taylor z (∏ j ∈ s, (X - C (v j))) =
      ∏ j ∈ s, (X + C (z - v j)) := by
    induction s using Finset.induction_on with
    | empty => simp [taylor_apply]
    | insert j s hj ih => rw [prod_insert hj, prod_insert hj, taylor_mul, hfactor, ih]
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not s (fun j => v j = z)]
  congr 1
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [(Finset.mem_filter.mp hj).2]

open scoped Classical in
/-- The confluent determinant is the product of differences between unequal nodes.
The order of the derivative at a node counts its preceding occurrences. -/
private theorem det_confluent {n : ℕ} (v : Fin n → ℂ) :
    (Matrix.of fun i (j : Fin n) =>
      (taylor (v i) (X ^ (j : ℕ))).coeff ((Iio i).filter fun l => v l = v i).card).det =
      ∏ i, ∏ l ∈ Iio i with v l ≠ v i, (v i - v l) := by
  let k (i : Fin n) := ((Iio i).filter fun l => v l = v i).card
  let f (j : Fin n) : ℂ[X] := ∏ l ∈ Iio j, (X - C (v l))
  have hf (j : Fin n) : (f j).Monic := (monic_natDegree_newton v (Iio j)).1
  have hd (j : Fin n) : (f j).natDegree = j := by
    simp [f, (monic_natDegree_newton v (Iio j)).2]
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (taylor (v i) (f j)).coeff (k i)
  have hM : M.IsLowerTriangular := by
    intro i j hij
    change (taylor (v i) (f j)).coeff (k i) = 0
    have hss : insert i ((Iio i).filter fun l => v l = v i) ⊆
        (Iio j).filter fun l => v l = v i := by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact Finset.mem_filter.mpr ⟨mem_Iio.mpr hij, rfl⟩
      · obtain ⟨hlt, heq⟩ := Finset.mem_filter.mp hl
        exact Finset.mem_filter.mpr ⟨mem_Iio.mpr ((mem_Iio.mp hlt).trans hij), heq⟩
    have hc := Finset.card_le_card hss
    rw [Finset.card_insert_of_notMem (by simp)] at hc
    have hlt : k i < ((Iio j).filter fun l => v l = v i).card := by
      dsimp only [k]
      omega
    dsimp only [f]
    rw [taylor_newton, coeff_X_pow_mul']
    simp [hlt.not_ge]
  change (Matrix.of fun i (j : Fin n) => (taylor (v i) (X ^ (j : ℕ))).coeff (k i)).det = _
  rw [← det_taylor_basis v k f hf hd]
  change M.det = _
  trans ∏ i, M i i
  · exact Matrix.det_of_isLowerTriangular M hM
  · refine Finset.prod_congr rfl fun i _ => ?_
    change (taylor (v i) (f i)).coeff (k i) = _
    dsimp only [f]
    rw [taylor_newton, coeff_X_pow_mul']
    have hki : ((Iio i).filter fun j => v j = v i).card = k i := rfl
    rw [hki]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_eval_zero, eval_prod]
    simp

/-- A Taylor coefficient of a monomial has a uniform bound in terms of the node modulus. -/
private theorem norm_taylor_monomial_le {n : ℕ} (j : Fin n) (z : ℂ) (k : ℕ) :
    ‖(taylor z (X ^ (j : ℕ))).coeff k‖ ≤ (n : ℝ) ^ k * (max 1 ‖z‖) ^ (n - 1) := by
  have hchoose : (j : ℕ).choose k ≤ n ^ k :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left j.isLt.le _)
  calc
    ‖(taylor z (X ^ (j : ℕ))).coeff k‖ = ((j : ℕ).choose k : ℝ) * ‖z‖ ^ ((j : ℕ) - k) := by
      rw [taylor_coeff, ← monomial_one_right_eq_X_pow, hasseDeriv_monomial, mul_one, eval_monomial]
      simp only [norm_mul, norm_natCast, norm_pow]
    _ ≤ (n : ℝ) ^ k * (max 1 ‖z‖) ^ (n - 1) := by
      apply mul_le_mul (by exact_mod_cast hchoose) _ (by positivity) (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))

/-- Hadamard's inequality bounds the square of the Taylor evaluation determinant. -/
private theorem norm_det_taylor_sq_le {n : ℕ} (v : Fin n → ℂ) (k : Fin n → ℕ) :
    ‖(Matrix.of fun i (j : Fin n) => (taylor (v i) (X ^ (j : ℕ))).coeff (k i)).det‖ ^ 2 ≤
      (n : ℝ) ^ (∑ i, (2 * k i + 1)) * (∏ i, max 1 ‖v i‖) ^ (2 * (n - 1)) := by
  let A : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => (taylor (v i) (X ^ (j : ℕ))).coeff (k i)
  let B (i : Fin n) := (n : ℝ) ^ (2 * k i + 1) * (max 1 ‖v i‖) ^ (2 * (n - 1))
  have hrow (i : Fin n) : ∑ j : Fin n, Complex.normSq (A i j) ≤ B i := by
    calc
      ∑ j : Fin n, Complex.normSq (A i j)
          ≤ ∑ _j : Fin n, ((n : ℝ) ^ k i * (max 1 ‖v i‖) ^ (n - 1)) ^ 2 := by
            apply Finset.sum_le_sum
            intro j _
            rw [Complex.normSq_eq_norm_sq]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_taylor_monomial_le j (v i) (k i)) 2
      _ = B i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [B]
        rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ, mul_comm (2 : ℕ) (k i),
          mul_comm (2 : ℕ) (n - 1)]
        ring
  have hH := MathlibExt.LinearAlgebra.Matrix.HadamardDeterminant.hadamard_determinant_inequality A
  have hsqrt :
      (∏ i : Fin n, √(∑ j : Fin n, Complex.normSq (A i j))) ^ 2 =
        ∏ i : Fin n, ∑ j : Fin n, Complex.normSq (A i j) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt
      (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A i j))
  calc
    ‖A.det‖ ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, Complex.normSq (A i j) :=
      hsqrt ▸ pow_le_pow_left₀ (norm_nonneg _) hH 2
    _ ≤ ∏ i, B i :=
      Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
        (fun i _ => hrow i)
    _ = _ := by
      simp only [B, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum]

/-- Distinct prime collisions give independent choices among conjugates. -/
private theorem two_pow_card_le_of_pow_collisions {K : Type*} [Field K] {a : K}
    (ha : a ≠ 0) (roots : Finset K) (ha_mem : a ∈ roots) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ ∃ σ : K ≃+* K,
      (∀ x ∈ roots, σ x ∈ roots) ∧ σ a ≠ a ∧ (σ a) ^ p = a ^ p) :
    2 ^ s.card ≤ roots.card := by
  classical
  have hex : ∃ t ⊆ roots, 2 ^ s.card ≤ t.card ∧
      ∀ x ∈ t, x ^ (∏ p ∈ s, p) = a ^ (∏ p ∈ s, p) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨{a}, Finset.singleton_subset_iff.mpr ha_mem, by simp, ?_⟩
      simp
    | insert p s hp ih =>
      obtain ⟨hpp, σ, hσ, hσne, hσpow⟩ := hs p (mem_insert_self _ _)
      obtain ⟨t, ht, hcard, htp⟩ := ih fun q hq => hs q (mem_insert_of_mem hq)
      let P : ℕ := ∏ q ∈ s, q
      have hcop : p.Coprime P := by
        rw [Nat.coprime_prod_right_iff]
        intro q hq
        exact (Nat.coprime_primes hpp (hs q (mem_insert_of_mem hq)).1).mpr
          (fun heq => hp (heq ▸ hq))
      have hne : (σ a) ^ P ≠ a ^ P := by
        intro heq
        have pow_div_one {n : ℕ} (h : (σ a) ^ n = a ^ n) : (σ a / a) ^ n = 1 := by
          rw [div_pow, h, div_self (pow_ne_zero _ ha)]
        have ho := Nat.eq_one_of_dvd_coprimes hcop
          (orderOf_dvd_of_pow_eq_one (pow_div_one hσpow))
          (orderOf_dvd_of_pow_eq_one (pow_div_one heq))
        exact hσne ((div_eq_one_iff_eq ha).mp (orderOf_eq_one_iff.mp ho))
      have hdisj : Disjoint t (t.image σ) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
        apply hne
        calc
          (σ a) ^ P = (σ y) ^ P := by
            simpa only [map_pow] using congrArg σ (htp y hy).symm
          _ = a ^ P := htp _ hx
      refine ⟨t ∪ t.image σ, Finset.union_subset ht ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact hσ y (ht hy)
      · rw [Finset.card_insert_of_notMem hp, pow_succ, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ σ.injective]
        omega
      · intro x hx
        rw [Finset.prod_insert hp, mul_comm p, pow_mul, pow_mul]
        rcases Finset.mem_union.mp hx with hx | hx
        · rw [htp x hx]
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          have h : (σ y) ^ P = (σ a) ^ P := by
            simpa only [map_pow] using congrArg σ (htp y hy)
          rw [h, ← pow_mul, mul_comm P, pow_mul, hσpow, ← pow_mul, mul_comm, pow_mul]
  obtain ⟨t, ht, hcard, _⟩ := hex
  exact hcard.trans (Finset.card_le_card ht)

open IntermediateField in
/-- An automorphism of the complex field sends any specified conjugate to another. -/
private theorem exists_rat_algEquiv_of_conjugate {x y : ℂ} (hy : IsAlgebraic ℚ y)
    (hxy : aeval x (minpoly ℚ y) = 0) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ x = y := by
  have hx : IsAlgebraic ℚ x := ⟨minpoly ℚ y, minpoly.ne_zero hy.isIntegral, hxy⟩
  let L := algebraicClosure ℚ ℂ
  let x' : L := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  let y' : L := ⟨y, mem_algebraicClosure_iff.mpr hy⟩
  have h' : aeval x' (minpoly ℚ y') = 0 := by
    apply L.val.injective
    change L.val (aeval x' (minpoly ℚ y')) = L.val 0
    rw [← aeval_algHom_apply, map_zero, IntermediateField.minpoly_eq]
    exact hxy
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic y') h'
  obtain ⟨τ, hτ, _⟩ := Complex.exists_ringEquiv_restrict_eq σ.toRingEquiv
  let ρ : ℂ ≃ₐ[ℚ] ℂ := { τ with commutes' := fun q => by simp }
  exact ⟨ρ, (hτ x').trans (congrArg Subtype.val hσ)⟩

/-- Distinct positive powers of conjugates of a nontorsion element cannot coincide. -/
private theorem powers_ne_of_finite_orbit {K : Type*} [Field K] {x : K}
    (hx : x ≠ 0) (htors : ¬IsOfFinOrder x) (S : Set K) (hS : S.Finite)
    (hxS : x ∈ S) (σ : K ≃+* K) (hσ : ∀ y ∈ S, σ y ∈ S)
    {p q : ℕ} (hpq : p < q) :
    (σ x) ^ p ≠ x ^ q := by
  intro h
  have hmem (n : ℕ) : (σ : K → K)^[n] x ∈ S := by
    induction n with
    | zero => exact hxS
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hσ _ ih
  obtain ⟨a, b, hab, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem hS
  let m := b - a
  have hm : 0 < m := by dsimp [m]; omega
  have hb : b = a + m := by dsimp [m]; omega
  rw [hb, Function.iterate_add_apply] at heq
  have hperiod := (σ.injective.iterate a) heq
  have hiter (n : ℕ) : ((σ : K → K)^[n] x) ^ (p ^ n) = x ^ (q ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← map_pow, ih, map_pow,
        ← pow_mul, mul_comm, pow_mul, h, ← pow_mul, mul_comm, ← pow_succ]
  have heq' : x ^ (p ^ m) = x ^ (q ^ m) := by
    simpa only [← hperiod] using hiter m
  have hlt : p ^ m < q ^ m := Nat.pow_lt_pow_left hpq hm.ne'
  apply htors
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨q ^ m - p ^ m, by omega, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (p ^ m) hx)
  rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, heq']

open scoped Classical in
/-- The square of a confluent Vandermonde determinant counts both orders of each pair. -/
private theorem norm_det_confluent_sq {n : ℕ} (v : Fin n → ℂ) :
    ‖(Matrix.of fun i (j : Fin n) =>
      (taylor (v i) (X ^ (j : ℕ))).coeff ((Iio i).filter fun l => v l = v i).card).det‖ ^ 2 =
      ∏ i, ∏ j, (if v i = v j then 1 else ‖v i - v j‖) := by
  let D (i j : Fin n) := if v i = v j then 1 else ‖v i - v j‖
  have hsym (i j : Fin n) : D i j = D j i := by
    simp only [D, eq_comm (a := v i), norm_sub_rev (v i) (v j)]
  have hdiag (i : Fin n) : D i i = 1 := by simp [D]
  have hprod : (∏ i, ∏ j ∈ Iio i with v j ≠ v i, ‖v i - v j‖) =
      ∏ i, ∏ j ∈ Ioi i, D i j := by
    have hlo (i : Fin n) : (univ.filter fun j => j < i) = Iio i := by ext j; simp
    have hhi (i : Fin n) : (univ.filter fun j => i < j) = Ioi i := by ext j; simp
    calc
      ∏ i, ∏ j ∈ Iio i with v j ≠ v i, ‖v i - v j‖ =
          ∏ i, ∏ j, if j < i then D i j else 1 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_filter, hlo, Finset.prod_filter]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases h : v i = v j
        · simp [D, h]
        · simp [D, h, Ne.symm h]
      _ = ∏ j, ∏ i, if j < i then D j i else 1 := by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
        rw [hsym i j]
      _ = ∏ j, ∏ i ∈ Ioi j, D j i := by
        simp_rw [← Finset.prod_filter, hhi]
  rw [det_confluent v, norm_prod]
  simp_rw [norm_prod]
  rw [hprod, ← Finset.prod_pow]
  calc
    ∏ i, (∏ j ∈ Ioi i, D i j) ^ 2 = ∏ i, ∏ j ∈ Ioi i, D j i * D i j := by
      simp_rw [← Finset.prod_pow, sq, hsym]
    _ = ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), D i j := by
      rw [Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag]
      exact Finset.prod_congr rfl fun i _ =>
        Finset.prod_congr rfl fun j _ => hsym j i
    _ = ∏ i, ∏ j, D i j := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.compl_singleton, ← Finset.mul_prod_erase _ _ (mem_univ i), hdiag, one_mul]

/-- Summing the first odd numbers gives the square of the number of terms. -/
private theorem sum_odd_fin (n : ℕ) : (∑ j : Fin n, (2 * (j : ℕ) + 1)) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

open scoped Classical in
/-- The confluent Vandermonde estimate with any finite family of distinct nodes and weights. -/
private theorem prod_sub_pow_le {ι : Type*} [Fintype ι] (u : ι → ℂ)
    (hu : Function.Injective u) (w : ι → ℕ) :
    (∏ a, ∏ b, (if a = b then 1 else ‖u a - u b‖) ^ (w a * w b)) ≤
      ((∑ a, w a : ℕ) : ℝ) ^ (∑ a, w a ^ 2) *
        (∏ a, (max 1 ‖u a‖) ^ w a) ^ (2 * ((∑ a, w a) - 1)) := by
  let N := ∑ a, w a
  let Row := Σ a : ι, Fin (w a)
  have hN : Fintype.card Row = N := by simp [Row, N]
  let code (a : Row) : ℕ := ((Fintype.equivFin ι) a.1 : ℕ) * (N + 1) + a.2
  have hcode (a : Row) : (a.2 : ℕ) < N + 1 := by
    have hw : w a.1 ≤ N := single_le_sum (fun j _ => Nat.zero_le (w j)) (mem_univ a.1)
    exact a.2.isLt.trans (Nat.lt_succ_of_le hw)
  have hcinj : Function.Injective code := by
    intro a b heq
    have hdiv (c : Row) : code c / (N + 1) = ((Fintype.equivFin ι) c.1 : ℕ) := by
      unfold code
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (hcode c), add_zero]
    have hab : a.1 = b.1 := (Fintype.equivFin ι).injective
      (Fin.ext ((hdiv a).symm.trans ((congrArg (· / (N + 1)) heq).trans (hdiv b))))
    obtain ⟨a, i⟩ := a
    obtain ⟨b, j⟩ := b
    dsimp only at hab
    subst b
    have hij : (i : ℕ) = (j : ℕ) := by dsimp only [code] at heq; omega
    rw [Fin.ext hij]
  let instRowOrder : LinearOrder Row := LinearOrder.lift' code hcinj
  let e : Fin N ≃o Row := Fintype.orderIsoFinOfCardEq Row hN
  let v (i : Fin N) := u (e i).1
  let k (i : Fin N) := ((Iio i).filter fun j => v j = v i).card
  have hk (i : Fin N) : k i = ((e i).2 : ℕ) := by
    let emb : Fin (w (e i).1) ↪ Fin N :=
      ⟨fun j => e.symm ⟨(e i).1, j⟩, fun _ _ h => by
        have h' := e.symm.injective h
        exact eq_of_heq (Sigma.ext_iff.mp h').2⟩
    have heq : (Iio i).filter (fun j => v j = v i) = (Iio (e i).2).map emb := by
      ext j
      simp only [mem_filter, mem_Iio, mem_map, v, hu.eq_iff]
      constructor
      · rintro ⟨hj, he⟩
        have h' : e j < e i := e.strictMono hj
        change code (e j) < code (e i) at h'
        cases he' : e j with
        | mk a t =>
          rw [he'] at he h'
          dsimp only at he
          subst a
          have hlt : (t : ℕ) < ((e i).2 : ℕ) := by dsimp only [code] at h'; omega
          refine ⟨t, hlt, ?_⟩
          change e.symm ⟨(e i).1, t⟩ = j
          rw [← he', e.symm_apply_apply]
      · rintro ⟨l, hl, rfl⟩
        have hlt : (l : ℕ) < ((e i).2 : ℕ) := hl
        have hl' : (⟨(e i).1, l⟩ : Row) < e i := by
          change code ⟨(e i).1, l⟩ < code (e i)
          dsimp only [code]
          omega
        refine ⟨?_, ?_⟩
        · change e.symm ⟨(e i).1, l⟩ < i
          simpa only [e.symm_apply_apply] using e.symm.strictMono hl'
        · change (e (e.symm ⟨(e i).1, l⟩)).1 = (e i).1
          rw [e.apply_symm_apply]
    change ((Iio i).filter (fun j => v j = v i)).card = _
    rw [heq, Finset.card_map, Fin.card_Iio]
  have hsum : ∑ i, (2 * k i + 1) = ∑ a, w a ^ 2 := by
    simp_rw [hk]
    change (∑ i, (2 * ((e.toEquiv i).2 : ℕ) + 1)) = _
    rw [e.toEquiv.sum_comp (fun a : Row => 2 * (a.2 : ℕ) + 1)]
    simp only [Row, Fintype.sum_sigma, sum_odd_fin]
  have hnorm : ∏ i, max 1 ‖v i‖ = ∏ a, (max 1 ‖u a‖) ^ w a := by
    change (∏ i, max 1 ‖u (e.toEquiv i).1‖) = _
    rw [e.toEquiv.prod_comp (fun a : Row => max 1 ‖u a.1‖)]
    simp [Row, Fintype.prod_sigma]
  have hpair : ∏ i, ∏ j, (if v i = v j then 1 else ‖v i - v j‖) =
      ∏ a, ∏ b, (if a = b then 1 else ‖u a - u b‖) ^ (w a * w b) := by
    let f (a b : Row) := if a.1 = b.1 then 1 else ‖u a.1 - u b.1‖
    simp only [v, hu.eq_iff]
    change (∏ i, ∏ j, f (e i) (e j)) = _
    calc
      (∏ i, ∏ j, f (e i) (e j)) = ∏ i, ∏ b, f (e i) b :=
        Finset.prod_congr rfl fun i _ => e.toEquiv.prod_comp (f (e i))
      _ = ∏ a, ∏ b, f a b := e.toEquiv.prod_comp (fun a => ∏ b, f a b)
      _ = _ := by
        simp only [Row, Fintype.prod_sigma, f, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [← pow_mul, mul_comm]
  have h := norm_det_taylor_sq_le v k
  rw [← hpair, ← norm_det_confluent_sq v]
  simpa only [hsum, hnorm, N] using h

/-- The finite set of conjugates of a complex algebraic number. -/
private noncomputable def conjugates (α : ℂ) : Finset ℂ :=
  ((minpoly ℚ α).aroots ℂ).toFinset

private theorem mem_conjugates {α x : ℂ} (hα : IsIntegral ℚ α) :
    x ∈ conjugates α ↔ aeval x (minpoly ℚ α) = 0 := by
  simp [conjugates, minpoly.ne_zero hα]

private theorem card_conjugates {α : ℂ} (hα : IsIntegral ℚ α) :
    (conjugates α).card = (minpoly ℚ α).natDegree := by
  have hs := (minpoly.irreducible hα).separable
  dsimp only [conjugates]
  rw [aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots hs.map),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]

private theorem conjugates_stable (σ : ℂ ≃ₐ[ℚ] ℂ) {α x : ℂ} (hα : IsIntegral ℚ α)
    (hx : x ∈ conjugates α) : σ x ∈ conjugates α := by
  rw [mem_conjugates hα] at hx ⊢
  rw [aeval_algHom_apply, hx, map_zero]

private theorem minpoly_eq_of_mem_conjugates {α x : ℂ} (hα : IsIntegral ℚ α)
    (hx : x ∈ conjugates α) : minpoly ℚ α = minpoly ℚ x :=
  minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hα)
    ((mem_conjugates hα).mp hx) (minpoly.monic hα)

private theorem conj_orbit {α x y : ℂ} (hα : IsIntegral ℚ α) (hx : x ∈ conjugates α)
    (hy : y ∈ conjugates α) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ x = y := by
  have hy' : IsAlgebraic ℚ y := ⟨minpoly ℚ α, minpoly.ne_zero hα, (mem_conjugates hα).mp hy⟩
  apply exists_rat_algEquiv_of_conjugate hy'
  rw [← minpoly_eq_of_mem_conjugates hα hy]
  exact (mem_conjugates hα).mp hx

open scoped Classical in
/-- The total number of collision primes is at most the base-two logarithm of the degree. -/
private theorem two_pow_card_bad_primes_le {α : ℂ} (hα : IsIntegral ℚ α) (hα0 : α ≠ 0)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hbad : ∀ p ∈ s, ¬ Set.InjOn (fun x : ℂ => x ^ p) (conjugates α : Set ℂ)) :
    2 ^ s.card ≤ (minpoly ℚ α).natDegree := by
  rw [← card_conjugates hα]
  have ha : α ∈ conjugates α := (mem_conjugates hα).mpr (minpoly.aeval ℚ α)
  apply two_pow_card_le_of_pow_collisions hα0 (conjugates α) ha s
  intro p hp
  have hn := hbad p hp
  simp only [Set.InjOn, Finset.mem_coe, not_forall] at hn
  obtain ⟨x, hx, y, hy, hpowy, hxy⟩ := hn
  obtain ⟨σ, hσ⟩ := conj_orbit hα hx ha
  obtain ⟨τ, hτ⟩ := conj_orbit hα ha (conjugates_stable σ hα hy)
  refine ⟨hs p hp, τ.toRingEquiv, fun z hz => conjugates_stable τ hα hz, ?_, ?_⟩
  · change τ α ≠ α
    rw [hτ, ← hσ, ne_eq, σ.injective.eq_iff]
    exact fun he => hxy he.symm
  · change (τ α) ^ p = α ^ p
    rw [hτ, ← hσ, ← map_pow, ← map_pow, hpowy]

/-- If the exponents differ, the powers of two conjugates of a nontorsion element differ. -/
private theorem conjugate_powers_ne {α x y : ℂ} (hα : IsIntegral ℚ α) (hα0 : α ≠ 0)
    (hαroot : ¬IsOfFinOrder α) (hx : x ∈ conjugates α) (hy : y ∈ conjugates α)
    {p q : ℕ} (hpq : p < q) : x ^ p ≠ y ^ q := by
  obtain ⟨σ, hσ⟩ := conj_orbit hα hy hx
  obtain ⟨ρ, hρ⟩ := conj_orbit hα ((mem_conjugates hα).mpr (minpoly.aeval ℚ α)) hy
  have hy0 : y ≠ 0 := by simpa only [← hρ, ne_eq, map_eq_zero_iff ρ ρ.injective] using hα0
  have hyt : ¬IsOfFinOrder y := by
    rw [← hρ, isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, he⟩
    apply hαroot
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ρ.injective ?_⟩
    rwa [map_pow, map_one]
  rw [← hσ]
  exact powers_ne_of_finite_orbit hy0 hyt (conjugates α : Set ℂ)
    (conjugates α).finite_toSet hy σ.toRingEquiv (fun _ hz => conjugates_stable σ hα hz) hpq

/-- An integral polynomial evaluated at a full set of distinct roots has integral product. -/
private theorem exists_int_prod_eval {s : Finset ℂ} {P G : ℤ[X]} (hP : P.Monic)
    (hs : (P.map (Int.castRingHom ℂ)).roots = s.val) :
    ∃ k : ℤ, ∏ x ∈ s, (G.map (Int.castRingHom ℂ)).eval x = (k : ℂ) := by
  let Cint := Int.castRingHom ℂ
  refine ⟨P.resultant G P.natDegree G.natDegree, ?_⟩
  change _ = Cint _
  rw [← Polynomial.resultant_map_map, ← hP.natDegree_map Cint]
  rw [Polynomial.resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hP.map Cint).leadingCoeff, one_pow, one_mul, hs, Finset.prod_map_val]

private theorem roots_minpoly_int_power {α : ℂ} (hα : IsIntegral ℤ α) (p : ℕ)
    (hp : Set.InjOn (fun x : ℂ => x ^ p) (conjugates α : Set ℂ)) :
    ((minpoly ℤ (α ^ p)).map (Int.castRingHom ℂ)).roots =
      (conjugates α).val.map (fun x => x ^ p) := by
  have hint : IsIntegral ℚ (α ^ p) := (hα.pow p).tower_top
  have hmap : ((minpoly ℤ (α ^ p)).map (Int.castRingHom ℂ)) =
      (minpoly ℚ (α ^ p)).map (algebraMap ℚ ℂ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hα.pow p), Polynomial.map_map]
    congr 1
  rw [hmap]
  apply (Multiset.Nodup.ext (nodup_roots (minpoly.irreducible hint).separable.map)
    (Multiset.Nodup.map_on (fun x hx y hy he => hp hx hy he) (conjugates α).nodup)).mpr
  intro z
  rw [← aroots_def, mem_aroots, Multiset.mem_map]
  constructor
  · rintro ⟨_, hz⟩
    obtain ⟨σ, hσ⟩ := exists_rat_algEquiv_of_conjugate hint.isAlgebraic hz
    have hσz : σ.symm (α ^ p) = z := by simp [← hσ]
    refine ⟨σ.symm α, ?_, by simpa only [map_pow] using hσz⟩
    exact conjugates_stable σ.symm hα.tower_top
      ((mem_conjugates hα.tower_top).mpr (minpoly.aeval ℚ α))
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨σ, hσ⟩ := conj_orbit hα.tower_top
      ((mem_conjugates hα.tower_top).mpr (minpoly.aeval ℚ α)) hx
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [← hσ, ← map_pow σ, aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem one_le_prod_norm_eval {s : Finset ℂ} {P G : ℤ[X]} (hP : P.Monic)
    (hs : (P.map (Int.castRingHom ℂ)).roots = s.val)
    (hG : ∀ x ∈ s, (G.map (Int.castRingHom ℂ)).eval x ≠ 0) :
    1 ≤ ∏ x ∈ s, ‖(G.map (Int.castRingHom ℂ)).eval x‖ := by
  obtain ⟨k, hk⟩ := exists_int_prod_eval (G := G) hP hs
  have hk0 : k ≠ 0 := by
    intro he
    exact Finset.prod_ne_zero_iff.mpr hG (by simp [hk, he])
  rw [← norm_prod, hk, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hk0

/-- The Frobenius congruence gives a factor of the prime at every root of the base polynomial. -/
private theorem prime_pow_card_le_prod_norm_eval_power {s : Finset ℂ} {P : ℤ[X]}
    (hP : P.Monic) (hs : (P.map (Int.castRingHom ℂ)).roots = s.val)
    {q : ℕ} (hq : q.Prime)
    (hn : ∀ x ∈ s, (P.map (Int.castRingHom ℂ)).eval (x ^ q) ≠ 0) :
    (q : ℝ) ^ s.card ≤ ∏ x ∈ s, ‖(P.map (Int.castRingHom ℂ)).eval (x ^ q)‖ := by
  let instQPrime : Fact q.Prime := ⟨hq⟩
  let H := expand ℤ q P - P ^ q
  have hH : H.map (Int.castRingHom (ZMod q)) = 0 := by
    simp only [H, Polynomial.map_sub, map_expand, Polynomial.map_pow, ZMod.expand_card, sub_self]
  have hd : C (q : ℤ) ∣ H := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (H.coeff i) q).mp
    have hz := congrArg (fun F : (ZMod q)[X] => F.coeff i) hH
    simpa only [coeff_map, coeff_zero, eq_intCast] using hz
  obtain ⟨G, hG⟩ := hd
  let c := Int.castRingHom ℂ
  have heval (x : ℂ) (hx : x ∈ s) : (P.map c).eval (x ^ q) = (q : ℂ) * (G.map c).eval x := by
    have hx' : (P.map c).eval x = 0 := by
      apply (mem_roots (hP.map _).ne_zero).mp
      rw [hs]
      exact hx
    have hv := congrArg (fun F : ℤ[X] => (F.map c).eval x) hG
    simpa [H, c, map_expand, expand_eval, hx', zero_pow hq.ne_zero] using hv
  have hG' : ∀ x ∈ s, (G.map c).eval x ≠ 0 := by
    intro x hx hzero
    exact hn x hx (by rw [heval x hx, hzero, mul_zero])
  calc
    (q : ℝ) ^ s.card ≤ (q : ℝ) ^ s.card * ∏ x ∈ s, ‖(G.map c).eval x‖ :=
      le_mul_of_one_le_right (by positivity) (one_le_prod_norm_eval hP hs hG')
    _ = ∏ x ∈ s, ‖(P.map c).eval (x ^ q)‖ := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun x hx => by rw [heval x hx, norm_mul, Complex.norm_natCast]

/-- Products of distance factors within a block are the norms of derivative values. -/
private theorem eval_derivative_eq_prod_erase {s : Finset ℂ} {P : ℂ[X]}
    (hP : P.Monic) (hs : P.roots = s.val) {x : ℂ} (hx : x ∈ s) :
    P.derivative.eval x = ∏ y ∈ s.erase x, (x - y) := by
  have heq : P = ∏ y ∈ s, (X - C y) := by
    rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP, hs, Finset.prod_map_val]
  rw [heq, ← Finset.mul_prod_erase _ _ hx, derivative_mul]
  simp [eval_prod]

open scoped Classical in
/-- Applying the confluent determinant bound to the base and prime-power conjugates. -/
private theorem weighted_measure_bound {α : ℂ} (ha : IsIntegral ℤ α)
    (hzero : α ≠ 0) (hroot : ¬IsOfFinOrder α) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hgood : ∀ p ∈ s, Set.InjOn (fun z : ℂ => z ^ p) (conjugates α : Set ℂ))
    (m : ℕ) (hm : 0 < m) (w : ℕ → ℕ) :
    let d := (minpoly ℚ α).natDegree
    let T := m + ∑ p ∈ s, w p
    2 * (m : ℝ) * (∑ p ∈ s, (w p : ℝ) * Real.log p) ≤
      ((m : ℝ) ^ 2 + ∑ p ∈ s, (w p : ℝ) ^ 2) * Real.log ((d : ℝ) * T) +
        2 * (T : ℝ) * (m + ∑ p ∈ s, (p : ℝ) * w p) *
          Real.log (∏ z ∈ conjugates α, max 1 ‖z‖) := by
  dsimp only
  let R := conjugates α
  let d := (minpoly ℚ α).natDegree
  have hRcard : R.card = d := card_conjugates ha.tower_top
  have hd : 0 < d := minpoly.natDegree_pos ha.tower_top
  have h1 : 1 ∉ s := fun hh => Nat.not_prime_one (hs 1 hh)
  let S := insert 1 s
  let W (p : ℕ) := if p = 1 then m else w p
  let J := {p // p ∈ S}
  let Z := {z // z ∈ R}
  have hW1 : W 1 = m := by simp [W]
  have hWs (p : ℕ) (hp : p ∈ s) : W p = w p := by
    have hp' : p ≠ 1 := (hs p hp).ne_one
    simp [W, hp']
  have hinj (p : J) : Set.InjOn (fun z : ℂ => z ^ (p : ℕ)) (R : Set ℂ) := by
    rcases mem_insert.mp p.2 with hp | hp
    · intro x hx y hy he
      simpa only [hp, pow_one] using he
    · exact hgood p hp
  let u (a : J × Z) := (a.2 : ℂ) ^ (a.1 : ℕ)
  have hu : Function.Injective u := by
    rintro ⟨p, x⟩ ⟨q, y⟩ he
    change (x : ℂ) ^ (p : ℕ) = (y : ℂ) ^ (q : ℕ) at he
    rcases lt_trichotomy (p : ℕ) (q : ℕ) with hpq | hpq | hpq
    · exact (conjugate_powers_ne ha.tower_top hzero hroot x.2 y.2 hpq he).elim
    · have h : p = q := Subtype.ext hpq
      subst q
      exact Prod.ext rfl (Subtype.ext (hinj _ x.2 y.2 he))
    · exact (conjugate_powers_ne ha.tower_top hzero hroot y.2 x.2 hpq he.symm).elim
  let P (p : J) := minpoly ℤ (α ^ (p : ℕ))
  let c := Int.castRingHom ℂ
  have hP (p : J) : (P p).Monic := minpoly.monic (ha.pow _)
  have hPr (p : J) : ((P p).map c).roots = R.val.map (fun z => z ^ (p : ℕ)) :=
    roots_minpoly_int_power ha p (hinj p)
  let v (p : J) : Z → ℂ := fun z => (z : ℂ) ^ (p : ℕ)
  let A (p : J) : Finset ℂ := R.image (fun z => z ^ (p : ℕ))
  have hA (p : J) : ((P p).map c).roots = (A p).val := by
    dsimp only [A]
    rw [hPr, Finset.image_val, Multiset.dedup_eq_self.mpr]
    exact Multiset.Nodup.map_on (fun x hx y hy he => hinj p hx hy he) R.nodup
  have hAv (p : J) (F : ℂ → ℝ) :
      ∏ z : Z, F (v p z) = ∏ a ∈ A p, F a := by
    dsimp only [A]
    rw [Finset.prod_image (hinj p)]
    exact (Finset.prod_subtype R (fun _ => Iff.rfl) (fun z => F (z ^ (p : ℕ)))).symm
  let B (p q : J) (z t : Z) := if (p, z) = (q, t) then (1 : ℝ) else ‖v p z - v q t‖
  let Cpq (p q : J) := ∏ z : Z, ∏ t : Z, B p q z t
  have hBsym (p q : J) (z t : Z) : B p q z t = B q p t z := by
    simp only [B, eq_comm (a := (p, z)), norm_sub_rev (v p z) (v q t)]
  have hCsymm (p q : J) : Cpq p q = Cpq q p := by
    dsimp only [Cpq]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun z _ => hBsym p q z t
  have hpoly (q : J) : (P q).map c = ∏ a ∈ A q, (X - C a) := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic ((hP q).map c), hA,
      Finset.prod_map_val]
  have hCeval {p q : J} (hpq : p ≠ q) :
      Cpq p q = ∏ a ∈ A p, ‖((P q).map c).eval a‖ := by
    rw [← hAv]
    refine Finset.prod_congr rfl fun z _ => ?_
    have hpq' (t : Z) : (p, z) ≠ (q, t) := fun he => hpq (congrArg Prod.fst he)
    simp only [B, hpq', ↓reduceIte]
    rw [hAv q (fun a => ‖v p z - a‖), hpoly, eval_prod, norm_prod]
    simp
  have hCne {p q : J} (hpq : p ≠ q) :
      ∀ a ∈ A p, ((P q).map c).eval a ≠ 0 := by
    intro a ha' hzero'
    have hm : a ∈ A q := by
      rw [← Finset.mem_val, ← hA]
      exact (mem_roots ((hP q).map c).ne_zero).mpr hzero'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hm
    exact hpq (congrArg Prod.fst (hu (a₁ := (p, (⟨x, hx⟩ : Z)))
      (a₂ := (q, (⟨y, hy⟩ : Z))) he.symm))
  have hCdiag (p : J) : Cpq p p = ∏ a ∈ A p, ‖((P p).map c).derivative.eval a‖ := by
    rw [← hAv]
    refine Finset.prod_congr rfl fun z _ => ?_
    have hz : v p z ∈ A p := mem_image_of_mem _ z.2
    have hfilter : (A p).erase (v p z) = (A p).filter (fun a => a ≠ v p z) := by
      ext a
      simp [and_comm]
    rw [eval_derivative_eq_prod_erase ((hP p).map c) (hA p) hz, norm_prod, hfilter,
      Finset.prod_filter, ← hAv p (fun a => if a ≠ v p z then ‖v p z - a‖ else 1)]
    refine Finset.prod_congr rfl fun t _ => ?_
    have he : (p, z) = (p, t) ↔ v p z = v p t :=
      ⟨fun h => congrArg u h, fun h => hu h⟩
    by_cases h : v p z = v p t
    · simp only [B, ite_eq_left (he.mpr h), h, ne_self_iff_false, ite_false]
    · simp only [B, ite_eq_right (he.not.mpr h), ite_eq_left (Ne.symm h)]
  have hCge (p q : J) : 1 ≤ Cpq p q := by
    by_cases hpq : p = q
    · subst q
      rw [hCdiag, derivative_map]
      refine one_le_prod_norm_eval (hP p) (hA p) fun z hz => ?_
      rw [← derivative_map, eval_derivative_eq_prod_erase ((hP p).map c) (hA p) hz]
      exact Finset.prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (mem_erase.mp hy).1.symm
    · rw [hCeval hpq]
      exact one_le_prod_norm_eval (hP p) (hA p) (hCne hpq)
  let b : J := ⟨1, Finset.mem_insert_self _ _⟩
  have hb (p : J) (hp : p ≠ b) : (p : ℕ) ∈ s := by
    rcases mem_insert.mp p.2 with h | h
    · exact (hp (Subtype.ext h)).elim
    · exact h
  have hCb (p : J) : (p : ℝ) ^ d ≤ Cpq p b := by
    by_cases hp : p = b
    · subst p
      simpa [b] using hCge b b
    · have hAb : A b = R := by
        ext z
        simp [A, b]
      have hn (x : ℂ) (hx : x ∈ R) :
          ((P b).map c).eval (x ^ (p : ℕ)) ≠ 0 :=
        hCne hp _ (mem_image_of_mem _ hx)
      rw [hCeval hp, ← hAv]
      have h := prime_pow_card_le_prod_norm_eval_power (hP b)
        (by rw [hA, hAb]) (hs _ (hb p hp)) hn
      rw [hRcard, Finset.prod_subtype R (fun _ => Iff.rfl)
        (fun x => ‖((P b).map c).eval (x ^ (p : ℕ))‖)] at h
      exact h
  let V := ∏ z ∈ R, max 1 ‖z‖
  have hV : 1 ≤ V := Finset.one_le_prod₀ fun _ _ => le_max_left _ _
  let T := m + ∑ q ∈ s, w q
  let U := m + ∑ q ∈ s, q * w q
  let Q := m ^ 2 + ∑ q ∈ s, w q ^ 2
  have hsum_subtype (G : ℕ → ℕ) :
      (∑ p : J, G p) = G 1 + ∑ p ∈ s, G p := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl), Finset.sum_insert h1]
  have hZ : Fintype.card Z = d := by simpa [Z] using hRcard
  have hsw : ∑ p ∈ s, W p = ∑ p ∈ s, w p := Finset.sum_congr rfl hWs
  have hsq : ∑ p ∈ s, W p ^ 2 = ∑ p ∈ s, w p ^ 2 :=
    Finset.sum_congr rfl fun p hp => by rw [hWs p hp]
  have hT : ∑ a : J × Z, W a.1 = d * T := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, hZ, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_subtype W, hW1, hsw, T, Nat.cast_id]
  have hQ : ∑ a : J × Z, W a.1 ^ 2 = d * Q := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, hZ, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_subtype (fun p => W p ^ 2), hW1, hsq, Q, Nat.cast_id]
  have hU : ∏ a : J × Z, (max 1 ‖u a‖) ^ W a.1 = V ^ U := by
    have he (z : ℂ) (p : ℕ) : max 1 ‖z ^ p‖ = (max 1 ‖z‖) ^ p := by
      rw [norm_pow]
      rcases le_total 1 ‖z‖ with hz | hz
      · rw [max_eq_right hz, max_eq_right (one_le_pow₀ hz)]
      · rw [max_eq_left hz, one_pow, max_eq_left (pow_le_one₀ (norm_nonneg _) hz)]
    simp only [Fintype.prod_prod_type, u, he, ← pow_mul, Finset.prod_pow]
    have hV' : (∏ z : Z, max 1 ‖(z : ℂ)‖) = V :=
      (Finset.prod_subtype R (fun _ => Iff.rfl) (fun z => max 1 ‖z‖)).symm
    rw [hV', Finset.prod_pow_eq_pow_sum, hsum_subtype (fun p => p * W p), hW1, one_mul]
    have hsw' : ∑ p ∈ s, p * W p = ∑ p ∈ s, p * w p :=
      Finset.sum_congr rfl fun p hp => by rw [hWs p hp]
    rw [hsw']
  have hD := prod_sub_pow_le u hu (fun a => W a.1)
  rw [hT, hQ, hU] at hD
  have hleft :
      (∏ p : J, ∏ q : J, Cpq p q ^ (W p * W q)) ≤
      ((d * T : ℕ) : ℝ) ^ (d * Q) * (V ^ U) ^ (2 * (d * T - 1)) := by
    refine le_trans (le_of_eq ?_) hD
    simp only [Fintype.prod_prod_type, u, v, Cpq, B, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    exact Finset.prod_comm
  have hNV : 0 < ((d * T : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hd (by dsimp only [T]; omega)
  have hlog := Real.log_le_log (Finset.prod_pos fun p _ =>
    Finset.prod_pos fun q _ => pow_pos (zero_lt_one.trans_le (hCge p q)) _) hleft
  rw [Real.log_prod (fun p _ => Finset.prod_ne_zero_iff.mpr fun q _ =>
      pow_ne_zero _ (ne_of_gt (zero_lt_one.trans_le (hCge p q)))),
    Real.log_mul (pow_ne_zero _ hNV.ne') (pow_ne_zero _ (pow_ne_zero _ (by linarith))),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  simp_rw [Real.log_prod (fun q (_ : q ∈ univ) =>
    pow_ne_zero _ (ne_of_gt (zero_lt_one.trans_le (hCge _ q)))), Real.log_pow] at hlog
  have hlower (p q : J) :
      (if p = b then (W p : ℝ) * W q * d * Real.log q else 0) +
        (if q = b then (W p : ℝ) * W q * d * Real.log p else 0) ≤
      ((W p * W q : ℕ) : ℝ) * Real.log (Cpq p q) := by
    push_cast
    have hlog1 (j k : J) := Real.log_nonneg (hCge j k)
    have hlogb (j : J) : (d : ℝ) * Real.log j ≤ Real.log (Cpq j b) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by exact_mod_cast
        (show 0 < (j : ℕ) from (mem_insert.mp j.2).elim (by omega)
          (fun h => (hs _ h).pos))) _) (hCb j)
    by_cases hp : p = b <;> by_cases hq : q = b
    · subst p q
      simp [b, mul_nonneg, hlog1]
    · subst p
      rw [hCsymm b q]
      simp only [↓reduceIte, hq, add_zero]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hlogb q)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · subst q
      simp only [↓reduceIte, hp, zero_add]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hlogb p)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · simpa only [hp, hq, ↓reduceIte, add_zero] using
        mul_nonneg (mul_nonneg (Nat.cast_nonneg (W p)) (Nat.cast_nonneg (W q))) (hlog1 p q)
  have hl := Finset.sum_le_sum fun p (_ : p ∈ univ) =>
    Finset.sum_le_sum fun q (_ : q ∈ univ) => hlower p q
  have hfinish : (∑ p : J, (W p : ℝ) * Real.log p) =
      ∑ p ∈ s, (w p : ℝ) * Real.log p := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl)
      (fun p => (W p : ℝ) * Real.log p), Finset.sum_insert h1]
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun p hp => by rw [hWs p hp]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hl
  rw [Finset.sum_comm (f := fun p q : J =>
    if p = b then (W p : ℝ) * W q * d * Real.log q else 0)] at hl
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hl
  have hbW : W b = m := hW1
  simp only [hbW] at hl
  have hl' : (d : ℝ) * (2 * m * ∑ p ∈ s, (w p : ℝ) * Real.log p) ≤
      ∑ p : J, ∑ q : J, ((W p * W q : ℕ) : ℝ) * Real.log (Cpq p q) := by
    convert hl using 1
    simp_rw [show ∀ p : J, (m : ℝ) * W p * d * Real.log p =
        (m * d) * ((W p : ℝ) * Real.log p) by intro p; ring,
      show ∀ p : J, (W p : ℝ) * m * d * Real.log p =
        (m * d) * ((W p : ℝ) * Real.log p) by intro p; ring,
      ← Finset.mul_sum, hfinish]
    ring
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  have hNsub : ((2 * (d * T - 1) : ℕ) : ℝ) ≤ 2 * d * (T : ℝ) := by
    rw [mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.sub_le (d * T) 1))
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV
  have hlast := mul_le_mul_of_nonneg_right hNsub
    (mul_nonneg (Nat.cast_nonneg U) hlogV)
  have hc := (hl'.trans hlog).trans (add_le_add_right hlast _)
  apply (mul_le_mul_iff_right₀ hdreal).mp
  convert hc using 1
  push_cast [Q, T, U, V, R, d]
  ring

open Filter Topology

private noncomputable def sumWeights (x : ℝ) : ℝ := x * (x + 1) / 2
private noncomputable def sumWeightSquares (x : ℝ) : ℝ := x * (x + 1) * (2 * x + 1) / 6
private noncomputable def sumIndexWeights (x : ℝ) : ℝ := x * (x + 1) * (x - 1) / 6

/-- Linear weights on the first `r` primes have explicit first and second moments. -/
private theorem weight_sums (r : ℕ) :
    (∑ j ∈ range r, ((r - j : ℕ) : ℝ)) = sumWeights r ∧
    (∑ j ∈ range r, ((r - j : ℕ) : ℝ) ^ 2) = sumWeightSquares r ∧
    (∑ j ∈ range r, (j : ℝ) * (r - j : ℕ)) = sumIndexWeights r := by
  induction r with
  | zero => norm_num [sumWeights, sumWeightSquares, sumIndexWeights]
  | succ r ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    have he (j : ℕ) : r + 1 - (j + 1) = r - j := by omega
    constructor
    · rw [Finset.sum_range_succ']
      simp only [he, Nat.sub_zero, h₁, Nat.cast_succ, sumWeights]
      ring
    constructor
    · rw [Finset.sum_range_succ']
      simp only [he, Nat.sub_zero, h₂, Nat.cast_succ, sumWeightSquares]
      ring
    · rw [Finset.sum_range_succ']
      simp only [he, Nat.cast_zero, zero_mul, add_zero, Nat.cast_succ, add_mul, one_mul,
        Finset.sum_add_distrib, h₁, h₃, sumIndexWeights, sumWeights]
      ring

/-- Summing the linear weights against log-primes dominates the corresponding factorial sum. -/
private theorem sum_log_factorials_le (r : ℕ) :
    (∑ j ∈ range r, Real.log ((j + 1).factorial : ℝ)) ≤
      ∑ j ∈ range r, ((r - j : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime j : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hfactor :
        Real.log ((r + 1).factorial : ℝ) ≤
          ∑ j ∈ range (r + 1), Real.log (Nat.nth Nat.Prime j : ℝ) := by
      rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Real.log_prod (by
        intro j hj
        positivity)]
      apply Finset.sum_le_sum
      intro j hj
      push_cast
      exact Real.log_le_log (by positivity) (by
        exact_mod_cast (Nat.add_two_le_nth_prime j).trans' (by omega : j + 1 ≤ j + 2))
    rw [Finset.sum_range_succ]
    have he :
        (∑ j ∈ range (r + 1), ((r + 1 - j : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime j : ℝ)) =
          (∑ j ∈ range r, ((r - j : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime j : ℝ)) +
            ∑ j ∈ range (r + 1), Real.log (Nat.nth Nat.Prime j : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_sub_cancel_left,
        Nat.cast_one, one_mul, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have h : r + 1 - j = r - j + 1 := by have := mem_range.mp hj; omega
      rw [h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [he]
    exact add_le_add ih hfactor

private theorem weight_log_lower (r : ℕ) :
    sumWeights r * Real.log r - (r : ℝ) ^ 2 ≤
      ∑ j ∈ range r, ((r - j : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime j : ℝ) := by
  apply le_trans _ (sum_log_factorials_le r)
  have hir :
      (∑ j ∈ range r, ((j + 1 : ℕ) : ℝ)) = sumWeights r := by
    induction r with
    | zero => norm_num [sumWeights]
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      unfold sumWeights
      ring
  have hsq : (r : ℝ) ^ 2 = ∑ _j ∈ range r, (r : ℝ) := by
    simp [sq, nsmul_eq_mul]
  rw [← hir, Finset.sum_mul, hsq, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have hle : (j + 1 : ℕ) ≤ r := mem_range.mp hj
  have hpos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hrpos : (0 : ℝ) < r := hpos.trans_le (by exact_mod_cast hle)
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hrpos hpos)) hpos.le
  rw [Real.log_div hrpos.ne' hpos.ne'] at h
  have hh : ((j + 1 : ℕ) : ℝ) * ((r : ℝ) / (j + 1 : ℕ) - 1) =
      (r : ℝ) - (j + 1 : ℕ) := by field_simp
  rw [hh] at h
  have hfac := Real.le_sum_log_nat (j + 1)
  rw [Real.sum_log_eq_log_factorial] at hfac
  linarith

/-- A shifted upper bound for the prime of any index, deduced from the prime number theorem. -/
private theorem nth_prime_le_shifted {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ j : ℕ,
      (Nat.nth Nat.Prime j : ℝ) ≤ (1 + δ) * ((j : ℝ) + A) * Real.log ((j : ℝ) + A) := by
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_ge_atTop (2 : ℕ)).mono fun n hn => by
      have hn' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      exact (mul_pos (by positivity) (Real.log_pos hn')).ne')).mp
      MetaMathlibExt.nth_prime_isEquivalent_mul_log
  have h := hratio.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + δ by linarith))
  obtain ⟨A, hA⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (2 : ℕ)))
  have h2 : 2 ≤ A := (hA _ le_rfl).2
  refine ⟨A, h2, ?_⟩
  intro j
  let k := max j A
  have hk : A ≤ k := le_max_right _ _
  have hk2 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0 : 0 < (k : ℝ) * Real.log k := mul_pos (by positivity) (Real.log_pos hk2)
  have hkj : (k : ℝ) ≤ (j : ℝ) + A := by
    exact_mod_cast (max_le (Nat.le_add_right j A) (Nat.le_add_left A j))
  calc
    (Nat.nth Nat.Prime j : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := by
      exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (le_max_left j A)
    _ ≤ (1 + δ) * (k : ℝ) * Real.log k := by
      simpa only [mul_assoc] using ((div_lt_iff₀ hk0).mp (hA k hk).1).le
    _ ≤ _ := by
      have hlog := Real.log_le_log (zero_lt_one.trans hk2) hkj
      gcongr

private noncomputable def weightedLogLower (d r A : ℝ) : ℝ :=
  sumWeights r * Real.log r - r ^ 2 - r * (3 * Real.log (r + A)) * (Real.log d / Real.log 2)

private noncomputable def weightedPrimeUpper (r A δ : ℝ) : ℝ :=
  (1 + δ) * Real.log (r + A) * (sumIndexWeights r + A * sumWeights r)

/-- Bound the contribution discarded at collision primes and enlarge the upper bounds
to sums over all selected prime indices. -/
private theorem measure_bound_with_moments {α : ℂ} (ha : IsIntegral ℤ α)
    (hzero : α ≠ 0) (hroot : ¬IsOfFinOrder α) {δ : ℝ} (hδ : 0 < δ)
    (A r m : ℕ) (hA : 2 ≤ A) (hr : 1 + δ ≤ (r : ℝ) + A) (hm : 0 < m)
    (hprimeBound : ∀ j : ℕ,
      (Nat.nth Nat.Prime j : ℝ) ≤ (1 + δ) * ((j : ℝ) + A) * Real.log ((j : ℝ) + A)) :
    let d := ((minpoly ℚ α).natDegree : ℝ)
    2 * (m : ℝ) * weightedLogLower d r A ≤
      ((m : ℝ) ^ 2 + sumWeightSquares r) * Real.log (d * (m + sumWeights r)) +
        2 * (m + sumWeights r) * (m + weightedPrimeUpper r A δ) *
          Real.log (∏ z ∈ conjugates α, max 1 ‖z‖) := by
  classical
  dsimp only
  let d : ℝ := (minpoly ℚ α).natDegree
  let p := Nat.nth Nat.Prime
  have hp : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let P (j : ℕ) := Set.InjOn (fun z : ℂ => z ^ p j) (conjugates α : Set ℂ)
  let I := (range r).filter P
  let E := (range r).filter (fun j => ¬P j)
  let s := I.image p
  let bad := E.image p
  let w (n : ℕ) := r - Nat.primeCounting' n
  have hw (j : ℕ) : w (p j) = r - j := by
    have h : Nat.count Nat.Prime (p j) = j :=
      Nat.count_nth fun hf => (Nat.infinite_setOfPred_prime.not_finite hf).elim
    unfold w
    change r - Nat.count Nat.Prime (p j) = _
    rw [h]
  have hbad : (E.card : ℝ) ≤ Real.log d / Real.log 2 := by
    have h := two_pow_card_bad_primes_le ha.tower_top hzero bad
      (fun q hq => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
        exact Nat.prime_nth_prime j)
      (fun q hq => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
        exact (mem_filter.mp hj).2)
    rw [Finset.card_image_of_injective _ hp.injective] at h
    have hc : (2 : ℝ) ^ E.card ≤ (minpoly ℚ α).natDegree := by exact_mod_cast h
    have h' := Real.log_le_log (show (0 : ℝ) < 2 ^ E.card by positivity) hc
    rw [Real.log_pow] at h'
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 h'
  have hrA : (1 : ℝ) < (r : ℝ) + A := by
    have : (2 : ℝ) ≤ A := by exact_mod_cast hA
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hpr : (p r : ℝ) ≤ ((r : ℝ) + A) ^ 3 := by
    have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans hrA)
    calc
      (p r : ℝ) ≤ (1 + δ) * ((r : ℝ) + A) * Real.log ((r : ℝ) + A) := hprimeBound r
      _ ≤ ((r : ℝ) + A) * ((r : ℝ) + A) * ((r : ℝ) + A) := by
        have hlog0 := Real.log_nonneg hrA.le
        exact mul_le_mul (mul_le_mul_of_nonneg_right hr (by positivity))
          (by linarith) hlog0 (by positivity)
      _ = _ := by ring
  have hlogp (j : ℕ) : 0 ≤ Real.log (p j : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_nth_prime j).one_lt.le)
  have hL : weightedLogLower d r A ≤ ∑ j ∈ I, ((r - j : ℕ) : ℝ) * Real.log (p j) := by
    have hE : ∑ j ∈ E, ((r - j : ℕ) : ℝ) * Real.log (p j) ≤
        (E.card : ℝ) * ((r : ℝ) * (3 * Real.log ((r : ℝ) + A))) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro j hj
      have hjr := mem_range.mp (mem_filter.mp hj).1
      have hlogle := Real.log_le_log (by exact_mod_cast (Nat.prime_nth_prime j).pos)
        ((by exact_mod_cast hp.monotone hjr.le : (p j : ℝ) ≤ p r).trans hpr)
      rw [Real.log_pow] at hlogle
      exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) (by exact_mod_cast hlogle)
        (hlogp j) (Nat.cast_nonneg _)
    have hE' := hE.trans (mul_le_mul_of_nonneg_right hbad
      (mul_nonneg (Nat.cast_nonneg r) (mul_nonneg (by norm_num) (Real.log_nonneg hrA.le))))
    have hsplit := Finset.sum_filter_add_sum_filter_not (range r) P
      (fun j => ((r - j : ℕ) : ℝ) * Real.log (p j))
    change (∑ j ∈ I, _) + (∑ j ∈ E, _) = _ at hsplit
    unfold weightedLogLower
    linarith only [weight_log_lower r, hE', hsplit]
  have hsub : I ⊆ range r := Finset.filter_subset _ _
  have hW : ∑ j ∈ I, ((r - j : ℕ) : ℝ) ≤ sumWeights r := by
    rw [← (weight_sums r).1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hQ : ∑ j ∈ I, ((r - j : ℕ) : ℝ) ^ 2 ≤ sumWeightSquares r := by
    rw [← (weight_sums r).2.1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hU : ∑ j ∈ I, (p j : ℝ) * (r - j : ℕ) ≤ weightedPrimeUpper r A δ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans ?_
    calc
      ∑ j ∈ range r, (p j : ℝ) * (r - j : ℕ)
          ≤ ∑ j ∈ range r, ((1 + δ) * Real.log ((r : ℝ) + A)) *
              (((j : ℝ) + A) * (r - j : ℕ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjr := mem_range.mp hj
        have hpos : (0 : ℝ) < (j : ℝ) + A := by
          have : (2 : ℝ) ≤ A := by exact_mod_cast hA
          positivity
        calc
          (p j : ℝ) * (r - j : ℕ) ≤ ((1 + δ) * ((j : ℝ) + A) *
              Real.log ((j : ℝ) + A)) * (r - j : ℕ) :=
            mul_le_mul_of_nonneg_right (hprimeBound j) (by positivity)
          _ ≤ _ := by
            have hlog := Real.log_le_log hpos (add_le_add_left (Nat.cast_le.mpr hjr.le) _)
            rw [show ∀ a b c e : ℝ, a * b * c * e = a * c * (b * e) by intros; ring]
            gcongr
      _ = weightedPrimeUpper r A δ := by
        simp only [weightedPrimeUpper, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib,
          (weight_sums r).2.2, (weight_sums r).1]
  have h := weighted_measure_bound ha hzero hroot s
    (fun q hq => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hq; exact Nat.prime_nth_prime i)
    (fun q hq => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hq; exact (mem_filter.mp hi).2)
    m hm w
  dsimp only at h
  simp only [s, Finset.sum_image (fun _ _ _ _ h => hp.injective h), hw,
    Nat.cast_add, Nat.cast_sum] at h
  have hd : 1 ≤ d := by
    change (1 : ℝ) ≤ (minpoly ℚ α).natDegree
    exact_mod_cast (show 1 ≤ (minpoly ℚ α).natDegree from minpoly.natDegree_pos ha.tower_top)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hT : (1 : ℝ) ≤ m + ∑ j ∈ I, ((r - j : ℕ) : ℝ) :=
    hm1.trans (le_add_of_nonneg_right (by positivity))
  have hlogV : 0 ≤ Real.log (∏ z ∈ conjugates α, max 1 ‖z‖) :=
    Real.log_nonneg (Finset.one_le_prod₀ fun _ _ => le_max_left _ _)
  refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans (h.trans ?_)
  have hlog := Real.log_le_log (zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hd hT))
    (mul_le_mul_of_nonneg_left (add_le_add_right hW m) (zero_le_one.trans hd))
  have hlog0 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hd hT)
  gcongr
  · unfold sumWeightSquares
    positivity
  · unfold sumWeights
    positivity

private noncomputable def logLogDegree (d : ℕ) : ℝ := Real.log (Real.log d)

private noncomputable def inverseScale (d : ℕ) : ℝ := Real.log d / logLogDegree d

private noncomputable def primeCountParameter (d : ℕ) : ℕ :=
  ⌊(2 / 3 : ℝ) * inverseScale d ^ 2⌋₊

private noncomputable def baseMultiplicity (d : ℕ) : ℕ :=
  ⌊(4 / 9 : ℝ) * inverseScale d ^ 3⌋₊

private theorem tendsto_small_scale :
    Tendsto dobrowolskiScale atTop (𝓝 0) := by
  have hlog : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  change Tendsto (fun d : ℕ => (Real.log (Real.log d) / Real.log d) ^ 3) atTop (𝓝 0)
  simpa only [Function.comp_apply, id, zero_pow (by decide : 3 ≠ 0)] using h.pow 3

private theorem tendsto_inverseScale : Tendsto inverseScale atTop atTop := by
  have hlog : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have hpos : ∀ᶠ d : ℕ in atTop, 0 < Real.log (Real.log d) / Real.log d := by
    filter_upwards [hlog.eventually_gt_atTop 1] with d hd
    exact div_pos (Real.log_pos hd) (by linarith)
  have h' : Tendsto (fun d : ℕ => Real.log (Real.log d) / Real.log d) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h, hpos⟩
  change Tendsto (fun d : ℕ => Real.log d / Real.log (Real.log d)) atTop atTop
  exact (h'.inv_tendsto_nhdsGT_zero).congr fun d => inv_div _ _

private theorem floor_parameter {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun d : ℕ => (⌊a * inverseScale d ^ k⌋₊ : ℝ) / inverseScale d ^ k)
      atTop (𝓝 a) := by
  have hT := ((tendsto_pow_atTop (α := ℝ) hk).comp tendsto_inverseScale).const_mul_atTop ha
  have heq := Asymptotics.isEquivalent_nat_floor.comp_tendsto hT
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one
    (hT.eventually_ne_atTop 0)).mp heq
  have hh := hratio.mul_const a
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [tendsto_inverseScale.eventually_gt_atTop 0] with d hd
  change ((⌊a * inverseScale d ^ k⌋₊ : ℝ) / (a * inverseScale d ^ k)) * a = _
  field_simp

/-- With linear multiplicities on the primes, the normalized determinant bound has
leading numerator `8/81` and leading denominator `(1+δ)*32/729`. -/
private theorem parameters_eventually {b δ : ℝ} (hgap : b * (1 + δ) < 9 / 4)
    (A : ℕ) :
    ∀ᶠ d : ℕ in atTop,
      let r : ℝ := primeCountParameter d
      let m : ℝ := baseMultiplicity d
      b * dobrowolskiScale d *
          (2 * (m + sumWeights r) * (m + weightedPrimeUpper r A δ)) <
        2 * m * weightedLogLower d r A -
          (m ^ 2 + sumWeightSquares r) * Real.log (d * (m + sumWeights r)) := by
  let L (d : ℕ) := Real.log d
  let l := logLogDegree
  let t := inverseScale
  let r (d : ℕ) : ℝ := primeCountParameter d
  let m (d : ℕ) : ℝ := baseMultiplicity d
  let W (d : ℕ) := sumWeights (r d)
  let Q (d : ℕ) := sumWeightSquares (r d)
  let J (d : ℕ) := sumIndexWeights (r d)
  let N (d : ℕ) := m d + W d
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto l atTop atTop := Real.tendsto_log_atTop.comp hL
  have ht : Tendsto t atTop atTop := tendsto_inverseScale
  have hp : ∀ᶠ d : ℕ in atTop, 0 < t d ∧ 0 < l d ∧ 0 < L d ∧ 0 < (d : ℝ) :=
    ((ht.eventually_gt_atTop 0).and ((hl.eventually_gt_atTop 0).and
      ((hL.eventually_gt_atTop 0).and
        (tendsto_natCast_atTop_atTop.eventually_gt_atTop 0))))
  have hr : Tendsto (fun d => r d / t d ^ 2) atTop (𝓝 (2 / 3)) :=
    floor_parameter (by norm_num) (by norm_num)
  have hm : Tendsto (fun d => m d / t d ^ 3) atTop (𝓝 (4 / 9)) :=
    floor_parameter (by norm_num) (by norm_num)
  have hinv (k : ℕ) (hk : k ≠ 0) :
      Tendsto (fun d => (t d ^ k)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (α := ℝ) hk).comp ht).inv_tendsto_atTop
  have hw : Tendsto (fun d => W d / t d ^ 4) atTop (𝓝 (2 / 9)) := by
    refine (show Tendsto (fun d => (r d / t d ^ 2) *
      (r d / t d ^ 2 + (t d ^ 2)⁻¹) / 2) atTop (𝓝 (2 / 9)) by
        convert (hr.mul (hr.add (hinv 2 (by norm_num)))).div_const 2 using 1
        norm_num).congr' ?_
    filter_upwards [hp] with d hd
    dsimp [W, sumWeights]
    field_simp [hd.1.ne']
  have hq : Tendsto (fun d => Q d / t d ^ 6) atTop (𝓝 (8 / 81)) := by
    have h₂ := (hr.const_mul 2).add (hinv 2 (by norm_num))
    refine (show Tendsto (fun d => (r d / t d ^ 2) *
      (r d / t d ^ 2 + (t d ^ 2)⁻¹) * (2 * (r d / t d ^ 2) + (t d ^ 2)⁻¹) / 6)
      atTop (𝓝 (8 / 81)) by
        convert ((hr.mul (hr.add (hinv 2 (by norm_num)))).mul h₂).div_const 6 using 1
        norm_num).congr' ?_
    filter_upwards [hp] with d hd
    dsimp [Q, sumWeightSquares]
    field_simp [hd.1.ne']
  have hj : Tendsto (fun d => J d / t d ^ 6) atTop (𝓝 (4 / 81)) := by
    have hi := hinv 2 (by norm_num)
    refine (show Tendsto (fun d => (r d / t d ^ 2) *
      (r d / t d ^ 2 + (t d ^ 2)⁻¹) * (r d / t d ^ 2 - (t d ^ 2)⁻¹) / 6)
      atTop (𝓝 (4 / 81)) by
        convert ((hr.mul (hr.add hi)).mul (hr.sub hi)).div_const 6 using 1
        norm_num).congr' ?_
    filter_upwards [hp] with d hd
    dsimp [J, sumIndexWeights]
    field_simp [hd.1.ne']
  have hn : Tendsto (fun d => N d / t d ^ 4) atTop (𝓝 (2 / 9)) := by
    convert (((hm.mul (hinv 1 one_ne_zero)).add hw).congr' ?_) using 1
    · norm_num
    · filter_upwards [hp] with d hd
      dsimp [N]
      field_simp [hd.1.ne']
  have hlogt : Tendsto (fun d => Real.log (t d) / l d) atTop (𝓝 1) := by
    have hsmall : Tendsto (fun d => Real.log (l d) / l d) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
    refine (show Tendsto (fun d => 1 - Real.log (l d) / l d) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.sub hsmall).congr' ?_
    filter_upwards [hp] with d hd
    change _ = Real.log (L d / l d) / l d
    rw [Real.log_div hd.2.2.1.ne' hd.2.1.ne']
    change _ = (l d - Real.log (l d)) / l d
    field_simp [hd.2.1.ne']
  have hlogNorm {f : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (k : ℕ)
      (hf : Tendsto (fun d => f d / t d ^ k) atTop (𝓝 a)) :
      Tendsto (fun d => Real.log (f d) / l d) atTop (𝓝 (k : ℝ)) := by
    have hlog := (Real.continuousAt_log ha.ne').tendsto.comp hf
    have he := (hlog.mul hl.inv_tendsto_atTop).add (hlogt.const_mul (k : ℝ))
    refine (show Tendsto (fun d => Real.log (f d / t d ^ k) * (l d)⁻¹ +
        (k : ℝ) * (Real.log (t d) / l d)) atTop (𝓝 (k : ℝ)) by
      simpa only [Function.comp_apply, Pi.inv_apply, mul_zero, mul_one, zero_add]
        using he).congr' ?_
    filter_upwards [hp, hf.eventually (lt_mem_nhds ha)] with d hd hfd
    have hf0 : f d ≠ 0 := fun he => by simp [he] at hfd
    rw [Real.log_div hf0 (pow_ne_zero _ hd.1.ne'), Real.log_pow]
    ring
  have hlogr : Tendsto (fun d => Real.log (r d) / l d) atTop (𝓝 2) :=
    hlogNorm (by norm_num) 2 hr
  have hrA : Tendsto (fun d => (r d + A) / t d ^ 2) atTop (𝓝 (2 / 3)) := by
    simpa only [div_eq_mul_inv, add_mul, mul_zero, add_zero] using
      hr.add ((hinv 2 (by norm_num)).const_mul (A : ℝ))
  have hlogrA : Tendsto (fun d => Real.log (r d + A) / l d) atTop (𝓝 2) :=
    hlogNorm (by norm_num) 2 hrA
  have hlogN : Tendsto (fun d => Real.log (N d) / l d) atTop (𝓝 4) :=
    hlogNorm (by norm_num) 4 hn
  have hsmall : Tendsto (fun d => l d / L d) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hdegree : Tendsto (fun d : ℕ => Real.log ((d : ℝ) * N d) / L d) atTop (𝓝 1) := by
    refine (show Tendsto (fun d => 1 + (Real.log (N d) / l d) * (l d / L d))
        atTop (𝓝 1) by simpa using (hlogN.mul hsmall).const_add (1 : ℝ)).congr' ?_
    filter_upwards [hp, hn.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 2 / 9))]
      with d hd hN
    have hn0 : N d ≠ 0 := fun he => by simp [he] at hN
    rw [Real.log_mul hd.2.2.2.ne' hn0]
    change _ = (L d + Real.log (N d)) / L d
    field_simp [hd.2.2.1.ne', hd.2.1.ne']
  have hslow : Tendsto (fun d => L d / t d ^ 2) atTop (𝓝 0) := by
    have he := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hL
    refine (show Tendsto (fun d => l d ^ 2 / L d) atTop (𝓝 0) by
      simpa [Function.comp_def, l, logLogDegree, L] using he).congr' ?_
    filter_upwards [hp] with d hd
    change _ = L d / (L d / l d) ^ 2
    field_simp [hd.2.2.1.ne', hd.2.1.ne']
  have hweightedLog : Tendsto (fun d : ℕ => weightedLogLower d (r d) A / (t d ^ 4 * l d))
      atTop (𝓝 (4 / 9)) := by
    have hx := (hw.mul hlogr).sub ((hr.pow 2).mul hl.inv_tendsto_atTop)
    have hy := (((hr.mul (hlogrA.const_mul 3)).mul hslow).div_const (Real.log 2))
    refine (show Tendsto (fun d => (W d / t d ^ 4) * (Real.log (r d) / l d) -
        (r d / t d ^ 2) ^ 2 * (l d)⁻¹ -
        ((r d / t d ^ 2) * (3 * (Real.log (r d + A) / l d)) *
          (L d / t d ^ 2)) / Real.log 2) atTop (𝓝 (4 / 9)) by
      convert hx.sub hy using 1
      norm_num).congr' ?_
    filter_upwards [hp] with d hd
    dsimp [weightedLogLower, W, L]
    ring
  have hweightedPrime : Tendsto (fun d =>
      (m d + weightedPrimeUpper (r d) A δ) / (t d ^ 6 * l d))
      atTop (𝓝 ((1 + δ) * (8 / 81))) := by
    have hx := (hm.mul (hinv 3 (by norm_num))).mul hl.inv_tendsto_atTop
    have hz := (hw.mul (hinv 2 (by norm_num))).const_mul (A : ℝ)
    have hy := (hlogrA.const_mul (1 + δ)).mul (hj.add hz)
    refine (show Tendsto (fun d =>
      (m d / t d ^ 3) * (t d ^ 3)⁻¹ * (l d)⁻¹ +
        ((1 + δ) * (Real.log (r d + A) / l d)) *
          (J d / t d ^ 6 + A * (W d / t d ^ 4 * (t d ^ 2)⁻¹)))
        atTop (𝓝 ((1 + δ) * (8 / 81))) by
          convert hx.add hy using 1
          congr 1
          ring).congr' ?_
    filter_upwards [hp] with d hd
    dsimp [weightedPrimeUpper, W, J]
    ring
  have hnum := ((hm.const_mul 2).mul hweightedLog).sub (((hm.pow 2).add hq).mul hdegree)
  have hden := (hn.const_mul (2 * b)).mul hweightedPrime
  have hlim := hnum.sub hden
  have hlimpos : 0 < 2 * (4 / 9 : ℝ) * (4 / 9) -
      ((4 / 9) ^ 2 + 8 / 81) * 1 - (2 * b) * (2 / 9) * ((1 + δ) * (8 / 81)) := by
    linarith only [hgap]
  filter_upwards [hp, hlim.eventually (lt_mem_nhds hlimpos)] with d hd hvalue
  dsimp only at hvalue ⊢
  change _ * _ * (2 * N d * (m d + weightedPrimeUpper (r d) A δ)) <
    2 * m d * weightedLogLower d (r d) A -
      (m d ^ 2 + Q d) * Real.log ((d : ℝ) * N d)
  have hdenpos : 0 < t d ^ 7 * l d := mul_pos (pow_pos hd.1 _) hd.2.1
  apply (div_lt_div_iff_of_pos_right hdenpos).mp
  have hsc : dobrowolskiScale d = (t d)⁻¹ ^ 3 := by
    simp [dobrowolskiScale, t, inverseScale, logLogDegree]
  rw [hsc]
  have hLt : L d = t d * l d := by
    change L d = (L d / l d) * l d
    rw [div_mul_cancel₀ _ hd.2.1.ne']
  have hden' :
      b * (t d)⁻¹ ^ 3 * (2 * N d * (m d + weightedPrimeUpper (r d) A δ)) /
          (t d ^ 7 * l d) =
        (2 * b) * (N d / t d ^ 4) *
          ((m d + weightedPrimeUpper (r d) A δ) / (t d ^ 6 * l d)) := by ring
  rw [hden']
  have hnum' :
      (2 * m d * weightedLogLower d (r d) A -
        (m d ^ 2 + Q d) * Real.log ((d : ℝ) * N d)) / (t d ^ 7 * l d) =
      2 * (m d / t d ^ 3) * (weightedLogLower d (r d) A / (t d ^ 4 * l d)) -
        ((m d / t d ^ 3) ^ 2 + Q d / t d ^ 6) *
          (Real.log ((d : ℝ) * N d) / L d) := by
    rw [hLt]
    ring
  rw [hnum']
  exact sub_pos.mp hvalue

/-- **Louboutin's lower bound for the asymptotic Dobrowolski constant.** The asymptotic
Dobrowolski constant is at least $9/4$, as an extended real number.

Source: Louboutin (1983), as reported by Voutier, coefficient `9/4`. -/
public theorem louboutin_nine_fourths_le_asymptoticConstant :
    ((9 : ℝ) / 4 : EReal) ≤ asymptoticDobrowolskiConstant := by
  apply coe_le_asymptoticDobrowolskiConstant
  intro ε hε
  let b : ℝ := 9 / 4 - ε
  by_cases hb : 0 < b
  swap
  · refine ⟨3, le_rfl, fun α _ _ _ hd => ?_⟩
    have h := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hb) (dobrowolskiScale_pos hd).le
    change 1 + b * dobrowolskiScale (minpoly ℚ α).natDegree ≤ _
    exact le_trans (by linarith only [h]) (NumberField.one_le_algebraicMahlerMeasure α)
  let δ : ℝ := ε / 9
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hgap : b * (1 + δ) < 9 / 4 := by
    have hδ₀ : 0 ≤ δ := hδ.le
    have h₂ := mul_le_mul_of_nonneg_right (show b ≤ 9 / 4 by dsimp [b]; linarith) hδ₀
    dsimp only [b, δ] at h₂ ⊢
    linarith only [h₂, hε]
  obtain ⟨A, hA, hprime⟩ := nth_prime_le_shifted hδ
  have hr : Tendsto primeCountParameter atTop atTop :=
    tendsto_nat_floor_atTop.comp
      (((tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp
        tendsto_inverseScale).const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3))
  have hm : Tendsto baseMultiplicity atTop atTop :=
    tendsto_nat_floor_atTop.comp
      (((tendsto_pow_atTop (α := ℝ) (by norm_num : 3 ≠ 0)).comp
        tendsto_inverseScale).const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 9))
  have hR : ∀ᶠ d in atTop, max 1 (1 + δ) ≤ (primeCountParameter d : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hr).eventually_ge_atTop _
  have hs : ∀ᶠ d in atTop, b * dobrowolskiScale d < 1 :=
    (by simpa using tendsto_small_scale.const_mul b :
      Tendsto (fun d => b * dobrowolskiScale d) atTop (𝓝 0)).eventually (gt_mem_nhds zero_lt_one)
  have hev := (parameters_eventually hgap A).and
    ((eventually_ge_atTop (3 : ℕ)).and (hR.and ((hm.eventually_gt_atTop 0).and hs)))
  obtain ⟨D, hD⟩ := eventually_atTop.mp hev
  refine ⟨D, (hD D le_rfl).2.1, ?_⟩
  intro α hα hα0 hαroot hd
  let d := (minpoly ℚ α).natDegree
  obtain ⟨hproxy, hd3, hr', hm', hsmall⟩ := hD d hd
  let P := NumberField.positivePrimitiveIntMinpoly α
  change 1 + b * dobrowolskiScale d ≤ NumberField.algebraicMahlerMeasure α
  have hpos := NumberField.positivePrimitiveIntMinpoly_leadingCoeff_pos α
  by_cases hP : P.Monic
  · have hrootP : aeval α (P.map (Int.castRingHom ℚ)) = 0 := by
      rw [aeval_def, eval₂_map]
      rw [show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ by
        exact RingHom.ext_int _ _]
      exact NumberField.positivePrimitiveIntMinpoly_eval₂_at α hα
    have hPmin : P.map (Int.castRingHom ℚ) = minpoly ℚ α := by
      refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hα.isIntegral) (hP.map _)
        (minpoly.dvd ℚ α hrootP) ?_
      rw [hP.natDegree_map, NumberField.positivePrimitiveIntMinpoly_natDegree_eq]
    have hintegral : IsIntegral ℤ α := by
      refine ⟨P, hP, ?_⟩
      rw [algebraMap_int_eq]
      exact NumberField.positivePrimitiveIntMinpoly_eval₂_at α hα
    have hM : NumberField.algebraicMahlerMeasure α = ∏ z ∈ conjugates α, max 1 ‖z‖ := by
      change ((P.map (Int.castRingHom ℂ)).mahlerMeasure) = _
      have hmap : P.map (Int.castRingHom ℂ) = (minpoly ℚ α).map (algebraMap ℚ ℂ) := by
        rw [← hPmin, Polynomial.map_map]
        exact congrArg (fun f : ℤ →+* ℂ => P.map f) (RingHom.ext_int _ _)
      rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hP.map _).leadingCoeff, norm_one,
        one_mul, hmap, ← aroots_def, conjugates, ← Finset.prod_map_val,
        Multiset.toFinset_val, Multiset.dedup_eq_self.mpr]
      exact nodup_roots (minpoly.irreducible hα.isIntegral).separable.map
    let r := primeCountParameter d
    let m := baseMultiplicity d
    have hr1 : (1 : ℝ) ≤ r := (le_max_left _ _).trans hr'
    have hrA : 1 + δ ≤ (r : ℝ) + A :=
      ((le_max_right 1 (1 + δ)).trans hr').trans
        (le_add_of_nonneg_right (Nat.cast_nonneg A))
    have hmoment := measure_bound_with_moments hintegral hα0 hαroot hδ A r m hA hrA hm' hprime
    dsimp only at hmoment hproxy
    rw [← hM] at hmoment
    let E : ℝ := 2 * (m + sumWeights r) * (m + weightedPrimeUpper r A δ)
    have hE : 0 < E := by
      have h₁ : (0 : ℝ) < m := by exact_mod_cast hm'
      have h₂ : 0 ≤ sumWeights r := by unfold sumWeights; positivity
      have h₃ : 0 ≤ weightedPrimeUpper r A δ := by
        have hlog : 0 ≤ Real.log ((r : ℝ) + A) :=
          Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg A) |>.trans' hr1)
        have hJ : 0 ≤ sumIndexWeights r := by
          unfold sumIndexWeights
          exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr1)) (by norm_num)
        unfold weightedPrimeUpper
        positivity
      exact mul_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg h₁ h₂))
        (add_pos_of_pos_of_nonneg h₁ h₃)
    have hprod : b * dobrowolskiScale d * E < E * Real.log
        (NumberField.algebraicMahlerMeasure α) := by
      dsimp only [E, r, m]
      linarith only [hproxy, hmoment]
    have hlog : b * dobrowolskiScale d < Real.log (NumberField.algebraicMahlerMeasure α) := by
      rw [mul_comm E] at hprod
      exact lt_of_mul_lt_mul_right hprod hE.le
    rw [add_comm]
    exact (Real.add_one_le_exp _).trans
      ((Real.le_log_iff_exp_le (zero_lt_one.trans_le
        (NumberField.one_le_algebraicMahlerMeasure α))).mp hlog.le)
  · have hP' : P.leadingCoeff ≠ 1 := hP
    have hlc : (2 : ℤ) ≤ P.leadingCoeff := by dsimp only [P] at *; omega
    have hM : (2 : ℝ) ≤ NumberField.algebraicMahlerMeasure α := by
      calc
        (2 : ℝ) ≤ (P.leadingCoeff : ℝ) := by exact_mod_cast hlc
        _ = ‖P.leadingCoeff‖ := by rw [Int.norm_eq_abs, abs_of_nonneg (by exact_mod_cast hpos.le)]
        _ ≤ _ := Polynomial.leadingCoeff_le_mapMahlerMeasure _ _ Complex.isometry_intCast
    exact le_trans (by linarith only [hsmall]) hM

end MathlibExt.NumberTheory.AsymptoticDobrowolski
