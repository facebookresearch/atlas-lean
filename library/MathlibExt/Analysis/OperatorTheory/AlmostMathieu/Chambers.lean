/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.TransferMatrix

/-!
# Chambers' formula

For a rational frequency `p / q` in lowest terms, the trace of the transfer matrix of the almost
Mathieu operator over a period depends on the phase `x` only through `-2 λ ^ q cos (2 π q x)`.
-/

@[expose] public section

open Filter Topology Complex Set Matrix Polynomial
open scoped ComplexConjugate

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- The potential `x ↦ 2 λ cos (2 π x)` of the almost Mathieu operator with coupling `λ`. -/
noncomputable def amoV (lam x : ℝ) : ℝ := 2 * lam * Real.cos (2 * Real.pi * x)

/-- The character `x ↦ exp (2 π i x)`. -/
noncomputable def ex (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * I)

/-- The character `ex` turns sums into products. -/
theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  rw [ex, ex, ex, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The character `ex` takes the value `1` at `0`. -/
theorem ex_zero : ex 0 = 1 := by simp [ex]

/-- The character `ex` has no zeros. -/
theorem ex_ne_zero (x : ℝ) : ex x ≠ 0 := Complex.exp_ne_zero _

/-- The character `ex` has modulus one at every real number. -/
theorem norm_ex (x : ℝ) : ‖ex x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The value of the character `ex` at `-x` is the inverse of its value at `x`. -/
theorem ex_neg (x : ℝ) : ex (-x) = (ex x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← ex_add, neg_add_cancel, ex_zero])

/-- The character `ex` takes the value `1` at every integer. -/
theorem ex_int (n : ℤ) : ex n = 1 := by
  rw [ex, Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

/-- The character `ex` is invariant under translation by integers. -/
theorem ex_add_int (x : ℝ) (n : ℤ) : ex (x + n) = ex x := by rw [ex_add, ex_int, mul_one]

private theorem ex_nat_mul (n : ℕ) (x : ℝ) : ex (n * x) = ex x ^ n := by
  rw [ex, ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem ex_half : ex (1 / 2) = -1 := by
  rw [ex, show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * I = Real.pi * I by push_cast; ring,
    Complex.exp_pi_mul_I]

private theorem ex_quarter : ex (1 / 4) = I := by
  rw [ex, show ((2 * Real.pi * (1 / 4) : ℝ) : ℂ) * I = Real.pi / 2 * I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

private theorem ex_add_ex_neg (x : ℝ) :
    ex x + ex (-x) = ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  have h1 : ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) =
      2 * Complex.cos ((2 * Real.pi * x : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.two_cos, ex, ex]
  congr 2
  push_cast
  ring

/-- The character `ex` is continuous. -/
theorem continuous_ex : Continuous ex := by
  unfold ex
  fun_prop

/-- The potential `2 λ cos (2 π x)` equals `λ (ex x + (ex x)⁻¹)`, as a complex number. -/
theorem ofReal_amoV (lam x : ℝ) : (amoV lam x : ℂ) = lam * (ex x + (ex x)⁻¹) := by
  rw [← ex_neg, ex_add_ex_neg, amoV]
  push_cast
  ring

/-- The potential of the almost Mathieu operator is even. -/
theorem amoV_neg (lam x : ℝ) : amoV lam (-x) = amoV lam x := by
  simp [amoV]

/-- The potential of the almost Mathieu operator is `1`-periodic. -/
theorem amoV_add_one (lam x : ℝ) : amoV lam (x + 1) = amoV lam x := by
  rw [amoV, amoV, show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

/-- The potential of the almost Mathieu operator is continuous. -/
theorem continuous_amoV (lam : ℝ) : Continuous (amoV lam) := by
  unfold amoV
  fun_prop

/-- The potential of the almost Mathieu operator with coupling `λ` has absolute value at most
`2 |λ|`. -/
theorem abs_amoV_le (lam x : ℝ) : |amoV lam x| ≤ 2 * |lam| := by
  rw [amoV, abs_mul, abs_mul, abs_two]
  calc 2 * |lam| * |Real.cos (2 * Real.pi * x)| ≤ 2 * |lam| * 1 := by
        gcongr
        exact Real.abs_cos_le_one _
    _ = 2 * |lam| := mul_one _

/-- The one-step transfer matrix of the almost Mathieu operator, multiplied by `y = exp (2 π i x)`,
as a matrix of polynomials in `y`. -/
noncomputable def chMat (lam z w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  !![0, X; -X, C z * X - C lam * (C w * X ^ 2 + C w⁻¹)]

/-- The product of the first `n` matrices `chMat lam z (w j)`, `j ≥ 1`. -/
noncomputable def chQ (lam z : ℂ) (w : ℕ → ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ[X]
  | 0 => 1
  | n + 1 => chMat lam z (w (n + 1)) * chQ lam z w n

private theorem eval_chMat (lam α x : ℝ) (z : ℂ) (t : ℝ) :
    (evalRingHom (ex x)).mapMatrix (chMat lam z (ex (t * α))) =
      ex x • transT (amoV lam) (x + t * α) z := by
  have h1 : (amoV lam (x + t * α) : ℂ) =
      lam * (ex (t * α) * ex x + (ex (t * α))⁻¹ * (ex x)⁻¹) := by
    rw [ofReal_amoV, add_comm x, ex_add, mul_inv]
  have h2 := ex_ne_zero x
  ext i j
  fin_cases i <;> fin_cases j
  · simp [chMat, transT]
  · simp [chMat, transT]
  · simp [chMat, transT]
  · simp [chMat, transT, h1]
    field_simp

private theorem eval_chQ (lam α x : ℝ) (z : ℂ) (n : ℕ) :
    (evalRingHom (ex x)).mapMatrix (chQ lam z (fun j ↦ ex (j * α)) n) =
      ex x ^ n • transA (amoV lam) α x z n := by
  induction n with
  | zero => simp [chQ, transA]
  | succ n ih =>
    rw [chQ, map_mul, ih, transA, eval_chMat, Matrix.mul_smul, Matrix.smul_mul, pow_succ,
      mul_smul]
    push_cast
    rfl

private theorem natDegree_chQ_le (lam z : ℂ) (w : ℕ → ℂ) (n : ℕ) :
    ∀ i j, (chQ lam z w n i j).natDegree ≤ 2 * n := by
  induction n with
  | zero =>
    intro i j
    rw [chQ, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    have h1 : ∀ i k, (chMat lam z (w (n + 1)) i k).natDegree ≤ 2 := by
      intro i k
      fin_cases i <;> fin_cases k
      · simp [chMat]
      · simp [chMat]
      · simp [chMat]
      · simp only [chMat, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        compute_degree
    intro i j
    rw [chQ, Matrix.mul_apply, Fin.sum_univ_two]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have := h1 i 0
      have := ih 0 j
      omega
    · refine natDegree_mul_le.trans ?_
      have := h1 i 1
      have := ih 1 j
      omega

private theorem eval_zero_chQ (lam z : ℂ) (w : ℕ → ℂ) (n : ℕ) :
    (evalRingHom 0).mapMatrix (chQ lam z w (n + 1)) =
      !![0, 0; 0, ∏ j ∈ Finset.range (n + 1), (-lam * (w (j + 1))⁻¹)] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chQ, chMat]
  | succ n ih =>
    rw [chQ, map_mul, ih, Finset.prod_range_succ _ (n + 1)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chMat, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- Let `v` be `1`-periodic and let `q α = p` for a natural number `q` and an integer `p`. At every
energy, the trace of the transfer matrix over `q` steps is the same at the phases `x + α` and
`x`. -/
theorem trace_transA_add {v : ℝ → ℝ} (hp : Function.Periodic v 1) {α : ℝ} {p : ℤ} {q : ℕ}
    (hα : q * α = p) (x : ℝ) (z : ℂ) :
    (transA v α (x + α) z q).trace = (transA v α x z q).trace := by
  have h1 := transA_add v α x z q 1
  have h2 := transA_add v α x z 1 q
  rw [add_comm q 1, h2] at h1
  have h3 : transA v α (x + q * α) z 1 = transA v α x z 1 := by
    rw [hα]
    have : v (x + p + (((0 : ℕ) : ℝ) + 1) * α) = v (x + (((0 : ℕ) : ℝ) + 1) * α) := by
      have h := hp.int_mul p (x + (((0 : ℕ) : ℝ) + 1) * α)
      rw [mul_one] at h
      rw [← h]
      congr 1
      ring
    simp only [transA, transT, this]
  rw [h3, Nat.cast_one, one_mul] at h1
  set S := transA v α x z 1 with hS
  have hSdet : IsUnit S.det := by rw [hS, det_transA]; exact isUnit_one
  have h4 : transA v α (x + α) z q = S * transA v α x z q * S⁻¹ := by
    rw [h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSdet, Matrix.mul_one]
  rw [h4, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mul]

private theorem infinite_range_ex : (Set.range ex).Infinite := by
  have h1 : IsPreconnected (Set.range ex) := isPreconnected_range continuous_ex
  refine h1.infinite_of_nontrivial ⟨ex 0, ⟨0, rfl⟩, ex (1 / 2), ⟨_, rfl⟩, ?_⟩
  rw [ex_zero, ex_half]
  norm_num

/- The trace over a period as a trigonometric polynomial with frequencies `0, ± q`. -/
private theorem exists_trace_eq (lam : ℝ) {α : ℝ} {p : ℤ} {q : ℕ} (hq : q ≠ 0)
    (hcop : IsCoprime p (q : ℤ)) (hα : q * α = p) (z : ℂ) :
    ∃ b c : ℂ, ∀ x : ℝ, (transA (amoV lam) α x z q).trace =
      (∏ j ∈ Finset.range q, (-lam * (ex (((j + 1 : ℕ) : ℝ) * α))⁻¹)) * (ex x ^ q)⁻¹ + b +
        c * ex x ^ q := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hα' : α = p / q := by rw [← hα]; field_simp
  set w : ℕ → ℂ := fun j ↦ ex (j * α) with hw
  set Q : ℂ[X] := (chQ lam z w q).trace with hQ
  have heval : ∀ x, Q.eval (ex x) = ex x ^ q * (transA (amoV lam) α x z q).trace := by
    intro x
    have h := eval_chQ lam α x z q
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coe_evalRingHom, Matrix.smul_apply,
      smul_eq_mul] at h0 h1
    rw [hQ, Matrix.trace_fin_two, eval_add, h0, h1, Matrix.trace_fin_two]
    ring
  have hdeg : Q.natDegree < 2 * q + 1 := by
    rw [hQ, Matrix.trace_fin_two]
    refine Nat.lt_succ_of_le ((natDegree_add_le _ _).trans (max_le ?_ ?_))
    · exact natDegree_chQ_le lam z w q 0 0
    · exact natDegree_chQ_le lam z w q 1 1
  -- invariance under rotation by the primitive root `ω`
  set ω : ℂ := ex α with hω
  have hprim : IsPrimitiveRoot ω q := by
    have h := Complex.isPrimitiveRoot_exp_of_isCoprime p q hq hcop
    have h2 : ω = Complex.exp (2 * Real.pi * I * (p / q)) := by
      rw [hω, ex, hα']
      congr 1
      push_cast
      ring
    rw [h2]
    exact h
  have hinv : Q.comp (C ω * X) = Q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (infinite_range_ex.mono ?_)
    rintro _ ⟨x, rfl⟩
    change (Q.comp (C ω * X)).eval (ex x) = Q.eval (ex x)
    rw [eval_comp, eval_mul, eval_C, eval_X, hω, ← ex_add, add_comm α x, heval, heval,
      trace_transA_add (amoV_add_one lam) hα, ex_add, mul_pow, ← hω, hprim.pow_eq_one, mul_one]
  have hcoeff : ∀ k, ¬ q ∣ k → Q.coeff k = 0 := by
    intro k hk
    have h1 := congrArg (fun P ↦ P.coeff k) hinv
    simp only [comp_C_mul_X_coeff] at h1
    have h2 : ω ^ k ≠ 1 := fun h ↦ hk (hprim.dvd_of_pow_eq_one k h)
    have h3 : Q.coeff k * (ω ^ k - 1) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr h2)
  have hsum : ∀ y : ℂ, Q.eval y =
      Q.coeff 0 + Q.coeff q * y ^ q + Q.coeff (2 * q) * y ^ (2 * q) := by
    intro y
    rw [eval_eq_sum_range' hdeg]
    have hsub : ({0, q, 2 * q} : Finset ℕ) ⊆ Finset.range (2 * q + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · simp only [pow_zero, mul_one]
        ring
      · simp only [Finset.mem_singleton]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · intro k hk hk'
      rw [hcoeff k, zero_mul]
      rintro ⟨m, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
      rw [Finset.mem_range] at hk
      obtain ⟨h1, h2, h3⟩ := hk'
      have hm0 : m ≠ 0 := by rintro rfl; exact h1 (mul_zero q)
      have hm1 : m ≠ 1 := by rintro rfl; exact h2 (mul_one q)
      have hm2 : m ≠ 2 := by rintro rfl; exact h3 (mul_comm q 2)
      have hm3 : 3 ≤ m := by omega
      have : q * 3 ≤ q * m := Nat.mul_le_mul_left q hm3
      omega
  have h0 : Q.coeff 0 = ∏ j ∈ Finset.range q, (-lam * (ex (((j + 1 : ℕ) : ℝ) * α))⁻¹) := by
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    rw [coeff_zero_eq_eval_zero]
    have h := eval_zero_chQ lam z w n
    have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 1) 1
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coe_evalRingHom] at h1 h2
    rw [hQ, Matrix.trace_fin_two, eval_add, h1, h2]
    simp [hw]
  refine ⟨Q.coeff q, Q.coeff (2 * q), fun x ↦ ?_⟩
  have h1 := heval x
  rw [hsum, h0] at h1
  have h2 : ex x ^ q ≠ 0 := pow_ne_zero _ (ex_ne_zero x)
  generalize (∏ j ∈ Finset.range q, (-(lam : ℂ) * (ex (((j + 1 : ℕ) : ℝ) * α))⁻¹)) = P at h1 ⊢
  rw [← inv_mul_cancel_left₀ h2 (transA (amoV lam) α x z q).trace, ← h1, mul_comm 2 q, pow_mul]
  field_simp

private theorem sum_range_succ_cast (q : ℕ) :
    2 * ∑ j ∈ Finset.range q, ((j + 1 : ℕ) : ℝ) = q * (q + 1) := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem prod_ex (f : ℕ → ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range n, ex (f j) = ex (∑ j ∈ Finset.range n, f j) := by
  induction n with
  | zero => simp [ex_zero]
  | succ n ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, ex_add]

/- The product of the phases over a period of a rational frequency in lowest terms. -/
private theorem prod_neg_lam_ex (lam : ℝ) {α : ℝ} {p : ℤ} {q : ℕ} (hcop : IsCoprime p (q : ℤ))
    (hα : q * α = p) :
    ∏ j ∈ Finset.range q, (-(lam : ℂ) * (ex (((j + 1 : ℕ) : ℝ) * α))⁻¹) = -(lam : ℂ) ^ q := by
  have h1 : ∀ j : ℕ, (ex (((j + 1 : ℕ) : ℝ) * α))⁻¹ = ex (-(((j + 1 : ℕ) : ℝ) * α)) := fun j ↦
    (ex_neg _).symm
  simp only [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, prod_ex,
    Finset.sum_neg_distrib, ← Finset.sum_mul]
  have h2 : (∑ j ∈ Finset.range q, ((j + 1 : ℕ) : ℝ)) * α = ((p * (q + 1) : ℤ) : ℝ) / 2 := by
    have h3 := sum_range_succ_cast q
    push_cast at h3 ⊢
    rw [← hα]
    linear_combination (α / 2) * h3
  rw [h2]
  rcases Nat.even_or_odd q with hq | hq
  · have hp : Odd p := by
      rcases Int.even_or_odd p with h | h
      · exfalso
        obtain ⟨a, ha⟩ := h
        obtain ⟨b, hb⟩ := hq
        have h3 : (2 : ℤ) ∣ p := ⟨a, by rw [ha]; ring⟩
        have h4 : (2 : ℤ) ∣ (q : ℤ) := ⟨b, by rw [hb]; push_cast; ring⟩
        have h5 := hcop.isUnit_of_dvd' h3 h4
        rw [Int.isUnit_iff] at h5
        omega
      · exact h
    have hodd : Odd (p * (q + 1) : ℤ) :=
      hp.mul (by obtain ⟨b, hb⟩ := hq; exact ⟨b, by rw [hb]; push_cast; ring⟩)
    obtain ⟨m, hm⟩ := hodd
    have h6 : -(((p * (q + 1) : ℤ) : ℝ) / 2) = 1 / 2 + ((-m - 1 : ℤ) : ℝ) := by
      rw [hm]; push_cast; ring
    rw [h6, ex_add_int, ex_half, hq.neg_pow]
    ring
  · have heven : Even (p * (q + 1) : ℤ) := by
      refine Even.mul_left ?_ p
      obtain ⟨b, hb⟩ := hq
      exact ⟨b + 1, by rw [hb]; push_cast; ring⟩
    obtain ⟨m, hm⟩ := heven
    have h6 : -(((p * (q + 1) : ℤ) : ℝ) / 2) = ((-m : ℤ) : ℝ) := by
      rw [hm]; push_cast; ring
    rw [h6, ex_int, hq.neg_pow, mul_one]

/-- **Chambers' formula.** Let `q ≠ 0`, let `p` be coprime to `q` and let `q α = p`. For every `z`
there is a complex number `b` such that at every phase `x` the trace of the transfer matrix over `q`
steps of the almost Mathieu operator with coupling `λ` is `b - 2 λ ^ q cos (2 π q x)`. -/
theorem exists_trace_eq_sub_cos (lam : ℝ) {α : ℝ} {p : ℤ} {q : ℕ} (hq : q ≠ 0)
    (hcop : IsCoprime p (q : ℤ)) (hα : q * α = p) (z : ℂ) : ∃ b : ℂ, ∀ x : ℝ,
      (transA (amoV lam) α x z q).trace =
        b - ((2 * lam ^ q * Real.cos (2 * Real.pi * (q * x)) : ℝ) : ℂ) := by
  obtain ⟨b, c, h1⟩ := exists_trace_eq lam hq hcop hα z
  have hα' : q * (-α) = ((-p : ℤ) : ℝ) := by push_cast; rw [← hα]; ring
  obtain ⟨b', c', h2⟩ := exists_trace_eq lam hq hcop.neg_left hα' z
  rw [prod_neg_lam_ex lam hcop hα] at h1
  rw [prod_neg_lam_ex lam hcop.neg_left hα'] at h2
  -- the reflection `x ↦ -x`, `α ↦ -α`
  have h3 : ∀ x, ∀ n, transA (amoV lam) (-α) (-x) z n = transA (amoV lam) α x z n := by
    intro x n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [transA, transA, ih]
      congr 1
      rw [transT, transT, show -x + ((n : ℝ) + 1) * -α = -(x + (n + 1) * α) by ring, amoV_neg]
  have h4 : ∀ x : ℝ, -(lam : ℂ) ^ q * (ex (q * x))⁻¹ + b + c * ex (q * x) =
      -(lam : ℂ) ^ q * ex (q * x) + b' + c' * (ex (q * x))⁻¹ := by
    intro x
    have h5 := h1 x
    have h6 := h2 (-x)
    rw [h3, h5, ex_neg, inv_pow, inv_inv, ← ex_nat_mul] at h6
    exact h6
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have e0 := h4 0
  have e1 := h4 (1 / 4 / q)
  have e2 := h4 (1 / 2 / q)
  rw [mul_zero, ex_zero] at e0
  rw [mul_div_cancel₀ _ hq0, ex_quarter] at e1
  rw [mul_div_cancel₀ _ hq0, ex_half] at e2
  have hc : c = -(lam : ℂ) ^ q := by
    rw [Complex.inv_I] at e1
    norm_num at e0 e2
    have e3 : (c + (lam : ℂ) ^ q) * I = 0 := by
      have hI : I * I = -1 := Complex.I_mul_I
      linear_combination (1 / 2 : ℂ) * e1 - (1 / 4 : ℂ) * e0 - (1 / 4 : ℂ) * e2 +
        (I / 4) * e0 - (I / 4) * e2
    have e4 := (mul_eq_zero.mp e3).resolve_right Complex.I_ne_zero
    linear_combination e4
  refine ⟨b, fun x ↦ ?_⟩
  rw [h1 x, hc, ← ex_nat_mul, ← ex_neg]
  have h7 := ex_add_ex_neg (q * x)
  push_cast at h7 ⊢
  linear_combination (-(lam : ℂ) ^ q) * h7

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
