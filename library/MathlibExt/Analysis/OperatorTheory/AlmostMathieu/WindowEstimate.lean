/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.PeriodicSpectrum

/-!
# Excluding energies by comparison with a periodic operator on windows

If the resolvents of the operators with a nearby frequency are bounded by `1 / d` at an energy
`E`, uniformly in the phase, and their transfer matrices grow at the scale `K`, then the energy
`E` is not an approximate eigenvalue for the original frequency, provided that the change of the
potential on windows of length `K` is small compared with `d`.
-/

@[expose] public section

open Filter Topology Complex Set Matrix

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/- If `w = M₁ a` and `b = M₂ w` with `det M₁ = 1`, then `w` is small compared with `a` and `b`
whenever some entry of `M₂ M₁` is large compared with the entries of `M₁` and `M₂`. -/
private theorem norm_mul_le_of_dichotomy {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ} (hdet : M₁.det = 1)
    {a w b : Fin 2 → ℂ} (hw : w = M₁ *ᵥ a) (hb : b = M₂ *ᵥ w) {S N m : ℝ} (hS : 0 ≤ S)
    (h1 : ∀ i j, ‖M₁ i j‖ ≤ S) (h2 : ∀ i j, ‖M₂ i j‖ ≤ S) (ha : ∀ i, ‖a i‖ ≤ N)
    (hbN : ∀ i, ‖b i‖ ≤ N) (hm : ∀ i, ‖w i‖ ≤ m) (hm' : m = ‖w 0‖ ∨ m = ‖w 1‖) (i j : Fin 2) :
    ‖(M₂ * M₁) i j‖ * m ≤ 4 * S * N := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (ha 0)
  rcases hm0.eq_or_lt with h0 | hmpos
  · rw [← h0, mul_zero]; positivity
  have hw0 : w 0 = M₁ 0 0 * a 0 + M₁ 0 1 * a 1 := by
    rw [hw]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hw1 : w 1 = M₁ 1 0 * a 0 + M₁ 1 1 * a 1 := by
    rw [hw]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hbi : b i = M₂ i 0 * w 0 + M₂ i 1 * w 1 := by
    rw [hb]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [Matrix.det_fin_two] at hdet
  -- `ω (a, e_j)`
  set c : ℂ := a 0 * (if j = 1 then 1 else 0) - a 1 * (if j = 0 then 1 else 0) with hc
  have hcN : ‖c‖ ≤ N := by
    rw [hc]
    fin_cases j
    · simpa using ha 1
    · simpa using ha 0
  have key : (M₂ * M₁) i j * (w 0 * (starRingEnd ℂ) (w 0) + w 1 * (starRingEnd ℂ) (w 1)) =
      (M₁ 0 j * (starRingEnd ℂ) (w 0) + M₁ 1 j * (starRingEnd ℂ) (w 1)) * b i +
        c * (M₂ i 1 * (starRingEnd ℂ) (w 0) - M₂ i 0 * (starRingEnd ℂ) (w 1)) := by
    have hc' : c = w 0 * M₁ 1 j - w 1 * M₁ 0 j := by
      rw [hc, hw0, hw1]
      fin_cases j
      · simp
        linear_combination (a 1) * hdet
      · simp
        linear_combination (-a 0) * hdet
    rw [hc', hbi, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hsq : w 0 * (starRingEnd ℂ) (w 0) + w 1 * (starRingEnd ℂ) (w 1) =
      ((‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hm2 : m ^ 2 ≤ ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
    rcases hm' with h | h
    · rw [h]; nlinarith [sq_nonneg ‖w 1‖]
    · rw [h]; nlinarith [sq_nonneg ‖w 0‖]
  have hle : ‖(M₂ * M₁) i j‖ * m ^ 2 ≤ 4 * S * N * m := by
    calc ‖(M₂ * M₁) i j‖ * m ^ 2 ≤ ‖(M₂ * M₁) i j‖ * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by gcongr
      _ = ‖(M₂ * M₁) i j * (w 0 * (starRingEnd ℂ) (w 0) + w 1 * (starRingEnd ℂ) (w 1))‖ := by
          rw [hsq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ (S * m + S * m) * N + N * (S * m + S * m) := by
          rw [key]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          gcongr
          · refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
            gcongr
            · exact h1 0 j
            · exact hm 0
            · exact h1 1 j
            · exact hm 1
          · exact hbN i
          · refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
            gcongr
            · exact h2 i 1
            · exact hm 0
            · exact h2 i 0
            · exact hm 1
      _ = 4 * S * N * m := by ring
  have : ‖(M₂ * M₁) i j‖ * m * m ≤ 4 * S * N * m := by rw [mul_assoc, ← pow_two]; exact hle
  exact le_of_mul_le_mul_right this hmpos

/- Transport of a solution by the transfer matrices. -/
private theorem mulVec_transA_of_solution (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) {ζ : ℤ → ℂ} (n : ℤ) (k : ℕ)
    (h : ∀ m : ℤ, n < m → m ≤ n + k →
      ζ (m + 1) + ζ (m - 1) + (v (x + m * α) : ℂ) * ζ m = z * ζ m) :
    ![ζ (n + k), ζ (n + k + 1)] = transA v α (x + n * α) z k *ᵥ ![ζ n, ζ (n + 1)] := by
  induction k with
  | zero => simp [transA]
  | succ k ih =>
    have ih' := ih fun m h1 h2 ↦ h m h1 (by push_cast; omega)
    rw [transA, ← Matrix.mulVec_mulVec, ← ih']
    have h1 := h (n + k + 1) (by omega) (by push_cast; omega)
    have e1 : x + n * α + ((k : ℝ) + 1) * α = x + ((n + k + 1 : ℤ) : ℝ) * α := by push_cast; ring
    rw [e1, transT]
    rw [show n + (k : ℤ) + 1 - 1 = n + k by ring] at h1
    ext i
    fin_cases i
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_add, Nat.cast_one, Fin.zero_eta,
        Fin.isValue, Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Int.cast_add,
        Int.cast_natCast, Int.cast_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Fin.sum_univ_two, zero_mul, Matrix.cons_val_one, one_mul, zero_add]
      congr 1
      ring
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_add, Nat.cast_one, Fin.mk_one,
        Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.mulVec, dotProduct,
        Int.cast_add, Int.cast_natCast, Int.cast_one, Matrix.of_apply, Matrix.cons_val',
        Fin.sum_univ_two, Matrix.cons_val_zero, neg_mul, one_mul]
      rw [show n + ((k : ℤ) + 1) + 1 = n + k + 1 + 1 by ring]
      push_cast at h1
      linear_combination h1

private theorem norm_sq_le_sum {w : L2Z} {T : Finset ℤ} {b : ℤ → ℝ} (h0 : ∀ n ∉ T, w n = 0)
    (hb : ∀ n ∈ T, ‖w n‖ ^ 2 ≤ b n) : ‖w‖ ^ 2 ≤ ∑ n ∈ T, b n := by
  have h1 : HasSum (fun n ↦ ‖w n‖ ^ 2) (∑ n ∈ T, ‖w n‖ ^ 2) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [h0 n hn]; simp
  rw [(hasSum_norm_sq w).unique h1]
  exact Finset.sum_le_sum hb

private theorem sum_norm_sq_le (w : L2Z) (T : Finset ℤ) : ∑ n ∈ T, ‖w n‖ ^ 2 ≤ ‖w‖ ^ 2 :=
  sum_le_hasSum T (fun _ _ ↦ by positivity) (hasSum_norm_sq w)

/- Summation over all windows of a given length. -/
private theorem hasSum_window {a : ℤ → ℝ} {A : ℝ} (h : HasSum a A) (s : ℤ) (L : ℕ) :
    HasSum (fun c : ℤ ↦ ∑ n ∈ Finset.Ico (c + s) (c + s + L), a n) (L * A) := by
  have h1 : ∀ c : ℤ, ∑ n ∈ Finset.Ico (c + s) (c + s + L), a n =
      ∑ i ∈ Finset.Ico (0 : ℤ) L, a (c + (s + i)) := by
    intro c
    refine Finset.sum_nbij' (fun n ↦ n - (c + s)) (fun i ↦ c + s + i) (fun n hn ↦ ?_)
      (fun i hi ↦ ?_) (fun n _ ↦ by ring) (fun i _ ↦ by ring) fun n _ ↦ ?_
    · rw [Finset.mem_Ico] at hn ⊢; omega
    · rw [Finset.mem_Ico] at hi ⊢; omega
    · congr 1; ring
  simp only [h1]
  have h2 : HasSum (fun c : ℤ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) L, a (c + (s + i)))
      (∑ _i ∈ Finset.Ico (0 : ℤ) L, A) :=
    hasSum_sum fun i _ ↦ (Equiv.addRight (s + i)).hasSum_iff.mpr h
  simpa using h2

section

variable {v : ℝ → ℝ} {B : ℝ}

/- A solution of the homogeneous equation near a site is small there. -/
private theorem norm_apply_le_of_homogeneous (hB : ∀ x, |v x| ≤ B) {α y e : ℝ} {K : ℕ} {S Y : ℝ}
    (hY0 : 0 < Y) (hS : ∀ y i j, ‖transA v α y e K i j‖ ≤ S)
    (hY : ∀ y, ∃ i j, Y ≤ ‖transA v α y e (K + K) i j‖) (ζ : L2Z) (n : ℤ)
    (h : ∀ m : ℤ, n - K < m → m ≤ n + K →
      schrOp (fun j : ℤ ↦ v (y + j * α)) ζ m = (e : ℂ) * ζ m) :
    ‖ζ n‖ ≤ 4 * S / Y * ‖ζ‖ := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 0 0)
  have h' : ∀ m : ℤ, n - K < m → m ≤ n + K →
      ζ (m + 1) + ζ (m - 1) + (v (y + m * α) : ℂ) * ζ m = (e : ℂ) * ζ m := by
    intro m h1 h2
    rw [← schrOp_apply (V := fun j : ℤ ↦ v (y + j * α)) (fun j ↦ hB _) ζ m]
    exact h m h1 h2
  have t1 := mulVec_transA_of_solution v α y (e : ℂ) (ζ := ζ) (n - K) K
    (fun m h1 h2 ↦ h' m h1 (by omega))
  have t2 := mulVec_transA_of_solution v α y (e : ℂ) (ζ := ζ) n K
    (fun m h1 h2 ↦ h' m (by omega) h2)
  rw [show n - (K : ℤ) + K = n by ring] at t1
  obtain ⟨i, j, hij⟩ := hY (y + ((n - K : ℤ) : ℝ) * α)
  have hprod : transA v α (y + ((n - K : ℤ) : ℝ) * α) e (K + K) =
      transA v α (y + n * α) e K * transA v α (y + ((n - K : ℤ) : ℝ) * α) e K := by
    rw [transA_add, show y + ((n - K : ℤ) : ℝ) * α + K * α = y + n * α by push_cast; ring]
  rw [hprod] at hij
  have hN : ∀ k : ℤ, ‖ζ k‖ ≤ ‖ζ‖ := norm_apply_le ζ
  have key := norm_mul_le_of_dichotomy (det_transA v α _ _ _) t1 t2 hS0
    (hS _) (hS _) (N := ‖ζ‖) (m := max ‖ζ n‖ ‖ζ (n + 1)‖)
    (fun i ↦ by fin_cases i <;> simp [hN]) (fun i ↦ by fin_cases i <;> simp [hN])
    (fun i ↦ by fin_cases i <;> simp)
    (by
      rcases max_choice ‖ζ n‖ ‖ζ (n + 1)‖ with h1 | h1
      · left; simpa using h1
      · right; simpa using h1) i j
  have h3 : Y * ‖ζ n‖ ≤ 4 * S * ‖ζ‖ := by
    calc Y * ‖ζ n‖ ≤ Y * max ‖ζ n‖ ‖ζ (n + 1)‖ := by gcongr; exact le_max_left _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_right hij
          ((norm_nonneg _).trans (le_max_left _ _))).trans key
  rw [div_mul_eq_mul_div, le_div_iff₀ hY0]
  linarith

/- The estimate on one window. -/
private theorem window_estimate (hB : ∀ x, |v x| ≤ B) {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hLip : ∀ a b, |v a - v b| ≤ Cv * |a - b|) {α α' e d S Y : ℝ} {K : ℕ} (hK : 0 < K)
    (hd : 0 < d) (hY0 : 0 < Y)
    (hres : ∀ y, ∃ R : L2Z →L[ℂ] L2Z, ‖R‖ ≤ 1 / d ∧
      (∀ u, schrOp (fun j : ℤ ↦ v (y + j * α')) (R u) - (e : ℂ) • R u = u) ∧
      ∀ u, R (schrOp (fun j : ℤ ↦ v (y + j * α')) u - (e : ℂ) • u) = u)
    (hS : ∀ y i j, ‖transA v α' y e K i j‖ ≤ S)
    (hY : ∀ y, ∃ i j, Y ≤ ‖transA v α' y e (K + K) i j‖) (x : ℝ) (ψ f : L2Z)
    (hf : f = schrOp (fun j : ℤ ↦ v (x + j * α)) ψ - (e : ℂ) • ψ) (c : ℤ) :
    ∑ n ∈ Finset.Ico c (c + K), ‖ψ n‖ ^ 2 ≤
      ∑ n ∈ Finset.Ico (c + (-(2 * K + 2) : ℤ)) (c + (-(2 * K + 2) : ℤ) + (5 * K + 4 : ℕ)),
        (4 / d ^ 2 * ‖f n‖ ^ 2 +
          (4 * (Cv * (3 * K * |α - α'|)) ^ 2 + 8 * K * (4 * S / Y) ^ 2) / d ^ 2 * ‖ψ n‖ ^ 2) := by
  set κ : ℝ := Cv * (3 * K * |α - α'|) with hκ
  set δ : ℝ := 4 * S / Y with hδ
  have hκ0 : 0 ≤ κ := by positivity
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 0 0)
  have hδ0 : 0 ≤ δ := by positivity
  set y : ℝ := x + c * (α - α') with hy
  obtain ⟨R, hR, hR1, hR2⟩ := hres y
  set H := schrOp (fun j : ℤ ↦ v (y + j * α')) with hH
  have hHa : ∀ (u : L2Z) (m : ℤ), H u m = u (m + 1) + u (m - 1) + (v (y + m * α') : ℂ) * u m :=
    fun u m ↦ schrOp_apply (V := fun j : ℤ ↦ v (y + j * α')) (fun j ↦ hB _) u m
  have hfa : ∀ m : ℤ, f m = ψ (m + 1) + ψ (m - 1) + (v (x + m * α) : ℂ) * ψ m - (e : ℂ) * ψ m := by
    intro m
    rw [hf, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      schrOp_apply (V := fun j : ℤ ↦ v (x + j * α)) (fun j ↦ hB _) ψ m]
  -- the cut-off
  let χ : ℤ → ℂ := fun n ↦ if c - 2 * K ≤ n ∧ n < c + 3 * K then 1 else 0
  have hχ : ∀ n, χ n = 1 ∨ χ n = 0 := fun n ↦ by simp only [χ]; split_ifs <;> simp
  have hχn : ∀ n, ‖χ n‖ ≤ 1 := fun n ↦ by rcases hχ n with h | h <;> simp [h]
  have hmem : ∀ w : L2Z, Summable fun n ↦ ‖χ n * w n‖ ^ 2 := by
    intro w
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (summable_norm_sq w)
    rw [norm_mul, mul_pow]
    calc ‖χ n‖ ^ 2 * ‖w n‖ ^ 2 ≤ 1 ^ 2 * ‖w n‖ ^ 2 := by gcongr; exact hχn n
      _ = ‖w n‖ ^ 2 := by ring
  set φ : L2Z := mkL2Z (fun n ↦ χ n * ψ n) (hmem ψ) with hφ
  set W : ℤ → ℝ := fun n ↦ v (y + n * α') - v (x + n * α) with hW
  have hWb : ∀ n : ℤ, c - 2 * K ≤ n → n < c + 3 * K → |W n| ≤ κ := by
    intro n h1 h2
    refine (hLip _ _).trans ?_
    rw [hκ]
    gcongr
    have e1 : y + n * α' - (x + n * α) = ((c - n : ℤ) : ℝ) * (α - α') := by
      rw [hy]; push_cast; ring
    rw [e1, abs_mul]
    gcongr
    have h3 : |c - n| ≤ 3 * (K : ℤ) := by rw [abs_le]; constructor <;> omega
    have h4 : ((|c - n| : ℤ) : ℝ) ≤ ((3 * (K : ℤ) : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4 ⊢
    exact h4
  have hg1s : Summable fun n ↦ ‖χ n * (f n + (W n : ℂ) * ψ n)‖ ^ 2 := by
    have hWs : Summable fun n ↦ ‖f n + (W n : ℂ) * ψ n‖ ^ 2 := by
      have hWB : ∀ n, |W n| ≤ B + B := fun n ↦
        (abs_sub _ _).trans (add_le_add (hB _) (hB _))
      exact summable_norm_sq (f + mulLin W (B + B) hWB ψ)
    exact hmem (mkL2Z _ hWs)
  set g1 : L2Z := mkL2Z (fun n ↦ χ n * (f n + (W n : ℂ) * ψ n)) hg1s with hg1
  set Bd : L2Z := H φ - (e : ℂ) • φ - g1 with hBd
  have hBda : ∀ n, Bd n = (χ (n + 1) - χ n) * ψ (n + 1) + (χ (n - 1) - χ n) * ψ (n - 1) := by
    intro n
    rw [hBd, lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, hHa]
    simp only [hφ, hg1, mkL2Z_apply, hfa, hW]
    push_cast
    ring
  have hχeq : ∀ n m : ℤ, c - 2 * K ≤ n → n < c + 3 * K → c - 2 * K ≤ m → m < c + 3 * K →
      χ n = χ m := by
    intro n m h1 h2 h3 h4
    simp only [χ]
    rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h3, h4⟩]
  -- the window
  set T : Finset ℤ :=
    Finset.Ico (c + (-(2 * K + 2) : ℤ)) (c + (-(2 * K + 2) : ℤ) + (5 * K + 4 : ℕ)) with hT
  have hTmem : ∀ n : ℤ, n ∈ T ↔ c - 2 * K - 2 ≤ n ∧ n < c + 3 * K + 2 := by
    intro n
    rw [hT, Finset.mem_Ico]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  -- the boundary terms
  have hBdn : ‖Bd‖ ^ 2 ≤ 4 * ∑ n ∈ T, ‖ψ n‖ ^ 2 := by
    set T' : Finset ℤ := Finset.Ico (c - 2 * K - 1) (c + 3 * K + 1) with hT'
    have h1 : ‖Bd‖ ^ 2 ≤ ∑ n ∈ T', (2 * ‖ψ (n + 1)‖ ^ 2 + 2 * ‖ψ (n - 1)‖ ^ 2) := by
      refine norm_sq_le_sum (fun n hn ↦ ?_) fun n _ ↦ ?_
      · rw [hT', Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
        have h2 : χ n = 0 := by
          simp only [χ]; rw [ite_eq_right]; rintro ⟨h3, h4⟩; rcases hn with h | h <;> linarith
        have h3 : χ (n + 1) = 0 := by
          simp only [χ]; rw [ite_eq_right]; rintro ⟨h3, h4⟩; rcases hn with h | h <;> linarith
        have h4 : χ (n - 1) = 0 := by
          simp only [χ]; rw [ite_eq_right]; rintro ⟨h3, h4⟩; rcases hn with h | h <;> linarith
        rw [hBda, h2, h3, h4]
        simp
      · rw [hBda]
        have hdiff : ∀ i j, ‖χ i - χ j‖ ≤ 1 := by
          intro i j
          rcases hχ i with h | h <;> rcases hχ j with h' | h' <;> simp [h, h']
        have h2 : ‖(χ (n + 1) - χ n) * ψ (n + 1) + (χ (n - 1) - χ n) * ψ (n - 1)‖ ≤
            ‖ψ (n + 1)‖ + ‖ψ (n - 1)‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hdiff _ _)
          · rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hdiff _ _)
        calc _ ≤ (‖ψ (n + 1)‖ + ‖ψ (n - 1)‖) ^ 2 := by gcongr
          _ ≤ _ := by nlinarith [sq_nonneg (‖ψ (n + 1)‖ - ‖ψ (n - 1)‖)]
    refine h1.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 : ∑ n ∈ T', ‖ψ (n + 1)‖ ^ 2 ≤ ∑ n ∈ T, ‖ψ n‖ ^ 2 := by
      have h4 : ∑ n ∈ T', ‖ψ (n + 1)‖ ^ 2 = ∑ n ∈ T'.map (addRightEmbedding (1 : ℤ)),
          ‖ψ n‖ ^ 2 := by
        rw [Finset.sum_map]
        rfl
      rw [h4]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun _ _ _ ↦ by positivity
      rw [Finset.mem_map] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      rw [hT', Finset.mem_Ico] at hm
      rw [hTmem, addRightEmbedding_apply]
      omega
    have h3 : ∑ n ∈ T', ‖ψ (n - 1)‖ ^ 2 ≤ ∑ n ∈ T, ‖ψ n‖ ^ 2 := by
      have h4 : ∑ n ∈ T', ‖ψ (n - 1)‖ ^ 2 = ∑ n ∈ T'.map (addRightEmbedding (-1 : ℤ)),
          ‖ψ n‖ ^ 2 := by
        rw [Finset.sum_map]
        rfl
      rw [h4]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun _ _ _ ↦ by positivity
      rw [Finset.mem_map] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      rw [hT', Finset.mem_Ico] at hm
      rw [hTmem, addRightEmbedding_apply]
      omega
    linarith
  -- the main term
  have hg1n : ‖g1‖ ^ 2 ≤ ∑ n ∈ T, (2 * ‖f n‖ ^ 2 + 2 * κ ^ 2 * ‖ψ n‖ ^ 2) := by
    refine norm_sq_le_sum (fun n hn ↦ ?_) fun n _ ↦ ?_
    · rw [hTmem, not_and_or, not_le, not_lt] at hn
      have h2 : χ n = 0 := by
        simp only [χ]; rw [ite_eq_right]; rintro ⟨h3, h4⟩; rcases hn with h | h <;> linarith
      rw [hg1, mkL2Z_apply, h2, zero_mul]
    · rw [hg1, mkL2Z_apply]
      by_cases h1 : c - 2 * K ≤ n ∧ n < c + 3 * K
      · have h2 : χ n = 1 := by simp only [χ]; rw [ite_eq_left h1]
        rw [h2, one_mul]
        have h3 : ‖f n + (W n : ℂ) * ψ n‖ ≤ ‖f n‖ + κ * ‖ψ n‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
          exact hWb n h1.1 h1.2
        calc _ ≤ (‖f n‖ + κ * ‖ψ n‖) ^ 2 := by gcongr
          _ ≤ _ := by nlinarith [sq_nonneg (‖f n‖ - κ * ‖ψ n‖)]
      · have h2 : χ n = 0 := by simp only [χ]; rw [ite_eq_right h1]
        rw [h2, zero_mul, norm_zero, zero_pow two_ne_zero]
        positivity
  -- decomposition of the cut-off function
  set ζ : L2Z := R Bd with hζ
  have hdec : φ = R g1 + ζ := by
    rw [hζ, ← map_add, hBd, add_sub_cancel, hR2]
  have hζn : ‖ζ‖ ≤ 1 / d * ‖Bd‖ := (R.le_opNorm Bd).trans (by gcongr)
  have hRg : ‖R g1‖ ≤ 1 / d * ‖g1‖ := (R.le_opNorm g1).trans (by gcongr)
  have hζs : ∀ n ∈ Finset.Ico c (c + K), ‖ζ n‖ ≤ δ * ‖ζ‖ := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    refine norm_apply_le_of_homogeneous (y := y) hB hY0 hS hY ζ n fun m h1 h2 ↦ ?_
    have h3 := congrArg (fun w : L2Z ↦ w m) (hR1 Bd)
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3
    have h4 : Bd m = 0 := by
      rw [hBda, hχeq (m + 1) m (by omega) (by omega) (by omega) (by omega),
        hχeq (m - 1) m (by omega) (by omega) (by omega) (by omega)]
      ring
    rw [h4] at h3
    exact sub_eq_zero.mp h3
  have hψφ : ∀ n ∈ Finset.Ico c (c + K), ψ n = R g1 n + ζ n := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have h1 : χ n = 1 := by simp only [χ]; rw [ite_eq_left ⟨by omega, by omega⟩]
    have h2 : φ n = ψ n := by rw [hφ, mkL2Z_apply, h1, one_mul]
    rw [← h2, hdec, lp.coeFn_add, Pi.add_apply]
  have hsum1 : ∑ n ∈ Finset.Ico c (c + K), ‖ψ n‖ ^ 2 ≤
      2 * ‖R g1‖ ^ 2 + K * (2 * (δ * ‖ζ‖) ^ 2) := by
    calc ∑ n ∈ Finset.Ico c (c + K), ‖ψ n‖ ^ 2
        ≤ ∑ n ∈ Finset.Ico c (c + K), (2 * ‖R g1 n‖ ^ 2 + 2 * (δ * ‖ζ‖) ^ 2) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [hψφ n hn]
          have h1 := hζs n hn
          calc ‖R g1 n + ζ n‖ ^ 2 ≤ (‖R g1 n‖ + δ * ‖ζ‖) ^ 2 := by
                gcongr
                exact (norm_add_le _ _).trans (by gcongr)
            _ ≤ _ := by nlinarith [sq_nonneg (‖R g1 n‖ - δ * ‖ζ‖)]
      _ = 2 * ∑ n ∈ Finset.Ico c (c + K), ‖R g1 n‖ ^ 2 + K * (2 * (δ * ‖ζ‖) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]
          simp
      _ ≤ _ := by gcongr; exact sum_norm_sq_le _ _
  have h1 : ‖R g1‖ ^ 2 ≤ 1 / d ^ 2 * ‖g1‖ ^ 2 := by
    calc ‖R g1‖ ^ 2 ≤ (1 / d * ‖g1‖) ^ 2 := by gcongr
      _ = _ := by ring
  have h2 : (δ * ‖ζ‖) ^ 2 ≤ δ ^ 2 / d ^ 2 * ‖Bd‖ ^ 2 := by
    calc (δ * ‖ζ‖) ^ 2 ≤ (δ * (1 / d * ‖Bd‖)) ^ 2 := by gcongr
      _ = _ := by ring
  calc ∑ n ∈ Finset.Ico c (c + K), ‖ψ n‖ ^ 2
      ≤ 2 * (1 / d ^ 2 * ∑ n ∈ T, (2 * ‖f n‖ ^ 2 + 2 * κ ^ 2 * ‖ψ n‖ ^ 2)) +
        K * (2 * (δ ^ 2 / d ^ 2 * (4 * ∑ n ∈ T, ‖ψ n‖ ^ 2))) := by
        refine hsum1.trans ?_
        gcongr
        · exact h1.trans (by gcongr)
        · exact h2.trans (by gcongr)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum]
        field_simp
        ring

/-- **Exclusion of approximate eigenvalues.** Let `v` be bounded and Lipschitz with a constant
`Cv ≥ 0`, let `α, α', e, S, τ` be real, let `d, Y > 0` and let `K > 0` be a natural number. Suppose
that the following hold at every phase `y`. If `H'` is the discrete Schrödinger operator with
potential `j ↦ v (y + j α')`, then `H' - e` has a two-sided inverse of norm at most `1 / d`. For the
frequency `α'` and the energy `e`, all entries of the transfer matrix over `K` steps have modulus at
most `S`, and some entry of the one over `2 K` steps has modulus at least `Y`. If
`9 (4 τ ^ 2 + 4 (3 Cv K |α - α'|) ^ 2 + 8 K (4 S / Y) ^ 2) < d ^ 2`, then every `ψ ∈ ℓ²(ℤ)` with
`‖H ψ - e ψ‖ ≤ τ ‖ψ‖` is zero, where `H` is the discrete Schrödinger operator with potential
`j ↦ v (x + j α)` for some phase `x`. -/
theorem eq_zero_of_window_estimate (hB : ∀ x, |v x| ≤ B) {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hLip : ∀ a b, |v a - v b| ≤ Cv * |a - b|) {α α' e d S Y τ : ℝ} {K : ℕ} (hK : 0 < K)
    (hd : 0 < d) (hY0 : 0 < Y)
    (hres : ∀ y, ∃ R : L2Z →L[ℂ] L2Z, ‖R‖ ≤ 1 / d ∧
      (∀ u, schrOp (fun j : ℤ ↦ v (y + j * α')) (R u) - (e : ℂ) • R u = u) ∧
      ∀ u, R (schrOp (fun j : ℤ ↦ v (y + j * α')) u - (e : ℂ) • u) = u)
    (hS : ∀ y i j, ‖transA v α' y e K i j‖ ≤ S)
    (hY : ∀ y, ∃ i j, Y ≤ ‖transA v α' y e (K + K) i j‖) (x : ℝ) (ψ : L2Z)
    (hτ : ‖schrOp (fun j : ℤ ↦ v (x + j * α)) ψ - (e : ℂ) • ψ‖ ≤ τ * ‖ψ‖)
    (hsmall : 9 * (4 * τ ^ 2 + 4 * (Cv * (3 * K * |α - α'|)) ^ 2 + 8 * K * (4 * S / Y) ^ 2) <
      d ^ 2) : ψ = 0 := by
  set f : L2Z := schrOp (fun j : ℤ ↦ v (x + j * α)) ψ - (e : ℂ) • ψ with hf
  set C2 : ℝ := (4 * (Cv * (3 * K * |α - α'|)) ^ 2 + 8 * K * (4 * S / Y) ^ 2) / d ^ 2 with hC2
  have h1 : HasSum (fun c : ℤ ↦ ∑ n ∈ Finset.Ico c (c + K), ‖ψ n‖ ^ 2) (K * ‖ψ‖ ^ 2) := by
    simpa using hasSum_window (hasSum_norm_sq ψ) 0 K
  have h2 := hasSum_window
    (((hasSum_norm_sq f).mul_left (4 / d ^ 2)).add ((hasSum_norm_sq ψ).mul_left C2))
    (-(2 * K + 2) : ℤ) (5 * K + 4)
  have h3 := hasSum_le (fun c ↦ window_estimate hB hCv hLip hK hd hY0 hres hS hY x ψ f hf c) h1 h2
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h4 : ‖f‖ ^ 2 ≤ τ ^ 2 * ‖ψ‖ ^ 2 := by
    calc ‖f‖ ^ 2 ≤ (τ * ‖ψ‖) ^ 2 := by gcongr
      _ = _ := by ring
  have hC20 : 0 ≤ C2 := by positivity
  have h5 : (K : ℝ) * ‖ψ‖ ^ 2 ≤ K * (9 * (4 / d ^ 2 * (τ ^ 2 * ‖ψ‖ ^ 2) + C2 * ‖ψ‖ ^ 2)) := by
    calc (K : ℝ) * ‖ψ‖ ^ 2 ≤ ((5 * K + 4 : ℕ) : ℝ) * (4 / d ^ 2 * ‖f‖ ^ 2 + C2 * ‖ψ‖ ^ 2) := h3
      _ ≤ (K * 9) * (4 / d ^ 2 * (τ ^ 2 * ‖ψ‖ ^ 2) + C2 * ‖ψ‖ ^ 2) := by
          gcongr
          push_cast
          linarith
      _ = _ := by ring
  have h6 : ‖ψ‖ ^ 2 ≤ 9 * (4 / d ^ 2 * (τ ^ 2 * ‖ψ‖ ^ 2) + C2 * ‖ψ‖ ^ 2) :=
    le_of_mul_le_mul_left h5 (by linarith)
  have h7 : d ^ 2 * ‖ψ‖ ^ 2 ≤ 9 * (4 * τ ^ 2 + 4 * (Cv * (3 * K * |α - α'|)) ^ 2 +
      8 * K * (4 * S / Y) ^ 2) * ‖ψ‖ ^ 2 := by
    calc d ^ 2 * ‖ψ‖ ^ 2 ≤ d ^ 2 * (9 * (4 / d ^ 2 * (τ ^ 2 * ‖ψ‖ ^ 2) + C2 * ‖ψ‖ ^ 2)) := by
          gcongr
      _ = _ := by
          rw [hC2]
          field_simp
          ring
  by_contra hne
  have h8 : 0 < ‖ψ‖ ^ 2 := by
    have := norm_pos_iff.mpr hne
    positivity
  nlinarith

end

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
