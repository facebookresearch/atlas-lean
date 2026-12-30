/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.WindowEstimate
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.UniformBounds
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.RealRooted

/-!
# The Lyapunov exponent on an interval of the spectrum

For the almost Mathieu operator with irrational frequency and coupling `0 < λ ≤ 1`, if all
energies of an interval are approximate eigenvalues, then the Lyapunov exponent vanishes almost
everywhere on the interval.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory Polynomial
open scoped ENNReal

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- The real number `E` is an approximate eigenvalue of the discrete Schrödinger operators `H x`:
for every `τ > 0` there are a phase `x` and a nonzero `ψ ∈ ℓ²(ℤ)` with `‖H x ψ - E ψ‖ ≤ τ ‖ψ‖`.
At each phase `x`, the potential of `H x` is `n ↦ v (x + n α)` if this sequence is bounded and
the zero sequence otherwise. -/
def IsApproxEnergy (v : ℝ → ℝ) (α E : ℝ) : Prop :=
  ∀ τ > 0, ∃ (x : ℝ) (ψ : L2Z), ψ ≠ 0 ∧
    ‖schrOp (fun j : ℤ ↦ v (x + j * α)) ψ - (E : ℂ) • ψ‖ ≤ τ * ‖ψ‖

section Growth

variable {v : ℝ → ℝ} {α e C L : ℝ}

private theorem norm_transA_le (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h : ∀ x n, ‖dirDet v α x e n‖ ≤ C * Real.exp (n * L)) {n : ℕ} (hn : 2 ≤ n) (x : ℝ)
    (i j : Fin 2) : ‖transA v α x e n i j‖ ≤ C * Real.exp (n * L) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hmono : ∀ k : ℕ, k ≤ m + 2 → C * Real.exp (k * L) ≤ C * Real.exp ((m + 2 : ℕ) * L) := by
    intro k hk
    have : (k : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hk
    gcongr
  rw [transA_eq]
  fin_cases i <;> fin_cases j
  · simpa using (h (x + α) m).trans (hmono m (by omega))
  · simpa using (h x (m + 1)).trans (hmono (m + 1) (by omega))
  · simpa using (h (x + α) (m + 1)).trans (hmono (m + 1) (by omega))
  · simpa using h x (m + 2)

/- If the trace over `q` steps is large, some entry of the transfer matrix over `m` steps is
large. -/
private theorem exists_entry_ge (hC : 0 < C) (hL : 0 ≤ L)
    (h : ∀ x n, ‖dirDet v α x e n‖ ≤ C * Real.exp (n * L)) {m q : ℕ} (hmq : m + 2 ≤ q) {T : ℝ}
    (y : ℝ) (hT : T ≤ ‖(transA v α y e q).trace‖) :
    ∃ i j, T / (4 * (C * Real.exp ((q - m : ℕ) * L))) ≤ ‖transA v α y e m i j‖ := by
  set S : ℝ := C * Real.exp ((q - m : ℕ) * L) with hS
  have hSpos : 0 < S := by positivity
  by_contra hcon
  push Not at hcon
  have h1 := norm_transA_le hC.le hL h (n := q - m) (by omega) (y + m * α)
  have h2 : transA v α y e q = transA v α (y + m * α) e (q - m) * transA v α y e m := by
    rw [← transA_add]
    congr 1
    omega
  rw [h2, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two] at hT
  have h3 : ∀ i j k l, ‖transA v α (y + m * α) e (q - m) i j * transA v α y e m k l‖ <
      T / 4 := by
    intro i j k l
    rw [norm_mul]
    calc _ ≤ S * ‖transA v α y e m k l‖ := by gcongr; exact h1 i j
      _ < S * (T / (4 * S)) := by gcongr; exact hcon k l
      _ = T / 4 := by field_simp
  have h4 := norm_add_le
    (transA v α (y + m * α) e (q - m) 0 0 * transA v α y e m 0 0 +
      transA v α (y + m * α) e (q - m) 0 1 * transA v α y e m 1 0)
    (transA v α (y + m * α) e (q - m) 1 0 * transA v α y e m 0 1 +
      transA v α (y + m * α) e (q - m) 1 1 * transA v α y e m 1 1)
  have h5 := norm_add_le (transA v α (y + m * α) e (q - m) 0 0 * transA v α y e m 0 0)
    (transA v α (y + m * α) e (q - m) 0 1 * transA v α y e m 1 0)
  have h6 := norm_add_le (transA v α (y + m * α) e (q - m) 1 0 * transA v α y e m 0 1)
    (transA v α (y + m * α) e (q - m) 1 1 * transA v α y e m 1 1)
  linarith [h3 0 0 0 0, h3 0 1 1 0, h3 1 0 0 1, h3 1 1 1 1]

end Growth

/- Exclusion of an energy from the approximate eigenvalues by a rational frequency. -/
private theorem not_isApproxEnergy {v : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hLip : ∀ a b, |v a - v b| ≤ Cv * |a - b|) {α α' e d C L T τ : ℝ} {p : ℤ} {n K : ℕ}
    (hα' : ((n + 2 : ℕ) : ℝ) * α' = p) (hC : 0 < C) (hL : 0 ≤ L) (hd : 0 < d) (hτ : 0 < τ)
    (hT0 : 0 < T)
    (hdir : ∀ x m, ‖dirDet v α' x e m‖ ≤ C * Real.exp (m * L))
    (htr : ∀ y, T ≤ ‖(transA v α' y e (n + 2)).trace‖)
    (hgap : ∀ s : ℝ, |s - e| < d → ∀ y, 2 < ‖(transA v α' y s (n + 2)).trace‖) (hK : 2 ≤ K)
    (hKq : K + K + 2 ≤ n + 2)
    (hsmall : 9 * (4 * τ ^ 2 + 4 * (Cv * (3 * K * |α - α'|)) ^ 2 + 8 * K *
      (4 * (C * Real.exp (K * L)) /
        (T / (4 * (C * Real.exp ((n + 2 - (K + K) : ℕ) * L))))) ^ 2) < d ^ 2) :
    ¬ IsApproxEnergy v α e := by
  intro hap
  obtain ⟨x, ψ, hψ, h1⟩ := hap τ hτ
  apply hψ
  refine eq_zero_of_window_estimate hB hCv hLip (α := α) (α' := α') (K := K) (by omega) hd
    (Y := T / (4 * (C * Real.exp ((n + 2 - (K + K) : ℕ) * L)))) (by positivity) (fun y ↦ ?_)
    (fun y i j ↦ norm_transA_le hC.le hL hdir hK y i j)
    (fun y ↦ exists_entry_ge hC hL hdir hKq y (htr y)) x ψ h1 hsmall
  refine exists_resolvent (isSelfAdjoint_schrOp (V := fun j : ℤ ↦ v (y + j * α')) fun j ↦ hB _) hd
    fun s hs hmem ↦ ?_
  exact absurd (norm_trace_le_two_of_mem_spectrum hB hp hα' y hmem) (not_le.mpr (hgap s hs y))

/-- For `0 < λ ≤ 1` the potential of the almost Mathieu operator with coupling `λ` is Lipschitz with
the constant `4 π`. -/
theorem amoV_lipschitz {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (a b : ℝ) :
    |amoV lam a - amoV lam b| ≤ 4 * Real.pi * |a - b| := by
  have h2 : amoV lam a - amoV lam b =
      2 * lam * (Real.cos (2 * Real.pi * a) - Real.cos (2 * Real.pi * b)) := by
    rw [amoV, amoV]; ring
  have h3 : |Real.cos (2 * Real.pi * a) - Real.cos (2 * Real.pi * b)| ≤ 2 * Real.pi * |a - b| := by
    refine (Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)
    rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
  rw [h2, abs_mul, abs_mul, abs_two, abs_of_pos h0]
  calc 2 * lam * |Real.cos (2 * Real.pi * a) - Real.cos (2 * Real.pi * b)|
      ≤ 2 * 1 * (2 * Real.pi * |a - b|) := by gcongr
    _ = 4 * Real.pi * |a - b| := by ring

/-- Let `0 < λ ≤ 1` and let `q α = p` for a natural number `q ≠ 0` and an integer `p` coprime to
`q`. At every energy, the moduli of the traces of the transfer matrix over `q` steps of the almost
Mathieu operator with coupling `λ` at two phases `x` and `y` differ by at most `4`. -/
theorem norm_trace_sub_trace_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {α : ℝ} {p : ℤ} {q : ℕ}
    (hq : q ≠ 0) (hcop : IsCoprime p (q : ℤ)) (hα : q * α = p) (x y : ℝ) (z : ℂ) :
    ‖(transA (amoV lam) α x z q).trace‖ ≤ ‖(transA (amoV lam) α y z q).trace‖ + 4 := by
  obtain ⟨b, hb⟩ := exists_trace_eq_sub_cos lam hq hcop hα z
  have h2 : ‖(transA (amoV lam) α x z q).trace - (transA (amoV lam) α y z q).trace‖ ≤ 4 := by
    rw [hb, hb, sub_sub_sub_cancel_left, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul, abs_two, abs_of_pos (by positivity)]
    have h3 : lam ^ q ≤ 1 := pow_le_one₀ h0.le h1
    have h4 : |Real.cos (2 * Real.pi * (q * y)) - Real.cos (2 * Real.pi * (q * x))| ≤ 2 := by
      have := abs_sub (Real.cos (2 * Real.pi * (q * y))) (Real.cos (2 * Real.pi * (q * x)))
      linarith [Real.abs_cos_le_one (2 * Real.pi * (q * y)),
        Real.abs_cos_le_one (2 * Real.pi * (q * x))]
    calc 2 * lam ^ q * |Real.cos (2 * Real.pi * (q * y)) - Real.cos (2 * Real.pi * (q * x))|
        ≤ 2 * 1 * 2 := by gcongr
      _ = 4 := by norm_num
  have h3 := norm_sub_norm_le (transA (amoV lam) α x z q).trace (transA (amoV lam) α y z q).trace
  linarith

/- The numerical part of the choice of parameters. -/
private theorem parameters_small {Cv C L L₀ κ ℓ K q δ X : ℝ} (hCv : 0 < Cv) (hC : 0 < C)
    (hK : 1 ≤ K) (hq : 0 < q) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / q ^ 2) (hL : L = L₀ + κ) (hκ : 0 < κ)
    (hL₀ : ℓ ≤ L₀) (hKℓ : 4 * κ * q ≤ K * ℓ) (hX : X = Real.exp (q * (L₀ - 2 * κ)))
    (hE : q ^ 4 * Real.exp (-(2 * κ) * q) ≤ 900 * Cv ^ 2 / (72 * (64 * C ^ 2) ^ 2)) :
    9 * (4 * (3 * (Cv * K / q ^ 2)) ^ 2 + 4 * (Cv * (3 * K * δ)) ^ 2 + 8 * K *
      (4 * (C * Real.exp (K * L)) /
        (X / 4 / (4 * (C * Real.exp ((q - (K + K)) * L))))) ^ 2) < (40 * (Cv * K / q ^ 2)) ^ 2 := by
  set u : ℝ := Cv * K / q ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have hK0 : 0 < K := by linarith
  have h1 : Cv * (3 * K * δ) ≤ 3 * u := by
    calc Cv * (3 * K * δ) ≤ Cv * (3 * K * (1 / q ^ 2)) := by gcongr
      _ = 3 * u := by rw [hu]; ring
  have h2 : (Cv * (3 * K * δ)) ^ 2 ≤ (3 * u) ^ 2 := by gcongr
  have hXpos : 0 < X := by rw [hX]; positivity
  have h3 : 4 * (C * Real.exp (K * L)) / (X / 4 / (4 * (C * Real.exp ((q - (K + K)) * L)))) ≤
      64 * C ^ 2 * Real.exp (-κ * q) := by
    have h4 : 4 * (C * Real.exp (K * L)) / (X / 4 / (4 * (C * Real.exp ((q - (K + K)) * L)))) =
        64 * C ^ 2 * (Real.exp (K * L) * Real.exp ((q - (K + K)) * L) / X) := by
      field_simp
      ring
    have h5 : Real.exp (K * L) * Real.exp ((q - (K + K)) * L) / X ≤ Real.exp (-κ * q) := by
      rw [hX, ← Real.exp_add, ← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have h6 : K * ℓ ≤ K * L₀ := by gcongr
      have h7 : 0 ≤ K * κ := by positivity
      rw [hL]
      linarith
    rw [h4]
    gcongr
  have h4 : 0 ≤ 4 * (C * Real.exp (K * L)) /
      (X / 4 / (4 * (C * Real.exp ((q - (K + K)) * L)))) := by
    positivity
  have h5 : (4 * (C * Real.exp (K * L)) /
      (X / 4 / (4 * (C * Real.exp ((q - (K + K)) * L))))) ^ 2 ≤
      (64 * C ^ 2) ^ 2 * Real.exp (-(2 * κ) * q) := by
    calc _ ≤ (64 * C ^ 2 * Real.exp (-κ * q)) ^ 2 := by gcongr
      _ = (64 * C ^ 2) ^ 2 * Real.exp (-(2 * κ) * q) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
  have h6 : 72 * K * ((64 * C ^ 2) ^ 2 * Real.exp (-(2 * κ) * q)) ≤ 900 * u ^ 2 := by
    have h7 : 72 * (64 * C ^ 2) ^ 2 * (q ^ 4 * Real.exp (-(2 * κ) * q)) ≤ 900 * Cv ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at hE
      linarith
    have h8 : 72 * K * ((64 * C ^ 2) ^ 2 * Real.exp (-(2 * κ) * q)) =
        K / q ^ 4 * (72 * (64 * C ^ 2) ^ 2 * (q ^ 4 * Real.exp (-(2 * κ) * q))) := by
      field_simp
    rw [h8]
    calc K / q ^ 4 * (72 * (64 * C ^ 2) ^ 2 * (q ^ 4 * Real.exp (-(2 * κ) * q)))
        ≤ K / q ^ 4 * (900 * Cv ^ 2) := by gcongr
      _ ≤ K ^ 2 / q ^ 4 * (900 * Cv ^ 2) := by
          gcongr
          nlinarith
      _ = 900 * u ^ 2 := by rw [hu]; field_simp
  have h7 : 8 * K * (4 * (C * Real.exp (K * L)) /
      (X / 4 / (4 * (C * Real.exp ((q - (K + K)) * L))))) ^ 2 ≤
      8 * K * ((64 * C ^ 2) ^ 2 * Real.exp (-(2 * κ) * q)) := by gcongr
  nlinarith [sq_nonneg u, pow_pos hu0 2]

private theorem le_exp_of_twenty_le {t : ℝ} (ht : 20 ≤ t) : 221 ≤ Real.exp t := by
  have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t by linarith)
  nlinarith

/- An energy with large Lyapunov exponent which avoids the exceptional sets of a rational
approximation of the frequency is not an approximate eigenvalue. -/
private theorem not_isApproxEnergy_of_good {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    {α ε κ ℓ C L₀ E : ℝ} {p : ℤ} {n K : ℕ} (hε0 : 0 < ε) (hκ0 : 0 < κ) (hκℓ : κ ≤ ℓ / 100)
    (hℓ : 0 < ℓ) (hC : 0 < C) (hcop : IsCoprime p ((n + 2 : ℕ) : ℤ))
    (hpq : |α - p / ((n + 2 : ℕ) : ℝ)| < 1 / ((n + 2 : ℕ) : ℝ) ^ 2)
    (hq1 : 40 ≤ ((n + 2 : ℕ) : ℝ) * ℓ)
    (hq5 : ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(2 * κ) * ((n + 2 : ℕ) : ℝ)) ≤
      900 * (4 * Real.pi) ^ 2 / (72 * (64 * C ^ 2) ^ 2))
    (hK2 : 2 ≤ K) (hKge : 4 * κ * ((n + 2 : ℕ) : ℝ) ≤ K * ℓ) (hKq : K + K + 2 ≤ n + 2)
    (hL₀ℓ : ℓ ≤ L₀)
    (hly : |lyap (amoV lam) (p / ((n + 2 : ℕ) : ℝ)) (E + ε * I) - L₀| ≤ κ)
    (hdir : ∀ x m, ‖dirDet (amoV lam) (p / ((n + 2 : ℕ) : ℝ)) x E m‖ ≤
      C * Real.exp (m * (L₀ + κ)))
    (hg1 : ‖(tracePoly (amoV lam) (p / ((n + 2 : ℕ) : ℝ)) 0 n).eval ((E : ℂ) + ε * I)‖ ≤
      Real.exp (κ * ((n + 2 : ℕ) : ℝ)) *
        ‖(tracePoly (amoV lam) (p / ((n + 2 : ℕ) : ℝ)) 0 n).eval (E : ℂ)‖)
    (hg2 : ∀ r ∈ (tracePoly (amoV lam) (p / ((n + 2 : ℕ) : ℝ)) 0 n).roots,
      (1 + 4 / ℓ) * (40 * (4 * Real.pi * K / ((n + 2 : ℕ) : ℝ) ^ 2)) ≤ ‖(E : ℂ) - r‖) :
    ¬ IsApproxEnergy (amoV lam) α E := by
  have hv : Continuous (amoV lam) := continuous_amoV lam
  have hp : Function.Periodic (amoV lam) 1 := amoV_add_one lam
  have hB : ∀ x, |amoV lam x| ≤ 2 * |lam| := abs_amoV_le lam
  obtain ⟨q, hn⟩ : ∃ q, q = n + 2 := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := by omega
  rw [← hn] at hcop hpq hq1 hq5 hKge hly hdir hg1 hg2
  obtain ⟨α', hα'def⟩ : ∃ α' : ℝ, α' = p / q := ⟨_, rfl⟩
  rw [← hα'def] at hpq hly hdir hg1 hg2
  have hqpos : (0 : ℝ) < q := by positivity
  have hα' : (q : ℝ) * α' = p := by rw [hα'def]; field_simp
  have hαn : ((n + 2 : ℕ) : ℝ) * α' = p := by rw [← hn]; exact hα'
  have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + 4 / ℓ := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hM]
    have : 0 < 4 / ℓ := by positivity
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 40 * (4 * Real.pi * K / (q : ℝ) ^ 2) := ⟨_, rfl⟩
  have hdpos : 0 < d := by rw [hd]; positivity
  rw [← hM, ← hd] at hg2
  obtain ⟨P, hP⟩ : ∃ P, P = tracePoly (amoV lam) α' 0 n := ⟨_, rfl⟩
  rw [← hP] at hg1 hg2
  obtain ⟨hPm, hPdeg⟩ := tracePoly_monic (amoV lam) α' 0 n
  rw [← hP, ← hn] at hPdeg
  rw [← hP] at hPm
  have hPe : ∀ z, P.eval z = (transA (amoV lam) α' 0 z q).trace := by
    intro z; rw [hP, eval_tracePoly, hn]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (E : ℂ) + ε * I := ⟨_, rfl⟩
  have hzim : 0 < z.im := by rw [hz]; simpa using hε0
  rw [← hz] at hly hg1
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (q * (L₀ - 2 * κ)) := ⟨_, rfl⟩
  have hX221 : 221 ≤ X := by
    rw [hX]
    refine le_exp_of_twenty_le ?_
    have : ℓ / 2 ≤ L₀ - 2 * κ := by linarith
    calc (20 : ℝ) ≤ q * (ℓ / 2) := by linarith
      _ ≤ q * (L₀ - 2 * κ) := by gcongr
  -- the trace is large at `z`
  have hPz : Real.exp (q * (L₀ - κ)) - 5 ≤ ‖P.eval z‖ := by
    obtain ⟨x, hx⟩ := exists_norm_trace_ge hv hB hp hq0 hα' hzim
    have h2 := norm_trace_sub_trace_le h0 h1 hq0 hcop hα' x 0 z
    have h3 := (abs_le.mp hly).1
    have h4 : Real.exp (q * (L₀ - κ)) ≤ Real.exp (q * lyap (amoV lam) α' z) := by
      refine Real.exp_le_exp.mpr ?_
      gcongr
      linarith
    rw [hPe]
    linarith
  -- and at `E`
  have hPE : X - 5 ≤ ‖P.eval (E : ℂ)‖ := by
    have h2 := hPz.trans hg1
    have h3 : Real.exp (q * (L₀ - κ)) = Real.exp (κ * q) * X := by
      rw [hX, ← Real.exp_add]; congr 1; ring
    have h4 : 1 ≤ Real.exp (κ * q) := Real.one_le_exp (by positivity)
    rw [h3] at h2
    have h5 : Real.exp (κ * q) * (X - 5) ≤ Real.exp (κ * q) * ‖P.eval (E : ℂ)‖ := by nlinarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have htr : ∀ y, X / 4 ≤ ‖(transA (amoV lam) α' y E (n + 2)).trace‖ := by
    intro y
    have h2 := norm_trace_sub_trace_le h0 h1 hq0 hcop hα' 0 y (E : ℂ)
    rw [← hPe] at h2
    rw [← hn]
    linarith
  have h4 : Real.exp (-(ℓ / 4)) ≤ 1 - 1 / M := by
    have h5 : 1 - 1 / M = 1 / (1 + ℓ / 4) := by
      rw [hM]; field_simp; ring
    rw [h5, Real.exp_neg, ← one_div]
    gcongr
    linarith [Real.add_one_le_exp (ℓ / 4)]
  have h6 : Real.exp (q * (-(ℓ / 4))) ≤ (1 - 1 / M) ^ q := by
    rw [Real.exp_nat_mul]
    gcongr
  have h7 : 221 ≤ Real.exp (q * (-(ℓ / 4))) * X := by
    rw [hX, ← Real.exp_add]
    refine le_exp_of_twenty_le ?_
    have : ℓ / 2 ≤ -(ℓ / 4) + (L₀ - 2 * κ) := by linarith
    calc (20 : ℝ) ≤ q * (ℓ / 2) := by linarith
      _ ≤ q * (-(ℓ / 4) + (L₀ - 2 * κ)) := by gcongr
      _ = _ := by ring
  have h8 : Real.exp (q * (-(ℓ / 4))) * (X / 2) ≤ (1 - 1 / M) ^ q * ‖P.eval (E : ℂ)‖ :=
    mul_le_mul h6 (by linarith) (by linarith) ((Real.exp_pos _).le.trans h6)
  have hgap : ∀ s : ℝ, |s - E| < d → ∀ y, 2 < ‖(transA (amoV lam) α' y s (n + 2)).trace‖ := by
    intro s hs y
    have h2 := norm_eval_ge_of_dist hPm (E := E) (d := d) (M := M) hM1 (s := (s : ℂ))
      (fun r hr ↦ hg2 r hr) (by rw [← Complex.ofReal_sub, Complex.norm_real]; exact hs.le)
    rw [hPdeg] at h2
    have h3 := norm_trace_sub_trace_le h0 h1 hq0 hcop hα' 0 y (s : ℂ)
    rw [← hPe] at h3
    rw [← hn]
    linarith
  have hsmall := parameters_small (Cv := 4 * Real.pi) (C := C) (L := L₀ + κ) (L₀ := L₀) (κ := κ)
    (ℓ := ℓ) (K := K) (q := q) (δ := |α - α'|) (X := X) (by positivity) hC (by linarith) hqpos
    (abs_nonneg _) hpq.le rfl hκ0 hL₀ℓ hKge hX hq5
  have hcast : ((n + 2 - (K + K) : ℕ) : ℝ) = q - (K + K) := by
    rw [Nat.cast_sub (by omega), ← hn]
    push_cast
    ring
  refine not_isApproxEnergy hB hp (Cv := 4 * Real.pi) (by positivity) (amoV_lipschitz h0 h1)
    (α := α) (α' := α') (e := E) (d := d) (C := C) (L := L₀ + κ) (T := X / 4)
    (τ := 3 * (4 * Real.pi * K / (q : ℝ) ^ 2)) hαn hC (by linarith) hdpos (by positivity)
    (by positivity) hdir htr hgap hK2 hKq ?_
  rw [hcast, hd]
  exact hsmall

/- Choice of a small parameter. -/
private theorem exists_small_parameter {σ c : ℝ≥0∞} (hσ : 0 < σ) (hc : c ≠ ∞) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (C' : ℝ) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ ℓ / 100 ∧ ENNReal.ofReal (2 * κ) * c < σ ∧
      ENNReal.ofReal (C' * κ) < σ := by
  have t0 : ∀ C : ℝ, Tendsto (fun κ : ℝ ↦ ENNReal.ofReal (C * κ)) (𝓝[>] 0) (𝓝 0) := by
    intro C
    have h3 : Continuous fun κ : ℝ ↦ ENNReal.ofReal (C * κ) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h4
  have t1 : Tendsto (fun κ : ℝ ↦ ENNReal.ofReal (2 * κ) * c) (𝓝[>] 0) (𝓝 0) := by
    have h3 := ENNReal.Tendsto.mul_const (t0 2) (Or.inr hc)
    simpa using h3
  have e1 : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ < min 1 (ℓ / 100) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  obtain ⟨κ, h2, h3, h4, h5⟩ := ((t1.eventually (gt_mem_nhds hσ)).and
    (((t0 C').eventually (gt_mem_nhds hσ)).and (e1.and self_mem_nhdsWithin))).exists
  exact ⟨κ, h5, (h4.trans_le (min_le_left _ _)).le, (h4.trans_le (min_le_right _ _)).le, h2, h3⟩

/- All conditions on the denominator hold for large denominators. -/
private theorem eventually_denominator {κ ℓ δ c₆ : ℝ} (hκ0 : 0 < κ) (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hc₆ : 0 < c₆) : ∀ᶠ q : ℕ in atTop, 40 ≤ (q : ℝ) * ℓ ∧ 2 / (q : ℝ) ≤ κ ∧ 10 ≤ q ∧
      1 / (q : ℝ) ^ 2 < δ ∧ (q : ℝ) ^ 4 * Real.exp (-(2 * κ) * q) ≤ c₆ := by
  have t0 : Tendsto (fun q : ℕ ↦ (q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun q : ℕ ↦ (q : ℝ) * ℓ) atTop atTop := t0.atTop_mul_const hℓ
  have t2 : Tendsto (fun q : ℕ ↦ 2 / (q : ℝ)) atTop (𝓝 0) := t0.const_div_atTop 2
  have t3 : Tendsto (fun q : ℕ ↦ 1 / (q : ℝ) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (two_ne_zero)).comp t0).const_div_atTop 1
  have t4 : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ 4 * Real.exp (-(2 * κ) * q)) atTop (𝓝 0) := by
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
    have h3 : Tendsto (fun q : ℕ ↦ 2 * κ * (q : ℝ)) atTop atTop :=
      t0.const_mul_atTop (by positivity)
    have h4 := (h2.comp h3).const_mul (1 / (2 * κ) ^ 4)
    rw [mul_zero] at h4
    refine h4.congr fun q ↦ ?_
    simp only [Function.comp_apply]
    rw [neg_mul]
    field_simp
  filter_upwards [t1.eventually_ge_atTop 40, t2.eventually (ge_mem_nhds hκ0),
    eventually_ge_atTop 10, t3.eventually (gt_mem_nhds hδ), t4.eventually (ge_mem_nhds hc₆)]
    with q e1 e2 e3 e4 e5
  exact ⟨e1, e2, e3, e4, e5⟩

/- Choice of the scale of the windows. -/
private theorem exists_scale {κ ℓ : ℝ} {q : ℕ} (hκ0 : 0 < κ) (hκℓ : κ ≤ ℓ / 100) (hℓ : 0 < ℓ)
    (hq : 10 ≤ q) : ∃ K : ℕ, 2 ≤ K ∧ 4 * κ * q ≤ K * ℓ ∧ (K : ℝ) ≤ 4 * κ * q / ℓ + 2 ∧
      K + K + 2 ≤ q := by
  have hqpos : (0 : ℝ) < q := by
    have : 0 < q := by omega
    exact_mod_cast this
  have hKpos : 0 < 4 * κ * q / ℓ := by positivity
  have hKle : ((⌈4 * κ * q / ℓ⌉₊ + 1 : ℕ) : ℝ) ≤ 4 * κ * q / ℓ + 2 := by
    push_cast
    linarith [Nat.ceil_lt_add_one hKpos.le]
  refine ⟨⌈4 * κ * q / ℓ⌉₊ + 1, ?_, ?_, hKle, ?_⟩
  · have : 0 < ⌈4 * κ * q / ℓ⌉₊ := Nat.ceil_pos.mpr hKpos
    omega
  · have h2 : 4 * κ * q / ℓ ≤ ((⌈4 * κ * q / ℓ⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (4 * κ * q / ℓ)]
    rwa [div_le_iff₀ hℓ] at h2
  · have h3 : 4 * κ * q / ℓ ≤ q / 25 := by
      rw [div_le_iff₀ hℓ]
      nlinarith
    have h4 : (10 : ℝ) ≤ q := by exact_mod_cast hq
    have h5 : ((⌈4 * κ * q / ℓ⌉₊ + 1 + (⌈4 * κ * q / ℓ⌉₊ + 1) + 2 : ℕ) : ℝ) ≤ ((q : ℕ) : ℝ) := by
      push_cast at hKle ⊢
      linarith
    exact_mod_cast h5

/-- Let `v` be bounded and `1`-periodic and let `(n + 2) α` be an integer. All roots of the
polynomial `tracePoly v α x n` are real. -/
theorem im_eq_zero_of_mem_roots_tracePoly {v : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) {α : ℝ} {p : ℤ} {n : ℕ} (hα : ((n + 2 : ℕ) : ℝ) * α = p) (x : ℝ) :
    ∀ r ∈ (tracePoly v α x n).roots, r.im = 0 := by
  intro r hr
  have h2 := (mem_roots'.mp hr).2
  rw [IsRoot.def, eval_tracePoly] at h2
  exact im_eq_zero_of_trace_transA hB hp hα x (c := 0) (by simp) (by simpa using h2)

/- Outside the exceptional sets of a polynomial with real roots there remain points of a given
set of large enough measure. -/
private theorem exists_good_energy {P : ℂ[X]} (hPm : P.Monic) (hPr : ∀ r ∈ P.roots, r.im = 0)
    (hdeg : P.natDegree ≠ 0) {A : Set ℝ} {a b ε κ D : ℝ} (hA : A ⊆ Icc a b) (hε : 0 < ε)
    (hκ : 0 < κ)
    (hb1 : ENNReal.ofReal (2 * √ε / κ) * (ENNReal.ofReal (b - a) + sqrtConst) < volume A / 2)
    (hb2 : (P.natDegree : ℝ≥0∞) * ENNReal.ofReal (2 * D) < volume A / 2) :
    ∃ E ∈ A, ‖P.eval ((E : ℂ) + ε * I)‖ ≤ Real.exp (κ * P.natDegree) * ‖P.eval (E : ℂ)‖ ∧
      ∀ r ∈ P.roots, D ≤ ‖(E : ℂ) - r‖ := by
  have hbad1 := volume_bad_le (P := P) hPm hPr (a := a) (b := b) hε hκ hdeg
  have hbad2 := volume_near_roots_le P D
  by_contra hcon
  push Not at hcon
  have hsub : A ⊆ {E : ℝ | E ∈ Icc a b ∧ Real.exp (κ * P.natDegree) * ‖P.eval (E : ℂ)‖ <
      ‖P.eval ((E : ℂ) + ε * I)‖} ∪ {E : ℝ | ∃ r ∈ P.roots, ‖(E : ℂ) - r‖ < D} := by
    intro E hEA
    by_cases h : ‖P.eval ((E : ℂ) + ε * I)‖ ≤ Real.exp (κ * P.natDegree) * ‖P.eval (E : ℂ)‖
    · exact Or.inr (hcon E hEA h)
    · exact Or.inl ⟨hA hEA, not_le.mp h⟩
  have h2 := (measure_mono hsub).trans (measure_union_le (μ := volume) _ _)
  have h3 := h2.trans_lt (ENNReal.add_lt_add (hbad1.trans_lt hb1) (hbad2.trans_lt hb2))
  rw [ENNReal.add_halves] at h3
  exact lt_irrefl _ h3

/- Size of the neighbourhoods of the roots. -/
private theorem root_neighbourhood_le {κ ℓ K Q : ℝ} (hℓ : 0 < ℓ) (hQ : 0 < Q)
    (hKle : K ≤ 4 * κ * Q / ℓ + 2) (hq2 : 2 / Q ≤ κ) :
    Q * (2 * ((1 + 4 / ℓ) * (40 * (4 * Real.pi * K / Q ^ 2)))) ≤
      80 * (1 + 4 / ℓ) * (4 * Real.pi) * (4 / ℓ + 1) * κ := by
  have h2 : Q * (2 * ((1 + 4 / ℓ) * (40 * (4 * Real.pi * K / Q ^ 2)))) =
      80 * (1 + 4 / ℓ) * (4 * Real.pi) * (K / Q) := by
    field_simp
    ring
  have h3 : K / Q ≤ (4 / ℓ + 1) * κ := by
    rw [div_le_iff₀ hQ]
    have h4 : 2 ≤ κ * Q := by rwa [div_le_iff₀ hQ] at hq2
    calc K ≤ 4 * κ * Q / ℓ + 2 := hKle
      _ ≤ 4 * κ * Q / ℓ + κ * Q := by gcongr
      _ = (4 / ℓ + 1) * κ * Q := by field_simp
  rw [h2]
  calc 80 * (1 + 4 / ℓ) * (4 * Real.pi) * (K / Q)
      ≤ 80 * (1 + 4 / ℓ) * (4 * Real.pi) * ((4 / ℓ + 1) * κ) := by gcongr
    _ = _ := by ring

/- The set of energies in an interval of approximate eigenvalues at which the Lyapunov exponent
is bounded away from zero has measure zero. -/
private theorem volume_lyap_ge_eq_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {α : ℝ}
    (hα : Irrational α) {a b : ℝ} (hE : ∀ E ∈ Icc a b, IsApproxEnergy (amoV lam) α E) {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    volume {E : ℝ | E ∈ Icc a b ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ℓ ≤ lyap (amoV lam) α (E + ε * I)} = 0 := by
  by_contra hne
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ, A = {E : ℝ | E ∈ Icc a b ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ℓ ≤ lyap (amoV lam) α (E + ε * I)} := ⟨_, rfl⟩
  rw [← hA] at hne
  have hv : Continuous (amoV lam) := continuous_amoV lam
  have hp : Function.Periodic (amoV lam) 1 := amoV_add_one lam
  have hB : ∀ x, |amoV lam x| ≤ 2 * |lam| := abs_amoV_le lam
  have hc₅top : ENNReal.ofReal (b - a) + sqrtConst ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, sqrtConst_lt_top.ne⟩
  have hA2 : 0 < volume A / 2 := by
    rw [pos_iff_ne_zero, Ne, ENNReal.div_eq_zero_iff, not_or]
    exact ⟨hne, by simp⟩
  obtain ⟨κ, hκ0, hκ1, hκℓ, hk1, hk2⟩ := exists_small_parameter hA2 hc₅top hℓ
    (80 * (1 + 4 / ℓ) * (4 * Real.pi) * (4 / ℓ + 1))
  have hε0 : 0 < κ ^ 4 := by positivity
  have hsqrt : √(κ ^ 4) = κ ^ 2 := by
    rw [show κ ^ 4 = (κ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  obtain ⟨C, hC, hdir⟩ := eventually_norm_dirDet_le hv hB hp (amoV_neg lam) hα hε0
    (pow_le_one₀ hκ0.le hκ1) a b hκ0
  have hly := eventually_lyap_close hv hB hp hε0 a b α hκ0
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp (hdir.and hly)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_denominator hκ0 hℓ hδ
    (show 0 < 900 * (4 * Real.pi) ^ 2 / (72 * (64 * C ^ 2) ^ 2) by positivity))
  obtain ⟨p, q, hNq, hq0, hcop, hpq⟩ := exists_coprime_approx hα N
  obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := hN q hNq
  have hqpos : (0 : ℝ) < q := by positivity
  obtain ⟨hd1, hd2⟩ := hδ' (y := p / q) (by
    rw [Real.dist_eq, abs_sub_comm]; exact hpq.trans hq4)
  obtain ⟨K, hK2, hKge, hKle, hKq⟩ := exists_scale hκ0 hκℓ hℓ hq3
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  obtain ⟨hPm, hPdeg⟩ := tracePoly_monic (amoV lam) (p / ((n + 2 : ℕ) : ℝ)) 0 n
  have hPr := im_eq_zero_of_mem_roots_tracePoly hB hp (α := p / ((n + 2 : ℕ) : ℝ)) (p := p) (n := n)
    (mul_div_cancel₀ _ hqpos.ne') 0
  have hb1 : ENNReal.ofReal (2 * √(κ ^ 4) / κ) * (ENNReal.ofReal (b - a) + sqrtConst) <
      volume A / 2 := by
    rw [hsqrt, show 2 * κ ^ 2 / κ = 2 * κ by field_simp]
    exact hk1
  have hb2 : ((tracePoly (amoV lam) (p / ((n + 2 : ℕ) : ℝ)) 0 n).natDegree : ℝ≥0∞) *
      ENNReal.ofReal (2 * ((1 + 4 / ℓ) * (40 * (4 * Real.pi * K / ((n + 2 : ℕ) : ℝ) ^ 2)))) <
      volume A / 2 := by
    rw [hPdeg]
    refine lt_of_le_of_lt ?_ hk2
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hqpos.le]
    exact ENNReal.ofReal_le_ofReal (root_neighbourhood_le hℓ hqpos hKle hq2)
  obtain ⟨E, hEA, hE1, hE2⟩ := exists_good_energy hPm hPr (by rw [hPdeg]; exact hq0)
    (hA ▸ fun E hE ↦ hE.1) hε0 hκ0 hb1 hb2
  rw [hPdeg] at hE1
  rw [hA] at hEA
  obtain ⟨hEI, hEℓ⟩ := hEA
  exact not_isApproxEnergy_of_good h0 h1 hε0 hκ0 hκℓ hℓ hC hcop hpq hq1 hq5 hK2 hKge hKq
    (hEℓ _ hε0 (pow_le_one₀ hκ0.le hκ1)) (hd2 E hEI) (hd1 E hEI) hE1 hE2 (hE E hEI)

/-- **Vanishing of the Lyapunov exponent.** Let `0 < λ ≤ 1` and let `α` be irrational. If every
`E ∈ [a, b]` is an approximate eigenvalue (`IsApproxEnergy`) of the almost Mathieu operators with
coupling `λ` and frequency `α`, then for almost every `E ∈ [a, b]` their Lyapunov exponent at
`E + i ε` tends to zero as `ε ↓ 0`. -/
theorem ae_tendsto_lyap_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {α : ℝ}
    (hα : Irrational α) {a b : ℝ} (hE : ∀ E ∈ Icc a b, IsApproxEnergy (amoV lam) α E) :
    ∀ᵐ E : ℝ, E ∈ Icc a b →
      Tendsto (fun ε : ℝ ↦ lyap (amoV lam) α (E + ε * I)) (𝓝[>] 0) (𝓝 0) := by
  have hv : Continuous (amoV lam) := continuous_amoV lam
  have hp : Function.Periodic (amoV lam) 1 := amoV_add_one lam
  have hB : ∀ x, |amoV lam x| ≤ 2 * |lam| := abs_amoV_le lam
  have h2 : ∀ k : ℕ, ∀ᵐ E : ℝ, ¬ (E ∈ Icc a b ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 1 / ((k : ℝ) + 1) ≤ lyap (amoV lam) α (E + ε * I)) := by
    intro k
    rw [ae_iff]
    simp only [not_not]
    exact volume_lyap_ge_eq_zero h0 h1 hα hE (by positivity)
  rw [← ae_all_iff] at h2
  filter_upwards [h2] with E h3 hEI
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
  have h4 := h3 k
  push Not at h4
  obtain ⟨ε, hε, -, h5⟩ := h4 hEI
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  have h6 : 0 ≤ lyap (amoV lam) α (E + t * I) := lyap_nonneg hv hp hB α (by simpa using ht.1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h6]
  exact (lyap_mono hv hp hB α E ht.1 ht.2.le).trans_lt (h5.trans hk)

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
