/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.PowerSums.CompletePeriod
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison of weighted phases with the uniform measure

On each complete period, hold the slowly varying factor fixed at the left endpoint.
The unweighted rational phases have the same mean on the progression and the interval.
The progression weights sum to the interval length. Their variation contributes an error
whose bound telescopes because the successive gaps are nondecreasing.
-/

open Finset Polynomial Filter

namespace MathlibExt.Combinatorics.Additive.PowerSums

@[expose] public noncomputable section

variable {k D M N : ℕ}

/-- The Fourier sum on progression values with weights given by successive differences. -/
def weighted (k D N : ℕ) (α : ℝ) :=
  ∑ j ∈ range N, (step k D j : ℂ) * phase (α * prog k D j)

private theorem prefix_bound (w : ℕ → ℕ) (hw : Monotone w) (z : ℕ → ℂ) (N : ℕ) {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ H ≤ N, ‖∑ i ∈ range H, z i‖ ≤ B) :
    ‖∑ i ∈ range N, (w i : ℂ) * z i‖ ≤ 2 * w (N - 1) * B := by
  have e := Finset.sum_range_by_parts (fun i => (w i : ℝ)) z N
  simp only [Complex.real_smul, Complex.ofReal_natCast] at e
  rw [e]
  apply (norm_sub_le ..).trans
  rw [norm_mul, Complex.norm_natCast]
  have h₁ := mul_le_mul_of_nonneg_left (h N le_rfl) (Nat.cast_nonneg (w (N - 1)))
  have h₂ : ‖∑ i ∈ range (N - 1), (↑((w (i + 1) : ℝ) - w i) : ℂ) *
      ∑ j ∈ range (i + 1), z j‖ ≤ ((w (N - 1) : ℝ) - w 0) * B := by
    refine (norm_sum_le ..).trans ?_
    nth_rw 1 [← sum_range_sub (fun i => (w i : ℝ)) (N - 1)]
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hn : (0 : ℝ) ≤ w (i + 1) - (w i : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr
      (hw (Nat.le_succ i)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (h _ (by omega)) hn
  linarith [mul_nonneg (Nat.cast_nonneg (w 0) : (0 : ℝ) ≤ _) hb]

private theorem long_prefix (hk : 2 ≤ k) (hN : 0 < N) {η α : ℝ}
    (h : η * prog k D N ≤ ‖weighted k D N α‖) :
    ∃ H ≤ N, η / (2 * k) * N ≤ ‖∑ j ∈ range H, phase (α * prog k D j)‖ := by
  let z := fun j => phase (α * prog k D j)
  have hp : 0 < prog k D N := hN.trans_le ((prog_inc k D).id_le N)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨H, hH, hmax⟩ := exists_max_image (range (N + 1))
    (fun H => ‖∑ j ∈ range H, z j‖) (nonempty_range_iff.mpr (by omega))
  refine ⟨H, Nat.le_of_lt_succ (mem_range.mp hH), ?_⟩
  let B := ‖∑ j ∈ range H, z j‖
  have h₁ : η * prog k D N ≤ 2 * step k D (N - 1) * B := h.trans
    (prefix_bound _ (step_mono k D) z N (norm_nonneg _)
      (fun h hh => hmax _ (mem_range.mpr (by omega))))
  have h₂ : (N : ℝ) * step k D (N - 1) ≤ k * (prog k D N : ℝ) := by
    have := step_bound hk D (N - 1)
    rw [Nat.sub_add_cancel hN] at this
    exact_mod_cast this
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hp : 0 < (prog k D N : ℝ))
  change η * N * prog k D N ≤ B * (2 * k) * prog k D N
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ B from norm_nonneg _)]

private theorem freeze {ι : Type} (s : Finset ι) (w : ι → ℝ) (u v : ι → ℂ)
    (a B : ℝ) (μ b : ℂ) (ha : 0 ≤ a) (hw : ∀ i ∈ s, a ≤ w i)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) (hv : ∀ i ∈ s, ‖v i - b‖ ≤ B)
    (hb : ‖b‖ = 1) (hμ : ‖μ‖ ≤ 1) (hc : ∑ i ∈ s, u i = s.card * μ) :
    ‖(∑ i ∈ s, (w i : ℂ) * u i * v i) - (∑ i ∈ s, (w i : ℂ)) * μ * b‖ ≤
      B * (∑ i ∈ s, w i) + 2 * ∑ i ∈ s, (w i - a) := by
  have hzero : (∑ i ∈ s, (a : ℂ) * (u i - μ) * b) = 0 := by
    rw [← sum_mul, ← mul_sum, sum_sub_distrib, hc, sum_const, nsmul_eq_mul, sub_self,
      mul_zero, zero_mul]
  rw [← sub_zero ((∑ i ∈ s, (w i : ℂ) * u i * v i) - _), ← hzero,
    Finset.sum_mul, Finset.sum_mul,
    ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hiw := hw i hi
  rw [show (w i : ℂ) * u i * v i - (w i : ℂ) * μ * b - (a : ℂ) * (u i - μ) * b =
    (w i : ℂ) * u i * (v i - b) + ↑(w i - a) * (u i - μ) * b by push_cast; ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul, hu i hi, hb, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (ha.trans hiw), abs_of_nonneg (sub_nonneg.mpr hiw), mul_one]
  rw [mul_comm B, mul_comm 2]
  exact add_le_add (mul_le_mul_of_nonneg_left (hv i hi) (ha.trans hiw))
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [hu i hi]; linarith))
      (sub_nonneg.mpr hiw))

private theorem drift (β : ℝ) {x y W : ℕ} (hx : x ≤ y) (hy : y - x ≤ W) :
    ‖phase (β * y) - phase (β * x)‖ ≤ 2 * Real.pi * |β| * W := by
  have he : phase (β * y) - phase (β * x) =
      (phase (β * ((y - x : ℕ) : ℝ)) - 1) * phase (β * x) := by
    rw [sub_mul, ← phase.map_add_eq_mul, Nat.cast_sub hx, ← mul_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, norm_phase, mul_one]
  apply (phase_bound _).trans
  rw [abs_mul, Nat.abs_cast, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy) (by positivity)

private theorem block [NeZero M] (hd : IsNilpotent (D : ZMod M)) (a : ℤ) (β : ℝ)
    {b : ℕ} (hb : M ∣ b) (hN : b + M ≤ N) :
    let α := (a : ℝ) / M + β
    let B := 2 * Real.pi * |β| * (M * step k D (N - 1) : ℕ)
    ‖(∑ j ∈ Ico b (b + M), (step k D j : ℂ) * phase (α * prog k D j)) -
      ∑ x ∈ Ico (prog k D b) (prog k D (b + M)), phase (α * x)‖ ≤
      2 * B * (prog k D (b + M) - prog k D b : ℕ) +
        2 * M * ((step k D (b + M - 1) : ℝ) - step k D b) := by
  intro α B
  let x := prog k D b
  let y := prog k D (b + M)
  let I := Ico b (b + M)
  let W := step k D (N - 1)
  have hm := NeZero.pos M
  have hxy : x ≤ y := (prog_inc k D).monotone (Nat.le_add_right ..)
  have hcard : I.card = M := by simp [I]
  have hmass : (∑ j ∈ I, (step k D j : ℝ)) = ((y - x : ℕ) : ℝ) := by
    have aux (j) : (step k D j : ℝ) = (prog k D (j + 1) : ℝ) - prog k D j :=
      Nat.cast_sub ((prog_inc k D) (Nat.lt_succ_self j)).le
    simp_rw [aux]
    rw [sum_Ico_sub (fun j => (prog k D j : ℝ)) (Nat.le_add_right b M), Nat.cast_sub hxy]
  have ht : y - x ≤ M * W := by
    have h : (∑ j ∈ I, (step k D j : ℝ)) ≤ ∑ _j ∈ I, (W : ℝ) := by
      refine sum_le_sum fun j hj => Nat.cast_le.mpr (step_mono k D ?_)
      have := (mem_Ico.mp hj).2
      omega
    rw [hmass, sum_const, nsmul_eq_mul, hcard] at h
    exact_mod_cast h
  let μ : ℂ := if (a : ZMod M) = 0 then 1 else 0
  have hμ : ‖μ‖ ≤ 1 := by unfold μ; split <;> simp
  let z := phase (β * x)
  have hc : (∑ j ∈ I, phase ((a : ℝ) / M * prog k D j)) = I.card * μ := by
    rw [hcard]; exact progression_sum k hd hb a
  have hf := freeze I (fun j => (step k D j : ℝ))
    (fun j => phase ((a : ℝ) / M * prog k D j)) (fun j => phase (β * prog k D j))
    (step k D b) B μ z (by positivity)
    (fun j hj => Nat.cast_le.mpr (step_mono k D (mem_Ico.mp hj).1)) (fun _ _ => norm_phase _)
    (fun j hj => drift β ((prog_inc k D).monotone (mem_Ico.mp hj).1)
      ((Nat.sub_le_sub_right ((prog_inc k D).monotone (mem_Ico.mp hj).2.le) x).trans ht))
    (norm_phase _) hμ hc
  have hc' : (∑ j ∈ Ico x y, phase ((a : ℝ) / M * j)) = (Ico x y).card * μ := by
    rw [Nat.card_Ico]
    exact interval_sum (dvd_prog hb _ _) (dvd_prog (dvd_add hb dvd_rfl) _ _) hxy a
  have hg := freeze (Ico x y) (fun _ => 1) (fun j => phase ((a : ℝ) / M * j))
    (fun j => phase (β * j)) 1 B μ z zero_le_one (fun _ _ => le_rfl) (fun _ _ => norm_phase _)
    (fun j hj => drift β (mem_Ico.mp hj).1
      ((Nat.sub_le_sub_right (mem_Ico.mp hj).2.le x).trans ht)) (norm_phase _) hμ hc'
  have hw : (∑ j ∈ I, ((step k D j : ℝ) - step k D b)) ≤
      M * ((step k D (b + M - 1) : ℝ) - step k D b) := by
    rw [← show (I.card : ℝ) = (M : ℝ) from congrArg Nat.cast hcard, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj => sub_le_sub ?_ le_rfl
    have := (mem_Ico.mp hj).2
    exact Nat.cast_le.mpr (step_mono k D (by omega))
  have e (j : ℕ) : phase ((a : ℝ) / M * j) * phase (β * j) = phase (α * j) := by
    rw [← phase.map_add_eq_mul, ← add_mul]
  rw [← Complex.ofReal_sum, hmass] at hf
  simp only [mul_assoc, e, Complex.ofReal_natCast] at hf
  rw [← mul_assoc _ μ z] at hf
  simp only [Complex.ofReal_one, one_mul, e, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    sub_self, mul_zero, add_zero] at hg
  rw [← dist_eq_norm] at hf hg ⊢
  apply (dist_triangle_right _ _ (((y - x : ℕ) : ℂ) * μ * z)).trans
  apply (add_le_add hf hg).trans
  linarith only [hw]

private theorem compare_blocks [NeZero M] (hd : IsNilpotent (D : ZMod M))
    (a : ℤ) (β : ℝ) {q : ℕ} (hq : q * M ≤ N) :
    let α := (a : ℝ) / M + β
    let B := 2 * Real.pi * |β| * (M * step k D (N - 1) : ℕ)
    ‖weighted k D (q * M) α - ∑ x ∈ range (prog k D (q * M)), phase (α * x)‖ ≤
      2 * B * prog k D (q * M) + 2 * M * step k D (q * M - 1) := by
  intro α B
  induction q with
  | zero =>
    simp only [zero_mul, zero_tsub]
    simpa [weighted, prog_zero] using
      (show (0 : ℝ) ≤ 2 * M * step k D 0 by positivity)
  | succ q ih =>
    rw [Nat.succ_mul] at hq ⊢
    specialize ih ((Nat.le_add_right _ _).trans hq)
    have hb := block (k := k) hd a β (dvd_mul_left M q) hq
    have hm := (prog_inc k D).monotone (Nat.le_add_right (q * M) M)
    have ht : (step k D (q * M - 1) : ℝ) ≤ step k D (q * M) :=
      Nat.cast_le.mpr (step_mono k D (Nat.sub_le _ _))
    dsimp only at hb
    rw [Nat.cast_sub hm] at hb
    unfold weighted
    rw [← sum_range_add_sum_Ico _ (Nat.le_add_right (q * M) M),
      ← sum_range_add_sum_Ico _ hm, add_sub_add_comm]
    apply (norm_add_le ..).trans
    apply (add_le_add ih hb).trans
    dsimp only [B]
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg M)]

private theorem near_bound [NeZero M] (hk : 2 ≤ k) (hd : IsNilpotent (D : ZMod M))
    (hN : 0 < N) (hdiv : M ∣ N) {a : ℤ} {α C : ℝ}
    (h : |M * α - a| * (N : ℝ) ^ k ≤ C)
    (hzero : ∑ x ∈ range (prog k D N), phase (α * x) = 0) :
    ‖weighted k D N α‖ * N ≤
      (4 * Real.pi * C * prog k D 1 * k + 2 * M * k) * prog k D N := by
  let β := α - (a : ℝ) / M
  have hp : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  obtain ⟨q, hq⟩ := hdiv
  have e : q * M = N := (Nat.mul_comm q M).trans hq.symm
  have hu := compare_blocks (N := N) (k := k) hd a β e.le
  dsimp only at hu
  have he : (a : ℝ) / M + β = α := add_sub_cancel ..
  rw [e, he, hzero, sub_zero, Nat.cast_mul] at hu
  have hb : (M : ℝ) * |β| * (N : ℝ) ^ k ≤ C := by
    rw [← abs_of_pos hp, ← abs_mul, show (M : ℝ) * β = M * α - a by
      unfold β; field_simp]
    exact h
  have ht : (M : ℝ) * |β| * prog k D N ≤ C * prog k D 1 := by
    have hd' : (prog k D N : ℝ) ≤ prog k D 1 * (N : ℝ) ^ k := by
      exact_mod_cast prog_le hk D hN
    apply (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (M : ℝ) * |β|)).trans
    rw [mul_comm (prog k D 1 : ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have hw : (N : ℝ) * step k D (N - 1) ≤ k * (prog k D N : ℝ) := by
    have hstep := step_bound hk D (N - 1)
    rw [Nat.sub_add_cancel hN] at hstep
    exact_mod_cast hstep
  apply (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg N)).trans
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul ht hw (by positivity)
    ((by positivity : 0 ≤ (M : ℝ) * |β| * prog k D N).trans ht)) Real.pi_pos.le
  linarith only [h₁, mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg M)]

/-- For any `k ≥ 2` and `η > 0` one can fix a positive scale `D` and choose arbitrarily
large `N` such that whenever a frequency has zero sum on `[0, prog k D N)`, the weighted
sum on the first `N` progression values has norm less than `η` times that interval length. -/
theorem mixing (hk : 2 ≤ k) {η : ℝ} (he : 0 < η) :
    ∃ D : ℕ, 0 < D ∧ ∀ R : ℕ, ∃ N > R, ∀ α : ℝ,
      (∑ x ∈ range (prog k D N), phase (α * x)) = 0 →
        ‖weighted k D N α‖ < η * prog k D N := by
  have hk' : 0 < k := by omega
  let δ : ℝ := η / (2 * k)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Q, hQ, C, hc, hInv⟩ := inverse k hk' hδ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hInv
  -- Only the degree and the desired density have entered the choice of `Q`.
  let D := k * Q
  let M := Q * top k D
  have hd : 0 < D := by unfold D; positivity
  have hp : 0 < M := by unfold M top; positivity
  have : NeZero M := ⟨hp.ne'⟩
  let A := C / δ ^ k
  let U := 4 * Real.pi * A * prog k D 1 * k + 2 * M * k
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N₀ / δ) (U / η))
  refine ⟨D, hd, fun R => ?_⟩
  let N := M * (n + R + 1)
  have ht : n + R + 1 ≤ N := Nat.le_mul_of_pos_left _ hp
  have hn' : (n : ℝ) < N := by exact_mod_cast (show n < N by omega)
  have hN : 0 < N := by omega
  have hg : (N₀ : ℝ) < δ * N := by
    rw [mul_comm, ← div_lt_iff₀ hδ]
    exact (le_max_left ..).trans_lt (hn.trans hn')
  have hU : U < η * N := by
    rw [mul_comm, ← div_lt_iff₀ he]
    exact (le_max_right ..).trans_lt (hn.trans hn')
  refine ⟨N, by omega, fun α hzero => ?_⟩
  by_contra! hlarge
  obtain ⟨H, hHN, hH⟩ := long_prefix hk hN hlarge
  have hlen : δ * N ≤ H := hH.trans ((norm_sum_le ..).trans (by simp [norm_phase]))
  have h₀ : N₀ ≤ H := by exact_mod_cast hg.le.trans hlen
  let F := Polynomial.C α * (poly k D).map (Nat.castRingHom ℝ)
  obtain ⟨hdeg, htop⟩ := prog_poly hk D
  have hf : F.natDegree ≤ k := (natDegree_C_mul_le ..).trans (natDegree_map_le.trans hdeg)
  have hval (j : ℕ) : F.eval (j : ℝ) = α * prog k D j := by
    rw [← eval_poly, eval_mul, eval_C]
    exact congrArg (α * ·) (Polynomial.eval_map_apply (Nat.castRingHom ℝ) j)
  obtain ⟨a, ha⟩ := hN₀ H h₀ F hf (by
    simp_rw [hval]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hHN) hδ.le).trans hH)
  have heq : Q * F.coeff k = M * α := by
    unfold F M
    rw [coeff_C_mul, coeff_map, htop, Nat.cast_mul]
    change (Q : ℝ) * (α * top k D) = _
    ring
  rw [heq] at ha
  have hb : |M * α - a| * (N : ℝ) ^ k ≤ A := by
    apply (le_div_iff₀ (pow_pos hδ k)).mpr
    rw [mul_assoc, mul_comm ((N : ℝ) ^ k), ← mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlen k)
      (abs_nonneg _)).trans ha
  have ht' := near_bound hk (nilpotent k Q) hN (dvd_mul_right M _) hb hzero
  have hpos : 0 < (prog k D N : ℝ) := by exact_mod_cast hN.trans_le ((prog_inc k D).id_le N)
  have hlt := ht'.trans_lt (mul_lt_mul_of_pos_right hU hpos)
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg N)))
    (hlt.trans_eq (by ring))

end

end MathlibExt.Combinatorics.Additive.PowerSums
