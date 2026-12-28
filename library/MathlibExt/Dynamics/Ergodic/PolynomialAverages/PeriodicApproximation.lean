/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import MathlibExt.Dynamics.Ergodic.PolynomialAverages.PolynomialSequence
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.Sarkozy

/-!
# Polynomial averages of isometries modulo periodic vectors

Let `V` be an action of `ℤ` on a real Hilbert space by linear isometries; a vector is periodic when
some `V q` with `q ≠ 0` fixes it.

## Main results

* `tendsto_average_zero_of_orthogonal_periodic`: along every nonconstant polynomial sequence of
  integers, the averages of a vector orthogonal to all periodic vectors tend to zero.
* `exists_periodic_average_sub_le`: every vector differs from a periodic vector by a vector whose
  averages along every nonconstant polynomial sequence of integers are eventually at most `ε`.
-/

@[expose] public section

namespace MathlibExt.Dynamics.PolynomialAverages

open Filter Topology Finset
open scoped InnerProductSpace

/-- A periodic polynomial sequence of integers is constant. -/
private lemma IsPolySeq.const_of_periodic {e : ℕ} {L : ℕ → ℤ} (hL : IsPolySeq e L) {d : ℕ}
    (hd : 1 ≤ d) (hper : ∀ n, L (n + d) = L n) : IsPolySeq 0 L := by
  induction e generalizing L with
  | zero => exact hL
  | succ e ih =>
    have hR : IsPolySeq 0 (fwdDiff 1 L) := ih (hL 1) fun n => by
      simp only [fwdDiff]
      rw [add_right_comm, hper, hper]
    have hlin : ∀ n : ℕ, L n = L 0 + n * (L (0 + 1) - L 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        have := hR n
        simp only [fwdDiff] at this
        push_cast
        linarith
    have h1 := hper 0
    rw [hlin (0 + d)] at h1
    have h2 : (d : ℤ) * (L (0 + 1) - L 0) = 0 := by
      push_cast at h1
      linarith
    have h3 : L (0 + 1) - L 0 = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · omega
      · exact h
    intro n
    rw [hlin n, h3]
    simp

/-- A polynomial sequence of integers of degree at most one is affine. -/
private lemma IsPolySeq.eq_affine {Q : ℕ → ℤ} (hQ : IsPolySeq 1 Q) (n : ℕ) :
    Q n = Q 0 + n * (Q (0 + 1) - Q 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := hQ 1 n
    simp only [fwdDiff] at this
    push_cast
    linarith

/-- The differences of a polynomial sequence of integers that is not affine are not constant. -/
private lemma IsPolySeq.not_const_diff {e : ℕ} {Q : ℕ → ℤ} (hQ : IsPolySeq e Q)
    (h1 : ¬ IsPolySeq 1 Q) {d : ℕ} (hd : 1 ≤ d) : ¬ IsPolySeq 0 (fwdDiff d Q) := by
  intro hc
  refine h1 ?_
  set c : ℤ := Q (0 + d) - Q 0 with hcdef
  have hc' : ∀ n, Q (n + d) = Q n + c := fun n => by
    have := hc n
    simp only [fwdDiff] at this
    linarith
  have hlin : IsPolySeq 1 fun n : ℕ => (n : ℤ) * c := by
    intro h n
    simp only [fwdDiff]
    push_cast
    ring
  have hlin' : IsPolySeq (e + 1) fun n : ℕ => (n : ℤ) * c := by
    clear hQ
    induction e with
    | zero => exact hlin
    | succ e ih => exact ih.succ
  have hL : IsPolySeq (e + 1) fun n : ℕ => (d : ℤ) * Q n - (n : ℤ) * c :=
    ((hQ.map (AddMonoidHom.mulLeft (d : ℤ))).succ).sub hlin'
  have hconst := hL.const_of_periodic hd fun n => by
    rw [hc' n]
    push_cast
    ring
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 hd
  have h2 : ∀ n : ℕ, (d : ℤ) * Q n = n * c + d * Q 0 := by
    intro n
    have := hconst n
    simp only [Nat.cast_zero, zero_mul, sub_zero] at this
    linarith
  intro h n
  simp only [fwdDiff]
  refine mul_left_cancel₀ hd0 ?_
  have a1 := h2 (n + h)
  have a2 := h2 n
  have a3 := h2 (0 + h)
  push_cast at a1 a3
  rw [mul_sub, mul_sub]
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {V : ℤ → H →ₗᵢ[ℝ] H}

private lemma iterate_of_action (hV : ∀ j k x, V (j + k) x = V j (V k x)) (hV0 : ∀ x, V 0 x = x)
    (a : ℤ) (n : ℕ) (x : H) : (V a)^[n] x = V (n * a) x := by
  induction n with
  | zero => simp [hV0]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← hV]
    congr 2
    push_cast
    ring

/-- A vector fixed by `V a` is fixed by `V (b * a)`. -/
lemma fixed_mul_of_action (hV : ∀ j k x, V (j + k) x = V j (V k x)) (hV0 : ∀ x, V 0 x = x)
    {a : ℤ} {w : H} (hw : V a w = w) (b : ℤ) : V (b * a) w = w := by
  have hn : ∀ n : ℕ, V (n * a) w = w := by
    intro n
    rw [← iterate_of_action hV hV0]
    exact Function.iterate_fixed hw n
  rcases Int.eq_nat_or_neg b with ⟨n, rfl | rfl⟩
  · exact hn n
  · have h1 : V (-(n : ℤ) * a) (V (n * a) w) = w := by
      rw [← hV, ← hV0 w]
      congr 2
      · ring
      · exact hV0 w
    rwa [hn n] at h1

variable [CompleteSpace H]

/-- Along every nonconstant polynomial sequence of integers, the averages of a vector that is
orthogonal to all periodic vectors tend to zero. -/
theorem tendsto_average_zero_of_orthogonal_periodic (hV : ∀ j k x, V (j + k) x = V j (V k x))
    (hV0 : ∀ x, V 0 x = x) {v : H}
    (hv : ∀ q : ℤ, q ≠ 0 → ∀ w, V q w = w → ⟪v, w⟫_ℝ = 0) (e : ℕ) :
    ∀ Q : ℕ → ℤ, IsPolySeq e Q → ¬ IsPolySeq 0 Q →
      Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ n ∈ range M, V (Q n) v) atTop (𝓝 0) := by
  induction e with
  | zero => exact fun Q hQ hnc => absurd hQ hnc
  | succ e ih =>
    intro Q hQ hnc
    by_cases h1 : IsPolySeq 1 Q
    · -- the affine case is the mean ergodic theorem
      set a : ℤ := Q (0 + 1) - Q 0 with ha
      have haff := h1.eq_affine
      have ha0 : a ≠ 0 := by
        intro h0
        refine hnc fun n => ?_
        rw [haff n, ← ha, h0]
        simp
      have hmean := (V a).toContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection
        ((V a).norm_toContinuousLinearMap_le) v
      have hproj : ((V a).toContinuousLinearMap.eqLocus (1 : H →L[ℝ] H)).orthogonalProjectionOnto v
          = 0 := by
        rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal']
        intro w hw
        exact hv a ha0 w hw
      rw [hproj] at hmean
      have h2 := ((V (Q 0)).continuous.tendsto _).comp hmean
      simp only [ZeroMemClass.coe_zero, map_zero] at h2
      refine h2.congr fun N => ?_
      simp only [Function.comp_apply, birkhoffAverage, birkhoffSum, map_smul, map_sum, id]
      congr 1
      refine sum_congr rfl fun n _ => ?_
      rw [haff n, hV, ← iterate_of_action hV hV0]
      rfl
    · -- the general case follows by van der Corput's inequality
      refine MathlibExt.Combinatorics.Additive.SarkozyWanted.sarkozy_vdc_tendsto
        (fun n => V (Q n) v) ‖v‖ (norm_nonneg _) (fun n => ((V (Q n)).norm_map v).le) ?_
      intro d hd
      have h2 := ih _ (hQ d) (hQ.not_const_diff h1 hd)
      have h3 : Tendsto (fun M : ℕ => ⟪(M : ℝ)⁻¹ • ∑ n ∈ range M, V (Q (n + d) - Q n) v, v⟫_ℝ)
          atTop (𝓝 0) := by
        simpa [fwdDiff] using h2.inner (tendsto_const_nhds (x := v))
      refine h3.congr fun M => ?_
      rw [real_inner_smul_left, sum_inner]
      congr 1
      refine sum_congr rfl fun n _ => ?_
      rw [← (V (Q n)).inner_map_map, ← hV]
      congr 3
      ring

/-- Every vector differs from a periodic vector by a vector whose averages along any nonconstant
polynomial sequence of integers are eventually at most `ε`. -/
theorem exists_periodic_average_sub_le (hV : ∀ j k x, V (j + k) x = V j (V k x))
    (hV0 : ∀ x, V 0 x = x) (v : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ w : H, V q w = w ∧ ∀ (e : ℕ) (Q : ℕ → ℤ), IsPolySeq e Q →
      ¬ IsPolySeq 0 Q → ∃ K₀ : ℕ, ∀ K ≥ K₀,
        ‖(K : ℝ)⁻¹ • ∑ n ∈ range K, V (Q n) (v - w)‖ ≤ ε := by
  -- the increasing family of the spaces of vectors fixed by `V q!`
  let F : ℕ → Submodule ℝ H := fun q =>
    LinearMap.eqLocus (V (q.factorial : ℤ)).toLinearMap LinearMap.id
  have hF : ∀ q w, w ∈ F q ↔ V (q.factorial : ℤ) w = w := fun q w => Iff.rfl
  have hmono : Monotone F := by
    intro q q' hqq' w hw
    rw [hF] at hw ⊢
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hqq'
    rw [hm]
    push_cast
    rw [mul_comm]
    exact fixed_mul_of_action hV hV0 hw m
  let K : Submodule ℝ H := (⨆ q, F q).topologicalClosure
  have hKc : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hKc.completeSpace_coe
  obtain ⟨y, hy, z, hz, hvyz⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) v
  have hz0 : ∀ q : ℤ, q ≠ 0 → ∀ w, V q w = w → ⟪z, w⟫_ℝ = 0 := by
    intro q hq w hw
    refine (Submodule.mem_orthogonal' K z).1 hz w (Submodule.le_topologicalClosure _ ?_)
    refine Submodule.mem_iSup_of_mem q.natAbs ?_
    rw [hF]
    obtain ⟨m, hm⟩ := Nat.dvd_factorial (Int.natAbs_pos.2 hq) le_rfl
    have h1 : (q.natAbs.factorial : ℤ) = (m * q.sign) * q := by
      have h2 : (q.natAbs.factorial : ℤ) = (q.natAbs : ℤ) * m := by exact_mod_cast hm
      rw [h2, mul_assoc, Int.sign_mul_self_eq_abs, Int.natCast_natAbs, mul_comm]
    rw [h1]
    exact fixed_mul_of_action hV hV0 hw _
  obtain ⟨w, hw, hyw⟩ := Metric.mem_closure_iff.1
    (show y ∈ closure ((⨆ q, F q : Submodule ℝ H) : Set H) from hy) (ε / 2) (half_pos hε)
  obtain ⟨q, hq⟩ := (Submodule.mem_iSup_of_directed F hmono.directed_le).1 hw
  refine ⟨q.factorial, q.factorial_pos, w, (hF q w).1 hq, fun e Q hQ hnc => ?_⟩
  have hlim := tendsto_average_zero_of_orthogonal_periodic hV hV0 hz0 e Q hQ hnc
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  refine ⟨K₀, fun N hN => ?_⟩
  have h1 := hK₀ N hN
  rw [dist_zero_right] at h1
  have h2 : ‖(N : ℝ)⁻¹ • ∑ n ∈ range N, V (Q n) (y - w)‖ ≤ ε / 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simpa using (half_pos hε).le
    have hN' : (0 : ℝ) < N := by exact_mod_cast hNpos
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN'.le), inv_mul_le_iff₀ hN']
    calc ‖∑ n ∈ range N, V (Q n) (y - w)‖ ≤ ∑ n ∈ range N, ‖V (Q n) (y - w)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ range N, ε / 2 := sum_le_sum fun n _ => by
          rw [(V (Q n)).norm_map, ← dist_eq_norm]; exact hyw.le
      _ = _ := by simp
  have h3 : (N : ℝ)⁻¹ • ∑ n ∈ range N, V (Q n) (v - w) =
      (N : ℝ)⁻¹ • ∑ n ∈ range N, V (Q n) z + (N : ℝ)⁻¹ • ∑ n ∈ range N, V (Q n) (y - w) := by
    rw [← smul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [← map_add, hvyz]
    congr 1
    abel
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  linarith

end MathlibExt.Dynamics.PolynomialAverages
