/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MathlibExt.Dynamics.FiniteKuramotoModelShared

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Order

/-!
# Finite Kuramoto phase cohesiveness and synchronization

The definitions `WantedExt.Dynamics.FiniteKuramotoSync.freqSpread`,
`WantedExt.Dynamics.FiniteKuramotoSync.cohesiveArc`,
`WantedExt.Dynamics.FiniteKuramotoSync.IsKuramotoSolution` and
`WantedExt.Dynamics.FiniteKuramotoSync.IsPhaseLocked` describe the frequency spread,
phase-cohesive states, solution trajectories and phase-locked states.

## Main results

* `WantedExt.Dynamics.FiniteKuramotoSync.kuramotoField_cohesive_exp_sync`:
  the phase-cohesiveness and exponential synchronization interface for at least two oscillators,
  with a cohesive angle in `(0, π/2)` and coupling strictly above the frequency-spread threshold.

The proof fences the finite phase diameter using right slopes, contracts differences between
cohesive trajectories, and cancels the total coupling to identify the mean drift. Uniform bounds
on rotating-frame increments give a Cauchy limit and exponential coordinatewise error.
Continuity of the vector field and a derivative-limit argument establish phase locking.

The private lemmas `WantedExt.Dynamics.FiniteKuramotoSync.freqDiff_le`,
`WantedExt.Dynamics.FiniteKuramotoSync.coupling_pos`,
`WantedExt.Dynamics.FiniteKuramotoSync.sin_split_bound` and
`WantedExt.Dynamics.FiniteKuramotoSync.field_gap_boundary` establish the strict inward bound.
`WantedExt.Dynamics.FiniteKuramotoSync.solution_component`,
`WantedExt.Dynamics.FiniteKuramotoSync.finite_max_slope`,
`WantedExt.Dynamics.FiniteKuramotoSync.finite_max_continuous`,
`WantedExt.Dynamics.FiniteKuramotoSync.cohesive_iff_diameter_le` and
`WantedExt.Dynamics.FiniteKuramotoSync.cohesive_invariant` establish positive invariance.
`WantedExt.Dynamics.FiniteKuramotoSync.sin_secant_lower`,
`WantedExt.Dynamics.FiniteKuramotoSync.field_contract_gap` and
`WantedExt.Dynamics.FiniteKuramotoSync.trajectory_contract` establish contraction.
`WantedExt.Dynamics.FiniteKuramotoSync.field_sum`,
`WantedExt.Dynamics.FiniteKuramotoSync.mean_drift`,
`WantedExt.Dynamics.FiniteKuramotoSync.mean_zero_abs_le` and
`WantedExt.Dynamics.FiniteKuramotoSync.rotating_increment` control the rotating frame.
`WantedExt.Dynamics.FiniteKuramotoSync.exp_limit_from_increment`,
`WantedExt.Dynamics.FiniteKuramotoSync.derivative_limit_not_pos`,
`WantedExt.Dynamics.FiniteKuramotoSync.derivative_limit_zero` and
`WantedExt.Dynamics.FiniteKuramotoSync.cohesive_exp_sync` establish convergence and phase locking.

Sources: N. Chopra and M. W. Spong, "On exponential synchronization of Kuramoto
oscillators", IEEE Transactions on Automatic Control 54 (2009), no. 2, 353–357,
https://doi.org/10.1109/TAC.2008.2007884; F. Dörfler and F. Bullo, "On the critical coupling
for Kuramoto oscillators", SIAM Journal on Applied Dynamical Systems 10 (2011), no. 3,
1070–1099, Theorem 4.1, https://doi.org/10.1137/10081530X; S.-Y. Ha, T. Ha, and J.-H. Kim,
"On the complete synchronization of the Kuramoto phase model", Physica D 239 (2010), no. 17,
1692–1700, https://doi.org/10.1016/j.physd.2010.05.003.
-/

@[expose] public section

namespace WantedExt.Dynamics.FiniteKuramotoSync

open WantedExt.Dynamics.FiniteKuramotoModel

noncomputable def freqSpread (N : ℕ) (omega : Fin N → ℝ) : ℝ :=
  ⨆ i, ⨆ j, |omega i - omega j|

def cohesiveArc (N : ℕ) (γ : ℝ) : Set (Fin N → ℝ) :=
  {θ | ∀ i j, |θ i - θ j| ≤ γ}

def IsKuramotoSolution (N : ℕ) (omega : Fin N → ℝ) (K : ℝ) (θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ t, HasDerivAt θ (kuramotoField N omega K (θ t)) t

def IsPhaseLocked (N : ℕ) (omega : Fin N → ℝ) (K Ω : ℝ) (φ : Fin N → ℝ) : Prop :=
  ∀ i, kuramotoField N omega K φ i = Ω

open Set Filter
open scoped Topology

private lemma freqDiff_le (N : ℕ) (omega : Fin N → ℝ) (i j : Fin N) :
    |omega i - omega j| ≤ freqSpread N omega := by
  change |omega i - omega j| ≤ ⨆ i, ⨆ j, |omega i - omega j|
  exact (le_ciSup (Set.finite_range (fun j => |omega i - omega j|)).bddAbove j).trans
    (le_ciSup (Set.finite_range (fun i => ⨆ j, |omega i - omega j|)).bddAbove i)
private lemma coupling_pos (N : ℕ) (hN : 2 ≤ N) (omega : Fin N → ℝ)
    (K γ : ℝ) (hγ : 0 < γ ∧ γ < Real.pi / 2)
    (hK : freqSpread N omega / Real.sin γ < K) : 0 < K := by
  have hs : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ.1 (by linarith [Real.pi_pos])
  let i : Fin N := ⟨0, by omega⟩
  have hspread : 0 ≤ freqSpread N omega :=
    (abs_nonneg (omega i - omega i)).trans (freqDiff_le N omega i i)
  exact (div_nonneg hspread hs.le).trans_lt hK
private lemma sin_split_bound (γ a b : ℝ) (hγ : γ < Real.pi / 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = γ) :
    Real.sin γ ≤ Real.sin a + Real.sin b := by
  have haπ : a ≤ Real.pi := by linarith [Real.pi_pos]
  have hbπ : b ≤ Real.pi := by linarith [Real.pi_pos]
  have hsa := Real.sin_nonneg_of_nonneg_of_le_pi ha haπ
  have hsb := Real.sin_nonneg_of_nonneg_of_le_pi hb hbπ
  rw [← hab, Real.sin_add]
  have h₁ := mul_le_mul_of_nonneg_left (Real.cos_le_one b) hsa
  have h₂ := mul_le_mul_of_nonneg_right (Real.cos_le_one a) hsb
  nlinarith
private lemma field_gap_boundary (N : ℕ) (hN : 2 ≤ N) (omega : Fin N → ℝ)
    (K γ : ℝ) (hγ : 0 < γ ∧ γ < Real.pi / 2)
    (hK : freqSpread N omega / Real.sin γ < K) (u : Fin N → ℝ)
    (hu : u ∈ cohesiveArc N γ) (i j : Fin N) (hij : u i - u j = γ) :
    kuramotoField N omega K u i - kuramotoField N omega K u j ≤
      freqSpread N omega - K * Real.sin γ := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hKp := coupling_pos N hN omega K γ hγ hK
  have hterm (k : Fin N) : Real.sin (u k - u i) - Real.sin (u k - u j) ≤
      -Real.sin γ := by
    have hai : 0 ≤ u i - u k := by
      have := (abs_le.mp (hu k j)).2
      linarith
    have hbj : 0 ≤ u k - u j := by
      have := (abs_le.mp (hu i k)).2
      linarith
    have hs := sin_split_bound γ (u i - u k) (u k - u j) hγ.2 hai hbj (by linarith)
    rw [show u k - u i = -(u i - u k) by ring, Real.sin_neg]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hterm k)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg hKp.le hNp.le)
  have hfreq := (le_abs_self (omega i - omega j)).trans (freqDiff_le N omega i j)
  have hcancel : K / (N : ℝ) * ((N : ℝ) * -Real.sin γ) = -K * Real.sin γ := by
    field_simp
  dsimp [kuramotoField]
  rw [hcancel] at hmul
  nlinarith
private lemma field_sum (N : ℕ) (omega : Fin N → ℝ) (K : ℝ) (u : Fin N → ℝ) :
    ∑ i, kuramotoField N omega K u i = ∑ i, omega i := by
  have hsin : (∑ i, ∑ j, Real.sin (u j - u i)) = 0 := by
    have hflip : (∑ i, ∑ j, Real.sin (u j - u i)) =
        -(∑ i, ∑ j, Real.sin (u j - u i)) := by
      calc
        (∑ i, ∑ j, Real.sin (u j - u i)) = ∑ i, ∑ j, Real.sin (u i - u j) :=
          Finset.sum_comm
        _ = ∑ i, ∑ j, -Real.sin (u j - u i) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [show u i - u j = -(u j - u i) by ring, Real.sin_neg]
        _ = -(∑ i, ∑ j, Real.sin (u j - u i)) := by
          simp only [Finset.sum_neg_distrib]
    linarith
  simp only [kuramotoField, Finset.sum_add_distrib, ← Finset.mul_sum, hsin,
    mul_zero, add_zero]
private lemma solution_component (N : ℕ) (omega : Fin N → ℝ) (K : ℝ)
    (θ : ℝ → Fin N → ℝ) (hθ : IsKuramotoSolution N omega K θ) (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s => θ s i) (kuramotoField N omega K (θ t) i) t := by
  simpa using (hasDerivAt_const t (ContinuousLinearMap.proj (R := ℝ) i)).clm_apply (hθ t)
private lemma finite_max_slope {ι : Type*} [Finite ι] [Nonempty ι]
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x c : ℝ)
    (hf : ∀ i, HasDerivAt (f i) (f' i) x)
    (hbound : ∀ i, f i x = ⨆ j, f j x → f' i < c) :
    ∃ᶠ z in 𝓝[>] x, slope (fun y => ⨆ i, f i y) x z < c := by
  have hall (i : ι) : ∀ᶠ z in 𝓝[>] x,
      f i z < (⨆ j, f j x) + c * (z - x) := by
    by_cases hi : f i x = ⨆ j, f j x
    · have hs : ∀ᶠ z in 𝓝[>] x, slope (f i) x z < c :=
        (nhdsWithin_mono x (fun z hz => ne_of_gt hz))
          ((hf i).tendsto_slope.eventually (Iio_mem_nhds (hbound i hi)))
      filter_upwards [hs, self_mem_nhdsWithin] with z hz hzx
      change (z - x)⁻¹ * (f i z - f i x) < c at hz
      rw [← div_eq_inv_mul] at hz
      have := (div_lt_iff₀ (sub_pos.mpr hzx)).mp hz
      rw [hi] at this
      linarith
    · have hlt : f i x < ⨆ j, f j x :=
        lt_of_le_of_ne (le_ciSup (Set.finite_range (fun j => f j x)).bddAbove i) hi
      have he : ∀ᶠ z in 𝓝 x, f i z < (⨆ j, f j x) + c * (z - x) :=
        (hf i).continuousAt.eventually_lt
          (continuousAt_const.add (continuousAt_const.mul
            (continuousAt_id.sub continuousAt_const))) (by simpa using hlt)
      exact nhdsWithin_le_nhds he
  apply Filter.Eventually.frequently
  filter_upwards [Filter.eventually_all.mpr hall, self_mem_nhdsWithin] with z hz hzx
  have hlt : (⨆ i, f i z) < (⨆ i, f i x) + c * (z - x) :=
    Finite.ciSup_lt_iff.mpr hz
  change (z - x)⁻¹ * ((⨆ i, f i z) - (⨆ i, f i x)) < c
  rw [← div_eq_inv_mul, div_lt_iff₀ (sub_pos.mpr hzx)]
  linarith
private lemma finite_max_continuous {ι : Type*} [Finite ι] [Nonempty ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ⨆ i, f i x) := by
  let := Fintype.ofFinite ι
  simpa only [Finset.sup'_univ_eq_ciSup] using
    (Continuous.finset_sup'_apply (s := Finset.univ) Finset.univ_nonempty (fun i _ => hf i))
private lemma cohesive_iff_diameter_le (N : ℕ) (hN : 0 < N) (γ : ℝ) (u : Fin N → ℝ) :
    u ∈ cohesiveArc N γ ↔ (⨆ p : Fin N × Fin N, u p.1 - u p.2) ≤ γ := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  constructor
  · intro hu
    exact ciSup_le (fun p => (le_abs_self _).trans (hu p.1 p.2))
  · intro hu i j
    have h₁ := (le_ciSup (Set.finite_range (fun p : Fin N × Fin N => u p.1 - u p.2)).bddAbove
      (i, j)).trans hu
    have h₂ := (le_ciSup (Set.finite_range (fun p : Fin N × Fin N => u p.1 - u p.2)).bddAbove
      (j, i)).trans hu
    exact abs_le.mpr ⟨by linarith, h₁⟩
private lemma cohesive_invariant (N : ℕ) (hN : 2 ≤ N) (omega : Fin N → ℝ)
    (K γ : ℝ) (hγ : 0 < γ ∧ γ < Real.pi / 2)
    (hK : freqSpread N omega / Real.sin γ < K) (θ : ℝ → Fin N → ℝ)
    (hθ : IsKuramotoSolution N omega K θ) (h₀ : θ 0 ∈ cohesiveArc N γ)
    (t : ℝ) (ht : 0 ≤ t) : θ t ∈ cohesiveArc N γ := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let f (p : Fin N × Fin N) (s : ℝ) := θ s p.1 - θ s p.2
  let v (p : Fin N × Fin N) (s : ℝ) :=
    kuramotoField N omega K (θ s) p.1 - kuramotoField N omega K (θ s) p.2
  let D (s : ℝ) := ⨆ p, f p s
  let q := freqSpread N omega - K * Real.sin γ
  let d (s : ℝ) := if D s = γ then q else ⨆ p, v p s
  have hv (p : Fin N × Fin N) (s : ℝ) : HasDerivAt (f p) (v p s) s :=
    (solution_component N omega K θ hθ s p.1).sub
      (solution_component N omega K θ hθ s p.2)
  have hs : 0 < Real.sin γ :=
    Real.sin_pos_of_pos_of_lt_pi hγ.1 (by linarith [Real.pi_pos])
  have hq : q < 0 := by
    have := (div_lt_iff₀ hs).mp hK
    dsimp [q]
    linarith
  have hb (s : ℝ) (p : Fin N × Fin N) (hp : f p s = D s) : v p s ≤ d s := by
    by_cases hd : D s = γ
    · have hu : θ s ∈ cohesiveArc N γ :=
        (cohesive_iff_diameter_le N (by omega) γ (θ s)).mpr hd.le
      simpa only [d, ite_eq_left hd, q, v] using
        field_gap_boundary N hN omega K γ hγ hK (θ s) hu p.1 p.2 (hp.trans hd)
    · simpa only [d, ite_eq_right hd] using
        le_ciSup (Set.finite_range (fun p => v p s)).bddAbove p
  have hc : Continuous D := finite_max_continuous f (fun p =>
    continuous_iff_continuousAt.mpr (fun s => (hv p s).continuousAt))
  have hinit : D 0 ≤ γ := (cohesive_iff_diameter_le N (by omega) γ (θ 0)).mp h₀
  have hle : D t ≤ γ := image_le_of_liminf_slope_right_lt_deriv_boundary
    (f' := d) hc.continuousOn
    (fun s _ r hr => finite_max_slope f (fun p => v p s) s r (fun p => hv p s)
      (fun p hp => (hb s p hp).trans_lt hr)) hinit
    (fun s => hasDerivAt_const s γ)
    (fun s _ hs => by simpa only [d, ite_eq_left hs] using hq) ⟨ht, le_rfl⟩
  exact (cohesive_iff_diameter_le N (by omega) γ (θ t)).mpr hle
private lemma sin_secant_lower (γ : ℝ) (hγ : 0 < γ ∧ γ < Real.pi / 2)
    (x y : ℝ) (hx : |x| ≤ γ) (hy : |y| ≤ γ) (hxy : x ≤ y) :
    Real.cos γ * (y - x) ≤ Real.sin y - Real.sin x := by
  have hmono : MonotoneOn (fun z => Real.sin z - Real.cos γ * z) (Icc (-γ) γ) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (Real.continuous_sin.sub (continuous_const.mul continuous_id)).continuousOn
      (fun z _ => ((Real.hasDerivAt_sin z).sub
        ((hasDerivAt_id z).const_mul (Real.cos γ))).hasDerivWithinAt)
    intro z hz
    have hz' := interior_subset hz
    have habs : |z| ≤ γ := abs_le.mpr hz'
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z)
      (show γ ≤ Real.pi by linarith [Real.pi_pos]) habs
    simpa only [Real.cos_abs, mul_one, sub_nonneg] using hc
  have := hmono (abs_le.mp hx) (abs_le.mp hy) hxy
  linarith
private lemma field_contract_gap (N : ℕ) (hN : 0 < N) (omega : Fin N → ℝ)
    (K γ : ℝ) (hK : 0 < K) (hγ : 0 < γ ∧ γ < Real.pi / 2)
    (u v : Fin N → ℝ) (hu : u ∈ cohesiveArc N γ) (hv : v ∈ cohesiveArc N γ)
    (i j : Fin N) (hmax : ∀ k l, (u k - v k) - (u l - v l) ≤
      (u i - v i) - (u j - v j)) :
    (kuramotoField N omega K u i - kuramotoField N omega K v i) -
      (kuramotoField N omega K u j - kuramotoField N omega K v j) ≤
      -(K * Real.cos γ) * ((u i - v i) - (u j - v j)) := by
  have hterm (k : Fin N) :
      (Real.sin (u k - u i) - Real.sin (v k - v i)) -
        (Real.sin (u k - u j) - Real.sin (v k - v j)) ≤
        -Real.cos γ * ((u i - v i) - (u j - v j)) := by
    have hki : u k - u i ≤ v k - v i := by have := hmax k j; linarith
    have hjk : v k - v j ≤ u k - u j := by have := hmax i k; linarith
    have h₁ := sin_secant_lower γ hγ (u k - u i) (v k - v i)
      (hu k i) (hv k i) hki
    have h₂ := sin_secant_lower γ hγ (v k - v j) (u k - u j)
      (hv k j) (hu k j) hjk
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hterm k)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg hK.le hNp.le)
  have hcancel : K / (N : ℝ) * ((N : ℝ) *
      (-Real.cos γ * ((u i - v i) - (u j - v j)))) =
      -(K * Real.cos γ) * ((u i - v i) - (u j - v j)) := by
    field_simp
  rw [hcancel] at hmul
  dsimp [kuramotoField]
  nlinarith
private lemma trajectory_contract (N : ℕ) (hN : 0 < N) (omega : Fin N → ℝ)
    (K γ : ℝ) (hK : 0 < K) (hγ : 0 < γ ∧ γ < Real.pi / 2)
    (θ ψ : ℝ → Fin N → ℝ) (hθ : IsKuramotoSolution N omega K θ)
    (hψ : IsKuramotoSolution N omega K ψ)
    (hθc : ∀ s, 0 ≤ s → θ s ∈ cohesiveArc N γ)
    (hψc : ∀ s, 0 ≤ s → ψ s ∈ cohesiveArc N γ) (t : ℝ) (ht : 0 ≤ t) :
    (⨆ p : Fin N × Fin N, (θ t p.1 - ψ t p.1) - (θ t p.2 - ψ t p.2)) ≤
      (⨆ p : Fin N × Fin N, (θ 0 p.1 - ψ 0 p.1) - (θ 0 p.2 - ψ 0 p.2)) *
        Real.exp (-(K * Real.cos γ) * t) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let f (p : Fin N × Fin N) (s : ℝ) :=
    (θ s p.1 - ψ s p.1) - (θ s p.2 - ψ s p.2)
  let v (p : Fin N × Fin N) (s : ℝ) :=
    (kuramotoField N omega K (θ s) p.1 - kuramotoField N omega K (ψ s) p.1) -
      (kuramotoField N omega K (θ s) p.2 - kuramotoField N omega K (ψ s) p.2)
  let D (s : ℝ) := ⨆ p, f p s
  let a := -(K * Real.cos γ)
  have hv (p : Fin N × Fin N) (s : ℝ) : HasDerivAt (f p) (v p s) s :=
    ((solution_component N omega K θ hθ s p.1).sub
      (solution_component N omega K ψ hψ s p.1)).sub
      ((solution_component N omega K θ hθ s p.2).sub
        (solution_component N omega K ψ hψ s p.2))
  have hb (s : ℝ) (hs : 0 ≤ s) (p : Fin N × Fin N) (hp : f p s = D s) :
      v p s ≤ a * D s := by
    have hmax (k l : Fin N) : f (k, l) s ≤ f p s := by
      rw [hp]
      exact le_ciSup (Set.finite_range (fun p => f p s)).bddAbove (k, l)
    simpa only [v, a, ← hp, f] using field_contract_gap N hN omega K γ hK hγ
      (θ s) (ψ s) (hθc s hs) (hψc s hs) p.1 p.2 hmax
  have hc : Continuous D := finite_max_continuous f (fun p =>
    continuous_iff_continuousAt.mpr (fun s => (hv p s).continuousAt))
  have hle := le_gronwallBound_of_liminf_deriv_right_le
    (f' := fun s => a * D s) (δ := D 0) (K := a) (ε := 0) hc.continuousOn
    (fun s hs r hr => finite_max_slope f (fun p => v p s) s r (fun p => hv p s)
      (fun p hp => (hb s hs.1 p hp).trans_lt hr)) le_rfl (fun _ _ => by simp)
    t ⟨ht, le_rfl⟩
  simpa only [gronwallBound_ε0, sub_zero] using hle
private lemma mean_drift (N : ℕ) (omega : Fin N → ℝ) (K : ℝ)
    (θ : ℝ → Fin N → ℝ) (hθ : IsKuramotoSolution N omega K θ) (t : ℝ) :
    (∑ i, θ t i) = (∑ i, θ 0 i) + (∑ i, omega i) * t := by
  have hd (s : ℝ) : HasDerivAt (fun s => (∑ i, θ s i) - (∑ i, omega i) * s) 0 s := by
    have hs := (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => solution_component N omega K θ hθ s i)).sub
        ((hasDerivAt_id s).const_mul (∑ i, omega i))
    simpa only [field_sum, mul_one, sub_self, Pi.sub_def, id_eq] using hs
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [mul_zero, sub_zero, sub_eq_iff_eq_add, add_comm] using he
private lemma mean_zero_abs_le (N : ℕ) (hN : 0 < N) (u : Fin N → ℝ) (B : ℝ)
    (hu : ∑ i, u i = 0) (hB : ∀ i j, u i - u j ≤ B) (i : Fin N) : |u i| ≤ B := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hB i j)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hB j i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hu, sub_zero, zero_sub] at h₁ h₂
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
private lemma rotating_increment (N : ℕ) (hN : 2 ≤ N) (omega : Fin N → ℝ)
    (K γ : ℝ) (hγ : 0 < γ ∧ γ < Real.pi / 2)
    (hK : freqSpread N omega / Real.sin γ < K) (θ : ℝ → Fin N → ℝ)
    (hθ : IsKuramotoSolution N omega K θ) (h₀ : θ 0 ∈ cohesiveArc N γ)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (i : Fin N) :
    |(θ (t + s) i - ((∑ j, omega j) / (N : ℝ)) * (t + s)) -
      (θ t i - ((∑ j, omega j) / (N : ℝ)) * t)| ≤
      (2 * γ) * Real.exp (-(K * Real.cos γ) * t) := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let Ω := (∑ j, omega j) / (N : ℝ)
  let ψ (r : ℝ) := θ (r + s)
  have hψ : IsKuramotoSolution N omega K ψ := by
    intro r
    simpa only [ψ, Function.comp_def, one_smul, id_eq] using
      (hθ (r + s)).scomp r ((hasDerivAt_id r).add_const s)
  have hθc := cohesive_invariant N hN omega K γ hγ hK θ hθ h₀
  have hψc (r : ℝ) (hr : 0 ≤ r) : ψ r ∈ cohesiveArc N γ :=
    hθc (r + s) (add_nonneg hr hs)
  have hc := trajectory_contract N (by omega) omega K γ
    (coupling_pos N hN omega K γ hγ hK) hγ ψ θ hψ hθ hψc hθc t ht
  have hd₀ : (⨆ p : Fin N × Fin N,
      (ψ 0 p.1 - θ 0 p.1) - (ψ 0 p.2 - θ 0 p.2)) ≤ 2 * γ := by
    apply ciSup_le
    intro p
    have h₁ := (abs_le.mp (hψc 0 le_rfl p.1 p.2)).2
    have h₂ := (abs_le.mp (h₀ p.1 p.2)).1
    linarith
  have hbound (j k : Fin N) :
      (θ (t + s) j - θ t j - Ω * s) - (θ (t + s) k - θ t k - Ω * s) ≤
      (2 * γ) * Real.exp (-(K * Real.cos γ) * t) := by
    have hp := le_ciSup (Set.finite_range (fun p : Fin N × Fin N =>
      (ψ t p.1 - θ t p.1) - (ψ t p.2 - θ t p.2))).bddAbove (j, k)
    have he := mul_le_mul_of_nonneg_right hd₀ (Real.exp_pos (-(K * Real.cos γ) * t)).le
    dsimp [ψ] at hp hc he
    linarith
  have hsum : (∑ j, (θ (t + s) j - θ t j - Ω * s)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mean_drift N omega K θ hθ (t + s), mean_drift N omega K θ hθ t]
    have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    dsimp [Ω]
    field_simp
    ring
  have ha := mean_zero_abs_le N (by omega) (fun j => θ (t + s) j - θ t j - Ω * s)
    ((2 * γ) * Real.exp (-(K * Real.cos γ) * t)) hsum hbound i
  convert ha using 1
  dsimp [Ω]
  congr 1
  ring
private lemma exp_limit_from_increment (f : ℝ → ℝ) (C a : ℝ) (hC : 0 ≤ C) (ha : 0 < a)
    (hf : ∀ t s, 0 ≤ t → 0 ≤ s → |f (t + s) - f t| ≤ C * Real.exp (-a * t)) :
    ∃ φ, Tendsto f atTop (𝓝 φ) ∧ ∀ t, 0 ≤ t → |f t - φ| ≤ C * Real.exp (-a * t) := by
  have hb : Tendsto (fun t => C * Real.exp (-a * t)) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
    simpa only [Function.comp_apply, id_eq, neg_mul, mul_zero] using he.const_mul C
  have hdist (t s : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) :
      dist (f s) (f t) ≤ C * Real.exp (-a * t) := by
    simpa only [Real.dist_eq, add_sub_cancel] using hf t (s - t) ht (sub_nonneg.mpr hts)
  have hm (t s : ℝ) (hts : t ≤ s) : C * Real.exp (-a * s) ≤ C * Real.exp (-a * t) := by
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hts (neg_nonpos.mpr ha.le))
  have hc : Cauchy (Filter.map f atTop) := by
    apply Metric.cauchy_iff.mpr
    refine ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_order.mp hb).2 ε hε)
    let S := f '' Ici (max T 0)
    refine ⟨S, ?_, ?_⟩
    · change f ⁻¹' S ∈ atTop
      apply mem_of_superset (eventually_ge_atTop (max T 0))
      intro t ht
      exact ⟨t, ht, rfl⟩
    · rintro x ⟨t, ht, rfl⟩ y ⟨s, hs, rfl⟩
      rcases le_total t s with hts | hst
      · rw [dist_comm]
        exact ((hdist t s ((le_max_right T 0).trans ht) hts).trans
          (hm (max T 0) t ht)).trans_lt (hT _ (le_max_left T 0))
      · exact ((hdist s t ((le_max_right T 0).trans hs) hst).trans
          (hm (max T 0) s hs)).trans_lt (hT _ (le_max_left T 0))
  obtain ⟨φ, hφ⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨φ, hφ, ?_⟩
  intro t ht
  have hlim : Tendsto (fun s => |f t - f s|) atTop (𝓝 |f t - φ|) :=
    (tendsto_const_nhds.sub hφ).abs
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop t] with s hs
  simpa only [Real.dist_eq, abs_sub_comm] using hdist t s ht hs
private lemma derivative_limit_not_pos (f f' : ℝ → ℝ) (φ l : ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hφ : Tendsto f atTop (𝓝 φ))
    (hl : Tendsto f' atTop (𝓝 l)) : ¬0 < l := by
  intro hlp
  let b := l / 2
  have hbp : 0 < b := by dsimp [b]; linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_order.mp hl).1 b (by dsimp [b]; linarith))
  have hmono : MonotoneOn (fun t => f t - b * t) (Ici T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      ((continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)).sub
        (continuous_const.mul continuous_id)).continuousOn
      (fun t _ => ((hf t).sub ((hasDerivAt_id t).const_mul b)).hasDerivWithinAt)
    intro t ht
    have ht' : T ≤ t := interior_subset ht
    have := hT t ht'
    linarith
  obtain ⟨U, hU⟩ := eventually_atTop.mp ((tendsto_order.mp hφ).2 (φ + 1) (by linarith))
  let t := max (max T U) (T + (φ + 1 - f T) / b + 1)
  have htT : T ≤ t := (le_max_left T U).trans (le_max_left _ _)
  have htU : U ≤ t := (le_max_right T U).trans (le_max_left _ _)
  have htB : T + (φ + 1 - f T) / b + 1 ≤ t := le_max_right _ _
  have hm := hmono le_rfl htT htT
  have hu := hU t htU
  have hcancel : b * ((φ + 1 - f T) / b) = φ + 1 - f T :=
    mul_div_cancel₀ _ hbp.ne'
  nlinarith
private lemma derivative_limit_zero (f f' : ℝ → ℝ) (φ l : ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hφ : Tendsto f atTop (𝓝 φ))
    (hl : Tendsto f' atTop (𝓝 l)) : l = 0 := by
  have h₁ := derivative_limit_not_pos f f' φ l hf hφ hl
  have h₂ := derivative_limit_not_pos (fun t => -f t) (fun t => -f' t) (-φ) (-l)
    (fun t => (hf t).neg) hφ.neg hl.neg
  linarith
private lemma cohesive_exp_sync (N : ℕ) (hN : 2 ≤ N) (omega : Fin N → ℝ)
    (K γ : ℝ) (hγ : 0 < γ ∧ γ < Real.pi / 2)
    (hK : freqSpread N omega / Real.sin γ < K) (θ : ℝ → Fin N → ℝ)
    (hθ : IsKuramotoSolution N omega K θ) (h₀ : θ 0 ∈ cohesiveArc N γ) :
    ∃ Ω : ℝ, ∃ φ : Fin N → ℝ, IsPhaseLocked N omega K Ω φ ∧
      ∃ C lam : ℝ, 0 ≤ C ∧ 0 < lam ∧ ∀ t, 0 ≤ t → ∀ i,
        |θ t i - Ω * t - φ i| ≤ C * Real.exp (-lam * t) := by
  classical
  let Ω := (∑ j, omega j) / (N : ℝ)
  let a := K * Real.cos γ
  have ha : 0 < a := mul_pos (coupling_pos N hN omega K γ hγ hK)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ.2⟩)
  have hC : 0 ≤ 2 * γ := by linarith [hγ.1]
  have hlim (i : Fin N) : ∃ φ, Tendsto (fun t => θ t i - Ω * t) atTop (𝓝 φ) ∧
      ∀ t, 0 ≤ t → |θ t i - Ω * t - φ| ≤ (2 * γ) * Real.exp (-a * t) := by
    exact exp_limit_from_increment (fun t => θ t i - Ω * t) (2 * γ) a hC ha
      (fun t s ht hs => rotating_increment N hN omega K γ hγ hK θ hθ h₀ t s ht hs i)
  choose φ hφ hbound using hlim
  have hfield (t : ℝ) (i : Fin N) :
      kuramotoField N omega K (fun j => θ t j - Ω * t) i =
        kuramotoField N omega K (θ t) i := by
    simp only [kuramotoField, sub_sub_sub_cancel_right]
  have hlocked : IsPhaseLocked N omega K Ω φ := by
    intro i
    have hder (t : ℝ) : HasDerivAt (fun t => θ t i - Ω * t)
        (kuramotoField N omega K (fun j => θ t j - Ω * t) i - Ω) t := by
      rw [hfield]
      simpa only [mul_one, Pi.sub_def, id_eq] using
        (solution_component N omega K θ hθ t i).sub ((hasDerivAt_id t).const_mul Ω)
    have hs : Tendsto (fun t => ∑ j, Real.sin ((θ t j - Ω * t) - (θ t i - Ω * t)))
        atTop (𝓝 (∑ j, Real.sin (φ j - φ i))) :=
      tendsto_finsetSum Finset.univ (fun j _ =>
        Real.continuous_sin.continuousAt.tendsto.comp ((hφ j).sub (hφ i)))
    have hdlim : Tendsto (fun t =>
        kuramotoField N omega K (fun j => θ t j - Ω * t) i - Ω)
        atTop (𝓝 (kuramotoField N omega K φ i - Ω)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hs)).sub_const Ω
    exact sub_eq_zero.mp (derivative_limit_zero (fun t => θ t i - Ω * t)
      (fun t => kuramotoField N omega K (fun j => θ t j - Ω * t) i - Ω)
      (φ i) (kuramotoField N omega K φ i - Ω) hder (hφ i) hdlim)
  exact ⟨Ω, φ, hlocked, 2 * γ, a, hC, ha, fun t ht i => hbound i t ht⟩

/-- **Phase cohesiveness and exponential frequency synchronization for all-to-all finite-`N`
Kuramoto oscillators.** For `N ≥ 2` oscillators with natural frequencies `ω`, coupling `K`
and `γ ∈ (0, π/2)`, let `D(ω) = max_{i,j} |ω i - ω j|` (`freqSpread`) and let `Δ(γ)` be the
phase-cohesive arc of phases with all pairwise real differences `|θ i - θ j| ≤ γ`
(`cohesiveArc`). If `K > D(ω) / sin γ`, then `Δ(γ)` is positively invariant (every
`kuramotoField` solution starting in `Δ(γ)` stays in `Δ(γ)` for `t ≥ 0`), and every such
solution converges exponentially to a phase-locked state: there are a common frequency `Ω`
and offsets `φ` with `kuramotoField N ω K φ i = Ω` for all `i` (`IsPhaseLocked`), and
`C ≥ 0`, `λ > 0` with `|θ t i - Ω * t - φ i| ≤ C * exp (-λ t)` for all `t ≥ 0` and `i`
(real distance in the co-rotating frame). The bound `N ≥ 2` is the sources' standard
non-degeneracy (at least two oscillators).

Sources: N. Chopra and M. W. Spong, "On exponential synchronization of Kuramoto
oscillators", IEEE Transactions on Automatic Control 54 (2009), no. 2, 353–357,
https://doi.org/10.1109/TAC.2008.2007884; F. Dörfler and F. Bullo, "On the critical coupling
for Kuramoto oscillators", SIAM Journal on Applied Dynamical Systems 10 (2011), no. 3,
1070–1099, Theorem 4.1, https://doi.org/10.1137/10081530X; S.-Y. Ha, T. Ha, and J.-H. Kim,
"On the complete synchronization of the Kuramoto phase model", Physica D 239 (2010), no. 17,
1692–1700, https://doi.org/10.1016/j.physd.2010.05.003. -/
public theorem kuramotoField_cohesive_exp_sync (N : ℕ) (hN : 2 ≤ N)
    (omega : Fin N → ℝ) (K : ℝ) (γ : ℝ) (hγ : 0 < γ ∧ γ < Real.pi / 2)
    (hcoupling : freqSpread N omega / Real.sin γ < K) :
    (∀ θ : ℝ → Fin N → ℝ, IsKuramotoSolution N omega K θ → θ 0 ∈ cohesiveArc N γ →
      ∀ t : ℝ, 0 ≤ t → θ t ∈ cohesiveArc N γ) ∧
    (∀ θ : ℝ → Fin N → ℝ, IsKuramotoSolution N omega K θ → θ 0 ∈ cohesiveArc N γ →
      ∃ Ω : ℝ, ∃ φ : Fin N → ℝ, IsPhaseLocked N omega K Ω φ ∧
        ∃ C lam : ℝ, 0 ≤ C ∧ 0 < lam ∧
          ∀ t : ℝ, 0 ≤ t → ∀ i,
            |θ t i - Ω * t - φ i| ≤ C * Real.exp (-lam * t))
    := by
  exact ⟨cohesive_invariant N hN omega K γ hγ hcoupling,
    cohesive_exp_sync N hN omega K γ hγ hcoupling⟩

end WantedExt.Dynamics.FiniteKuramotoSync
