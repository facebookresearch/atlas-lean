/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Classical.Dioecy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of the monomorphic states under sex-specific viability selection

The coordinates of the mating pool are the female and male frequencies of the first allele,
in that order. The three viability vectors index the same two sexes.
-/

@[expose] public section

open Filter Set Topology
open MathlibExt.Biology.PopulationGenetics.Classical.Dioecy

namespace MathlibExt.Biology.PopulationGenetics.Classical.TwoSexViability

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 2)

-- The state space includes both fixation states and the two opposite-sex corners.
def square : Set E := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

-- One generation, extending the rational formula to the ambient plane for differentiation.
def step (w₁ w₂ w₃ : Fin 2 → ℝ) (x : E) : E :=
  let u := x 0 * x 1
  let v := x 0 * (1 - x 1) + x 1 * (1 - x 0)
  let w := (1 - x 0) * (1 - x 1)
  WithLp.toLp 2 fun i =>
    (2 * w₁ i * u + w₂ i * v) / (2 * (w₁ i * u + w₂ i * v + w₃ i * w))

-- Both Jacobian rows are multiples of this functional.
def total : E →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0 + PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1

-- The complex spectrum refers to the matrix with row i equal to (a i, a i).
def AtCorner (T : E → E) (z : E) (a : Fin 2 → ℝ) : Prop :=
  let r := a 0 + a 1
  T z = z ∧
  (∀ i, HasFDerivAt (fun x => T x i) (a i • total) z) ∧
  spectrum ℂ (Matrix.of fun i _ : Fin 2 => (a i : ℂ)) = {0, (r : ℂ)} ∧ 0 < r ∧
  (r < 1 → ∀ ε > 0, ∃ δ > 0, ∀ x ∈ square, dist x z < δ →
    (∀ n : ℕ, dist (T^[n] x) z < ε) ∧ Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 z)) ∧
  (1 < r → ∃ ε > 0, ∀ δ > 0, ∃ x ∈ square, dist x z < δ ∧ ∃ n : ℕ, ε < dist (T^[n] x) z)

private theorem spectrum_rows (a : Fin 2 → ℝ) :
    spectrum ℂ (Matrix.of fun i _ : Fin 2 => (a i : ℂ)) = {0, ((a 0 + a 1 : ℝ) : ℂ)} := by
  ext t
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.algebraMap_eq_diagonal,
    Matrix.det_fin_two]
  have factor : (t - a 0) * (t - a 1) - (a 0 : ℂ) * (a 1 : ℂ) = t * (t - (a 0 + a 1)) := by
    ring
  simp [Pi.algebraMap_def, factor, mul_eq_zero, sub_eq_zero, or_iff_not_imp_left]

private theorem step_mem {w₁ w₂ w₃ : Fin 2 → ℝ}
    (h₁ : ∀ i, 0 < w₁ i) (h₂ : ∀ i, 0 < w₂ i) (h₃ : ∀ i, 0 < w₃ i) :
    MapsTo (step w₁ w₂ w₃) square square := by
  intro x hx i
  let u := x 0 * x 1
  let v := x 0 * (1 - x 1) + x 1 * (1 - x 0)
  let w := (1 - x 0) * (1 - x 1)
  have hu := mul_nonneg (hx 0).1 (hx 1).1
  have hv : 0 ≤ v := add_nonneg (mul_nonneg (hx 0).1 (sub_nonneg.mpr (hx 1).2))
    (mul_nonneg (hx 1).1 (sub_nonneg.mpr (hx 0).2))
  have hw : 0 ≤ w := mul_nonneg (sub_nonneg.mpr (hx 0).2) (sub_nonneg.mpr (hx 1).2)
  have ha : 0 ≤ w₁ i * u := mul_nonneg (h₁ i).le hu
  have hb := mul_nonneg (h₂ i).le hv
  have hc := mul_nonneg (h₃ i).le hw
  have hd : 0 < 2 * (w₁ i * u + w₂ i * v + w₃ i * w) := by
    have hsum : u + v + w = 1 := by unfold u v w; ring
    by_contra! he
    have hzero (a b : ℝ) (ha : 0 < a) (hab : a * b ≤ 0) : b ≤ 0 :=
      nonpos_of_mul_nonpos_right hab ha
    linarith [hzero _ u (h₁ i) (by linarith), hzero _ v (h₂ i) (by linarith),
      hzero _ w (h₃ i) (by linarith)]
  exact ⟨div_nonneg (show 0 ≤ 2 * w₁ i * u + w₂ i * v by linarith) hd.le,
    (div_le_one hd).2 (show 2 * w₁ i * u + w₂ i * v ≤ _ by linarith)⟩

private theorem step_deriv {w₁ w₂ w₃ c : Fin 2 → ℝ} {z : E}
    (hc : ∀ i, 0 < c i) (hz : z = 0 ∧ c = w₃ ∨ z = !₂[1, 1] ∧ c = w₁) (i : Fin 2) :
    HasFDerivAt (fun x => step w₁ w₂ w₃ x i) ((w₂ i / (2 * c i)) • total) z := by
  have hf := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 0
  have hm := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 1
  have hu := hf.mul hm
  have hv := (hf.mul (hm.const_sub 1)).add (hm.mul (hf.const_sub 1))
  have hw := (hf.const_sub 1).mul (hm.const_sub 1)
  have hn := (hu.const_mul (2 * w₁ i)).add (hv.const_mul (w₂ i))
  have hd :=
    (((hu.const_mul (w₁ i)).add (hv.const_mul (w₂ i))).add (hw.const_mul (w₃ i))).const_mul 2
  have hne : 2 * (w₁ i * (z 0 * z 1) + w₂ i * (z 0 * (1 - z 1) + z 1 * (1 - z 0)) +
      w₃ i * ((1 - z 0) * (1 - z 1))) ≠ 0 := by
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ne_of_gt (hc i)]
  simp only [step, WithLp.ofLp_toLp, div_eq_mul_inv]
  refine (hn.mul ((hasDerivAt_inv hne).comp_hasFDerivAt z hd)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro x
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [total, smul_eq_mul] <;> field_simp [(hc i).ne']
  ring

private def gap (z x : E) := |total (x - z)|

private theorem gap_bounds {z x : E} (hz : z = 0 ∨ z = !₂[1, 1]) (hx : x ∈ square) :
    dist x z ≤ gap z x ∧ gap z x ≤ 2 * dist x z := by
  rw [dist_eq_norm]
  change ‖x - z‖ ≤ |(x - z) 0 + (x - z) 1| ∧ |(x - z) 0 + (x - z) 1| ≤ _
  constructor
  · have hp : 0 ≤ (x - z) 0 * (x - z) 1 := by
      rcases hz with rfl | rfl
      · simpa using mul_nonneg (hx 0).1 (hx 1).1
      · simpa using mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx 0).2)
          (sub_nonpos.mpr (hx 1).2)
    rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    linarith
  · rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (by simpa using PiLp.norm_apply_le (x - z) 0)
      (by simpa using PiLp.norm_apply_le (x - z) 1))

private theorem nearby {z : E} (hz : z = 0 ∨ z = !₂[1, 1]) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ square, 0 < gap z x ∧ gap z x < δ := by
  obtain ⟨t, ht, h⟩ := exists_between (lt_min hδ zero_lt_one)
  obtain ⟨htδ, ht1⟩ := lt_min_iff.mp h
  rcases hz with rfl | rfl
  · refine ⟨!₂[t, 0], ?_, ?_⟩
    · intro i; fin_cases i <;> simp [ht.le, ht1.le]
    · simpa [gap, total, abs_of_pos ht] using And.intro ht htδ
  · refine ⟨!₂[1 - t, 1], ?_, ?_⟩
    · intro i; fin_cases i <;> simp [ht.le, ht1.le]
    · simpa [gap, total, abs_of_pos ht] using And.intro ht htδ

private theorem atCorner_of_deriv {T : E → E} {z : E} {a : Fin 2 → ℝ}
    (hT : MapsTo T square square) (hz : z = 0 ∨ z = !₂[1, 1]) (hfix : T z = z)
    (ha : ∀ i, 0 < a i) (hd : ∀ i, HasFDerivAt (fun x => T x i) (a i • total) z) :
    AtCorner T z a := by
  let r := a 0 + a 1
  have hr : 0 < r := add_pos (ha 0) (ha 1)
  have hs : HasFDerivAt (fun x => total (T x)) (r • total) z := by
    rw [show r = a 0 + a 1 from rfl, add_smul]
    exact (hd 0).add (hd 1)
  have estimate (η : ℝ) (hη : 0 < η) : ∃ ρ > 0, ∀ x ∈ square, dist x z < ρ →
      |gap z (T x) - r * gap z x| ≤ η * gap z x := by
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.mp (hs.isLittleO.def hη)
    refine ⟨ρ, hρ, fun x hx hdist => ?_⟩
    have he := h hdist
    simp only [hfix, ← map_sub, smul_apply, smul_eq_mul, Real.norm_eq_abs] at he
    rw [← dist_eq_norm x z] at he
    unfold gap
    rw [← abs_of_pos hr, ← abs_mul]
    exact (abs_abs_sub_abs_le _ _).trans
      (he.trans (mul_le_mul_of_nonneg_left (gap_bounds hz hx).1 hη.le))
  refine ⟨hfix, hd, spectrum_rows a, hr, ?_, ?_⟩
  · intro hlt ε hε
    change r < 1 at hlt
    obtain ⟨k, hrk, hk⟩ := exists_between hlt
    have hk₀ := (hr.trans hrk).le
    obtain ⟨ρ, hρ, hstep⟩ := estimate (k - r) (sub_pos.mpr hrk)
    refine ⟨min ε ρ / 2, by positivity, fun x hx hdist => ?_⟩
    have hinit : gap z x < min ε ρ := by linarith [(gap_bounds hz hx).2]
    have horbit (n : ℕ) := gap_bounds hz (hT.iterate n hx)
    have small (n : ℕ) : k ^ n * gap z x < min ε ρ :=
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hk₀ hk.le)).trans_lt hinit
    have bound (n : ℕ) : gap z (T^[n] x) ≤ k ^ n * gap z x := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hnear := ((horbit n).1.trans ih).trans_lt ((small n).trans_le (min_le_right _ _))
        have h := (abs_le.mp (hstep _ (hT.iterate n hx) hnear)).2
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact le_trans (by linarith) (mul_le_mul_of_nonneg_left ih hk₀)
    have hdist' (n : ℕ) := (horbit n).1.trans (bound n)
    refine ⟨fun n => (hdist' n).trans_lt ((small n).trans_le (min_le_left _ _)),
      tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hk₀ hk).mul_const (gap z x)
    rw [zero_mul] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => dist_nonneg) hdist'
  · intro hgt
    change 1 < r at hgt
    obtain ⟨k, hk, hkr⟩ := exists_between hgt
    obtain ⟨ρ, hρ, hstep⟩ := estimate (r - k) (sub_pos.mpr hkr)
    refine ⟨ρ / 2, by positivity, fun δ hδ => ?_⟩
    obtain ⟨x, hx, hpos, hnear⟩ := nearby hz hδ
    refine ⟨x, hx, (gap_bounds hz hx).1.trans_lt hnear, ?_⟩
    by_contra! hstay
    have grow (n : ℕ) : k ^ n * gap z x ≤ gap z (T^[n] x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h := (abs_le.mp (hstep _ (hT.iterate n hx) (by linarith [hstay n]))).1
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ k)).trans (by linarith)
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hk).atTop_mul_const hpos
      |>.eventually (eventually_gt_atTop ρ)).exists
    exact (hn.trans_le (grow n)).not_ge (by linarith [(gap_bounds hz (hT.iterate n hx)).2, hstay n])

/-- **Stability of the monomorphic states under differential viability selection in the two
sexes.** At a biallelic autosomal locus, let $p_f,p_m$ be the frequencies of the first allele
in female and male gametes. Independent union gives the two homozygote frequencies
$u=p_f p_m$ and $w=(1-p_f)(1-p_m)$ and heterozygote frequency
$v=p_f(1-p_m)+p_m(1-p_f)$. For each sex $i$ (female first), assume strictly positive
viabilities $w_{1i},w_{2i},w_{3i}$ for these genotypes in order $u,v,w$. With Mendelian
segregation the next frequency in sex $i$ is
$(2w_{1i}u+w_{2i}v)/(2(w_{1i}u+w_{2i}v+w_{3i}w))$.

This map preserves the unit square and fixes both $(0,0)$ and $(1,1)$. At either point,
put $a_i=w_{2i}/(2w_{ji})$ with $j=3$ at zero and $j=1$ at one. Jacobian row $i$ is
$(a_i,a_i)$, and the eigenvalues are zero and the positive dominant value $r=a_f+a_m$.
If $r<1$, for every $ε>0$ all orbits starting sufficiently near the point in the square stay
at Euclidean distance less than $ε$ and converge to it. If $r>1$, some $ε>0$ admits starting
points arbitrarily close in the square with an iterate at distance greater than $ε$.
No stability conclusion is made at equality. Positivity and these metric conventions are
explicit assumptions and conventions of this formulation.

The Jacobian at $(1, 1)$, the zero eigenvalue at both corners, and the stability conclusions
under these Euclidean conventions are derived here and proved in `monomorphic_stability`.

Source: [J. F. Kidwell, M. T. Clegg, F. M. Stewart and T. Prout, *Regions of stable equilibria
for models of differential selection in the two sexes under random mating* (pp. 172–173,
(1a)–(1b), pp. 177–178, (4a)–(4b))][kidwell1977regions]. -/
theorem monomorphic_stability (w₁ w₂ w₃ : Fin 2 → ℝ)
    (h₁ : ∀ i, 0 < w₁ i) (h₂ : ∀ i, 0 < w₂ i) (h₃ : ∀ i, 0 < w₃ i) :
    (∀ pf pm : PMF Bool,
      let G := pf.bind fun b => pm.map (Prod.mk b)
      let f := (pf true).toReal
      let m := (pm true).toReal
      (G (true, true)).toReal = f * m ∧
      (G (true, false)).toReal + (G (false, true)).toReal = f * (1 - m) + m * (1 - f) ∧
      (G (false, false)).toReal = (1 - f) * (1 - m)) ∧
    MapsTo (step w₁ w₂ w₃) square square ∧
    AtCorner (step w₁ w₂ w₃) 0 (fun i => w₂ i / (2 * w₃ i)) ∧
    AtCorner (step w₁ w₂ w₃) !₂[1, 1] (fun i => w₂ i / (2 * w₁ i)) := by
  have hT := step_mem h₁ h₂ h₃
  refine ⟨?_, hT, ?_, ?_⟩
  · intro pf pm
    have comp (p : PMF Bool) : (p false).toReal = 1 - (p true).toReal := by
      have hp := p.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at hp
      rw [eq_sub_iff_add_eq, add_comm,
        ← ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), hp, ENNReal.toReal_one]
    simp only [bind_map_prodMk_apply, ENNReal.toReal_mul, comp, mul_comm (1 - (pf true).toReal),
      and_self]
  · refine atCorner_of_deriv hT (.inl rfl) ?_
      (fun i => div_pos (h₂ i) (mul_pos two_pos (h₃ i))) (step_deriv h₃ (.inl ⟨rfl, rfl⟩))
    ext i
    simp [step]
  · refine atCorner_of_deriv hT (.inr rfl) ?_
      (fun i => div_pos (h₂ i) (mul_pos two_pos (h₁ i))) (step_deriv h₁ (.inr ⟨rfl, rfl⟩))
    ext i
    fin_cases i <;> simp [step, (h₁ _).ne']

end

end MathlibExt.Biology.PopulationGenetics.Classical.TwoSexViability
