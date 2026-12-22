/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing
public import MathlibExt.Probability.Distributions.StdGaussianHyperplane
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# SimHash: random-hyperplane hashing for angles

Draw `r` from the standard Gaussian measure on a finite-dimensional real inner product space
`E` and hash `u ∈ E` to the bit `decide (0 ≤ ⟪u, r⟫)`. Two nonzero vectors get the same bit
with probability `1 - θ(u, v) / π`, where `θ(u, v)` is their unoriented angle. Hence the hash
is locality-sensitive for the angle on nonzero vectors and for cosine similarity on unit
vectors. The same holds in `ℝⁿ` with independent standard normal seed coordinates. The
collision law follows from `stdGaussian_sign_ne`, the probability that a random hyperplane
separates two unit vectors.

## References

* [M. S. Charikar, *Similarity Estimation Techniques from Rounding Algorithms*
  (§3)][charikar2002similarity]
-/

public section

namespace Cslib.Algorithms.Lean.LocalitySensitiveHashing

open Real MeasureTheory ProbabilityTheory InnerProductGeometry
open MathlibExt.Probability.Distributions.StdGaussianHyperplane
  (stdGaussian_sign_ne measurableSet_sign_ne)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem nonneg_inner_smul_left_iff {u r : E} {c : ℝ} (hc : 0 < c) :
    (0 ≤ inner ℝ (c • u) r) ↔ 0 ≤ inner ℝ u r := by
  rw [real_inner_smul_left]
  exact mul_nonneg_iff_of_pos_left hc

private theorem norm_inv_norm_smul {u : E} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]

private theorem simHash_collision_eq_compl (u v : E) :
    {r : E | decide (0 ≤ inner ℝ u r) = decide (0 ≤ inner ℝ v r)} =
      {r | (0 ≤ inner ℝ u r) ≠ (0 ≤ inner ℝ v r)}ᶜ := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, ne_eq, not_not, decide_eq_decide, eq_iff_iff]

variable [MeasurableSpace E] [BorelSpace E]

private theorem measurableSet_simHash_collision (u v : E) :
    MeasurableSet {r : E | decide (0 ≤ inner ℝ u r) = decide (0 ≤ inner ℝ v r)} := by
  rw [simHash_collision_eq_compl]
  exact (measurableSet_sign_ne (by fun_prop) (by fun_prop)).compl

variable [FiniteDimensional ℝ E]

/- The collision law for nonzero vectors: normalize both vectors, which changes neither the
signs nor the angle, and take the complement of the separation event. -/
private theorem simHash_collision {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    (stdGaussian E).real {r | decide (0 ≤ inner ℝ u r) = decide (0 ≤ inner ℝ v r)} =
      1 - angle u v / π := by
  have hcu : 0 < ‖u‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hu)
  have hcv : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
  have hset : {r : E | decide (0 ≤ inner ℝ u r) = decide (0 ≤ inner ℝ v r)} =
      {r | decide (0 ≤ inner ℝ (‖u‖⁻¹ • u) r) = decide (0 ≤ inner ℝ (‖v‖⁻¹ • v) r)} := by
    ext r
    simp only [Set.mem_ofPred_eq, nonneg_inner_smul_left_iff hcu, nonneg_inner_smul_left_iff hcv]
  have hangle : angle u v = arccos (inner ℝ (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)) := by
    rw [← angle_smul_left_of_pos u v hcu, ← angle_smul_right_of_pos _ v hcv, angle,
      norm_inv_norm_smul hu, norm_inv_norm_smul hv, mul_one, div_one]
  rw [hset, simHash_collision_eq_compl,
    measureReal_compl (measurableSet_sign_ne (by fun_prop) (by fun_prop)), probReal_univ,
    measureReal_def, stdGaussian_sign_ne (norm_inv_norm_smul hu) (norm_inv_norm_smul hv),
    ENNReal.toReal_ofReal (div_nonneg (arccos_nonneg _) pi_pos.le), hangle]

private theorem simHash_isLocalitySensitive_angle {θ₁ θ₂ : ℝ} (h : θ₁ < θ₂) :
    IsLocalitySensitive (X := {u : E // u ≠ 0}) (fun u v => angle (u : E) v) (stdGaussian E)
      (fun r u => decide (0 ≤ inner ℝ (u : E) r)) θ₁ θ₂ (1 - θ₁ / π) (1 - θ₂ / π) := by
  refine (isLocalitySensitive_iff ..).2
    ⟨h, fun u v => measurableSet_simHash_collision (u : E) v, ?_, ?_⟩ <;>
  · intro u v hd
    rw [← measureReal_def, simHash_collision u.2 v.2]
    have := pi_pos
    gcongr

private theorem simHash_isLocalitySensitive_cos {s₁ s₂ : ℝ} (h : s₂ < s₁) :
    IsLocalitySensitive (X := {u : E // ‖u‖ = 1}) (fun u v => 1 - inner ℝ (u : E) v)
      (stdGaussian E) (fun r u => decide (0 ≤ inner ℝ (u : E) r)) (1 - s₁) (1 - s₂)
      (1 - arccos s₁ / π) (1 - arccos s₂ / π) := by
  have hne (u : {u : E // ‖u‖ = 1}) : (u : E) ≠ 0 := by
    rw [← norm_ne_zero_iff, u.2]
    exact one_ne_zero
  have hangle (u v : {u : E // ‖u‖ = 1}) : angle (u : E) v = arccos (inner ℝ (u : E) v) := by
    rw [angle, u.2, v.2, mul_one, div_one]
  refine (isLocalitySensitive_iff ..).2
    ⟨by linarith, fun u v => measurableSet_simHash_collision (u : E) v, ?_, ?_⟩
  · intro u v hd
    rw [← measureReal_def, simHash_collision (hne u) (hne v), hangle]
    have := pi_pos
    gcongr
    linarith
  · intro u v hd
    rw [← measureReal_def, simHash_collision (hne u) (hne v), hangle]
    have := pi_pos
    gcongr
    linarith

/- Locality sensitivity passes from a seed law `ν` to any law `μ` whose image under a
measurable map `g` is `ν`, when the hash first applies `g`. -/
private theorem IsLocalitySensitive.of_map_eq {Ω Ω' X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Finite Y] {d : X → X → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {g : Ω → Ω'} (hg : Measurable g)
    (hμ : μ.map g = ν) {h : Ω' → X → Y} {d₁ d₂ p₁ p₂ : ℝ}
    (H : IsLocalitySensitive d ν h d₁ d₂ p₁ p₂) :
    IsLocalitySensitive d μ (fun ω => h (g ω)) d₁ d₂ p₁ p₂ := by
  obtain ⟨h₁₂, hs, h₁, h₂⟩ := (isLocalitySensitive_iff ..).1 H
  have he (x y : X) : μ {ω | h (g ω) x = h (g ω) y} = ν {ω' | h ω' x = h ω' y} := by
    rw [← hμ, Measure.map_apply hg (hs x y)]
    rfl
  exact (isLocalitySensitive_iff ..).2 ⟨h₁₂, fun x y => hg (hs x y),
    fun x y hd => he x y ▸ h₁ x y hd, fun x y hd => he x y ▸ h₂ x y hd⟩

private theorem sum_mul_eq_inner {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (r : Fin n → ℝ) :
    ∑ i, u i * r i = inner ℝ u (WithLp.toLp 2 r) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Charikar's SimHash collision law.** Let `E` be a finite-dimensional real inner product
space and draw `r` from the standard Gaussian measure on `E`. SimHash maps `u ∈ E` to the bit
`decide (0 ≤ ⟪u, r⟫)`. For nonzero `u`, `v` with unoriented angle
`θ(u, v) = arccos (⟪u, v⟫ / (‖u‖ ‖v‖)) ∈ [0, π]`, the two bits agree with probability
`1 - θ(u, v) / π`. Hence, whenever `θ₁ < θ₂`, SimHash is
`(θ₁, θ₂, 1 - θ₁ / π, 1 - θ₂ / π)`-sensitive for the angle on nonzero vectors. Whenever
`s₂ < s₁`, it is `(1 - arccos s₁ / π, 1 - arccos s₂ / π)`-sensitive for cosine similarity on
unit vectors: near pairs have similarity `⟪u, v⟫` at least `s₁` and far pairs at most `s₂`,
written as the distance `1 - ⟪u, v⟫` with cutoffs `1 - s₁` and `1 - s₂`. The same three
statements hold in `EuclideanSpace ℝ (Fin n)` when the coordinates `r i` are independent
standard normal and the bit of `u` is `decide (0 ≤ ∑ i, u i * r i)`. Charikar states the
collision law in `ℝ^d` with independent standard normal seed coordinates; the form for a
general inner product space and the two sensitivity statements are derived here.

Source: [M. S. Charikar, *Similarity Estimation Techniques from Rounding Algorithms*
(§3)][charikar2002similarity]. -/
theorem simHash_collision_isLocalitySensitive :
    (∀ u v : E, u ≠ 0 → v ≠ 0 →
      (stdGaussian E).real {r | decide (0 ≤ inner ℝ u r) = decide (0 ≤ inner ℝ v r)} =
        1 - angle u v / π) ∧
    (∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ →
      IsLocalitySensitive (X := {u : E // u ≠ 0}) (fun u v => angle (u : E) v) (stdGaussian E)
        (fun r u => decide (0 ≤ inner ℝ (u : E) r)) θ₁ θ₂ (1 - θ₁ / π) (1 - θ₂ / π)) ∧
    (∀ s₁ s₂ : ℝ, s₂ < s₁ →
      IsLocalitySensitive (X := {u : E // ‖u‖ = 1}) (fun u v => 1 - inner ℝ (u : E) v)
        (stdGaussian E) (fun r u => decide (0 ≤ inner ℝ (u : E) r)) (1 - s₁) (1 - s₂)
        (1 - arccos s₁ / π) (1 - arccos s₂ / π)) ∧
    ∀ n : ℕ,
      (∀ u v : EuclideanSpace ℝ (Fin n), u ≠ 0 → v ≠ 0 →
        (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
            {r | decide (0 ≤ ∑ i, u i * r i) = decide (0 ≤ ∑ i, v i * r i)} =
          1 - angle u v / π) ∧
      (∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ →
        IsLocalitySensitive (X := {u : EuclideanSpace ℝ (Fin n) // u ≠ 0})
          (fun u v => angle (u : EuclideanSpace ℝ (Fin n)) v)
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)
          (fun r u => decide (0 ≤ ∑ i, (u : EuclideanSpace ℝ (Fin n)) i * r i))
          θ₁ θ₂ (1 - θ₁ / π) (1 - θ₂ / π)) ∧
      (∀ s₁ s₂ : ℝ, s₂ < s₁ →
        IsLocalitySensitive (X := {u : EuclideanSpace ℝ (Fin n) // ‖u‖ = 1})
          (fun u v => 1 - inner ℝ (u : EuclideanSpace ℝ (Fin n)) v)
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)
          (fun r u => decide (0 ≤ ∑ i, (u : EuclideanSpace ℝ (Fin n)) i * r i))
          (1 - s₁) (1 - s₂) (1 - arccos s₁ / π) (1 - arccos s₂ / π)) := by
  refine ⟨fun u v hu hv => simHash_collision hu hv,
    fun θ₁ θ₂ h => simHash_isLocalitySensitive_angle h,
    fun s₁ s₂ h => simHash_isLocalitySensitive_cos h, fun n => ?_⟩
  have hg : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
    fun_prop
  have hμ := map_pi_eq_stdGaussian (ι := Fin n)
  simp_rw [sum_mul_eq_inner]
  refine ⟨fun u v hu hv => ?_, fun θ₁ θ₂ h =>
    (simHash_isLocalitySensitive_angle h).of_map_eq hg hμ,
    fun s₁ s₂ h => (simHash_isLocalitySensitive_cos h).of_map_eq hg hμ⟩
  rw [← simHash_collision hu hv, ← hμ,
    map_measureReal_apply hg (measurableSet_simHash_collision u v)]
  rfl

end Cslib.Algorithms.Lean.LocalitySensitiveHashing
