/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.GaussianB.SecondMoment
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A variance inequality for quadratic functions under Gaussian weights on symmetric convex sets

Let `K` be a compact, convex, origin-symmetric set, `q` a continuous convex function satisfying
the parallelogram law (a positive semidefinite quadratic form), and `Q`, `R` continuous functions.
Write `ρ = exp (-q)`, `Z = ∫_K ρ`. Assume that for every `u` there is a vector `z` with
`q (w + t • z) = q w + 2 t (Q ((u + w) / 2) - Q ((u - w) / 2)) + t² R u` for all `w` and `t`, and
that `R` satisfies the parallelogram law. Then
(`MathlibExt.ConvexGeometry.variance_le_of_parallelogram`)

`Z ∫_K Q² ρ - (∫_K Q ρ)² ≤ Z ∫_K R ρ`.

For a diagonal quadratic form `q = Σ aᵢ xᵢ²` and `Q = Σ aᵢ hᵢ xᵢ²`, `R = Σ aᵢ hᵢ² xᵢ²`, this is
the second-order condition behind the Gaussian (B) theorem. The proof doubles the variables:
`2 (Z ∫ Q² ρ - (∫ Q ρ)²) = ∫∫_{K×K} (Q x - Q y)² ρ ρ`,
substitutes `u = x + y`, `w = x - y`, and bounds the inner integral in `w`, which is the second
moment of a linear function under a log-concave even weight on the symmetric convex set
`{w | (u + w) / 2 ∈ K, (u - w) / 2 ∈ K}`, by
`MathlibExt.ConvexGeometry.setIntegral_sq_mul_exp_neg_le`.

## References

* D. Cordero-Erausquin, M. Fradelizi, B. Maurey, *The (B) conjecture for the Gaussian measure of
  dilates of symmetric convex sets and related problems*, J. Funct. Anal. 214 (2004), 410–427
  (not read; unverified).
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

section Parallelogram

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {q : F → ℝ}
  (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
include hq

omit [Module ℝ F] in
/-- A function satisfying the parallelogram law vanishes at `0`. -/
private theorem map_zero_of_parallelogram : q 0 = 0 := by
  have := hq 0 0
  rw [add_zero, sub_zero] at this
  linarith

omit [Module ℝ F] in
/-- A function satisfying the parallelogram law is even. -/
private theorem map_neg_of_parallelogram (x : F) : q (-x) = q x := by
  have := hq 0 x
  rw [zero_add, zero_sub, map_zero_of_parallelogram hq] at this
  linarith

/-- A function satisfying the parallelogram law is `2`-homogeneous at `1 / 2`. -/
private theorem map_half_smul_of_parallelogram (x : F) : q ((1 / 2 : ℝ) • x) = q x / 4 := by
  have := hq ((1 / 2 : ℝ) • x) ((1 / 2 : ℝ) • x)
  rw [sub_self, map_zero_of_parallelogram hq, ← add_smul,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul] at this
  linarith

/-- For a function satisfying the parallelogram law,
`q ((u + w) / 2) + q ((u - w) / 2) = (q u + q w) / 2`. -/
private theorem half_add_half_sub_of_parallelogram (u w : F) :
    q ((1 / 2 : ℝ) • (u + w)) + q ((1 / 2 : ℝ) • (u - w)) = (q u + q w) / 2 := by
  rw [smul_add, smul_sub, hq, map_half_smul_of_parallelogram hq,
    map_half_smul_of_parallelogram hq]
  ring

end Parallelogram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a compact convex set `K` and a vector `u`, the set
`{w | (u + w) / 2 ∈ K ∧ (u - w) / 2 ∈ K}` is convex, compact and origin-symmetric. -/
private theorem fiber_props {K : Set E} (hconv : Convex ℝ K) (hcomp : IsCompact K) (u : E) :
    Convex ℝ {w : E | (1 / 2 : ℝ) • (u + w) ∈ K ∧ (1 / 2 : ℝ) • (u - w) ∈ K} ∧
      IsCompact {w : E | (1 / 2 : ℝ) • (u + w) ∈ K ∧ (1 / 2 : ℝ) • (u - w) ∈ K} ∧
      ∀ w ∈ {w : E | (1 / 2 : ℝ) • (u + w) ∈ K ∧ (1 / 2 : ℝ) • (u - w) ∈ K},
        -w ∈ {w : E | (1 / 2 : ℝ) • (u + w) ∈ K ∧ (1 / 2 : ℝ) • (u - w) ∈ K} := by
  refine ⟨?_, ?_, ?_⟩
  · intro w₁ h₁ w₂ h₂ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    constructor
    · have := hconv h₁.1 h₂.1 ha hb hab
      convert this using 1
      module
    · have := hconv h₁.2 h₂.2 ha hb hab
      convert this using 1
      module
  · have hclosed : IsClosed {w : E | (1 / 2 : ℝ) • (u + w) ∈ K ∧ (1 / 2 : ℝ) • (u - w) ∈ K} :=
      (hcomp.isClosed.preimage (by fun_prop : Continuous fun w : E => (1 / 2 : ℝ) • (u + w))).inter
        (hcomp.isClosed.preimage (by fun_prop : Continuous fun w : E => (1 / 2 : ℝ) • (u - w)))
    refine (hcomp.image (by fun_prop : Continuous fun k : E => (2 : ℝ) • k - u)).of_isClosed_subset
      hclosed fun w hw => ⟨(1 / 2 : ℝ) • (u + w), hw.1, ?_⟩
    simp only
    module
  · intro w hw
    refine ⟨?_, ?_⟩
    · simpa [sub_eq_add_neg] using hw.2
    · simpa using hw.1

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Integrals over symmetric sets.** Let $E$ be a finite-dimensional real inner product space with
its standard Lebesgue measure (the unit cube of every orthonormal basis has volume $1$), and let $K
\subseteq E$ be a measurable set that is symmetric about the origin ($-x \in K$ whenever $x \in K$).
Then for every function $f : E \to \mathbb{R}$, $\int_K f(-y) \, dy = \int_K f(y) \, dy$. Here an
integral of a function that is not integrable is $0$; the two sides are integrable or not together.
-/
theorem setIntegral_comp_neg_of_symm {K : Set E} (hKm : MeasurableSet K)
    (hsymm : ∀ x ∈ K, -x ∈ K) (f : E → ℝ) :
    ∫ y in K, f (-y) = ∫ y in K, f y := by
  rw [← integral_indicator hKm, ← integral_indicator hKm]
  have h : K.indicator (fun y => f (-y)) = fun y => K.indicator f (-y) := by
    ext y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, indicator_of_mem (hsymm y hy)]
    · have hny : -y ∉ K := fun h => hy (by simpa using hsymm _ h)
      rw [indicator_of_notMem hy, indicator_of_notMem hny]
  rw [h]
  exact integral_neg_eq_self (K.indicator f) volume

/-- **Variance inequality for quadratic weights on symmetric convex sets.** Let $E$ be a
finite-dimensional real inner product space with its standard Lebesgue measure (the unit cube of
every orthonormal basis has volume $1$), and let $K \subseteq E$ be compact, convex and symmetric
about the origin ($-x \in K$ whenever $x \in K$). Let $q : E \to \mathbb{R}$ be continuous and
convex and satisfy the parallelogram law $q(x + y) + q(x - y) = 2 q(x) + 2 q(y)$ for all $x, y$ (so
$q$ is a positive semidefinite quadratic form). Let $Q, R : E \to \mathbb{R}$ be continuous, with
$R$ satisfying the parallelogram law. Assume that for every $u \in E$ there is $z \in E$ with $q(w +
t z) = q(w) + 2 t \bigl( Q(\tfrac{u + w}{2}) - Q(\tfrac{u - w}{2}) \bigr) + t^2 R(u)$ for all $w \in
E$ and $t \in \mathbb{R}$. Then, with $Z = \int_K e^{-q}$, $Z \int_K Q^2 e^{-q} - \bigl( \int_K Q
e^{-q} \bigr)^2 \le Z \int_K R e^{-q}$. This is the second-order inequality behind the Gaussian (B)
theorem. -/
theorem variance_le_of_parallelogram {K : Set E} (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (hsymm : ∀ x ∈ K, -x ∈ K) {q Q R : E → ℝ} (hq : ConvexOn ℝ univ q) (hqc : Continuous q)
    (hqpar : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (hQc : Continuous Q)
    (hRc : Continuous R) (hRpar : ∀ x y, R (x + y) + R (x - y) = 2 * R x + 2 * R y)
    (hz : ∀ u : E, ∃ z : E, ∀ (w : E) (t : ℝ),
      q (w + t • z) = q w + 2 * t * (Q ((1 / 2 : ℝ) • (u + w)) - Q ((1 / 2 : ℝ) • (u - w))) +
        t ^ 2 * R u) :
    (∫ x in K, exp (-q x)) * (∫ x in K, Q x ^ 2 * exp (-q x)) -
        (∫ x in K, Q x * exp (-q x)) ^ 2 ≤
      (∫ x in K, exp (-q x)) * ∫ x in K, R x * exp (-q x) := by
  have hKm : MeasurableSet K := hcomp.measurableSet
  have hKK : IsCompact (K ×ˢ K) := hcomp.prod hcomp
  have hKKm : MeasurableSet (K ×ˢ K) := hKm.prod hKm
  have heven : ∀ x, q (-x) = q x := map_neg_of_parallelogram hqpar
  set ν : Measure (E × E) := (volume : Measure E).prod volume with hν
  set Z := ∫ x in K, exp (-q x) with hZ
  set A1 := ∫ x in K, Q x * exp (-q x) with hA1
  set A2 := ∫ x in K, Q x ^ 2 * exp (-q x) with hA2
  set B := ∫ x in K, R x * exp (-q x) with hB
  have hI2 : ∀ f : E × E → ℝ, Continuous f → IntegrableOn f (K ×ˢ K) ν :=
    fun f hf => hf.continuousOn.integrableOn_compact hKK
  -- Step 1: the doubled variance.
  set F : E × E → ℝ := fun p => (Q p.1 - Q p.2) ^ 2 * (exp (-q p.1) * exp (-q p.2)) with hF
  have hFc : Continuous F := by simp only [hF]; fun_prop
  have hD1 : ∫ p in K ×ˢ K, F p ∂ν = 2 * (Z * A2 - A1 ^ 2) := by
    have i1 : IntegrableOn (fun p : E × E => Q p.1 ^ 2 * exp (-q p.1) * exp (-q p.2))
        (K ×ˢ K) ν := hI2 _ (by fun_prop)
    have i2 : IntegrableOn (fun p : E × E => exp (-q p.1) * (Q p.2 ^ 2 * exp (-q p.2)))
        (K ×ˢ K) ν := hI2 _ (by fun_prop)
    have i12 : IntegrableOn (fun p : E × E => Q p.1 ^ 2 * exp (-q p.1) * exp (-q p.2) +
        exp (-q p.1) * (Q p.2 ^ 2 * exp (-q p.2))) (K ×ˢ K) ν := hI2 _ (by fun_prop)
    have i3 : IntegrableOn (fun p : E × E => Q p.1 * exp (-q p.1) * (Q p.2 * exp (-q p.2)))
        (K ×ˢ K) ν := hI2 _ (by fun_prop)
    have p1 : ∫ p in K ×ˢ K, Q p.1 ^ 2 * exp (-q p.1) * exp (-q p.2) ∂ν = A2 * Z :=
      setIntegral_prod_mul (fun x => Q x ^ 2 * exp (-q x)) (fun y => exp (-q y)) K K
    have p2 : ∫ p in K ×ˢ K, exp (-q p.1) * (Q p.2 ^ 2 * exp (-q p.2)) ∂ν = Z * A2 :=
      setIntegral_prod_mul (fun x => exp (-q x)) (fun y => Q y ^ 2 * exp (-q y)) K K
    have p3 : ∫ p in K ×ˢ K, Q p.1 * exp (-q p.1) * (Q p.2 * exp (-q p.2)) ∂ν = A1 * A1 :=
      setIntegral_prod_mul (fun x => Q x * exp (-q x)) (fun y => Q y * exp (-q y)) K K
    calc ∫ p in K ×ˢ K, F p ∂ν
        = ∫ p in K ×ˢ K, ((Q p.1 ^ 2 * exp (-q p.1) * exp (-q p.2) +
            exp (-q p.1) * (Q p.2 ^ 2 * exp (-q p.2))) -
            2 * (Q p.1 * exp (-q p.1) * (Q p.2 * exp (-q p.2)))) ∂ν := by
          congr 1; ext p; simp only [hF]; ring
      _ = 2 * (Z * A2 - A1 ^ 2) := by
          rw [integral_sub i12 (i3.const_mul 2), integral_add i1 i2, integral_const_mul,
            p1, p2, p3]
          ring
  -- Step 2: the bound, computed.
  set G : E × E → ℝ := fun p => R (p.1 + p.2) * (exp (-q p.1) * exp (-q p.2)) with hG
  have hGc : Continuous G := by simp only [hG]; fun_prop
  have hD2 : ∫ p in K ×ˢ K, G p ∂ν = 2 * Z * B := by
    set G' : E × E → ℝ := fun p => R (p.1 - p.2) * (exp (-q p.1) * exp (-q p.2)) with hG'
    have hG'c : Continuous G' := by simp only [hG']; fun_prop
    have hswap : ∫ p in K ×ˢ K, G' p ∂ν = ∫ p in K ×ˢ K, G p ∂ν := by
      rw [setIntegral_prod _ (hI2 G' hG'c), setIntegral_prod _ (hI2 G hGc)]
      refine setIntegral_congr_fun hKm fun x _ => ?_
      have := setIntegral_comp_neg_of_symm hKm hsymm
        (fun y => R (x + y) * (exp (-q x) * exp (-q y)))
      simp only [heven] at this
      simp only [hG, hG']
      rw [← this]
      simp only [sub_eq_add_neg]
    have i1 : IntegrableOn (fun p : E × E => R p.1 * exp (-q p.1) * exp (-q p.2))
        (K ×ˢ K) ν := hI2 _ (by fun_prop)
    have i2 : IntegrableOn (fun p : E × E => exp (-q p.1) * (R p.2 * exp (-q p.2)))
        (K ×ˢ K) ν := hI2 _ (by fun_prop)
    have p1 : ∫ p in K ×ˢ K, R p.1 * exp (-q p.1) * exp (-q p.2) ∂ν = B * Z :=
      setIntegral_prod_mul (fun x => R x * exp (-q x)) (fun y => exp (-q y)) K K
    have p2 : ∫ p in K ×ˢ K, exp (-q p.1) * (R p.2 * exp (-q p.2)) ∂ν = Z * B :=
      setIntegral_prod_mul (fun x => exp (-q x)) (fun y => R y * exp (-q y)) K K
    have hsum : ∫ p in K ×ˢ K, G p ∂ν + ∫ p in K ×ˢ K, G' p ∂ν = 4 * Z * B := by
      rw [← integral_add (hI2 G hGc) (hI2 G' hG'c)]
      calc ∫ p in K ×ˢ K, (G p + G' p) ∂ν
          = ∫ p in K ×ˢ K, (2 * (R p.1 * exp (-q p.1) * exp (-q p.2)) +
              2 * (exp (-q p.1) * (R p.2 * exp (-q p.2)))) ∂ν := by
            congr 1; ext p
            simp only [hG, hG']
            have := hRpar p.1 p.2
            linear_combination (exp (-q p.1) * exp (-q p.2)) * this
        _ = 4 * Z * B := by
            rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
              integral_const_mul, p1, p2]
            ring
    linarith
  -- Step 3: the doubled variance is at most the bound.
  have hD3 : ∫ p in K ×ˢ K, F p ∂ν ≤ ∫ p in K ×ˢ K, G p ∂ν := by
    rw [← integral_indicator hKKm, ← integral_indicator hKKm]
    set ΦF : E × E → ℝ := (K ×ˢ K).indicator F with hΦF
    set ΦG : E × E → ℝ := (K ×ˢ K).indicator G with hΦG
    have hΦFi : Integrable ΦF ν := (integrable_indicator_iff hKKm).2 (hI2 F hFc)
    have hΦGi : Integrable ΦG ν := (integrable_indicator_iff hKKm).2 (hI2 G hGc)
    let L : (E × E) →ₗ[ℝ] (E × E) :=
      (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E).prod (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E)
    let S : (E × E) →ₗ[ℝ] (E × E) := (1 / 2 : ℝ) • L
    have hS : ∀ u w : E, S (u, w) = ((1 / 2 : ℝ) • (u + w), (1 / 2 : ℝ) • (u - w)) :=
      fun u w => rfl
    have hSL : S ∘ₗ L = LinearMap.id := by
      refine LinearMap.ext fun p => ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply, show L p = (p.1 + p.2, p.1 - p.2) from rfl,
        hS]
      refine Prod.ext ?_ ?_
      · change (1 / 2 : ℝ) • (p.1 + p.2 + (p.1 - p.2)) = p.1
        module
      · change (1 / 2 : ℝ) • (p.1 + p.2 - (p.1 - p.2)) = p.2
        module
    have hdet : LinearMap.det S ≠ 0 := by
      intro h
      have := congrArg LinearMap.det hSL
      rw [LinearMap.det_comp, h, zero_mul, LinearMap.det_id] at this
      exact zero_ne_one this
    have hSm : AEMeasurable S ν := S.continuous_of_finiteDimensional.measurable.aemeasurable
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar ν hdet
    set c : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det S)⁻¹| with hc
    have hc0 : 0 < c.toReal :=
      ENNReal.toReal_pos (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hdet))).ne'
        ENNReal.ofReal_ne_top
    have hcomp_eq : ∀ Φ : E × E → ℝ, Integrable Φ ν →
        Integrable (Φ ∘ S) ν ∧ ∫ p, Φ (S p) ∂ν = c.toReal * ∫ p, Φ p ∂ν := by
      intro Φ hΦ
      have hΦc : Integrable Φ (c • ν) := hΦ.smul_measure ENNReal.ofReal_ne_top
      have hΦm : AEStronglyMeasurable Φ (Measure.map S ν) := by
        rw [hmap]; exact hΦc.aestronglyMeasurable
      refine ⟨(integrable_map_measure hΦm hSm).1 (by rw [hmap]; exact hΦc), ?_⟩
      rw [← integral_map hSm hΦm, hmap, integral_smul_measure, smul_eq_mul]
    obtain ⟨hFS, eFS⟩ := hcomp_eq ΦF hΦFi
    obtain ⟨hGS, eGS⟩ := hcomp_eq ΦG hΦGi
    suffices h : ∫ p, ΦF (S p) ∂ν ≤ ∫ p, ΦG (S p) ∂ν by
      rw [eFS, eGS] at h
      exact le_of_mul_le_mul_left h hc0
    have eF2 : ∫ p, ΦF (S p) ∂ν = ∫ u, ∫ w, ΦF (S (u, w)) := integral_prod _ hFS
    have eG2 : ∫ p, ΦG (S p) ∂ν = ∫ u, ∫ w, ΦG (S (u, w)) := integral_prod _ hGS
    rw [eF2, eG2]
    refine integral_mono hFS.integral_prod_left hGS.integral_prod_left fun u => ?_
    dsimp only
    obtain ⟨hSuconv, hSucomp, hSusymm⟩ := fiber_props hconv hcomp u
    set Su := {w : E | (1 / 2 : ℝ) • (u + w) ∈ K ∧ (1 / 2 : ℝ) • (u - w) ∈ K} with hSu
    have hSum : MeasurableSet Su := hSucomp.measurableSet
    have hexp : ∀ w, exp (-q ((1 / 2 : ℝ) • (u + w))) * exp (-q ((1 / 2 : ℝ) • (u - w))) =
        exp (-(q u / 2)) * exp (-(q w / 2)) := by
      intro w
      rw [← exp_add, ← exp_add]
      congr 1
      linarith [half_add_half_sub_of_parallelogram hqpar u w]
    have eF : ∀ w, ΦF (S (u, w)) = Su.indicator (fun w => exp (-(q u / 2)) *
        ((Q ((1 / 2 : ℝ) • (u + w)) - Q ((1 / 2 : ℝ) • (u - w))) ^ 2 * exp (-(q w / 2)))) w := by
      intro w
      rw [hS, hΦF]
      by_cases hw : w ∈ Su
      · rw [indicator_of_mem hw, indicator_of_mem (Set.mk_mem_prod hw.1 hw.2)]
        simp only [hF]
        rw [hexp]
        ring
      · rw [indicator_of_notMem hw, indicator_of_notMem
          (show ((1 / 2 : ℝ) • (u + w), (1 / 2 : ℝ) • (u - w)) ∉ K ×ˢ K from fun h => hw h)]
    have eG : ∀ w, ΦG (S (u, w)) = Su.indicator (fun w => exp (-(q u / 2)) *
        (R u * exp (-(q w / 2)))) w := by
      intro w
      rw [hS, hΦG]
      by_cases hw : w ∈ Su
      · rw [indicator_of_mem hw, indicator_of_mem (Set.mk_mem_prod hw.1 hw.2)]
        simp only [hG]
        rw [hexp, show (1 / 2 : ℝ) • (u + w) + (1 / 2 : ℝ) • (u - w) = u by module]
        ring
      · rw [indicator_of_notMem hw, indicator_of_notMem
          (show ((1 / 2 : ℝ) • (u + w), (1 / 2 : ℝ) • (u - w)) ∉ K ×ˢ K from fun h => hw h)]
    simp only [eF, eG]
    rw [integral_indicator hSum, integral_indicator hSum, integral_const_mul, integral_const_mul,
      integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    obtain ⟨z, hzu⟩ := hz u
    have hq2 : ConvexOn ℝ univ (fun w : E => q w / 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have := hq.2 (mem_univ x) (mem_univ y) ha hb hab
      simp only [smul_eq_mul] at this ⊢
      linarith
    have hL : ∫ w in Su, (Q ((1 / 2 : ℝ) • (u + w)) - Q ((1 / 2 : ℝ) • (u - w))) ^ 2 *
          exp (-(q w / 2)) ≤ 2 * (R u / 2) * ∫ w in Su, exp (-(q w / 2)) :=
      setIntegral_sq_mul_exp_neg_le (q := fun w => q w / 2)
        (ℓ := fun w => Q ((1 / 2 : ℝ) • (u + w)) - Q ((1 / 2 : ℝ) • (u - w))) hSuconv hSucomp
        hSusymm hq2 (by fun_prop) (fun x => by simp only [heven]) (by fun_prop)
        (z := z) (σ := R u / 2) (fun w t => by rw [hzu]; ring)
    linarith
  linarith

end MathlibExt.ConvexGeometry
