/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusVecMulVec
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Latency and first-stage superinfection

The resident system has two infected stages and waning immunity. We treat the algebraic
parts of the model: the endemic equilibrium and the next-generation number of the mutant
block. Invasion here means a growing linear mode, not nonlinear persistence. The resident's
local stability and the classification of evolutionary outcomes are separate questions.

## References

* C. M. Saad-Roy et al., *Superinfection and the evolution of an initial asymptomatic stage*,
  Royal Society Open Science 8 (2021), 202212, equations (2.1)–(2.3) (not read; unverified).
-/

public section

noncomputable section

open Matrix Filter
open scoped NNReal
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

namespace Biology.Epidemiology.LatencySuperinfection

/-- **Parameters of the two-stage latency model.** The nonnegative constants are the birth
and death rate $δ$, immunity loss $μ$, second-stage transmission $α₂$ and recovery $ν₂$,
and the two scale, exponent and offset triples $(b₁,b₂,α_∞)$ and $(c₁,c₂,ν_∞)$ for the
first stage. Superinfection has relative rate $σ>0$. The real trait transform $F$ starts
at one, has positive derivative on $[0,∞)$ and tends to infinity at infinity.

Source: C. M. Saad-Roy et al., *Superinfection and the evolution of an initial asymptomatic
stage*, Royal Society Open Science 8 (2021), equations (2.1)–(2.3) (not read; unverified). -/
structure Parameters where
  δ : ℝ≥0
  μ : ℝ≥0
  α₂ : ℝ≥0
  ν₂ : ℝ≥0
  b₁ : ℝ≥0
  b₂ : ℝ≥0
  αInf : ℝ≥0
  c₁ : ℝ≥0
  c₂ : ℝ≥0
  νInf : ℝ≥0
  σ : ℝ
  sigma_pos : 0 < σ
  F : ℝ → ℝ
  initial : F 0 = 1
  increasing : ∀ t : ℝ, 0 ≤ t → 0 < deriv F t
  unbounded : Tendsto F atTop atTop

namespace Parameters

variable (p : Parameters)

/-- **First-stage transmission at a given latency.** For a real trait $t$, the transmission
rate is $b₁ F(t)^{-b₂} + α_∞$, using real powers. The model uses $t ≥ 0$. -/
def transmission (t : ℝ) : ℝ := p.b₁ * p.F t ^ (-(p.b₂ : ℝ)) + p.αInf

/-- **First-stage progression at a given latency.** For a real trait $t$, the progression
rate is $c₁ F(t)^{-c₂} + ν_∞$, using real powers. The model uses $t ≥ 0$. -/
def progression (t : ℝ) : ℝ := p.c₁ * p.F t ^ (-(p.c₂ : ℝ)) + p.νInf

private lemma rates_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ p.transmission t ∧ 0 ≤ p.progression t := by
  have mono : StrictMonoOn p.F (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x hx => (differentiableAt_of_deriv_ne_zero
        (p.increasing x hx).ne').continuousAt.continuousWithinAt)
      (fun x hx => p.increasing x (interior_subset hx))
  have h : 0 < p.F t := lt_of_lt_of_le (by rw [p.initial]; norm_num : 0 < p.F 0)
    (mono.monotoneOn (Set.mem_Ici.mpr le_rfl) ht ht)
  unfold transmission progression
  constructor <;> positivity

/-- **Resident SIIRS vector field.** For real latency $t$ and real state $(S,I₁,I₂,R)$,
write $a,n$ for first-stage transmission and progression at $t$, and $L=aI₁+α₂I₂$.
The four derivatives in order are $δ-SL-δS+μR$, $SL-(n+δ)I₁$, $nI₁-(ν₂+δ)I₂$ and
$ν₂I₂-(μ+δ)R$. Population fractions are nonnegative and sum to one.

Source: C. M. Saad-Roy et al., *Superinfection and the evolution of an initial asymptomatic
stage*, Royal Society Open Science 8 (2021), equation (2.1) (not read; unverified). -/
def residentField (t : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let incidence := x 0 * (p.transmission t * x 1 + p.α₂ * x 2)
  ![p.δ - incidence - p.δ * x 0 + p.μ * x 3,
    incidence - (p.progression t + p.δ) * x 1,
    p.progression t * x 1 - ((p.ν₂ : ℝ) + p.δ) * x 2,
    p.ν₂ * x 2 - ((p.μ : ℝ) + p.δ) * x 3]

/-- **Basic reproduction ratio of the resident.** For real latency $t$ with first-stage
rates $a,n$, the ratio is $a/(n+δ) + (n/(n+δ))(α₂/(ν₂+δ))$. Division by zero gives zero. -/
def basicRatio (t : ℝ) : ℝ :=
  p.transmission t / (p.progression t + p.δ) +
    p.progression t / (p.progression t + p.δ) * (p.α₂ / ((p.ν₂ : ℝ) + p.δ))

/-- **Endemic state formula for the resident.** For real latency $t$, let $s$ be the
reciprocal basic ratio, $u=n/(ν₂+δ)$ for first-stage progression $n$, and $v=ν₂/(μ+δ)$.
The state is $(s,i,ui,vui)$ with $i=(1-s)/(1+u+vu)$. Zero denominators give zero. -/
def endemicState (t : ℝ) : Fin 4 → ℝ :=
  let s := (p.basicRatio t)⁻¹
  let u := p.progression t / ((p.ν₂ : ℝ) + p.δ)
  let v := p.ν₂ / ((p.μ : ℝ) + p.δ)
  let i := (1 - s) / (1 + u + v * u)
  ![s, i, u * i, v * (u * i)]

/-- **Unique endemic equilibrium of the resident SIIRS system.** For nonnegative latency
$t$, positive exit rates from both infected stages and the immune class, and basic ratio
above one, a real quadruple is a nonnegative, unit-mass stationary state with positive
first-stage fraction exactly when it is the endemic state given by the formula above
($S$ is the reciprocal basic ratio, $I₂/I₁=n/(ν₂+δ)$ and $R=ν₂ I₂/(μ+δ)$).

Source: C. M. Saad-Roy et al., *Superinfection and the evolution of an initial asymptomatic
stage*, Royal Society Open Science 8 (2021), equations (2.1)–(2.3) (not read; unverified). -/
theorem endemic_equilibrium_iff {t : ℝ} (ht : 0 ≤ t) (h₁ : 0 < p.progression t + p.δ)
    (h₂ : 0 < (p.ν₂ : ℝ) + p.δ) (hr : 0 < (p.μ : ℝ) + p.δ) (hb : 1 < p.basicRatio t)
    (x : Fin 4 → ℝ) :
    (0 ≤ x ∧ x 0 + x 1 + x 2 + x 3 = 1 ∧ 0 < x 1 ∧ p.residentField t x = 0) ↔
      x = p.endemicState t := by
  let n := p.progression t
  let u := n / ((p.ν₂ : ℝ) + p.δ)
  let v := p.ν₂ / ((p.μ : ℝ) + p.δ)
  let s := (p.basicRatio t)⁻¹
  let i := (1 - s) / (1 + u + v * u)
  have hn : 0 ≤ n := (p.rates_nonneg ht).2
  have hu : 0 ≤ u := div_nonneg hn h₂.le
  have hv : 0 ≤ v := div_nonneg (by positivity) hr.le
  have hd : 0 < 1 + u + v * u := by positivity
  have hs : 0 < s := inv_pos.mpr (by linarith)
  have hi : 0 < i := div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)) hd
  have hU : ((p.ν₂ : ℝ) + p.δ) * u = n := mul_div_cancel₀ _ h₂.ne'
  have hV : ((p.μ : ℝ) + p.δ) * v = p.ν₂ := mul_div_cancel₀ _ hr.ne'
  have hB : p.basicRatio t * (n + p.δ) = p.transmission t + p.α₂ * u := by
    dsimp [basicRatio, u, n]
    field_simp
  have hS : s * (p.transmission t + p.α₂ * u) = n + p.δ := by
    rw [← hB, ← mul_assoc, inv_mul_cancel₀ (by linarith : p.basicRatio t ≠ 0), one_mul]
  change _ ↔ x = ![s, i, u * i, v * (u * i)]
  constructor
  · rintro ⟨_, mass, hx, eq⟩
    have e₁ : x 0 * (p.transmission t * x 1 + p.α₂ * x 2) -
        (p.progression t + p.δ) * x 1 = 0 := congrFun eq 1
    have e₂ : n * x 1 - ((p.ν₂ : ℝ) + p.δ) * x 2 = 0 := congrFun eq 2
    have e₃ : p.ν₂ * x 2 - ((p.μ : ℝ) + p.δ) * x 3 = 0 := congrFun eq 3
    have x₂ : x 2 = u * x 1 := by
      apply mul_left_cancel₀ h₂.ne'
      rw [← mul_assoc, hU]
      exact (sub_eq_zero.mp e₂).symm
    have x₃ : x 3 = v * x 2 := by
      apply mul_left_cancel₀ hr.ne'
      rw [← mul_assoc, hV]
      exact (sub_eq_zero.mp e₃).symm
    have x₀ : x 0 = s := by
      apply mul_right_cancel₀ (show p.transmission t + p.α₂ * u ≠ 0 by
        rw [← hB]; exact mul_ne_zero (by linarith) h₁.ne')
      rw [hS]
      apply mul_right_cancel₀ hx.ne'
      rw [x₂] at e₁
      dsimp [n]
      linear_combination e₁
    rw [x₀, x₃, x₂] at mass
    have x₁ : x 1 = i := by
      apply (eq_div_iff hd.ne').2
      linear_combination mass
    funext j
    fin_cases j <;> simp [x₀, x₃, x₂, x₁]
  · rintro rfl
    have mass : s + i + u * i + v * (u * i) = 1 := by
      have e : i * (1 + u + v * u) = 1 - s := div_mul_cancel₀ _ hd.ne'
      linear_combination e
    refine ⟨?_, mass, hi, ?_⟩
    · intro j
      fin_cases j
      · exact hs.le
      · exact hi.le
      · exact mul_nonneg hu hi.le
      · exact mul_nonneg hv (mul_nonneg hu hi.le)
    · funext j
      fin_cases j <;> simp [residentField, ← show n = p.progression t from rfl]
      · linear_combination -i * hS + i * hU + u * i * hV - (p.δ : ℝ) * mass
      · linear_combination i * hS
      · linear_combination -i * hU
      · linear_combination -(u * i) * hV

/-- **New infections in the mutant block.** For real mutant trait $y$ and resident state
$(S,I₁,I₂,R)$, the two-by-two matrix has first row $(S+σI₁)(a_y,α₂)$, where $a_y$ is
first-stage transmission, and zero second row. Only resident stage one permits replacement. -/
def mutantInfections (y : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(x 0 + p.σ * x 1) * p.transmission y, (x 0 + p.σ * x 1) * p.α₂; 0, 0]

/-- **Transfers in the mutant block.** For real resident and mutant traits $t,y$ and resident
state $(S,I₁,I₂,R)$, let $L=a_t I₁+α₂ I₂$ with transmission $a_t$. The transfer matrix is
lower triangular with diagonal $n_y+δ+σL,ν₂+δ$ and lower entry $-n_y$, where $n_y$ is mutant
progression. The linear mutant field is the infection matrix minus this matrix on mutant counts. -/
def mutantTransfers (t y : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let L := p.transmission t * x 1 + p.α₂ * x 2
  !![p.progression y + p.δ + p.σ * L, 0; -p.progression y, (p.ν₂ : ℝ) + p.δ]

/-- **Two-stage mutant equations in a fixed resident environment.** For real resident and
mutant traits $t,y$, real resident state $(S,I₁,I₂,R)$ and real mutant fractions $(J₁,J₂)$,
write $L=a_t I₁+α₂ I₂$ and $M=a_y J₁+α₂ J₂$ for the respective forces of infection.
The infection matrix minus the transfer matrix acts on the mutant fractions by giving
respectively $SM+σI₁ M-σJ₁ L-(n_y+δ)J₁$ and $n_y J₁-(ν₂+δ)J₂$ as the time derivatives
of $J₁,J₂$, where $a$ and $n$ denote first-stage transmission and progression. -/
theorem mutant_block (t y : ℝ) (x : Fin 4 → ℝ) (j : Fin 2 → ℝ) :
    let L := p.transmission t * x 1 + p.α₂ * x 2
    let M := p.transmission y * j 0 + p.α₂ * j 1
    (p.mutantInfections y x - p.mutantTransfers t y x) *ᵥ j =
      ![x 0 * M + p.σ * x 1 * M - p.σ * j 0 * L - (p.progression y + p.δ) * j 0,
        p.progression y * j 0 - ((p.ν₂ : ℝ) + p.δ) * j 1] := by
  intro L M
  funext k
  fin_cases k <;>
    simp [mutantInfections, mutantTransfers, mulVec, dotProduct, Fin.sum_univ_two, L, M] <;> ring

/-- **Mutant reproduction number and linear invasion criterion.** For nonnegative resident
and mutant traits $t,y$ and nonnegative resident state $(S,I₁,I₂,R)$, set $L=a_t I₁+α₂ I₂$
using first-stage transmission $a_t$. Suppose $d=n_y+δ+σL$ and $e=ν₂+δ$ are positive, where
$n_y$ is mutant progression. The spectral radius of the infection matrix times the inverse
transfer matrix is $(a_y/d+(n_y/d)(α₂/e))(S+σI₁)$. The difference of those matrices
(infections minus transfers) has an eigenvalue of positive real part exactly when this
number exceeds one. At the endemic state this gives the invasion reproduction number;
the identity for other frozen states and the spectral criterion are derived here. The
restriction $t ≥ 0$ retains the model's trait domain; the algebra does not need it once
$d>0$ is assumed.

Source: C. M. Saad-Roy et al., *Superinfection and the evolution of an initial asymptomatic
stage*, Royal Society Open Science 8 (2021), equation (2.3) (not read; unverified). -/
theorem mutant_reproduction_number {t y : ℝ} (_ht : 0 ≤ t) (hy : 0 ≤ y)
    {x : Fin 4 → ℝ} (hx : 0 ≤ x) (h₁ : 0 < p.progression y + p.δ +
      p.σ * (p.transmission t * x 1 + p.α₂ * x 2)) (h₂ : 0 < (p.ν₂ : ℝ) + p.δ) :
    let d := p.progression y + p.δ + p.σ * (p.transmission t * x 1 + p.α₂ * x 2)
    let r := (p.transmission y / d + p.progression y / d * (p.α₂ / ((p.ν₂ : ℝ) + p.δ))) *
      (x 0 + p.σ * x 1)
    R0 (p.mutantInfections y x) (p.mutantTransfers t y x) = r ∧
      ((∃ z ∈ spectrum ℂ (((p.mutantInfections y x) - p.mutantTransfers t y x).map
        (algebraMap ℝ ℂ)), 0 < z.re) ↔ 1 < r) := by
  intro d r
  let e := (p.ν₂ : ℝ) + p.δ
  let q := x 0 + p.σ * x 1
  let b := q * p.α₂ / e
  let V := p.mutantTransfers t y x
  let A := p.mutantInfections y x
  have hd : 0 < d := h₁
  have he : 0 < e := h₂
  have hq : 0 ≤ q := add_nonneg (hx 0) (mul_nonneg p.sigma_pos.le (hx 1))
  obtain ⟨ha, hn⟩ := p.rates_nonneg hy
  have hA : ∀ i j, 0 ≤ A i j := by
    change ∀ i j, 0 ≤ (!![q * p.transmission y, q * p.α₂; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j
    simp [Fin.forall_fin_two, mul_nonneg hq ha, mul_nonneg hq p.α₂.coe_nonneg]
  have hV : V.IsNonsingularMMatrix := by
    change (!![d, 0; -p.progression y, e] : Matrix (Fin 2) (Fin 2) ℝ).IsNonsingularMMatrix
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [hn] at hij ⊢
    · have tri : (-(!![d, 0; -p.progression y, e] :
          Matrix (Fin 2) (Fin 2) ℝ)).IsLowerTriangular := by
        intro i j hij
        change i < j at hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      rw [tri.isHurwitz_iff]
      intro i
      fin_cases i <;> simp [hd, he]
  have hr : 0 ≤ r := by
    change 0 ≤ (p.transmission y / d + p.progression y / d * (p.α₂ / e)) * q
    positivity
  have hK : A * V⁻¹ = !![r, b; 0, 0] := by
    have hmul : !![r, b; 0, 0] * V = A := by
      change !![(p.transmission y / d + p.progression y / d * (p.α₂ / e)) * q,
        b; 0, 0] * !![d, 0; -p.progression y, e] = !![q * p.transmission y, q * p.α₂; 0, 0]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, b] <;>
        field_simp
      ring
    rw [← hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hV.isUnit), Matrix.mul_one]
  have hR : R0 A V = r := by
    rw [R0, hK]
    have hrank : (!![r, b; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) =
        vecMulVec ![1, 0] ![(r : ℂ), (b : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [vecMulVec]
    rw [hrank, spectralRadius_vecMulVec]
    simp [dotProduct, Fin.sum_univ_two, abs_of_nonneg hr]
  exact ⟨hR, (exists_re_pos_iff_one_lt_R0 hA hV).trans (by rw [hR])⟩

/-- **Neutrality at equal latencies.** At any nonnegative stationary resident state with
positive first-stage fraction, if the common latency is nonnegative and both resident
infected stages have positive exit rates, the mutant next-generation number is one.
Thus reproduction number minus one vanishes on the endemic diagonal.

Source: derived here. -/
theorem equal_latency_neutral {t : ℝ} (ht : 0 ≤ t) (h₁ : 0 < p.progression t + p.δ)
    (h₂ : 0 < (p.ν₂ : ℝ) + p.δ) {x : Fin 4 → ℝ} (hx : 0 ≤ x) (hi : 0 < x 1)
    (eq : p.residentField t x = 0) :
    R0 (p.mutantInfections t x) (p.mutantTransfers t t x) = 1 := by
  let L := p.transmission t * x 1 + p.α₂ * x 2
  have hL : 0 ≤ L := add_nonneg (mul_nonneg (p.rates_nonneg ht).1 (hx 1))
    (mul_nonneg p.α₂.coe_nonneg (hx 2))
  have hd := add_pos_of_pos_of_nonneg h₁ (mul_nonneg p.sigma_pos.le hL)
  have e₁ : x 0 * L - (p.progression t + p.δ) * x 1 = 0 := congrFun eq 1
  have e₂ : p.progression t * x 1 - ((p.ν₂ : ℝ) + p.δ) * x 2 = 0 := congrFun eq 2
  rw [(p.mutant_reproduction_number ht ht hx hd h₂).1]
  have he : (p.transmission t + p.progression t * (p.α₂ / ((p.ν₂ : ℝ) + p.δ))) * x 1 = L := by
    rw [add_mul, mul_assoc, mul_comm (p.α₂ / _ : ℝ), ← mul_assoc, sub_eq_zero.mp e₂]
    dsimp [L]
    field_simp
  apply mul_right_cancel₀ hi.ne'
  rw [div_mul_eq_mul_div, ← add_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hd.ne',
    mul_right_comm _ (x 0 + _), he]
  linear_combination e₁

end Parameters

end Biology.Epidemiology.LatencySuperinfection
