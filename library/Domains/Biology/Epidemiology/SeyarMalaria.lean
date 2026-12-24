/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.LinearAlgebra.Matrix.BlockAntiDiagonal
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The SEYAR malaria model with exposure-dependent immunity

The algebraic part of the SEYAR threshold result: the disease-free equilibrium, the
next-generation matrix, its spectral radius and the spectral thresholds for the infected
subsystem. These are not assertions of nonlinear stability or of backward bifurcation.

## References

* [J. B. Aguilar and J. B. Gutierrez, *An Epidemiological Model of Malaria Accounting for
  Asymptomatic Carriers* (§§2–3, Eqs. 1, 4 and 7; §4.3) (not read; unverified)][aguilar2020seyar].
-/

noncomputable section

open Matrix MathlibExt.Biology.Epidemiology.NextGenerationMatrix

namespace Domains.Biology.Epidemiology.SeyarMalaria

public section

/-- **Parameters of the SEYAR malaria model.** Human and mosquito recruitment $Ω_H,Ω_M$ and
natural mortality $ξ_H,ξ_M$ are positive. Biting $σ$, progression $γ,τ$, excess mortality $δ$,
recovery $λ_{YR},λ_{AR}$ and loss of protection $λ_{RS}$ have nonnegative rates. The three
transmission probabilities lie in $[0,1]$. Immunity levels satisfy $0≤u_l<u_h<1$ and the
initial exposed fraction $ε₀$ satisfies $0≤ε₀≤\log(u_h/(u_h-u_l))$.

Source: [J. B. Aguilar and J. B. Gutierrez, *An Epidemiological Model of Malaria Accounting for
Asymptomatic Carriers* (§2, Eqs. 1 and 4) (not read; unverified)][aguilar2020seyar]. -/
structure Parameters where
  /-- **Human recruitment rate.** -/
  ΩH : ℝ
  /-- **Mosquito recruitment rate.** -/
  ΩM : ℝ
  /-- **Natural mortality rate of humans.** -/
  ξH : ℝ
  /-- **Natural mortality rate of mosquitoes.** -/
  ξM : ℝ
  /-- **Biting rate per mosquito.** -/
  σ : ℝ
  /-- **Progression rate of exposed humans.** -/
  γ : ℝ
  /-- **Progression rate of exposed mosquitoes.** -/
  τ : ℝ
  /-- **Excess mortality rate in symptomatic humans.** -/
  δ : ℝ
  /-- **Recovery rate of symptomatic humans.** -/
  rateYR : ℝ
  /-- **Recovery rate of asymptomatic humans.** -/
  rateAR : ℝ
  /-- **Rate of return from recovered to susceptible.** -/
  rateRS : ℝ
  /-- **Transmission probability from infectious mosquito to human.** -/
  βM : ℝ
  /-- **Transmission probability from symptomatic human to mosquito.** -/
  βY : ℝ
  /-- **Transmission probability from asymptomatic human to mosquito.** -/
  βA : ℝ
  /-- **Initial share with acquired immunity.** -/
  low : ℝ
  /-- **Upper limit of the immunity function.** -/
  high : ℝ
  /-- **Initial exposed fraction of humans.** -/
  ε₀ : ℝ
  hΩH : 0 < ΩH
  hΩM : 0 < ΩM
  hξH : 0 < ξH
  hξM : 0 < ξM
  hσ : 0 ≤ σ
  hγ : 0 ≤ γ
  hτ : 0 ≤ τ
  hδ : 0 ≤ δ
  hYR : 0 ≤ rateYR
  hAR : 0 ≤ rateAR
  hRS : 0 ≤ rateRS
  hβM : βM ∈ Set.Icc (0 : ℝ) 1
  hβY : βY ∈ Set.Icc (0 : ℝ) 1
  hβA : βA ∈ Set.Icc (0 : ℝ) 1
  hlow : 0 ≤ low
  hgap : low < high
  hhigh : high < 1
  hε : 0 ≤ ε₀
  hbound : ε₀ ≤ Real.log (high / (high - low))

variable (p : Parameters)

/-- **Exposure-dependent immunity in SEYAR.** At exposed fraction $ε$, the asymptomatic share
is $u(ε)=u_h+(u_l-u_h)\exp(ε₀-ε)$, with $ε₀$ the initial fraction.

Source: [J. B. Aguilar and J. B. Gutierrez, *An Epidemiological Model of Malaria Accounting for
Asymptomatic Carriers* (§2, Eq. 1) (not read; unverified)][aguilar2020seyar]. -/
def immunity (ε : ℝ) : ℝ := p.high + (p.low - p.high) * Real.exp (p.ε₀ - ε)

/-- **Initial condition and exposure derivative of SEYAR immunity.** At the initial exposure
$ε₀$ the share is $u_l$. Along any exposure curve differentiable at a time $t$ with derivative
$v$, the share has derivative $(u_h-u(ε(t)))v$ at $t$.

Source: derived here. -/
theorem immunity_ivp : immunity p p.ε₀ = p.low ∧ ∀ (ε : ℝ → ℝ) (v t : ℝ),
    HasDerivAt ε v t →
      HasDerivAt (fun s => immunity p (ε s)) ((p.high - immunity p (ε t)) * v) t := by
  refine ⟨by simp [immunity], ?_⟩
  intro ε v t h
  convert (((h.const_sub p.ε₀).exp).const_mul (p.low - p.high)).const_add p.high using 1 <;>
    unfold immunity <;> ring

/-- **SEYAR immunity bounds.** At every nonnegative exposure the share lies between zero and
$u_h$. At zero exposure it is no greater than $u_l$.

Source: derived here. -/
theorem immunity_bounds : (∀ ε : ℝ, 0 ≤ ε → immunity p ε ∈ Set.Icc 0 p.high) ∧
    immunity p 0 ≤ p.low := by
  have hg := sub_pos.mpr p.hgap
  have hh := lt_of_le_of_lt p.hlow p.hgap
  constructor
  · intro ε hε
    have he := Real.exp_le_exp.mpr ((sub_le_self p.ε₀ hε).trans p.hbound)
    rw [Real.exp_log (div_pos hh hg), le_div_iff₀ hg] at he
    unfold immunity
    exact ⟨by nlinarith, by nlinarith [Real.exp_pos (p.ε₀ - ε)]⟩
  · unfold immunity
    rw [sub_zero]
    nlinarith [Real.one_le_exp_iff.mpr p.hε]

/-- **SEYAR vector field.** Use order $S,E,Y,A,R,M_S,M_E,M_I$ and write $N=S+E+Y+A+R$,
$u=u(E/N)$, $h=σβ_M M_I/N$ and $m=σ(β_Y Y+β_A A)/N$. The human equations are

$$\begin{aligned}
\dot S &= Ω_H+λ_{RS}R-(h+ξ_H)S, & \dot E &= hS-(γ+ξ_H)E,\\
\dot Y &= γ(1-u)E-(λ_{YR}+ξ_H+δ)Y, & \dot A &= γuE-(λ_{AR}+ξ_H)A,\\
\dot R &= λ_{AR}A+λ_{YR}Y-(λ_{RS}+ξ_H)R.
\end{aligned}$$

The mosquito equations are

$$\dot M_S=Ω_M-(ξ_M+m)M_S,\quad \dot M_E=mM_S-(τ+ξ_M)M_E,\quad \dot M_I=τM_E-ξ_M M_I.$$

The population model uses $N>0$; the field assigns zero to quotients with zero denominator.

Source: [J. B. Aguilar and J. B. Gutierrez, *An Epidemiological Model of Malaria Accounting for
Asymptomatic Carriers* (§2, Eq. 4) (not read; unverified)][aguilar2020seyar]. -/
def vectorField (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let n := x 0 + x 1 + x 2 + x 3 + x 4
  let u := immunity p (x 1 / n)
  let h := p.σ * p.βM * x 7 / n
  let m := p.σ * (p.βY * x 2 + p.βA * x 3) / n
  ![p.ΩH + p.rateRS * x 4 - (h + p.ξH) * x 0,
    h * x 0 - (p.γ + p.ξH) * x 1,
    p.γ * (1 - u) * x 1 - (p.rateYR + p.ξH + p.δ) * x 2,
    p.γ * u * x 1 - (p.rateAR + p.ξH) * x 3,
    p.rateAR * x 3 + p.rateYR * x 2 - (p.rateRS + p.ξH) * x 4,
    p.ΩM - (p.ξM + m) * x 5,
    m * x 5 - (p.τ + p.ξM) * x 6,
    p.τ * x 6 - p.ξM * x 7]

/-- **Disease-free state of SEYAR.** Only susceptible humans and mosquitoes are present, with
counts $Ω_H/ξ_H$ and $Ω_M/ξ_M$ respectively.

Source: [J. B. Aguilar and J. B. Gutierrez, *An Epidemiological Model of Malaria Accounting for
Asymptomatic Carriers* (§3, disease-free equilibrium) (not read; unverified)][aguilar2020seyar]. -/
def diseaseFree : Fin 8 → ℝ := ![p.ΩH / p.ξH, 0, 0, 0, 0, p.ΩM / p.ξM, 0, 0]

/-- **Equilibrium of SEYAR without infection.** All eight derivatives vanish at the disease-free
state.

Source: derived here. -/
theorem vectorField_diseaseFree : vectorField p (diseaseFree p) = 0 := by
  funext i
  fin_cases i <;> simp [vectorField, diseaseFree] <;> field_simp [p.hξH.ne', p.hξM.ne'] <;> ring

/-- **SEYAR new-infection matrix at the disease-free state.** The coordinates are
$(M_E,M_I)$ and $(E,Y,A)$. New infections enter only $M_E$ and $E$. The coefficients of
$Y,A$ are $σβ_Y,σβ_A$ times the disease-free mosquito-to-human ratio, and that of $M_I$ is
$σβ_M$.

Source: derived here. -/
def infectionMatrix : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ :=
  let c := p.σ * (p.ΩM / p.ξM) / (p.ΩH / p.ξH)
  fromBlocks 0 !![0, c * p.βY, c * p.βA; 0, 0, 0] !![0, p.σ * p.βM; 0, 0; 0, 0] 0

/-- **SEYAR transition matrix at the disease-free state.** In order $(M_E,M_I)$ and $(E,Y,A)$,
the diagonal lists total exit rates. The only transfers within these classes have rates $τ$,
$γ(1-u(0))$ and $γu(0)$ and appear with negative signs.

Source: derived here. -/
def transitionMatrix : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ :=
  fromBlocks !![p.τ + p.ξM, 0; -p.τ, p.ξM] 0 0
    !![p.γ + p.ξH, 0, 0;
       -(p.γ * (1 - immunity p 0)), p.rateYR + p.ξH + p.δ, 0;
       -(p.γ * immunity p 0), 0, p.rateAR + p.ξH]

end

variable (p : Parameters)

private theorem transition_ok : (transitionMatrix p).IsNonsingularMMatrix := by
  have hu := ((immunity_bounds p).1 0 le_rfl).1
  have hv := sub_nonneg.mpr (((immunity_bounds p).2.trans p.hgap.le).trans p.hhigh.le)
  have hτ := p.hτ
  have hγ := p.hγ
  have hm := p.hξM
  have hh := p.hξH
  have ha := p.hAR
  have hy := p.hYR
  have hd := p.hδ
  have hY := mul_nonneg hγ hv
  have hA := mul_nonneg hγ hu
  constructor
  · intro i j hij
    cases i with | inl i | inr i =>
      cases j with | inl j | inr j =>
        fin_cases i <;> fin_cases j <;> simp_all [transitionMatrix]
  · rw [transitionMatrix, fromBlocks_neg, neg_zero, isHurwitz_fromBlocks_zero₁₂_iff]
    constructor
    all_goals
      apply (IsLowerTriangular.isHurwitz_iff ?_).2
      · intro i
        fin_cases i <;> simp <;> linarith
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp

private theorem infection_nonneg (i j : Fin 2 ⊕ Fin 3) : 0 ≤ infectionMatrix p i j := by
  have hσ := p.hσ
  have hM := p.hβM.1
  have hY := p.hβY.1
  have hA := p.hβA.1
  have hm := p.hξM
  have hh := p.hξH
  have hΩ := p.hΩM
  have hH := p.hΩH
  have hc : 0 ≤ p.σ * (p.ΩM / p.ξM) / (p.ΩH / p.ξH) := by positivity
  have hm' := mul_nonneg hσ hM
  have hy' := mul_nonneg hc hY
  have ha' := mul_nonneg hc hA
  cases i with | inl i | inr i =>
    cases j with | inl j | inr j =>
      fin_cases i <;> fin_cases j <;> simp_all [infectionMatrix]

public section

/-- **Spectral thresholds of the SEYAR infected subsystem.** The infected linearisation $F-V$
is Hurwitz exactly when the next-generation reproduction number is below one. It has an
eigenvalue with positive real part exactly when that number exceeds one. These are spectral
statements, not a classification of nonlinear stability at equality.

Source: derived here. -/
theorem infected_thresholds :
    ((infectionMatrix p - transitionMatrix p).IsHurwitz ↔
      R0 (infectionMatrix p) (transitionMatrix p) < 1) ∧
    ((∃ z ∈ spectrum ℂ ((infectionMatrix p - transitionMatrix p).map (algebraMap ℝ ℂ)),
      0 < z.re) ↔ 1 < R0 (infectionMatrix p) (transitionMatrix p)) :=
  ⟨isHurwitz_sub_iff_R0_lt_one (infection_nonneg p) (transition_ok p),
   exists_re_pos_iff_one_lt_R0 (infection_nonneg p) (transition_ok p)⟩

/-- **Entries of the SEYAR next-generation matrix.** In mosquito then human order, the two
same-population blocks vanish. Write $c=σ(Ω_M/ξ_M)/(Ω_H/ξ_H)$, $a=cβ_A/(λ_{AR}+ξ_H)$,
$y=cβ_Y/(λ_{YR}+ξ_H+δ)$, $b=σβ_M/ξ_M$ and $u=u(0)$. The only nonzero candidate rows are
$M_E$, with human columns $(γ((1-u)y+ua)/(γ+ξ_H),y,a)$, and $E$, with mosquito columns
$(τb/(τ+ξ_M),b)$.

Source: derived here. -/
theorem nextGenerationMatrix_eq :
    let c := p.σ * (p.ΩM / p.ξM) / (p.ΩH / p.ξH)
    let y := c * p.βY / (p.rateYR + p.ξH + p.δ)
    let a := c * p.βA / (p.rateAR + p.ξH)
    let b := p.σ * p.βM / p.ξM
    let u := immunity p 0
    infectionMatrix p * (transitionMatrix p)⁻¹ =
      fromBlocks 0 !![p.γ * ((1 - u) * y + u * a) / (p.γ + p.ξH), y, a; 0, 0, 0]
        !![p.τ * b / (p.τ + p.ξM), b; 0, 0; 0, 0] 0 := by
  intro c y a b u
  have hV := (Matrix.isUnit_iff_isUnit_det _).mp (transition_ok p).isUnit
  have hm := p.hξM
  have hh := p.hξH
  have hτ := p.hτ
  have hγ := p.hγ
  have ha := p.hAR
  have hy := p.hYR
  have hd := p.hδ
  suffices h : fromBlocks 0
      !![p.γ * ((1 - u) * y + u * a) / (p.γ + p.ξH), y, a; 0, 0, 0]
      !![p.τ * b / (p.τ + p.ξM), b; 0, 0; 0, 0] 0 * transitionMatrix p = infectionMatrix p by
    rw [← h, Matrix.mul_nonsing_inv_cancel_right _ _ hV]
  rw [transitionMatrix, fromBlocks_multiply, infectionMatrix]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, u, y, a, b, c] <;> field_simp
    ring

end

private theorem cycle_radius (r y a s b : ℝ) (h : 0 ≤ r * s) :
    (spectralRadius ℂ ((fromBlocks 0 !![r, y, a; 0, 0, 0] !![s, b; 0, 0; 0, 0] 0 :
        Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ).map (algebraMap ℝ ℂ))).toReal =
      Real.sqrt (r * s) := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := !![r, y, a; 0, 0, 0]
  let B : Matrix (Fin 3) (Fin 2) ℝ := !![s, b; 0, 0; 0, 0]
  let K := (fromBlocks 0 A B 0).map (algebraMap ℝ ℂ)
  have hab : A * B = !![r * s, r * b; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_succ]
  have ht : ((A * B).map (algebraMap ℝ ℂ)).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [hab]
  have hs : spectrum ℂ ((A * B).map (algebraMap ℝ ℂ)) = {((r * s : ℝ) : ℂ), 0} := by
    ext z
    rw [ht.mem_spectrum_iff]
    simp [hab, Fin.exists_fin_two, eq_comm]
  have hsq : (spectralRadius ℂ K).toReal ^ 2 = r * s := by
    rw [← ENNReal.toReal_pow]
    unfold K
    rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
      spectralRadius_fromBlocks_zero₁₁_zero₂₂_sq, ← Matrix.map_mul, spectralRadius_eq_of_unital,
      hs, iSup_insert, iSup_singleton]
    simpa using abs_of_nonneg h
  exact (Real.sqrt_sq ENNReal.toReal_nonneg).symm.trans (congrArg Real.sqrt hsq)

/-- **Spectral radius formula for the SEYAR malaria model.** Let $U=u(0)$ be the immune
share at zero exposure. The spectral radius of $FV^{-1}$ is

$$\sqrt{\frac{σ^2 τ γ Ω_M ξ_H β_M}{ξ_M^2(γ+ξ_H)(τ+ξ_M)Ω_H}
\left(\frac{β_A U}{λ_{AR}+ξ_H}+\frac{β_Y(1-U)}{λ_{YR}+ξ_H+δ}\right)}.$$

This includes zero transmission. The formula concerns the reproduction number alone, not
the nonlinear stability or bifurcation claims.

Source: [J. B. Aguilar and J. B. Gutierrez, *An Epidemiological Model of Malaria Accounting for
Asymptomatic Carriers* (§3, Lemma 1, Eq. 7) (not read; unverified)][aguilar2020seyar]. -/
public theorem reproductionNumber_eq :
    R0 (infectionMatrix p) (transitionMatrix p) =
      Real.sqrt (p.σ ^ 2 * p.τ * p.γ * p.ΩM * p.ξH * p.βM /
        (p.ξM ^ 2 * (p.γ + p.ξH) * (p.τ + p.ξM) * p.ΩH) *
        (p.βA * immunity p 0 / (p.rateAR + p.ξH) +
          p.βY * (1 - immunity p 0) / (p.rateYR + p.ξH + p.δ))) := by
  have hu := ((immunity_bounds p).1 0 le_rfl).1
  have hv := sub_nonneg.mpr (((immunity_bounds p).2.trans p.hgap.le).trans p.hhigh.le)
  have hσ := p.hσ
  have hM := p.hβM.1
  have hY := p.hβY.1
  have hA := p.hβA.1
  have hm := p.hξM
  have hh := p.hξH
  have hΩ := p.hΩM
  have hH := p.hΩH
  have hτ := p.hτ
  have hγ := p.hγ
  have ha := p.hAR
  have hy := p.hYR
  have hd := p.hδ
  rw [R0, nextGenerationMatrix_eq, cycle_radius _ _ _ _ _ (by positivity)]
  congr 1
  field_simp
  ring

/-- **Effect of omitting asymptomatic transmission in SEYAR.** Replacing $β_A$ by zero with
all other parameters fixed cannot increase the reproduction number. Equality is allowed, for
example if the asymptomatic share at zero exposure vanishes.

Source: [J. B. Aguilar and J. B. Gutierrez, *An Epidemiological Model of Malaria Accounting for
Asymptomatic Carriers* (§4.3) (not read; unverified)][aguilar2020seyar]. -/
public theorem withoutAsymptomatic_le :
    let q := { p with βA := 0, hβA := ⟨le_rfl, zero_le_one⟩ }
    R0 (infectionMatrix q) (transitionMatrix q) ≤ R0 (infectionMatrix p) (transitionMatrix p) := by
  intro q
  rw [reproductionNumber_eq, reproductionNumber_eq]
  have hu := ((immunity_bounds p).1 0 le_rfl).1
  have hσ := p.hσ
  have hM := p.hβM.1
  have hA := p.hβA.1
  have hm := p.hξM
  have hh := p.hξH
  have hΩ := p.hΩM
  have hH := p.hΩH
  have hτ := p.hτ
  have hγ := p.hγ
  have ha := p.hAR
  have he : immunity q 0 = immunity p 0 := rfl
  rw [he]
  simp only [q, zero_mul, zero_div, zero_add]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
    (by positivity))

/-- **Linearisation of the five infected SEYAR equations.** Along any differentiable state
curve through the disease-free equilibrium, the derivative of the infected vector field is
$(F-V)$ applied to the infected part of the tangent. The projection uses order $(M_E,M_I)$
and $(E,Y,A)$, with arbitrary variations of the other three compartments.

Source: derived here. -/
public theorem infected_linearisation (x : ℝ → Fin 8 → ℝ) (v : Fin 8 → ℝ) (t : ℝ)
    (hx : x t = diseaseFree p) (hv : HasDerivAt x v t) :
    let project := fun w : Fin 8 → ℝ => Sum.elim ![w 6, w 7] ![w 1, w 2, w 3]
    HasDerivAt (fun s => project (vectorField p (x s)))
      ((infectionMatrix p - transitionMatrix p) *ᵥ project v) t := by
  intro project
  have d := hasDerivAt_pi.mp hv
  have dn := ((((d 0).add (d 1)).add (d 2)).add (d 3)).add (d 4)
  have hn : x t 0 + x t 1 + x t 2 + x t 3 + x t 4 ≠ 0 := by
    simpa [hx, diseaseFree] using (div_pos p.hΩH p.hξH).ne'
  have du := (immunity_ivp p).2 _ _ _ ((d 1).div dn hn)
  have dy := (((du.const_sub 1).const_mul p.γ).mul (d 1)).sub
    ((d 2).const_mul (p.rateYR + p.ξH + p.δ))
  have da := ((du.const_mul p.γ).mul (d 1)).sub ((d 3).const_mul (p.rateAR + p.ξH))
  have de := ((((d 7).const_mul (p.σ * p.βM)).div dn hn).mul (d 0)).sub
    ((d 1).const_mul (p.γ + p.ξH))
  have dm := (((((d 2).const_mul p.βY).add ((d 3).const_mul p.βA)).const_mul p.σ).div dn hn)
  have dme := (dm.mul (d 5)).sub ((d 6).const_mul (p.τ + p.ξM))
  have dmi := ((d 6).const_mul p.τ).sub ((d 7).const_mul p.ξM)
  apply hasDerivAt_pi.mpr
  intro i
  rcases i with i | i <;> fin_cases i <;>
    [convert dme using 1; convert dmi using 1; convert de using 1;
      convert dy using 1; convert da using 1]
  all_goals try rfl
  all_goals
    simp [project, infectionMatrix, transitionMatrix, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_succ, hx, diseaseFree]
    field_simp [p.hΩH.ne', p.hξH.ne']
    ring

end Domains.Biology.Epidemiology.SeyarMalaria
