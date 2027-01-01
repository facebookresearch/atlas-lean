/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Fin.VecNotation
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

/-!
# A brassinosteroid signalling model

* `Domains.Biology.SystemsBiology.BrassinosteroidSignalling.field`: the nondimensional
  brassinosteroid signalling model in the BR level $b$, the free BKI1 fraction $k$ and the
  dephosphorylated BZR fraction $z$.
* `Domains.Biology.SystemsBiology.BrassinosteroidSignalling.wellPosed`: for any parameters
  ($\kappa \ge 1$, positive rate constants), every initial value in
  $M = [0, 1 + \beta_k\kappa] \times [0, 1]^2$ has a unique global $C^1$ solution, which stays in
  $M$.
* `Domains.Biology.SystemsBiology.BrassinosteroidSignalling.existsUnique_steadyState`: for any
  parameters the model has exactly one steady state in $M$.
* `Domains.Biology.SystemsBiology.BrassinosteroidSignalling.linearization`: at the steady state
  the Jacobian has characteristic polynomial $\lambda^3 + a_2\lambda^2 + a_1\lambda + a_0$; it is
  Hurwitz exactly when $a_2 > 0$, $a_0 > 0$ and $a_2 a_1 > a_0$, and these conditions give local
  exponential stability; if $a_2 > 0$, $a_0 > 0$ and $a_2 a_1 = a_0$, then $\pm i\sqrt{a_1}$ are
  eigenvalues.
-/

public section

namespace Domains.Biology.SystemsBiology.BrassinosteroidSignalling

open Set Polynomial
open MathlibExt.Analysis.ODE

/-- **Parameters of the brassinosteroid signalling model.** Positive constants
$\beta_k, \beta_b, \theta_b, \epsilon, \delta_z, \rho_z, \theta_z$, the ratio $\kappa \ge 1$ of
the receptor total to the BKI1 total, and Hill exponents $h_b, h_z$, which are natural numbers.

Source: as defined on the repository page [Well-posedness, unique steady state and Hopf bifurcation
of a brassinosteroid signalling
model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/stochastic-biochemical-dynamics/stochastic-cell-biology-transport-and-inference/brassinosteroid-signalling-pathway-models/well-posedness-unique-steady-state-and-hopf-bifurcation-of-the-br-signalling-model.md),
which credits [Henry R. Allen, Mariya Ptashnyk, *Mathematical Modelling and Analysis of the
Brassinosteroid and Gibberellin Signalling Pathways and their Interactions* (reduced model
(Section 3) and its nondimensional form (Section 4))][allen2017mathematical] (not read;
unverified). -/
structure Params where
  /-- The constant $\beta_k$ of BR release when BKI1 rebinds the receptor. -/
  βk : ℝ
  /-- The constant $\beta_b$ of BR binding. -/
  βb : ℝ
  /-- The ratio $\kappa$ of the receptor total to the BKI1 total. -/
  κ : ℝ
  /-- The constant $\theta_b$ of the Hill term of BR synthesis. -/
  θb : ℝ
  /-- The constant $\epsilon$ dividing the BKI1 equation. -/
  ε : ℝ
  /-- The constant $\delta_z$ of the term $\delta_z (1 - z) k$. -/
  δz : ℝ
  /-- The constant $\rho_z$ of the Hill term of the BZR equation. -/
  ρz : ℝ
  /-- The constant $\theta_z$ of the Hill term of the BZR equation. -/
  θz : ℝ
  /-- The Hill exponent $h_b$ of BR synthesis. -/
  hb : ℕ
  /-- The Hill exponent $h_z$ of the BZR equation. -/
  hz : ℕ
  βk_pos : 0 < βk
  βb_pos : 0 < βb
  one_le_κ : 1 ≤ κ
  θb_pos : 0 < θb
  ε_pos : 0 < ε
  δz_pos : 0 < δz
  ρz_pos : 0 < ρz
  θz_pos : 0 < θz

/-- **Brassinosteroid signalling model.** The plant hormone brassinosteroid (BR) binds the receptor
BRI1 and displaces the inhibitor BKI1; free BKI1 promotes dephosphorylation of the transcription
factor BZR, and dephosphorylated BZR represses BR biosynthesis. With conserved totals of BKI1,
BRI1 and BZR, the nondimensional state is $b$ (BR), $k$ (free BKI1, as a fraction of total) and
$z$ (dephosphorylated BZR, as a fraction of total), and the model is $\dot x = F(x)$ for
$x = (b, k, z)$ and the vector field $F$ with

$$
\begin{aligned}
\frac{db}{dt} &= \beta_k(\kappa - 1 + k)k - \beta_b(1 - k)b + \frac{1}{1 + (\theta_b z)^{h_b}} - b,
\\
\frac{dk}{dt} &= \frac{1}{\epsilon}\Big(\beta_b(1 - k)b - \beta_k(\kappa - 1 + k)k\Big),\\
\frac{dz}{dt} &= \delta_z(1 - z)k - \rho_z\frac{z}{1 + (\theta_z k)^{h_z}},
\end{aligned}
$$

with $\kappa \ge 1$ (ratio of receptor to BKI1 totals), positive rate constants
$\beta_k, \beta_b, \theta_b, \epsilon, \delta_z, \rho_z, \theta_z$ and Hill exponents
$h_b, h_z$. The first term of $db/dt$ and $dk/dt$ is release of BR when BKI1 rebinds the receptor,
the second is BR binding; the Hill term is BZR-repressed synthesis.

Conventions: a state is a vector in $\mathbb{R}^3$ listing $b, k, z$ in this order, indexed from
$0$ in Lean; the Hill exponents are natural numbers; a quotient with denominator $0$ is read as
$0$, which happens only outside the box $M$ of the well-posedness theorem.

Source: as defined on the repository page [Well-posedness, unique steady state and Hopf bifurcation
of a brassinosteroid signalling
model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/stochastic-biochemical-dynamics/stochastic-cell-biology-transport-and-inference/brassinosteroid-signalling-pathway-models/well-posedness-unique-steady-state-and-hopf-bifurcation-of-the-br-signalling-model.md),
which credits [Henry R. Allen, Mariya Ptashnyk, *Mathematical Modelling and Analysis of the
Brassinosteroid and Gibberellin Signalling Pathways and their Interactions* (reduced model
(Section 3) and its nondimensional form (Section 4))][allen2017mathematical] (not read;
unverified). -/
noncomputable def field (p : Params) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p.βk * (p.κ - 1 + x 1) * x 1 - p.βb * (1 - x 1) * x 0 + 1 / (1 + (p.θb * x 2) ^ p.hb) - x 0,
    1 / p.ε * (p.βb * (1 - x 1) * x 0 - p.βk * (p.κ - 1 + x 1) * x 1),
    p.δz * (1 - x 2) * x 1 - p.ρz * (x 2 / (1 + (p.θz * x 1) ^ p.hz))]

theorem field_eq (p : Params) (x : Fin 3 → ℝ) :
    field p x =
      ![p.βk * (p.κ - 1 + x 1) * x 1 - p.βb * (1 - x 1) * x 0 + 1 / (1 + (p.θb * x 2) ^ p.hb) -
          x 0,
        1 / p.ε * (p.βb * (1 - x 1) * x 0 - p.βk * (p.κ - 1 + x 1) * x 1),
        p.δz * (1 - x 2) * x 1 - p.ρz * (x 2 / (1 + (p.θz * x 1) ^ p.hz))] := by
  unfold field
  rfl

-- Proof-only lemmas.

-- A Hill denominator stays positive slightly below zero.
private lemma hill_pos {θ u c : ℝ} (hθ : 0 < θ) (hc : θ * c < 1) (hu : -c ≤ u) (h : ℕ) :
    0 < 1 + (θ * u) ^ h := by
  rcases le_or_gt 0 u with hu0 | hu0
  · positivity
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · norm_num
  have h1 : |θ * u| < 1 := by
    rw [abs_of_neg (mul_neg_of_pos_of_neg hθ hu0)]
    nlinarith
  have h2 : |(θ * u) ^ h| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) h1 hpos.ne'
  linarith [neg_abs_le ((θ * u) ^ h)]

private lemma contDiffAt_field (p : Params) {x : Fin 3 → ℝ} (h2 : 1 + (p.θb * x 2) ^ p.hb ≠ 0)
    (h1 : 1 + (p.θz * x 1) ^ p.hz ≠ 0) : ContDiffAt ℝ 1 (field p) x := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;>
    simp only [field_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    fun_prop (disch := assumption)

-- The box on which the field is `C¹`: it contains `M` with a margin.
private lemma contDiffOn_field (p : Params) :
    ContDiffOn ℝ 1 (field p)
      (Icc (fun _ => -(1 / (p.θb + p.θz + 1))) (fun _ => 1 + p.βk * p.κ + 1)) := by
  intro x hx
  have hθb := p.θb_pos
  have hθz := p.θz_pos
  have hcb : p.θb * (1 / (p.θb + p.θz + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  have hcz : p.θz * (1 / (p.θb + p.θz + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  exact (contDiffAt_field p (hill_pos hθb hcb (hx.1 2) _).ne'
    (hill_pos hθz hcz (hx.1 1) _).ne').contDiffWithinAt

private lemma mem_box_of_mem {p : Params} {x v : Fin 3 → ℝ}
    (hx : x ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1])
    (hv : dist v x ≤ 1 / (p.θb + p.θz + 1)) :
    v ∈ Icc (fun _ => -(1 / (p.θb + p.θz + 1))) (fun _ => 1 + p.βk * p.κ + 1) := by
  have hθb := p.θb_pos
  have hθz := p.θz_pos
  have hc1 : 1 / (p.θb + p.θz + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hB : 1 ≤ 1 + p.βk * p.κ := by
    have := mul_pos p.βk_pos (zero_lt_one.trans_le p.one_le_κ)
    linarith
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := abs_le.1 ((Real.dist_eq _ _).symm ▸ (dist_le_pi_dist v x i).trans hv)
    have h2 := hx.1 i
    simp only [Pi.zero_apply] at h2
    linarith [h1.1]
  · have h1 := abs_le.1 ((Real.dist_eq _ _).symm ▸ (dist_le_pi_dist v x i).trans hv)
    have h2 := hx.2 i
    have h3 : ![1 + p.βk * p.κ, 1, 1] i ≤ 1 + p.βk * p.κ := by
      fin_cases i <;> simp [hB]
    linarith [h1.2]

-- The field points into `M` on each face of `M`.
private lemma inward (p : Params) :
    ∀ y ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1], ∀ i,
      (y i = (0 : Fin 3 → ℝ) i → 0 ≤ field p y i) ∧
        (y i = ![1 + p.βk * p.κ, 1, 1] i → field p y i ≤ 0) := by
  intro y hy i
  have l0 : 0 ≤ y 0 := hy.1 0
  have l1 : 0 ≤ y 1 := hy.1 1
  have l2 : 0 ≤ y 2 := hy.1 2
  have u0 : y 0 ≤ 1 + p.βk * p.κ := hy.2 0
  have u1 : y 1 ≤ 1 := hy.2 1
  have u2 : y 2 ≤ 1 := hy.2 2
  have hβk := p.βk_pos
  have hβb := p.βb_pos
  have hκ := p.one_le_κ
  have hε := p.ε_pos
  have hδ := p.δz_pos
  have hρ := p.ρz_pos
  have hθb := p.θb_pos
  have hθz := p.θz_pos
  have hHb : 0 < 1 / (1 + (p.θb * y 2) ^ p.hb) := by positivity
  have hHb1 : 1 / (1 + (p.θb * y 2) ^ p.hb) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 0 ≤ (p.θb * y 2) ^ p.hb := by positivity
    linarith
  have hk : 0 ≤ p.βk * (p.κ - 1 + y 1) * y 1 :=
    mul_nonneg (mul_nonneg hβk.le (by linarith)) l1
  fin_cases i <;>
    simp only [field_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] <;>
    refine ⟨fun he => ?_, fun he => ?_⟩
  · rw [he]
    nlinarith
  · rw [he]
    have hkk : (p.κ - 1 + y 1) * y 1 ≤ p.κ := by nlinarith
    have : 0 ≤ p.βb * (1 - y 1) * (1 + p.βk * p.κ) :=
      mul_nonneg (mul_nonneg hβb.le (by linarith)) (by positivity)
    nlinarith
  · rw [he]
    exact mul_nonneg (by positivity) (by nlinarith)
  · rw [he]
    have : p.βb * (1 - 1) * y 0 - p.βk * (p.κ - 1 + 1) * 1 ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
  · rw [he]
    simp only [sub_zero, mul_one, zero_div, mul_zero]
    positivity
  · rw [he]
    simp only [sub_self, mul_zero, zero_mul, zero_sub, neg_nonpos]
    positivity

-- The three equations of a steady state.
private lemma steady_eqs {p : Params} {x : Fin 3 → ℝ} (hx : field p x = 0) :
    p.βb * (1 - x 1) * x 0 = p.βk * (p.κ - 1 + x 1) * x 1 ∧
      x 0 = 1 / (1 + (p.θb * x 2) ^ p.hb) ∧
      p.δz * (1 - x 2) * x 1 = p.ρz * (x 2 / (1 + (p.θz * x 1) ^ p.hz)) := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  simp only [field_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.zero_apply] at h0 h1 h2
  have hε := p.ε_pos
  have e1 : p.βb * (1 - x 1) * x 0 - p.βk * (p.κ - 1 + x 1) * x 1 = 0 :=
    (mul_eq_zero.1 h1).resolve_left (by positivity)
  exact ⟨by linarith, by linarith, by linarith⟩

-- Two steady states in `M` cannot have different BKI1 levels in increasing order.
private lemma not_lt_of_steady {p : Params} {x y : Fin 3 → ℝ}
    (hx : x ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1]) (hfx : field p x = 0)
    (hy : y ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1]) (hfy : field p y = 0) :
    ¬ x 1 < y 1 := by
  intro hlt
  obtain ⟨ex1, ex0, ex2⟩ := steady_eqs hfx
  obtain ⟨ey1, ey0, ey2⟩ := steady_eqs hfy
  have lx0 : 0 ≤ x 0 := hx.1 0
  have lx1 : 0 ≤ x 1 := hx.1 1
  have lx2 : 0 ≤ x 2 := hx.1 2
  have ux2 : x 2 ≤ 1 := hx.2 2
  have ly0 : 0 ≤ y 0 := hy.1 0
  have ly1 : 0 ≤ y 1 := hy.1 1
  have ly2 : 0 ≤ y 2 := hy.1 2
  have uy1 : y 1 ≤ 1 := hy.2 1
  have uy2 : y 2 ≤ 1 := hy.2 2
  have hβk := p.βk_pos
  have hβb := p.βb_pos
  have hκ := p.one_le_κ
  have hδ := p.δz_pos
  have hρ := p.ρz_pos
  have hθb := p.θb_pos
  have hθz := p.θz_pos
  have hy1 : y 1 < 1 := by
    rcases uy1.lt_or_eq with h | h
    · exact h
    · rw [h] at ey1
      nlinarith
  -- the binding balance makes `b` increase strictly with `k`
  have hb : x 0 < y 0 := by
    by_contra hge
    push Not at hge
    have h1 : p.βk * (p.κ - 1 + x 1) * x 1 < p.βk * (p.κ - 1 + y 1) * y 1 := by
      have : (p.κ - 1 + x 1) * x 1 < (p.κ - 1 + y 1) * y 1 := by
        nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < y 1 + x 1),
          mul_nonneg (by linarith : 0 ≤ p.κ - 1) (sub_pos.2 hlt).le]
      nlinarith [mul_lt_mul_of_pos_left this hβk]
    have h2 : p.βb * (1 - y 1) * y 0 ≤ p.βb * (1 - y 1) * x 0 :=
      mul_le_mul_of_nonneg_left hge (mul_nonneg hβb.le (by linarith))
    have h3 : p.βb * (1 - y 1) * x 0 ≤ p.βb * (1 - x 1) * x 0 := by
      nlinarith [mul_nonneg (mul_nonneg hβb.le lx0) (sub_nonneg.2 hlt.le)]
    linarith
  -- the BZR equation makes `z` increase with `k`
  have hz : x 2 ≤ y 2 := by
    by_contra hgt
    push Not at hgt
    have hgx : 0 < 1 + (p.θz * x 1) ^ p.hz := by positivity
    have hgy : 0 < 1 + (p.θz * y 1) ^ p.hz := by positivity
    have hpow : (p.θz * x 1) ^ p.hz ≤ (p.θz * y 1) ^ p.hz :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlt.le hθz.le) _
    -- clear the denominators
    rw [mul_div_assoc', eq_div_iff hgx.ne'] at ex2
    rw [mul_div_assoc', eq_div_iff hgy.ne'] at ey2
    have hdiff : 0 ≤ (x 2 - y 2) * x 1 + (1 - y 2) * (y 1 - x 1) :=
      add_nonneg (mul_nonneg (by linarith) lx1) (mul_nonneg (by linarith) (by linarith))
    have hl : p.δz * (1 - x 2) * x 1 ≤ p.δz * (1 - y 2) * y 1 := by
      nlinarith [mul_nonneg hδ.le hdiff]
    have hr : p.ρz * y 2 < p.ρz * x 2 := mul_lt_mul_of_pos_left hgt hρ
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ 1 - x 2)) lx1)
      (sub_nonneg.2 hpow), mul_nonneg (sub_nonneg.2 hl) hgy.le]
  -- BR synthesis decreases with `z`
  have hb' : y 0 ≤ x 0 := by
    rw [ex0, ey0]
    apply one_div_le_one_div_of_le (by positivity)
    have : (p.θb * x 2) ^ p.hb ≤ (p.θb * y 2) ^ p.hb :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hz hθb.le) _
    linarith
  linarith

private lemma eq_of_steady {p : Params} {x y : Fin 3 → ℝ}
    (hx : x ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1]) (hfx : field p x = 0)
    (hy : y ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1]) (hfy : field p y = 0) : x = y := by
  have hk : x 1 = y 1 :=
    le_antisymm (not_lt.1 (not_lt_of_steady hy hfy hx hfx))
      (not_lt.1 (not_lt_of_steady hx hfx hy hfy))
  obtain ⟨-, ex0, ex2⟩ := steady_eqs hfx
  obtain ⟨-, ey0, ey2⟩ := steady_eqs hfy
  have lx1 : 0 ≤ x 1 := hx.1 1
  have hδ := p.δz_pos
  have hρ := p.ρz_pos
  have hθz := p.θz_pos
  have hg : 0 < 1 + (p.θz * x 1) ^ p.hz := by positivity
  rw [← hk, mul_div_assoc', eq_div_iff hg.ne'] at ey2
  rw [mul_div_assoc', eq_div_iff hg.ne'] at ex2
  have hz : x 2 = y 2 := by
    have : (x 2 - y 2) * (p.δz * x 1 * (1 + (p.θz * x 1) ^ p.hz) + p.ρz) = 0 := by
      linear_combination ey2 - ex2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith [mul_nonneg (mul_nonneg hδ.le lx1) hg.le]
  have hb : x 0 = y 0 := by rw [ex0, ey0, hz]
  funext i
  fin_cases i
  · exact hb
  · exact hk
  · exact hz

-- The theorems of the page.

/-- **Well-posedness of the brassinosteroid signalling model.** Let $F$ be the vector field of the
brassinosteroid signalling model, whose entries are the right-hand sides of the equations for
$b$, $k$ and $z$, with any parameters as above, and let
$M = [0, 1 + \beta_k\kappa] \times [0, 1]^2$. For every initial value $x_0 \in M$ there is a
unique global $C^1$ solution $x(t)$, $t \ge 0$, of $\dot x = F(x)$ with $x(0) = x_0$, and it stays
in $M$; so $M$ is positively invariant.

Conventions: a solution has a derivative at every time $t \ge 0$; uniqueness is among all such
solutions with the same initial value.

Source: as stated on the repository page [Well-posedness, unique steady state and Hopf bifurcation
of a brassinosteroid signalling
model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/stochastic-biochemical-dynamics/stochastic-cell-biology-transport-and-inference/brassinosteroid-signalling-pathway-models/well-posedness-unique-steady-state-and-hopf-bifurcation-of-the-br-signalling-model.md),
which credits [Henry R. Allen, Mariya Ptashnyk, *Mathematical Modelling and Analysis of the
Brassinosteroid and Gibberellin Signalling Pathways and their Interactions* (Theorem 1
(well-posedness, Appendix 2.1))][allen2017mathematical] (not read; unverified). -/
theorem wellPosed (p : Params) {x₀ : Fin 3 → ℝ}
    (hx₀ : x₀ ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1]) :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧ IsForwardSolution (field p) x ∧ ContDiffOn ℝ 1 x (Ici 0) ∧
      (∀ t, 0 ≤ t → x t ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1]) ∧
      ∀ y : ℝ → Fin 3 → ℝ, y 0 = x₀ → IsForwardSolution (field p) y → ∀ t, 0 ≤ t → y t = x t := by
  obtain ⟨K, hK⟩ := (contDiffOn_field p).exists_lipschitzOnWith one_ne_zero (convex_Icc _ _)
    isCompact_Icc
  have hθb := p.θb_pos
  have hθz := p.θz_pos
  have hc : 0 < 1 / (p.θb + p.θz + 1) := by positivity
  have hMbox : Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1] ⊆
      Icc (fun _ => -(1 / (p.θb + p.θz + 1))) (fun _ => 1 + p.βk * p.κ + 1) :=
    fun v hv => mem_box_of_mem hv (by rw [dist_self]; exact hc.le)
  have hlohi : (0 : Fin 3 → ℝ) ≤ ![1 + p.βk * p.κ, 1, 1] := by
    have := mul_pos p.βk_pos (zero_lt_one.trans_le p.one_le_κ)
    intro i
    fin_cases i <;> simp
    linarith
  obtain ⟨x, hx0, hxM, hx⟩ :=
    exists_forward_solution_in_Icc hlohi (hK.mono hMbox) (inward p) 0 hx₀
  refine ⟨x, hx0, fun t ht => hx t ht, ?_, fun t ht => hxM t ht, ?_⟩
  · -- the derivative `F (x t)` is continuous in `t`
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht => (hx t ht).differentiableAt.differentiableWithinAt, ?_⟩
    refine ContinuousOn.congr ?_ fun t ht =>
      (hx t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
    exact (contDiffOn_field p).continuousOn.comp
      (fun t ht => (hx t ht).continuousAt.continuousWithinAt) fun t ht => hMbox (hxM t ht)
  · intro y hy0 hy t ht
    -- the set of times up to `t` where `y` and `x` agree is all of `[0, t]`
    have key : Icc 0 t ⊆ {s | y s = x s} := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by simp [hy0, hx0]) ?_
      · have hcont : ContinuousOn (fun s => y s - x s) (Icc 0 t) := fun s hs =>
          ((hy s hs.1).continuousAt.sub (hx s hs.1).continuousAt).continuousWithinAt
        convert hcont.preimage_isClosed_of_isClosed isClosed_Icc
          (isClosed_singleton (x := (0 : Fin 3 → ℝ))) using 1
        ext s
        simp [sub_eq_zero, and_comm]
      · rintro s ⟨hs, hs0, -⟩
        have hxs : x s ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1] := hxM s hs0
        have hev : ∀ᶠ u in nhds s, y u ∈ Metric.closedBall (x s) (1 / (p.θb + p.θz + 1)) := by
          have hmem : Metric.closedBall (x s) (1 / (p.θb + p.θz + 1)) ∈ nhds (y s) := by
            rw [show y s = x s from hs]
            exact Metric.closedBall_mem_nhds _ hc
          exact (hy s hs0).continuousAt.eventually_mem hmem
        obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
        have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => field p)
          (s := fun _ => Icc (fun _ => -(1 / (p.θb + p.θz + 1))) (fun _ => 1 + p.βk * p.κ + 1))
          (a := s) (b := s + η / 2) (fun _ _ => hK)
          (fun u hu => (hy u (hs0.trans hu.1)).continuousAt.continuousWithinAt)
          (fun u hu => (hy u (hs0.trans hu.1)).hasDerivWithinAt)
          (fun u hu => mem_box_of_mem hxs (hball (by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
            linarith [hu.2])))
          (fun u hu => (hx u (hs0.trans hu.1)).continuousAt.continuousWithinAt)
          (fun u hu => (hx u (hs0.trans hu.1)).hasDerivWithinAt)
          (fun u hu => hMbox (hxM u (hs0.trans hu.1))) hs
        filter_upwards [Ioo_mem_nhdsGT (by linarith : s < s + η / 2)] with u hu
        exact heq ⟨hu.1.le, hu.2.le⟩
    exact key ⟨ht, le_rfl⟩

/-- **The brassinosteroid signalling model has a unique steady state.** Let $F$ be the vector field
of the brassinosteroid signalling model, whose entries are the right-hand sides of the equations
for $b$, $k$ and $z$, with any parameters as above, and let
$M = [0, 1 + \beta_k\kappa] \times [0, 1]^2$. For every parameter set the system has exactly one
steady state $(b^*, k^*, z^*) \in M$, that is, exactly one $x^* \in M$ with $F(x^*) = 0$.

Source: as stated on the repository page [Well-posedness, unique steady state and Hopf bifurcation
of a brassinosteroid signalling
model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/stochastic-biochemical-dynamics/stochastic-cell-biology-transport-and-inference/brassinosteroid-signalling-pathway-models/well-posedness-unique-steady-state-and-hopf-bifurcation-of-the-br-signalling-model.md),
which credits [Henry R. Allen, Mariya Ptashnyk, *Mathematical Modelling and Analysis of the
Brassinosteroid and Gibberellin Signalling Pathways and their Interactions* (Theorem 2 (unique
steady state, Appendix 2.2))][allen2017mathematical] (not read; unverified). -/
theorem existsUnique_steadyState (p : Params) :
    ∃! x : Fin 3 → ℝ, x ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1] ∧ field p x = 0 := by
  have hβk := p.βk_pos
  have hβb := p.βb_pos
  have hκ := p.one_le_κ
  have hε := p.ε_pos
  have hδ := p.δz_pos
  have hρ := p.ρz_pos
  have hθb := p.θb_pos
  have hθz := p.θz_pos
  -- `z` as a function of `k`, from the BZR equation
  have hZ : ∀ k : ℝ, 0 ≤ k →
      0 ≤ p.δz * k / (p.δz * k + p.ρz * (1 / (1 + (p.θz * k) ^ p.hz))) ∧
        p.δz * k / (p.δz * k + p.ρz * (1 / (1 + (p.θz * k) ^ p.hz))) ≤ 1 := by
    intro k hk
    have hd : 0 < p.δz * k + p.ρz * (1 / (1 + (p.θz * k) ^ p.hz)) := by positivity
    refine ⟨by positivity, (div_le_one hd).2 ?_⟩
    have : 0 ≤ p.ρz * (1 / (1 + (p.θz * k) ^ p.hz)) := by positivity
    linarith
  -- the binding balance, with `b` read off the BR equation
  have hcont : ContinuousOn (fun k : ℝ => p.βk * (p.κ - 1 + k) * k - p.βb * (1 - k) *
      (1 / (1 + (p.θb * (p.δz * k / (p.δz * k + p.ρz * (1 / (1 + (p.θz * k) ^ p.hz))))) ^
        p.hb))) (Icc 0 1) := by
    fun_prop (disch := (intro k hk; have := hk.1; positivity))
  have hΦ0 : p.βk * (p.κ - 1 + 0) * 0 - p.βb * (1 - 0) *
      (1 / (1 + (p.θb * (p.δz * 0 / (p.δz * 0 + p.ρz * (1 / (1 + (p.θz * 0) ^ p.hz))))) ^
        p.hb)) ≤ 0 := by
    have : 0 ≤ 1 / (1 + (p.θb * (p.δz * 0 / (p.δz * 0 + p.ρz * (1 / (1 + (p.θz * 0) ^ p.hz))))) ^
        p.hb) := by positivity
    nlinarith [mul_nonneg hβb.le this]
  have hΦ1 : 0 ≤ p.βk * (p.κ - 1 + 1) * 1 - p.βb * (1 - 1) *
      (1 / (1 + (p.θb * (p.δz * 1 / (p.δz * 1 + p.ρz * (1 / (1 + (p.θz * 1) ^ p.hz))))) ^
        p.hb)) := by
    nlinarith [mul_pos hβk (zero_lt_one.trans_le hκ)]
  obtain ⟨k, hk, hΦk⟩ := intermediate_value_Icc zero_le_one hcont ⟨hΦ0, hΦ1⟩
  simp only at hΦk
  have hk0 : 0 ≤ k := hk.1
  have hk1 : k < 1 := by
    rcases hk.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hΦk
      simp only [sub_self, mul_zero, zero_mul, sub_zero, mul_one] at hΦk
      nlinarith
  obtain ⟨hz0, hz1⟩ := hZ k hk.1
  set z := p.δz * k / (p.δz * k + p.ρz * (1 / (1 + (p.θz * k) ^ p.hz))) with hz
  have hsteady : field p ![1 / (1 + (p.θb * z) ^ p.hb), k, z] = 0 := by
    have hg : 0 < 1 + (p.θz * k) ^ p.hz := by positivity
    have hd : 0 < p.δz * k + p.ρz * (1 / (1 + (p.θz * k) ^ p.hz)) := by positivity
    funext i
    fin_cases i <;>
      simp only [field_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    · linarith
    · rw [mul_eq_zero]
      right
      linarith
    · have key : z * (p.δz * k + p.ρz * (1 / (1 + (p.θz * k) ^ p.hz))) = p.δz * k := by
        rw [hz]
        exact div_mul_cancel₀ _ hd.ne'
      linear_combination -key
  have hmem : ![1 / (1 + (p.θb * z) ^ p.hb), k, z] ∈
      Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1] := by
    have hb0 : 0 ≤ 1 / (1 + (p.θb * z) ^ p.hb) := by positivity
    have hb1 : 1 / (1 + (p.θb * z) ^ p.hb) ≤ 1 + p.βk * p.κ := by
      have h1 : 1 / (1 + (p.θb * z) ^ p.hb) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : 0 ≤ (p.θb * z) ^ p.hb := by positivity
        linarith
      have := mul_pos hβk (zero_lt_one.trans_le hκ)
      linarith
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
      simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hb0
    · exact hk0
    · exact hz0
    · exact hb1
    · exact hk.2
    · exact hz1
  exact ⟨_, ⟨hmem, hsteady⟩, fun y hy => eq_of_steady hy.1 hy.2 hmem hsteady⟩

/-- **Linearization of the brassinosteroid signalling model at its steady state.** Let $F$ be the
vector field of the brassinosteroid signalling model, whose entries are the right-hand sides of
the equations for $b$, $k$ and $z$, with any parameters as above, let $x^*$ be its steady state in
$M = [0, 1 + \beta_k\kappa] \times [0, 1]^2$, and let $J$ be the Jacobian matrix of $F$ at $x^*$,
the matrix of the linearization. Then:

1. the characteristic polynomial of $J$ is a cubic $\lambda^3 + a_2\lambda^2 + a_1\lambda + a_0$;
2. the steady state is linearly stable, that is, all eigenvalues of $J$ have negative real part,
   exactly when the Routh–Hurwitz conditions $a_2 > 0$, $a_0 > 0$, $a_2 a_1 - a_0 > 0$ hold;
3. these conditions imply local asymptotic stability, in exponential form: there are
   $\delta, C, \alpha > 0$ such that every initial value $x_0$ with
   $\lVert x_0 - x^* \rVert < \delta$ starts a global solution, and every global solution from
   such an $x_0$ satisfies $\lVert x(t) - x^* \rVert \le C e^{-\alpha t} \lVert x_0 - x^* \rVert$
   for all $t \ge 0$;
4. on the boundary $a_2 a_1 = a_0$ of these conditions, with $a_2 > 0$ and $a_0 > 0$, the
   linearization has the purely imaginary pair of eigenvalues $\pm i\sqrt{a_1}$, with $a_1 > 0$.

Conventions: norms on $\mathbb{R}^3$ are maximum norms; a global solution has a derivative at
every time $t \ge 0$.

Items 2 and 3 rest on the Routh–Hurwitz test and on Lyapunov's indirect method.

Source: as stated on the repository page [Well-posedness, unique steady state and Hopf bifurcation
of a brassinosteroid signalling
model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/stochastic-biochemical-dynamics/stochastic-cell-biology-transport-and-inference/brassinosteroid-signalling-pathway-models/well-posedness-unique-steady-state-and-hopf-bifurcation-of-the-br-signalling-model.md),
which credits [Henry R. Allen, Mariya Ptashnyk, *Mathematical Modelling and Analysis of the
Brassinosteroid and Gibberellin Signalling Pathways and their Interactions* (Theorem 3 and
Section 4.1 (linearized stability and Hopf bifurcation))][allen2017mathematical] (not read;
unverified). -/
theorem linearization (p : Params) {xs : Fin 3 → ℝ}
    (hxs : xs ∈ Icc (0 : Fin 3 → ℝ) ![1 + p.βk * p.κ, 1, 1]) (hfxs : field p xs = 0)
    (J : Matrix (Fin 3) (Fin 3) ℝ)
    (hJ : J = LinearMap.toMatrix' (fderiv ℝ (field p) xs : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)) :
    ∃ a₂ a₁ a₀ : ℝ, J.charpoly = X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ ∧
      (J.IsHurwitz ↔ 0 < a₂ ∧ 0 < a₀ ∧ a₀ < a₂ * a₁) ∧
      (0 < a₂ → 0 < a₀ → a₀ < a₂ * a₁ →
        ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x₀ : Fin 3 → ℝ, ‖x₀ - xs‖ < δ →
          (∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧ IsForwardSolution (field p) x) ∧
          ∀ x : ℝ → Fin 3 → ℝ, IsForwardSolution (field p) x → x 0 = x₀ →
            ∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * Real.exp (-(α * t)) * ‖x₀ - xs‖) ∧
      (0 < a₂ → 0 < a₀ → a₀ = a₂ * a₁ → 0 < a₁ ∧
        ((Real.sqrt a₁ : ℂ) * Complex.I) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ∧
        -((Real.sqrt a₁ : ℂ) * Complex.I) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ))) := by
  have hcubic : J.charpoly = X ^ 3 + C (J.charpoly.coeff 2) * X ^ 2 +
      C (J.charpoly.coeff 1) * X + C (J.charpoly.coeff 0) := by
    obtain ⟨h2, h1, h0⟩ := Matrix.charpoly_coeff_fin_three J
    rw [h2, h1, h0, Matrix.charpoly_fin_three]
    simp only [map_neg]
    ring
  have hH := Matrix.isHurwitz_iff_charpoly_coeff_fin_three J
  obtain ⟨a₂, ha₂⟩ : ∃ a, J.charpoly.coeff 2 = a := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a, J.charpoly.coeff 1 = a := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a, J.charpoly.coeff 0 = a := ⟨_, rfl⟩
  rw [ha₂, ha₁, ha₀] at hcubic hH
  -- Item 2 is the Routh–Hurwitz test `Matrix.isHurwitz_iff_charpoly_coeff_fin_three` applied to
  -- `J`; item 3 follows from it by Lyapunov's indirect method,
  -- `LinearizedStability.exists_solution_and_decay_of_contDiffAt`: a `C¹` vector field whose
  -- Jacobian at a zero has only eigenvalues with negative real part is locally exponentially
  -- stable there.
  refine ⟨a₂, a₁, a₀, hcubic, hH, fun h2 h0 h20 => ?_, fun h2 h0 h20 => ?_⟩
  · have l1 : 0 ≤ xs 1 := hxs.1 1
    have l2 : 0 ≤ xs 2 := hxs.1 2
    have hθb := p.θb_pos
    have hθz := p.θz_pos
    have hC : ContDiffAt ℝ 1 (field p) xs := contDiffAt_field p (by positivity) (by positivity)
    have hJ' : HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) xs := by
      rw [hJ, Matrix.toLin'_toMatrix']
      convert (hC.differentiableAt one_ne_zero).hasFDerivAt using 1
      exact ContinuousLinearMap.ext fun _ => rfl
    exact LinearizedStability.exists_solution_and_decay_of_contDiffAt hfxs hJ'
      (hH.2 ⟨h2, h0, h20⟩) hC
  · have ha1 : 0 < a₁ := by
      by_contra h
      push Not at h
      nlinarith
    have hs : ((Real.sqrt a₁ : ℝ) : ℂ) ^ 2 = (a₁ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt ha1.le]
    have h0' : (a₀ : ℂ) = (a₂ : ℂ) * (a₁ : ℂ) := by
      rw [h20, Complex.ofReal_mul]
    refine ⟨ha1, ?_, ?_⟩ <;>
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, IsRoot, eval_map,
        hcubic] <;>
      simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, Complex.coe_algebraMap]
    · linear_combination ((Real.sqrt a₁ : ℂ) ^ 3 * Complex.I + (a₂ : ℂ) * (Real.sqrt a₁ : ℂ) ^ 2) *
        Complex.I_sq - ((Real.sqrt a₁ : ℂ) * Complex.I + (a₂ : ℂ)) * hs + h0'
    · linear_combination (-(Real.sqrt a₁ : ℂ) ^ 3 * Complex.I + (a₂ : ℂ) * (Real.sqrt a₁ : ℂ) ^ 2) *
        Complex.I_sq + ((Real.sqrt a₁ : ℂ) * Complex.I - (a₂ : ℂ)) * hs + h0'

end Domains.Biology.SystemsBiology.BrassinosteroidSignalling
