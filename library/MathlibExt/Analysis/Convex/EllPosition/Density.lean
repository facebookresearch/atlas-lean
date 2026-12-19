/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.Basic
public import MathlibExt.Analysis.Convex.EllPosition.TrigClass
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Density of trigonometric polynomials in `L²` of the standard Gaussian measure

Trigonometric polynomials `x ↦ ∑ⱼ (cos ⟪x, tⱼ⟫ • aⱼ + sin ⟪x, tⱼ⟫ • bⱼ)` are dense in
`L²(γ; E)`, `γ` the standard Gaussian measure on a finite-dimensional real inner product space
`E`. The proof: a real function `g ∈ L¹(γ)` orthogonal to every `cos ⟪·, t⟫` and `sin ⟪·, t⟫`
gives two finite measures `g⁺ γ` and `g⁻ γ` with the same characteristic function, hence
`g = 0` almost everywhere.
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Module Complex
open scoped RealInnerProductSpace ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace TrigPoly

/-- **Sum of two trigonometric polynomials.** Let $E$ be any type. A trigonometric polynomial on $E$
is the data of a number $m \ge 0$ of terms and, for $1 \le j \le m$, a frequency $t_j \in E$, a
cosine coefficient $a_j \in E$ and a sine coefficient $b_j \in E$. The sum of $G$ (with $m$ terms)
and $H$ (with $m'$ terms) is the trigonometric polynomial with $m + m'$ terms whose frequencies and
coefficients are those of $G$ followed by those of $H$; the construction uses no structure on $E$.
When $E$ is a real inner product space, $G$ defines the function $G(x) = \sum_j (\cos\langle x,
t_j\rangle \, a_j + \sin\langle x, t_j\rangle \, b_j)$, and the sum defines $x \mapsto G(x) + H(x)$
(proved below).

Source: defined here. -/
def add (G H : TrigPoly E) : TrigPoly E :=
  ⟨G.m + H.m, Fin.append G.freq H.freq, Fin.append G.cosCoef H.cosCoef,
    Fin.append G.sinCoef H.sinCoef⟩

/-- **Scalar multiple of a trigonometric polynomial.** Let $E$ be a real inner product space; only
its structure of real vector space is used. A trigonometric polynomial on $E$ is the data of a
number $m \ge 0$ of terms and, for $1 \le j \le m$, a frequency $t_j \in E$, a cosine coefficient
$a_j \in E$ and a sine coefficient $b_j \in E$. For a real number $c$ and a trigonometric polynomial
$G$, this is the trigonometric polynomial with the frequencies of $G$ and with coefficients $c a_j$
and $c b_j$. As $G$ defines the function $G(x) = \sum_j (\cos\langle x, t_j\rangle \, a_j +
\sin\langle x, t_j\rangle \, b_j)$, the result defines $x \mapsto c \, G(x)$ (proved below).

Source: defined here. -/
def smul (c : ℝ) (G : TrigPoly E) : TrigPoly E :=
  ⟨G.m, G.freq, fun j ↦ c • G.cosCoef j, fun j ↦ c • G.sinCoef j⟩

/-- **The zero trigonometric polynomial.** Let $E$ be any type. A trigonometric polynomial on $E$ is
the data of a number $m \ge 0$ of terms and, for $1 \le j \le m$, a frequency $t_j \in E$, a cosine
coefficient $a_j \in E$ and a sine coefficient $b_j \in E$. This is the trigonometric polynomial
with no terms ($m = 0$); it uses no structure on $E$. When $E$ is a real inner product space, it
defines the zero function (proved below).

Source: defined here. -/
def zero : TrigPoly E := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0⟩

/-- **A cosine monomial.** Let $E$ be a normed abelian group; only its zero element is used. A
trigonometric polynomial on $E$ is the data of a number $m \ge 0$ of terms and, for $1 \le j \le m$,
a frequency $t_j \in E$, a cosine coefficient $a_j \in E$ and a sine coefficient $b_j \in E$. For
$t, v \in E$ this is the trigonometric polynomial with one term, of frequency $t$, cosine
coefficient $v$ and sine coefficient $0$. When $E$ is a real inner product space, it defines the
function $x \mapsto \cos\langle x, t\rangle \, v$ (proved below).

Source: defined here. -/
def cosMono (t v : E) : TrigPoly E := ⟨1, fun _ ↦ t, fun _ ↦ v, fun _ ↦ 0⟩

/-- **A sine monomial.** Let $E$ be a normed abelian group; only its zero element is used. A
trigonometric polynomial on $E$ is the data of a number $m \ge 0$ of terms and, for $1 \le j \le m$,
a frequency $t_j \in E$, a cosine coefficient $a_j \in E$ and a sine coefficient $b_j \in E$. For
$t, v \in E$ this is the trigonometric polynomial with one term, of frequency $t$, cosine
coefficient $0$ and sine coefficient $v$. When $E$ is a real inner product space, it defines the
function $x \mapsto \sin\langle x, t\rangle \, v$ (proved below).

Source: defined here. -/
def sinMono (t v : E) : TrigPoly E := ⟨1, fun _ ↦ t, fun _ ↦ 0, fun _ ↦ v⟩

/-- **Evaluation of a sum of trigonometric polynomials.** Let $E$ be a real inner product space. A
trigonometric polynomial $G$ on $E$ is given by frequencies $t_j \in E$ and cosine and sine
coefficients $a_j, b_j \in E$ ($1 \le j \le m$), and defines the function $G(x) = \sum_j
(\cos\langle x, t_j\rangle \, a_j + \sin\langle x, t_j\rangle \, b_j)$. The sum of two trigonometric
polynomials $G$ and $H$ (the concatenation of their terms) takes the value $G(x) + H(x)$ at every
$x \in E$. -/
theorem eval_add (G H : TrigPoly E) (x : E) : (G.add H).eval x = G.eval x + H.eval x := by
  change ∑ j : Fin (G.m + H.m), (Real.cos ⟪x, Fin.append G.freq H.freq j⟫ •
      Fin.append G.cosCoef H.cosCoef j + Real.sin ⟪x, Fin.append G.freq H.freq j⟫ •
        Fin.append G.sinCoef H.sinCoef j) = G.eval x + H.eval x
  rw [Fin.sum_univ_add]
  simp [eval, Fin.append_left, Fin.append_right]

/-- **Evaluation of a scalar multiple of a trigonometric polynomial.** Let $E$ be a real inner
product space. A trigonometric polynomial $G$ on $E$ is given by frequencies $t_j \in E$ and cosine
and sine coefficients $a_j, b_j \in E$ ($1 \le j \le m$), and defines the function $G(x) = \sum_j
(\cos\langle x, t_j\rangle \, a_j + \sin\langle x, t_j\rangle \, b_j)$. For a real number $c$, the
trigonometric polynomial with the frequencies of $G$ and coefficients $c a_j$, $c b_j$ takes the
value $c \, G(x)$ at every $x \in E$. -/
theorem eval_smul (c : ℝ) (G : TrigPoly E) (x : E) : (G.smul c).eval x = c • G.eval x := by
  simp only [eval, smul, Finset.smul_sum, smul_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm c (Real.cos _), smul_comm c (Real.sin _)]

/-- **Evaluation of the zero trigonometric polynomial.** Let $E$ be a real inner product space. A
trigonometric polynomial $G$ on $E$ is given by frequencies $t_j \in E$ and cosine and sine
coefficients $a_j, b_j \in E$ ($1 \le j \le m$), and defines the function $G(x) = \sum_j
(\cos\langle x, t_j\rangle \, a_j + \sin\langle x, t_j\rangle \, b_j)$. The trigonometric polynomial
with no terms takes the value $0$ everywhere. -/
theorem eval_zero (x : E) : (zero : TrigPoly E).eval x = 0 := by
  unfold eval zero
  exact Fin.sum_univ_zero _

/-- **Evaluation of a cosine monomial.** Let $E$ be a real inner product space. A trigonometric
polynomial $G$ on $E$ is given by frequencies $t_j \in E$ and cosine and sine coefficients
$a_j, b_j \in E$ ($1 \le j \le m$), and defines the function $G(x) = \sum_j (\cos\langle x,
t_j\rangle \, a_j + \sin\langle x, t_j\rangle \, b_j)$. For $t, v \in E$, the one-term trigonometric
polynomial with frequency $t$, cosine coefficient $v$ and sine coefficient $0$ is the function
$x \mapsto \cos\langle x, t\rangle \, v$. -/
theorem eval_cosMono (t v x : E) : (cosMono t v).eval x = Real.cos ⟪x, t⟫ • v := by
  change ∑ _j : Fin 1, (Real.cos ⟪x, t⟫ • v + Real.sin ⟪x, t⟫ • (0 : E)) = _
  simp

/-- **Evaluation of a sine monomial.** Let $E$ be a real inner product space. A trigonometric
polynomial $G$ on $E$ is given by frequencies $t_j \in E$ and cosine and sine coefficients
$a_j, b_j \in E$ ($1 \le j \le m$), and defines the function $G(x) = \sum_j (\cos\langle x,
t_j\rangle \, a_j + \sin\langle x, t_j\rangle \, b_j)$. For $t, v \in E$, the one-term trigonometric
polynomial with frequency $t$, cosine coefficient $0$ and sine coefficient $v$ is the function
$x \mapsto \sin\langle x, t\rangle \, v$. -/
theorem eval_sinMono (t v x : E) : (sinMono t v).eval x = Real.sin ⟪x, t⟫ • v := by
  change ∑ _j : Fin 1, (Real.cos ⟪x, t⟫ • (0 : E) + Real.sin ⟪x, t⟫ • v) = _
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Square-integrability of trigonometric polynomials.** Let $E$ be a finite-dimensional real
inner product space and $\gamma$ the standard Gaussian measure on $E$, where $E$ carries its Borel
$\sigma$-algebra: the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$,
where $n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal
basis volume $1$. A trigonometric polynomial $G$ on $E$ is given by frequencies $t_j \in E$ and
cosine and sine coefficients $a_j, b_j \in E$ ($1 \le j \le m$), and defines the function $G(x) =
\sum_j (\cos\langle x, t_j\rangle \, a_j + \sin\langle x, t_j\rangle \, b_j)$. Every trigonometric
polynomial is square-integrable with respect to $\gamma$: the function $G$ is $\gamma$-almost
everywhere strongly measurable and $x \mapsto \lVert G(x)\rVert^2$ is $\gamma$-integrable. -/
theorem memLp_eval (G : TrigPoly E) : MemLp G.eval 2 (stdGaussian E) :=
  MemLp.of_bound G.continuous_eval.aestronglyMeasurable _ (ae_of_all _ G.norm_eval_le)

/-- **A trigonometric polynomial as an element of $L^2$.** Let $E$ be a finite-dimensional real
inner product space and $\gamma$ the standard Gaussian measure on $E$, where $E$ carries its Borel
$\sigma$-algebra: the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$,
where $n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal
basis volume $1$. Write $L^2(\gamma; E)$ for the Hilbert space of classes, modulo equality
$\gamma$-almost everywhere, of $\gamma$-almost everywhere strongly measurable functions
$F : E \to E$ such that $x \mapsto \lVert F(x)\rVert^2$ is $\gamma$-integrable. A trigonometric
polynomial $G$ on $E$ is given by frequencies $t_j \in E$ and cosine and sine coefficients
$a_j, b_j \in E$ ($1 \le j \le m$), and defines the function $G(x) = \sum_j (\cos\langle x,
t_j\rangle \, a_j + \sin\langle x, t_j\rangle \, b_j)$. This is the class in $L^2(\gamma; E)$ of the
function defined by a trigonometric polynomial.

Source: defined here. -/
noncomputable def toL2 (G : TrigPoly E) : Lp E 2 (stdGaussian E) := (memLp_eval G).toLp _

end TrigPoly

variable (E) in
/-- **The subspace of trigonometric polynomials.** Let $E$ be a finite-dimensional real inner
product space and $\gamma$ the standard Gaussian measure on $E$, where $E$ carries its Borel
$\sigma$-algebra: the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$,
where $n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal
basis volume $1$. Write $L^2(\gamma; E)$ for the Hilbert space of classes, modulo equality
$\gamma$-almost everywhere, of $\gamma$-almost everywhere strongly measurable functions
$F : E \to E$ such that $x \mapsto \lVert F(x)\rVert^2$ is $\gamma$-integrable. A trigonometric
polynomial $G$ on $E$ is given by frequencies $t_j \in E$ and cosine and sine coefficients
$a_j, b_j \in E$ ($1 \le j \le m$), and defines the function $G(x) = \sum_j (\cos\langle x,
t_j\rangle \, a_j + \sin\langle x, t_j\rangle \, b_j)$. This is the linear subspace of
$L^2(\gamma; E)$ formed by the classes of trigonometric polynomials; it is closed under sums and
real multiples by the two constructions above.

Source: defined here. -/
noncomputable def trigSubmodule [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Submodule ℝ (Lp E 2 (stdGaussian E)) where
  carrier := Set.range TrigPoly.toL2
  add_mem' := by
    rintro _ _ ⟨G, rfl⟩ ⟨H, rfl⟩
    refine ⟨G.add H, ?_⟩
    unfold TrigPoly.toL2
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ TrigPoly.eval_add G H x)
  zero_mem' := by
    refine ⟨TrigPoly.zero, ?_⟩
    have h0 : MemLp (0 : E → E) 2 (stdGaussian E) := MemLp.zero
    change (TrigPoly.memLp_eval TrigPoly.zero).toLp _ = 0
    rw [MemLp.toLp_congr (TrigPoly.memLp_eval TrigPoly.zero) h0
      (ae_of_all _ fun x ↦ TrigPoly.eval_zero x)]
    exact MemLp.toLp_zero h0
  smul_mem' := by
    rintro c _ ⟨G, rfl⟩
    refine ⟨G.smul c, ?_⟩
    change (TrigPoly.memLp_eval (G.smul c)).toLp _ = c • (TrigPoly.memLp_eval G).toLp _
    calc (TrigPoly.memLp_eval (G.smul c)).toLp _
        = ((TrigPoly.memLp_eval G).const_smul c).toLp (c • G.eval) :=
          MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ TrigPoly.eval_smul c G x)
      _ = c • (TrigPoly.memLp_eval G).toLp _ := MemLp.toLp_const_smul c _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Vanishing of an integrable function with zero trigonometric moments.** Let $E$ be a
finite-dimensional real inner product space and $\gamma$ the standard Gaussian measure on $E$, where
$E$ carries its Borel $\sigma$-algebra: the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with respect to the Lebesgue measure
that gives the unit cube of an orthonormal basis volume $1$. Let $g : E \to \mathbb{R}$ be
measurable and $\gamma$-integrable, and suppose that
$\int_E \cos\langle x, t\rangle \, g(x) \, d\gamma(x) = 0$ and
$\int_E \sin\langle x, t\rangle \, g(x) \, d\gamma(x) = 0$ for every $t \in E$. Then $g = 0$ almost
everywhere with respect to $\gamma$. -/
theorem ae_eq_zero_of_integral_trig {g : E → ℝ} (hgm : Measurable g)
    (hg : Integrable g (stdGaussian E))
    (hc : ∀ t, ∫ x, Real.cos ⟪x, t⟫ * g x ∂(stdGaussian E) = 0)
    (hs : ∀ t, ∫ x, Real.sin ⟪x, t⟫ * g x ∂(stdGaussian E) = 0) :
    g =ᵐ[stdGaussian E] 0 := by
  set γ := stdGaussian E
  let νp := γ.withDensity fun x ↦ ((g x).toNNReal : ℝ≥0∞)
  let νm := γ.withDensity fun x ↦ ((-g x).toNNReal : ℝ≥0∞)
  have hfp : IsFiniteMeasure νp := isFiniteMeasure_withDensity_ofReal hg.2
  have hfm : IsFiniteMeasure νm := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hcexp : ∀ t : E, Integrable (fun x : E ↦ (g x : ℂ) * cexp (⟪x, t⟫ * I)) γ := by
    intro t
    refine (hg.ofReal (𝕜 := ℂ)).mul_bdd (c := 1) ?_ ?_
    · exact (by fun_prop : Continuous fun x : E ↦ cexp (⟪x, t⟫ * I)).aestronglyMeasurable
    · exact ae_of_all _ fun x ↦ by rw [Complex.norm_exp_ofReal_mul_I]
  have hzero : ∀ t : E, ∫ x, (g x : ℂ) * cexp (⟪x, t⟫ * I) ∂γ = 0 := by
    intro t
    apply Complex.ext
    · rw [← RCLike.re_to_complex, ← integral_re (hcexp t)]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Complex.zero_re]
      rw [← hc t]
      exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    · rw [← RCLike.im_to_complex, ← integral_im (hcexp t)]
      simp only [RCLike.im_to_complex, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
        Complex.zero_im]
      rw [← hs t]
      exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hchar : charFun νp = charFun νm := by
    funext t
    have hp : charFun νp t = ∫ x, (((g x).toNNReal : ℝ) : ℂ) * cexp (⟪x, t⟫ * I) ∂γ := by
      rw [charFun_apply, integral_withDensity_eq_integral_smul
        (f := fun x ↦ (g x).toNNReal) hgm.real_toNNReal]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp only [NNReal.smul_def, Complex.real_smul])
    have hm : charFun νm t = ∫ x, (((-g x).toNNReal : ℝ) : ℂ) * cexp (⟪x, t⟫ * I) ∂γ := by
      rw [charFun_apply, integral_withDensity_eq_integral_smul
        (f := fun x ↦ (-g x).toNNReal) hgm.neg.real_toNNReal]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp only [NNReal.smul_def, Complex.real_smul])
    have hip : Integrable (fun x : E ↦ (((g x).toNNReal : ℝ) : ℂ) * cexp (⟪x, t⟫ * I)) γ := by
      refine (hg.real_toNNReal.ofReal (𝕜 := ℂ)).mul_bdd (c := 1) ?_ ?_
      · exact (by fun_prop : Continuous fun x : E ↦ cexp (⟪x, t⟫ * I)).aestronglyMeasurable
      · exact ae_of_all _ fun x ↦ by rw [Complex.norm_exp_ofReal_mul_I]
    have him : Integrable (fun x : E ↦ (((-g x).toNNReal : ℝ) : ℂ) * cexp (⟪x, t⟫ * I)) γ := by
      refine (hg.neg.real_toNNReal.ofReal (𝕜 := ℂ)).mul_bdd (c := 1) ?_ ?_
      · exact (by fun_prop : Continuous fun x : E ↦ cexp (⟪x, t⟫ * I)).aestronglyMeasurable
      · exact ae_of_all _ fun x ↦ by rw [Complex.norm_exp_ofReal_mul_I]
    rw [hp, hm, ← sub_eq_zero, ← integral_sub hip him, ← hzero t]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    rw [← sub_mul, Real.coe_toNNReal', Real.coe_toNNReal', ← Complex.ofReal_sub,
      max_zero_sub_max_neg_zero_eq_self]
  have heq : νp = νm := Measure.ext_of_charFun hchar
  have hae := (withDensity_eq_iff (μ := γ) (by fun_prop) (by fun_prop)
    (by
      have := hfp.measure_univ_lt_top
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
      exact this.ne)).1 heq
  filter_upwards [hae] with x hx
  simp only [ENNReal.coe_inj] at hx
  rcases le_total 0 (g x) with h | h
  · have : (-g x).toNNReal = 0 := Real.toNNReal_eq_zero.2 (by linarith)
    rw [this, Real.toNNReal_eq_zero] at hx
    simp only [Pi.zero_apply]; linarith
  · have : (g x).toNNReal = 0 := Real.toNNReal_eq_zero.2 h
    rw [this, eq_comm, Real.toNNReal_eq_zero] at hx
    simp only [Pi.zero_apply]; linarith

/-- **Orthogonal complement of the trigonometric polynomials.** Let $E$ be a finite-dimensional real
inner product space and $\gamma$ the standard Gaussian measure on $E$, where $E$ carries its Borel
$\sigma$-algebra: the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$,
where $n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal
basis volume $1$. Write $L^2(\gamma; E)$ for the Hilbert space of classes, modulo equality
$\gamma$-almost everywhere, of $\gamma$-almost everywhere strongly measurable functions
$F : E \to E$ such that $x \mapsto \lVert F(x)\rVert^2$ is $\gamma$-integrable. A trigonometric
polynomial $G$ on $E$ is given by frequencies $t_j \in E$ and cosine and sine coefficients
$a_j, b_j \in E$ ($1 \le j \le m$), and defines the function $G(x) = \sum_j (\cos\langle x,
t_j\rangle \, a_j + \sin\langle x, t_j\rangle \, b_j)$. The orthogonal complement in
$L^2(\gamma; E)$ of the subspace of classes of trigonometric polynomials is $\{0\}$. -/
theorem trigSubmodule_orthogonal : (trigSubmodule E)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have h : ∀ G : TrigPoly E, ∫ x, ⟪G.eval x, f x⟫ ∂(stdGaussian E) = 0 := fun G ↦ by
    have := (Submodule.mem_orthogonal _ _).1 hf (TrigPoly.toL2 G) ⟨G, rfl⟩
    rw [MeasureTheory.L2.inner_def] at this
    rw [← this]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (TrigPoly.memLp_eval G)] with x hx
    rw [TrigPoly.toL2, hx]
  have hint : Integrable f (stdGaussian E) := (Lp.memLp f).integrable one_le_two
  have hcoord : ∀ v : E, (fun x ↦ ⟪v, f x⟫) =ᵐ[stdGaussian E] 0 := by
    intro v
    refine ae_eq_zero_of_integral_trig ?_ (hint.const_inner v) (fun t ↦ ?_) (fun t ↦ ?_)
    · exact (Lp.stronglyMeasurable f).measurable.const_inner
    · have := h (TrigPoly.cosMono t v)
      simp_rw [TrigPoly.eval_cosMono, real_inner_smul_left] at this
      exact this
    · have := h (TrigPoly.sinMono t v)
      simp_rw [TrigPoly.eval_sinMono, real_inner_smul_left] at this
      exact this
  set b := stdOrthonormalBasis ℝ E
  have hall : ∀ᵐ x ∂(stdGaussian E), ∀ i, ⟪b i, f x⟫ = 0 :=
    ae_all_iff.2 fun i ↦ hcoord (b i)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hall] with x hx
  rw [← b.sum_repr' (f x)]
  simp [hx]

/-- **Density of trigonometric polynomials.** Let $E$ be a finite-dimensional real inner product
space and $\gamma$ the standard Gaussian measure on $E$, where $E$ carries its Borel
$\sigma$-algebra: the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$,
where $n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal
basis volume $1$. Write $L^2(\gamma; E)$ for the Hilbert space of classes, modulo equality
$\gamma$-almost everywhere, of $\gamma$-almost everywhere strongly measurable functions
$F : E \to E$ such that $x \mapsto \lVert F(x)\rVert^2$ is $\gamma$-integrable. A trigonometric
polynomial $G$ on $E$ is given by frequencies $t_j \in E$ and cosine and sine coefficients
$a_j, b_j \in E$ ($1 \le j \le m$), and defines the function $G(x) = \sum_j (\cos\langle x,
t_j\rangle \, a_j + \sin\langle x, t_j\rangle \, b_j)$. The classes of trigonometric polynomials are
dense in $L^2(\gamma; E)$. -/
theorem dense_range_toL2 : Dense (Set.range (TrigPoly.toL2 (E := E))) := by
  have h : (trigSubmodule E).topologicalClosure = ⊤ :=
    (Submodule.topologicalClosure_eq_top_iff).2 trigSubmodule_orthogonal
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 h

end MathlibExt.ConvexGeometry
