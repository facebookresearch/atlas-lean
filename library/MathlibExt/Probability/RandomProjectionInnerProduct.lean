/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Streaming.AMSSketch
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Random projections: the variance of an estimated inner product

Let $M \ge 1$ and let $A$ be an $M \times N$ random matrix whose entries have mean $0$, variance $1$
and fourth moment $\kappa$, any four of them being independent, and let $Au = ((\sum_i A_{m,i}
u_i)/\sqrt M)_{m < M}$. For vectors $u, v \in \mathbb{R}^N$, the inner product $\langle Au, Av
\rangle$ has mean $\langle u, v \rangle$ and variance $$\frac1M \Bigl(\|u\|^2 \|v\|^2 + \langle u, v
\rangle^2 + (\kappa - 3) \sum_i u_i^2 v_i^2\Bigr),$$ for every law of the entries with these
moments. For a nonempty family of entries, $\kappa \ge 1$, so random signs, for which $\kappa = 1$,
give the smallest variance for every pair of vectors; when the index set is empty, all inner
products and variances are $0$ and the comparison is trivial. As a consequence, for features
$\varphi(x)$ of finitely many weighted points $x$ and $f(x) = \langle \alpha, \varphi(x) \rangle$,
the function $x \mapsto \langle A\alpha, A\varphi(x) \rangle$, which is linear in the compressed
features $A\varphi(x)$, has a mean weighted squared error from $f$ given by the same expression,
averaged over the points.

## Implementation notes

The four-fold moments of the entries are computed once, for a family indexed by any finite type
of which any four members are independent: $E[X_p X_q X_r X_s]$ is $1$ for each pairing of the
four indices into two distinct pairs, $\kappa$ when all four are equal, and $0$ otherwise.

## References

* N. Alon, Y. Matias and M. Szegedy, *The space complexity of approximating the frequency
  moments*, J. Comput. System Sci. 58 (1999), 137–147, proof of Theorem 2.2 (not read; unverified).
* P. Li, T. J. Hastie and K. W. Church, *Very Sparse Random Projections*, Proceedings of the 12th
  ACM SIGKDD International Conference on Knowledge Discovery and Data Mining, 2006 (not read;
  unverified).
* O.-A. Maillard and R. Munos, *Linear Regression with Random Projections*, Journal of Machine
  Learning Research 13(89), 2735–2772, 2012 (not read; unverified).
-/

@[expose] public section

namespace ProbabilityTheory.RandomProjection

open MeasureTheory Finset MathlibExt.Probability.Streaming.AMS

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Independent random variables are four-wise independent.** Let $(X_t)_{t \in T}$ be a family of
real random variables on a measure space, indexed by any set $T$. If the family is mutually
independent, then every subfamily indexed by a finite set of at most four indices is mutually
independent.

Source: derived here. -/
theorem _root_.ProbabilityTheory.iIndepFun.fourWiseIndependent {T : Type*} {X : T → Ω → ℝ}
    (h : iIndepFun X μ) : FourWiseIndependent X μ :=
  fun _ _ => h.precomp Subtype.val_injective

/-- **Scaled random projection of a vector.** For an integer $M \ge 0$, a finite set $I$ of indices,
real random variables $A_{m,i}$ for $m < M$ and $i \in I$, a vector $u \in \mathbb{R}^I$ and an
outcome $\omega$, the projection of $u$ is the vector
$$Au = \Bigl(\frac{1}{\sqrt M} \sum_{i \in I} A_{m,i}(\omega)\, u_i\Bigr)_{m < M}$$
of $\mathbb{R}^M$, the empty vector when $M = 0$.

Source: O.-A. Maillard and R. Munos, *Linear Regression with Random Projections*, Journal of Machine
Learning Research 13(89), 2735–2772, 2012 (not read; unverified), for the compression of features by
a random matrix; adapted: the entries need only the moments assumed in the theorems, and the factor
$1/\sqrt M$ is written apart from the matrix. -/
noncomputable def project {M : ℕ} {ι : Type*} [Fintype ι] (A : Fin M × ι → Ω → ℝ) (u : ι → ℝ)
    (ω : Ω) : Fin M → ℝ :=
  fun m => (∑ i, A (m, i) ω * u i) / Real.sqrt M

section Moments

variable {T : Type*} {X : T → Ω → ℝ}

-- A fourth power of a variable with a finite fourth moment is integrable.
private theorem integrable_pow_four {f : Ω → ℝ} (h : MemLp f 4 μ) :
    Integrable (fun ω => f ω ^ 4) μ := by
  have h' : MemLp f ((4 : ℕ) : ENNReal) μ := by simpa using h
  refine (h'.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs]
  exact Even.pow_abs ⟨2, rfl⟩ _

-- A product of four variables with finite fourth moments is integrable.
private theorem integrable_mul_four (hmeas : ∀ p, Measurable (X p)) (h4 : ∀ p, MemLp (X p) 4 μ)
    (p q r s : T) : Integrable (fun ω => X p ω * X q ω * X r ω * X s ω) μ := by
  refine Integrable.mono' ((((integrable_pow_four (h4 p)).add (integrable_pow_four (h4 q))).add
    ((integrable_pow_four (h4 r)).add (integrable_pow_four (h4 s)))).div_const 4)
    ((((hmeas p).mul (hmeas q)).mul (hmeas r)).mul (hmeas s)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (X p ω * X q ω + X r ω * X s ω),
    sq_nonneg (X p ω * X q ω - X r ω * X s ω), sq_nonneg (X p ω ^ 2 - X q ω ^ 2),
    sq_nonneg (X r ω ^ 2 - X s ω ^ 2)]

-- A product of two variables with finite fourth moments is integrable.
private theorem integrable_mul_two [IsProbabilityMeasure μ] (h4 : ∀ p, MemLp (X p) 4 μ)
    (p q : T) : Integrable (fun ω => X p ω * X q ω) μ :=
  ((h4 p).mono_exponent (p := 2) (by norm_num)).integrable_mul (q := 2)
    ((h4 q).mono_exponent (by norm_num))

-- Two distinct members of a four-wise independent family are independent.
private theorem indepFun_of_ne (hind : FourWiseIndependent X μ) {p q : T} (h : p ≠ q) :
    IndepFun (X p) (X q) μ := by
  classical
  exact (hind {p, q} (Finset.card_le_two.trans (by norm_num))).indepFun (i := ⟨p, by simp⟩)
    (j := ⟨q, by simp⟩) fun hh => h (congrArg Subtype.val hh)

-- The fourth moment of a variable of second moment `1` is at least `1`.
private theorem one_le_of_moments [IsProbabilityMeasure μ] {f : Ω → ℝ} (h4 : MemLp f 4 μ)
    (h2 : ∫ ω, f ω ^ 2 ∂μ = 1) {κ : ℝ} (hκ : ∫ ω, f ω ^ 4 ∂μ = κ) : 1 ≤ κ := by
  have hf2 : Integrable (fun ω => f ω ^ 2) μ :=
    (h4.mono_exponent (p := 2) (by norm_num)).integrable_sq
  have hf4 := integrable_pow_four h4
  have h0 : 0 ≤ ∫ ω, (f ω ^ 2 - 1) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have e : ∫ ω, (f ω ^ 2 - 1) ^ 2 ∂μ = ∫ ω, f ω ^ 4 ∂μ - 2 * ∫ ω, f ω ^ 2 ∂μ + 1 := by
    have h := integral_add (f := fun ω => f ω ^ 4 - 2 * f ω ^ 2) (g := fun _ => (1 : ℝ))
      (hf4.sub (hf2.const_mul 2)) (integrable_const 1)
    rw [integral_sub (f := fun ω => f ω ^ 4) (g := fun ω => 2 * f ω ^ 2) hf4
      (hf2.const_mul 2), integral_const_mul] at h
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  rw [e, hκ, h2] at h0
  linarith

-- The second moments: `E[X_p X_q] = 1` if `p = q`, and `0` otherwise.
private theorem integral_mul_two [DecidableEq T]
    (hmeas : ∀ p, Measurable (X p)) (hind : FourWiseIndependent X μ)
    (h1 : ∀ p, ∫ ω, X p ω ∂μ = 0) (h2 : ∀ p, ∫ ω, X p ω ^ 2 ∂μ = 1) (p q : T) :
    ∫ ω, X p ω * X q ω ∂μ = if p = q then 1 else 0 := by
  split_ifs with hpq
  · subst hpq
    simpa [sq] using h2 p
  · have := (indepFun_of_ne hind hpq).integral_mul_eq_mul_integral (hmeas p).aestronglyMeasurable
      (hmeas q).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, h1 p, zero_mul]

-- A variable that occurs once in a product of four has mean zero against the other three.
private theorem integral_mul_four_eq_zero (hmeas : ∀ p, Measurable (X p))
    (hind : FourWiseIndependent X μ) (h1 : ∀ p, ∫ ω, X p ω ∂μ = 0) {x y z w : T} (hy : x ≠ y)
    (hz : x ≠ z) (hw : x ≠ w) : ∫ ω, X x ω * X y ω * X z ω * X w ω ∂μ = 0 := by
  classical
  set U : Finset T := {x, y, z, w}
  have hxU : x ∈ U := by simp [U]
  have hyU : y ∈ U := by simp [U]
  have hzU : z ∈ U := by simp [U]
  have hwU : w ∈ U := by simp [U]
  set S : Finset U := {⟨y, hyU⟩, ⟨z, hzU⟩, ⟨w, hwU⟩}
  have hx : (⟨x, hxU⟩ : U) ∉ S := by simp [S, hy, hz, hw]
  have hyS : (⟨y, hyU⟩ : U) ∈ S := by simp [S]
  have hzS : (⟨z, hzU⟩ : U) ∈ S := by simp [S]
  have hwS : (⟨w, hwU⟩ : U) ∈ S := by simp [S]
  have hi := ((hind U Finset.card_le_four).indepFun_finset {⟨x, hxU⟩} S
    (Finset.disjoint_singleton_left.2 hx) fun i => hmeas i).comp
    (φ := fun g => g ⟨⟨x, hxU⟩, Finset.mem_singleton_self _⟩)
    (ψ := fun g => g ⟨⟨y, hyU⟩, hyS⟩ * g ⟨⟨z, hzU⟩, hzS⟩ * g ⟨⟨w, hwU⟩, hwS⟩)
    (measurable_pi_apply _ : Measurable fun g : ↥({⟨x, hxU⟩} : Finset U) → ℝ =>
      g ⟨⟨x, hxU⟩, Finset.mem_singleton_self _⟩)
    ((((measurable_pi_apply _ : Measurable fun g : S → ℝ => g ⟨⟨y, hyU⟩, hyS⟩)).fun_mul
      (measurable_pi_apply _ : Measurable fun g : S → ℝ => g ⟨⟨z, hzU⟩, hzS⟩)).fun_mul
      (measurable_pi_apply _ : Measurable fun g : S → ℝ => g ⟨⟨w, hwU⟩, hwS⟩))
  have := hi.integral_mul_eq_mul_integral ((hmeas x).aestronglyMeasurable)
    ((((hmeas y).mul (hmeas z)).mul (hmeas w)).aestronglyMeasurable)
  simp only [Function.comp_def, Pi.mul_apply] at this
  rw [show (fun ω => X x ω * X y ω * X z ω * X w ω) =
    fun ω => X x ω * (X y ω * X z ω * X w ω) from funext fun ω => by ring, this, h1 x, zero_mul]

-- The fourth moments: `E[X_p X_q X_r X_s]` is `1` for each pairing of the indices into two
-- distinct pairs, `κ` when all four are equal, and `0` otherwise.
private theorem integral_mul_four [DecidableEq T]
    (hmeas : ∀ p, Measurable (X p)) (hind : FourWiseIndependent X μ)
    (h1 : ∀ p, ∫ ω, X p ω ∂μ = 0) (h2 : ∀ p, ∫ ω, X p ω ^ 2 ∂μ = 1) {κ : ℝ}
    (hκ : ∀ p, ∫ ω, X p ω ^ 4 ∂μ = κ) (p q r s : T) :
    ∫ ω, X p ω * X q ω * X r ω * X s ω ∂μ =
      (if p = q then 1 else 0) * (if r = s then 1 else 0) +
        (if p = r then 1 else 0) * (if q = s then 1 else 0) +
        (if p = s then 1 else 0) * (if q = r then 1 else 0) +
        (κ - 3) * ((if p = q then 1 else 0) * (if p = r then 1 else 0) *
          (if p = s then 1 else 0)) := by
  have kill := fun {x y z w : T} => integral_mul_four_eq_zero (μ := μ) hmeas hind h1 (x := x)
    (y := y) (z := z) (w := w)
  have pair : ∀ x y : T, x ≠ y → ∫ ω, X x ω * X x ω * X y ω * X y ω ∂μ = 1 := by
    intro x y hxy
    have hi := (indepFun_of_ne hind hxy).comp (φ := fun t => t ^ 2) (ψ := fun t => t ^ 2)
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have := hi.integral_mul_eq_mul_integral ((hmeas x).pow_const 2).aestronglyMeasurable
      ((hmeas y).pow_const 2).aestronglyMeasurable
    simp only [Function.comp_def, Pi.mul_apply] at this
    rw [show (fun ω => X x ω * X x ω * X y ω * X y ω) = fun ω => X x ω ^ 2 * X y ω ^ 2 from
      funext fun ω => by ring, this, h2, h2, one_mul]
  have perm : ∀ f g : Ω → ℝ, (∀ ω, f ω = g ω) → ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ :=
    fun f g h => integral_congr_ae (ae_of_all _ h)
  rcases eq_or_ne p q with rfl | hpq
  · rcases eq_or_ne r s with rfl | hrs
    · rcases eq_or_ne p r with rfl | hpr
      · rw [perm _ (fun ω => X p ω ^ 4) fun ω => by ring, hκ]
        simp
        ring
      · rw [pair p r hpr]
        simp [hpr]
    · rcases eq_or_ne r p with rfl | hrp
      · rw [perm _ (fun ω => X s ω * X r ω * X r ω * X r ω) fun ω => by ring, kill hrs.symm
          hrs.symm hrs.symm]
        simp [hrs]
      · rw [perm _ (fun ω => X r ω * X p ω * X p ω * X s ω) fun ω => by ring, kill hrp hrp hrs]
        simp [hrs, Ne.symm hrp]
  · rcases eq_or_ne p r with rfl | hpr
    · rcases eq_or_ne q s with rfl | hqs
      · rw [perm _ (fun ω => X p ω * X p ω * X q ω * X q ω) fun ω => by ring, pair p q hpq]
        simp [hpq, Ne.symm hpq]
      · rw [perm _ (fun ω => X q ω * X p ω * X p ω * X s ω) fun ω => by ring,
          kill (Ne.symm hpq) (Ne.symm hpq) hqs]
        simp [hpq, hqs, Ne.symm hpq]
    · rcases eq_or_ne p s with rfl | hps
      · rcases eq_or_ne q r with rfl | hqr
        · rw [perm _ (fun ω => X p ω * X p ω * X q ω * X q ω) fun ω => by ring, pair p q hpq]
          simp [hpq]
        · rw [perm _ (fun ω => X q ω * X p ω * X r ω * X p ω) fun ω => by ring,
            kill (Ne.symm hpq) hqr (Ne.symm hpq)]
          simp [hpq, hpr, hqr]
      · rw [kill hpq hpr hps]
        simp [hpq, hpr, hps]

variable [Fintype T]

-- The linear form `∑ p, a_p X_p`.
private noncomputable def lin (X : T → Ω → ℝ) (a : T → ℝ) (ω : Ω) : ℝ := ∑ p, a p * X p ω

-- A product of two linear forms in the variables is integrable, with mean the inner product of
-- their coefficients.
private theorem integral_lin_mul [IsProbabilityMeasure μ]
    (hmeas : ∀ p, Measurable (X p)) (hind : FourWiseIndependent X μ)
    (h4 : ∀ p, MemLp (X p) 4 μ) (h1 : ∀ p, ∫ ω, X p ω ∂μ = 0)
    (h2 : ∀ p, ∫ ω, X p ω ^ 2 ∂μ = 1) (a b : T → ℝ) :
    Integrable (fun ω => lin X a ω * lin X b ω) μ ∧ ∫ ω, lin X a ω * lin X b ω ∂μ = a ⬝ᵥ b := by
  classical
  have e : ∀ ω, lin X a ω * lin X b ω = ∑ p, ∑ q, a q * b p * (X q ω * X p ω) := fun ω => by
    simp only [lin, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have hI := fun p q => (integrable_mul_two h4 q p).const_mul (a q * b p)
  simp only [e]
  refine ⟨integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hI p q, ?_⟩
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hI p q, dotProduct]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => hI p q]
  simp [integral_const_mul, integral_mul_two hmeas hind h1 h2]

-- A product of four linear forms in the variables is integrable, with mean given by the fourth
-- moments of the variables.
private theorem integral_lin_mul_four (hmeas : ∀ p, Measurable (X p))
    (hind : FourWiseIndependent X μ)
    (h4 : ∀ p, MemLp (X p) 4 μ) (h1 : ∀ p, ∫ ω, X p ω ∂μ = 0)
    (h2 : ∀ p, ∫ ω, X p ω ^ 2 ∂μ = 1) {κ : ℝ} (hκ : ∀ p, ∫ ω, X p ω ^ 4 ∂μ = κ)
    (a b c d : T → ℝ) :
    Integrable (fun ω => lin X a ω * lin X b ω * lin X c ω * lin X d ω) μ ∧
    ∫ ω, lin X a ω * lin X b ω * lin X c ω * lin X d ω ∂μ =
      (a ⬝ᵥ b) * (c ⬝ᵥ d) + (a ⬝ᵥ c) * (b ⬝ᵥ d) + (a ⬝ᵥ d) * (b ⬝ᵥ c) +
        (κ - 3) * ∑ p, a p * b p * c p * d p := by
  classical
  have e : ∀ ω, lin X a ω * lin X b ω * lin X c ω * lin X d ω = ∑ p, ∑ q, ∑ r, ∑ s,
      a s * b r * c q * d p * (X s ω * X r ω * X q ω * X p ω) := fun ω => by
    simp only [lin, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
      sum_congr rfl fun s _ => by ring
  simp only [e]
  have hI := fun p q r s =>
    (integrable_mul_four hmeas h4 s r q p).const_mul (a s * b r * c q * d p)
  refine ⟨integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
    integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hI p q r s, ?_⟩
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
    integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hI p q r s]
  have hJ : ∀ p, ∫ ω, ∑ q, ∑ r, ∑ s, a s * b r * c q * d p * (X s ω * X r ω * X q ω * X p ω) ∂μ
      = ∑ q, ∑ r, ∑ s, a s * b r * c q * d p * ∫ ω, X s ω * X r ω * X q ω * X p ω ∂μ := by
    intro p
    rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun r _ =>
      integrable_finsetSum _ fun s _ => hI p q r s]
    refine sum_congr rfl fun q _ => ?_
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hI p q r s]
    refine sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun s _ => hI p q r s]
    exact sum_congr rfl fun s _ => integral_const_mul _ _
  simp only [hJ, integral_mul_four hmeas hind h1 h2 hκ]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun x y => a x * b y * c y * d x)]
  simp only [mul_comm, mul_assoc, mul_left_comm]

end Moments

section Projection

variable {M : ℕ} {ι : Type*} [Fintype ι]

-- The coefficients `(m', i) ↦ [m' = m] u_i` of the `m`-th coordinate of the projection of `u`.
private def row (m : Fin M) (u : ι → ℝ) : Fin M × ι → ℝ := fun p => if p.1 = m then u p.2 else 0

omit [MeasurableSpace Ω] in
-- The `m`-th coordinate of the projection, before scaling, is a linear form in the entries.
private theorem lin_row (A : Fin M × ι → Ω → ℝ) (m : Fin M) (u : ι → ℝ) (ω : Ω) :
    lin A (row m u) ω = ∑ i, A (m, i) ω * u i := by
  simp [lin, row, Fintype.sum_prod_type, Finset.sum_ite_irrel, mul_comm]

-- Inner products of the coefficients of two coordinates of projections.
private theorem row_dot (m m' : Fin M) (u v : ι → ℝ) :
    row m u ⬝ᵥ row m' v = if m = m' then u ⬝ᵥ v else 0 := by
  by_cases h : m = m'
  · subst h
    simp [dotProduct, row, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel]
  · simp [dotProduct, row, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel, h, Ne.symm h]

-- The fourfold sum of the coefficients of two coordinates of projections.
private theorem row_quad (m m' : Fin M) (u v : ι → ℝ) :
    ∑ p, row m u p * row m v p * row m' u p * row m' v p =
      if m = m' then ∑ i, u i * v i * u i * v i else 0 := by
  by_cases h : m = m'
  · subst h
    simp [row, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel]
  · simp [row, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel, h, Ne.symm h]

omit [MeasurableSpace Ω] in
-- The inner product of two projections, as an average over the coordinates.
private theorem project_dot (A : Fin M × ι → Ω → ℝ) (u v : ι → ℝ) (ω : Ω) :
    project A u ω ⬝ᵥ project A v ω =
      (M : ℝ)⁻¹ * ∑ m, lin A (row m u) ω * lin A (row m v) ω := by
  have hs : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (Nat.cast_nonneg M)
  simp only [dotProduct, project, lin_row]
  rw [Finset.mul_sum]
  exact sum_congr rfl fun m _ => by rw [div_mul_div_comm, hs, div_eq_inv_mul]

-- The mean, the second moment and the variance of the inner product of two projections.
private theorem project_dot_facts [IsProbabilityMeasure μ] (hM : 0 < M)
    {A : Fin M × ι → Ω → ℝ} {κ : ℝ} (hmeas : ∀ p, Measurable (A p))
    (hind : FourWiseIndependent A μ)
    (h4 : ∀ p, MemLp (A p) 4 μ) (h1 : ∀ p, ∫ ω, A p ω ∂μ = 0)
    (h2 : ∀ p, ∫ ω, A p ω ^ 2 ∂μ = 1) (hκ : ∀ p, ∫ ω, A p ω ^ 4 ∂μ = κ) (u v : ι → ℝ) :
    Measurable (fun ω => project A u ω ⬝ᵥ project A v ω) ∧
      MemLp (fun ω => project A u ω ⬝ᵥ project A v ω) 2 μ ∧
      ∫ ω, project A u ω ⬝ᵥ project A v ω ∂μ = u ⬝ᵥ v ∧
      Var[fun ω => project A u ω ⬝ᵥ project A v ω; μ] =
        ((u ⬝ᵥ u) * (v ⬝ᵥ v) + (u ⬝ᵥ v) ^ 2 + (κ - 3) * ∑ i, u i ^ 2 * v i ^ 2) / M := by
  classical
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hlin : ∀ a : Fin M × ι → ℝ, Measurable (lin A a) := fun a =>
    Finset.measurable_sum _ fun p _ => (hmeas p).const_mul _
  have hY : (fun ω => project A u ω ⬝ᵥ project A v ω) =
      fun ω => (M : ℝ)⁻¹ * ∑ m, lin A (row m u) ω * lin A (row m v) ω :=
    funext (project_dot A u v)
  have hmeasY : Measurable (fun ω => project A u ω ⬝ᵥ project A v ω) := by
    rw [hY]
    exact (Finset.measurable_sum _ fun m _ => (hlin _).mul (hlin _)).const_mul _
  have hsq : (fun ω => (project A u ω ⬝ᵥ project A v ω) ^ 2) = fun ω => (M : ℝ)⁻¹ ^ 2 *
      ∑ m, ∑ m', lin A (row m u) ω * lin A (row m v) ω * lin A (row m' u) ω *
        lin A (row m' v) ω := by
    funext ω
    rw [project_dot, mul_pow, sq (Finset.sum _ _), Finset.sum_mul_sum]
    congr 1
    exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => by ring
  have hQ := fun m m' : Fin M => integral_lin_mul_four (μ := μ) hmeas hind h4 h1 h2 hκ
    (row m u) (row m v) (row m' u) (row m' v)
  have hI := fun m m' => (hQ m m').1
  have hint2 : Integrable (fun ω => (project A u ω ⬝ᵥ project A v ω) ^ 2) μ := by
    rw [hsq]
    exact (integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ => hI m m').const_mul _
  have hL2 : MemLp (fun ω => project A u ω ⬝ᵥ project A v ω) 2 μ :=
    (memLp_two_iff_integrable_sq hmeasY.aestronglyMeasurable).2 hint2
  have hmean : ∫ ω, project A u ω ⬝ᵥ project A v ω ∂μ = u ⬝ᵥ v := by
    rw [hY, integral_const_mul, integral_finsetSum _ fun m _ =>
      (integral_lin_mul hmeas hind h4 h1 h2 (row m u) (row m v)).1]
    simp only [fun a b => (integral_lin_mul hmeas hind h4 h1 h2 a b).2, row_dot, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hK : ∀ m, ∫ ω, ∑ m', lin A (row m u) ω * lin A (row m v) ω * lin A (row m' u) ω *
      lin A (row m' v) ω ∂μ = ∑ m', ∫ ω, lin A (row m u) ω * lin A (row m v) ω *
        lin A (row m' u) ω * lin A (row m' v) ω ∂μ :=
    fun m => integral_finsetSum _ fun m' _ => hI m m'
  have hsecond : ∫ ω, (project A u ω ⬝ᵥ project A v ω) ^ 2 ∂μ = (u ⬝ᵥ v) ^ 2 +
      ((u ⬝ᵥ u) * (v ⬝ᵥ v) + (u ⬝ᵥ v) ^ 2 + (κ - 3) * ∑ i, u i ^ 2 * v i ^ 2) / M := by
    rw [hsq, integral_const_mul, integral_finsetSum _ fun m _ =>
      integrable_finsetSum _ fun m' _ => hI m m']
    simp only [hK, fun m m' => (hQ m m').2, row_dot, row_quad,
      dotProduct_comm v u]
    simp only [inv_pow, ↓reduceIte, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [show ∑ i, u i * v i * u i * v i = ∑ i, u i ^ 2 * v i ^ 2 from
      sum_congr rfl fun i _ => by ring]
    field_simp
    ring
  refine ⟨hmeasY, hL2, hmean, ?_⟩
  rw [variance_eq_sub hL2]
  change ∫ ω, (project A u ω ⬝ᵥ project A v ω) ^ 2 ∂μ - _ = _
  rw [hsecond, hmean]
  ring

/-- **Mean and variance of an inner product of random projections.** Let $(\Omega, P)$ be a
probability space, $M \ge 1$ an integer and $I$ a finite set, and let $A_{m,i}$, for $m < M$ and
$i \in I$, be real random variables with finite fourth moments such that every family of at most
four of them is independent (as when all of them are independent), with $E A_{m,i} = 0$,
$E A_{m,i}^2 = 1$ and $E A_{m,i}^4 = \kappa$ for all $m$ and $i$, where $\kappa$ is a real
number. For $u \in \mathbb{R}^I$ let $Au \in \mathbb{R}^M$ be the random vector with coordinates
$(Au)_m = M^{-1/2} \sum_{i \in I} A_{m,i} u_i$, and write $\langle u, v \rangle$ and $\|u\|$ for
the Euclidean inner product and norm. Then for all $u, v \in \mathbb{R}^I$:

1. the mean of $\langle Au, Av \rangle$ is $\langle u, v \rangle$;
2. the variance of $\langle Au, Av \rangle$ is
   $$\frac1M \Bigl(\|u\|^2 \|v\|^2 + \langle u, v \rangle^2 +
   (\kappa - 3) \sum_{i \in I} u_i^2 v_i^2\Bigr);$$
3. the variance of $\|Au\|^2$ is $\frac1M \bigl(2 \|u\|^4 + (\kappa - 3) \sum_i u_i^4\bigr)$;
4. if $\kappa \le 3$, the variance of $\langle Au, Av \rangle$ is at most
   $\frac1M \bigl(\|u\|^2 \|v\|^2 + \langle u, v \rangle^2\bigr)$, and this is at most
   $\frac2M \|u\|^2 \|v\|^2$;
5. the variance of $\langle Au, Av \rangle$ is at least the value of item 2 for $\kappa = 1$,
   which is the value for random signs:
   $$\frac1M \Bigl(\|u\|^2 \|v\|^2 + \langle u, v \rangle^2 -
   2 \sum_{i \in I} u_i^2 v_i^2\Bigr).$$

Source: for independent entries with $E A_{m,i}^3 = 0$, item 2 is known: P. Li, T. J. Hastie and K.
W. Church, *Very Sparse Random Projections*, Proceedings of the 12th ACM SIGKDD International
Conference on Knowledge Discovery and Data Mining, 2006 (not read; unverified). When $M = 1$, $u =
v$ and the entries are random signs, item 3 is N. Alon, Y. Matias and M. Szegedy, *The space
complexity of approximating the frequency moments*, J. Comput. System Sci. 58 (1999), 137–147, proof
of Theorem 2.2 (not read; unverified). Derived here: the statement for entries that are only
independent four by four and have any third moment, and items 4 and 5. -/
theorem mean_variance_dotProduct_project [IsProbabilityMeasure μ] (hM : 0 < M)
    {A : Fin M × ι → Ω → ℝ} {κ : ℝ} (hmeas : ∀ p, Measurable (A p))
    (hind : FourWiseIndependent A μ)
    (h4 : ∀ p, MemLp (A p) 4 μ) (h1 : ∀ p, ∫ ω, A p ω ∂μ = 0)
    (h2 : ∀ p, ∫ ω, A p ω ^ 2 ∂μ = 1) (hκ : ∀ p, ∫ ω, A p ω ^ 4 ∂μ = κ) (u v : ι → ℝ) :
    ∫ ω, project A u ω ⬝ᵥ project A v ω ∂μ = u ⬝ᵥ v ∧
      Var[fun ω => project A u ω ⬝ᵥ project A v ω; μ] =
        ((u ⬝ᵥ u) * (v ⬝ᵥ v) + (u ⬝ᵥ v) ^ 2 + (κ - 3) * ∑ i, u i ^ 2 * v i ^ 2) / M ∧
      Var[fun ω => project A u ω ⬝ᵥ project A u ω; μ] =
        (2 * (u ⬝ᵥ u) ^ 2 + (κ - 3) * ∑ i, u i ^ 4) / M ∧
      (κ ≤ 3 → Var[fun ω => project A u ω ⬝ᵥ project A v ω; μ] ≤
          ((u ⬝ᵥ u) * (v ⬝ᵥ v) + (u ⬝ᵥ v) ^ 2) / M ∧
        ((u ⬝ᵥ u) * (v ⬝ᵥ v) + (u ⬝ᵥ v) ^ 2) / M ≤ 2 * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) / M) ∧
      ((u ⬝ᵥ u) * (v ⬝ᵥ v) + (u ⬝ᵥ v) ^ 2 - 2 * ∑ i, u i ^ 2 * v i ^ 2) / M ≤
        Var[fun ω => project A u ω ⬝ᵥ project A v ω; μ] := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  obtain ⟨-, -, hmean, hvar⟩ := project_dot_facts hM hmeas hind h4 h1 h2 hκ u v
  obtain ⟨-, -, -, hvar'⟩ := project_dot_facts hM hmeas hind h4 h1 h2 hκ u u
  have hS : 0 ≤ ∑ i, u i ^ 2 * v i ^ 2 := sum_nonneg fun i _ => by positivity
  have hCS : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq univ u v
  have hκS : 0 ≤ (κ - 1) * ∑ i, u i ^ 2 * v i ^ 2 := by
    rw [Finset.mul_sum]
    exact sum_nonneg fun i _ => mul_nonneg
      (sub_nonneg.2 (one_le_of_moments (h4 (⟨0, hM⟩, i)) (h2 _) (hκ _))) (by positivity)
  refine ⟨hmean, hvar, ?_, fun hk => ⟨?_, ?_⟩, ?_⟩
  · rw [hvar', show ∑ i, u i ^ 2 * u i ^ 2 = ∑ i, u i ^ 4 from
      sum_congr rfl fun i _ => by ring]
    ring
  · rw [hvar]
    exact div_le_div_of_nonneg_right (by nlinarith) hMpos.le
  · exact div_le_div_of_nonneg_right (by linarith) hMpos.le
  · rw [hvar]
    exact div_le_div_of_nonneg_right (by linarith) hMpos.le

/-- **Mean squared error of a linear function on compressed features.** Let $(\Omega, P)$ be a
probability space, $M \ge 1$ an integer and $I$ a finite set, and let $A_{m,i}$, for $m < M$ and
$i \in I$, be real random variables with finite fourth moments such that every family of at most
four of them is independent (as when all of them are independent), with $E A_{m,i} = 0$,
$E A_{m,i}^2 = 1$ and $E A_{m,i}^4 = \kappa$ for all $m$ and $i$, where $\kappa$ is a real
number. For $u \in \mathbb{R}^I$ let $Au \in \mathbb{R}^M$ be the random vector with coordinates
$(Au)_m = M^{-1/2} \sum_{i \in I} A_{m,i} u_i$, and write $\langle u, v \rangle$ and $\|u\|$ for
the Euclidean inner product and norm. Let $\mathcal{X}$ be a finite set with real weights $w(x)$,
let $\varphi : \mathcal{X} \to \mathbb{R}^I$ be features and $\alpha \in \mathbb{R}^I$, and let
$f(x) = \langle \alpha, \varphi(x) \rangle$ and $g_A(x) = \langle A\alpha, A\varphi(x) \rangle$,
a linear function of the compressed features $A\varphi(x) \in \mathbb{R}^M$. Then
$$E \sum_{x \in \mathcal{X}} w(x) \bigl(g_A(x) - f(x)\bigr)^2 = \frac1M \sum_{x \in \mathcal{X}}
w(x) \Bigl(\|\alpha\|^2 \|\varphi(x)\|^2 + f(x)^2 +
(\kappa - 3) \sum_{i \in I} \alpha_i^2 \varphi_i(x)^2\Bigr).$$
If moreover $\kappa \le 3$ and the weights are nonnegative, this mean squared error is at most
$\frac1M \sum_{x \in \mathcal{X}} w(x) \bigl(\|\alpha\|^2 \|\varphi(x)\|^2 + f(x)^2\bigr)$.

Source: derived here. Bounds, with high probability, of the error of linear functions on features
compressed by a random projection are in O.-A. Maillard and R. Munos, *Linear Regression with Random
Projections*, Journal of Machine Learning Research 13(89), 2735–2772, 2012 (not read; unverified).
-/
theorem integral_sum_sq_compressed_error [IsProbabilityMeasure μ] (hM : 0 < M)
    {A : Fin M × ι → Ω → ℝ} {κ : ℝ} (hmeas : ∀ p, Measurable (A p))
    (hind : FourWiseIndependent A μ)
    (h4 : ∀ p, MemLp (A p) 4 μ) (h1 : ∀ p, ∫ ω, A p ω ∂μ = 0)
    (h2 : ∀ p, ∫ ω, A p ω ^ 2 ∂μ = 1) (hκ : ∀ p, ∫ ω, A p ω ^ 4 ∂μ = κ) {X : Type*} [Fintype X]
    (w : X → ℝ) (φ : X → ι → ℝ) (α : ι → ℝ) :
    ∫ ω, ∑ x, w x * (project A α ω ⬝ᵥ project A (φ x) ω - α ⬝ᵥ φ x) ^ 2 ∂μ =
      (∑ x, w x * ((α ⬝ᵥ α) * (φ x ⬝ᵥ φ x) + (α ⬝ᵥ φ x) ^ 2 +
        (κ - 3) * ∑ i, α i ^ 2 * φ x i ^ 2)) / M ∧
    (κ ≤ 3 → (∀ x, 0 ≤ w x) →
      ∫ ω, ∑ x, w x * (project A α ω ⬝ᵥ project A (φ x) ω - α ⬝ᵥ φ x) ^ 2 ∂μ ≤
        (∑ x, w x * ((α ⬝ᵥ α) * (φ x ⬝ᵥ φ x) + (α ⬝ᵥ φ x) ^ 2)) / M) := by
  have hF := fun x => project_dot_facts hM hmeas hind h4 h1 h2 hκ α (φ x)
  have hint : ∀ x, Integrable
      (fun ω => w x * (project A α ω ⬝ᵥ project A (φ x) ω - α ⬝ᵥ φ x) ^ 2) μ := fun x =>
    (((hF x).2.1.sub (memLp_const (α ⬝ᵥ φ x))).integrable_sq).const_mul (w x)
  have heq : ∫ ω, ∑ x, w x * (project A α ω ⬝ᵥ project A (φ x) ω - α ⬝ᵥ φ x) ^ 2 ∂μ =
      (∑ x, w x * ((α ⬝ᵥ α) * (φ x ⬝ᵥ φ x) + (α ⬝ᵥ φ x) ^ 2 +
        (κ - 3) * ∑ i, α i ^ 2 * φ x i ^ 2)) / M := by
    rw [integral_finsetSum _ fun x _ => hint x, Finset.sum_div]
    refine sum_congr rfl fun x _ => ?_
    have hv := variance_eq_integral (μ := μ) (hF x).1.aemeasurable
    rw [(hF x).2.2.1, (hF x).2.2.2] at hv
    rw [integral_const_mul, ← hv, mul_div_assoc]
  refine ⟨heq, fun hk hw => ?_⟩
  rw [heq]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x))
    (Nat.cast_nonneg M)
  have : 0 ≤ ∑ i, α i ^ 2 * φ x i ^ 2 := sum_nonneg fun i _ => by positivity
  nlinarith

end Projection

end ProbabilityTheory.RandomProjection
