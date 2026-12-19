/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.RingTheory.Polynomial.Basic
public import MathlibExt.Analysis.Numerical.QuadratureRule

/-!
# Orthogonal polynomials for a weight

A real polynomial `q` is orthogonal to the polynomials of degree at most `n` for a weight `W` on
`(a, b)` when the weighted integral of `p * q` vanishes for every real polynomial `p` of degree at
most `n`. This holds if and only if it holds for the monomials `X ^ k` with `k ≤ n`, and for every
`n` there is a monic such polynomial of degree exactly `n + 1`.

## Reference

* [D. Levy, *Introduction to Numerical Analysis* (§§4.3.5, 4.4 and 6.7.1)][levy2021numerical]
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace MetaMathlibExt.QuadratureWeight

variable {a b : ℝ} (W : QuadratureWeight a b)

/-- Let $w$ be a weight on the open interval $(a, b)$ (`QuadratureWeight`) and $n \ge 0$. A real
polynomial $q$ is *$w$-orthogonal to the polynomials of degree at most $n$* if
$$\int_{(a, b)} p(x)\, q(x)\, w(x)\, dx = 0$$
for every real polynomial $p$ of degree at most $n$, where the integral is the weighted integral
`QuadratureWeight.weightedIntegral` over the open interval. The zero polynomial is $w$-orthogonal
to the polynomials of every degree, and for $n = 0$ the condition says that
$\int_{(a, b)} q(x)\, w(x)\, dx = 0$.

Sources: [D. Levy, *Introduction to Numerical Analysis* (§6.7.1, Theorem 6.7,
p. 117)][levy2021numerical], for $w$-orthogonality to the polynomials of degree at most $n$, and
[D. Levy, *Introduction to Numerical Analysis* (§4.3.5, p. 76)][levy2021numerical], for the
weighted inner product $\langle f, g \rangle_w = \int_a^b f(x)\, g(x)\, w(x)\, dx$. Integrating
over the open interval $(a, b)$, where the weight is defined, is this definition's convention.

Source claims: the source constructs polynomials of every degree that are orthogonal for the weight
by Gram–Schmidt orthogonalization of $1, x, x^2, \dots$ (§4.3.5, pp. 76–77). For the weight $1$
on $[-1, 1]$ these are the Legendre polynomials (§4.4, item 1, p. 78), and the one of degree $2$,
$P_2(x) = \tfrac12(3x^2 - 1)$, is orthogonal to the polynomials of degree at most $1$ for this
weight (§6.7.1, Example 6.10, p. 119). -/
def IsOrthogonalUpTo (q : ℝ[X]) (n : ℕ) : Prop :=
  ∀ p : ℝ[X], p.natDegree ≤ n → W.weightedIntegral (fun x ↦ p.eval x * q.eval x) = 0

/-- The weighted integral of the values of a polynomial, as a linear functional. -/
private noncomputable def polyIntegral : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := W.weightedIntegral p.eval
  map_add' p q := by
    simp only [weightedIntegral, eval_add, add_mul]
    exact integral_add (W.integrable_eval_mul_weight p) (W.integrable_eval_mul_weight q)
  map_smul' c p := by
    simp only [weightedIntegral, eval_smul, smul_eq_mul, mul_assoc, integral_const_mul,
      RingHom.id_apply]

private theorem polyIntegral_mul (p q : ℝ[X]) :
    W.polyIntegral (p * q) = W.weightedIntegral (fun x ↦ p.eval x * q.eval x) := by
  change W.weightedIntegral (p * q).eval = _
  simp only [eval_mul]

/-- A polynomial whose square has weighted integral zero is zero. -/
private theorem eq_zero_of_polyIntegral_mul_self {r : ℝ[X]} (h : W.polyIntegral (r * r) = 0) :
    r = 0 := by
  by_contra hr
  let w : ℝ → ℝ := fun x ↦ if hx : x ∈ Ioo a b then W.weight ⟨x, hx⟩ else 0
  have hw (x : Ioo a b) : w x = W.weight x := by simp only [w, x.2, ↓reduceDIte]
  have hw_cont : ContinuousOn w (Ioo a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert W.continuous_weight using 1
    funext x
    exact hw x
  have hw_nonneg (x : ℝ) : 0 ≤ w x := by
    by_cases hx : x ∈ Ioo a b
    · simp only [w, hx, ↓reduceDIte]
      exact W.weight_nonneg ⟨x, hx⟩
    · simp only [w, hx, ↓reduceDIte, le_refl]
  set f : ℝ → ℝ := fun x ↦ (r * r).eval x * w x with hf
  have hf_int : IntegrableOn f (Ioo a b) := by
    rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioo]
    exact (W.integrable_eval_mul_weight (r * r)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [f, hw])
  have hf_zero : ∫ x in Ioo a b, f x = 0 := by
    rw [← W.weightedIntegral_eq_setIntegral _ w hw, ← h, polyIntegral_mul]
    simp [eval_mul]
  have hf_nonneg (x : ℝ) : 0 ≤ f x := by
    simp only [f, eval_mul]
    exact mul_nonneg (mul_self_nonneg _) (hw_nonneg x)
  rw [setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg) hf_int]
    at hf_zero
  have hf_eq : EqOn f 0 (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq hf_zero isOpen_Ioo
      ((r * r).continuous.continuousOn.mul hw_cont) continuousOn_const
  have hroots : volume {x : ℝ | r.IsRoot x} = 0 := (finite_setOfPred_isRoot hr).measure_zero _
  have hw_ae : w =ᵐ[volume.restrict (Ioo a b)] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hroots] with x hx hxI
    have := hf_eq hxI
    simp only [f, eval_mul, Pi.zero_apply, mul_eq_zero, or_self] at this
    exact this.resolve_left hx
  have hmass := W.weight_mass_pos
  simp_rw [← hw] at hmass
  rw [integral_subtype_comap measurableSet_Ioo w, integral_eq_zero_of_ae hw_ae] at hmass
  exact lt_irrefl 0 hmass

/-- If `q` is orthogonal to the monomials of degree below `m`, it is orthogonal to every
polynomial of degree below `m`. -/
private theorem polyIntegral_mul_eq_zero {p q : ℝ[X]} {m : ℕ} (hp : p.natDegree < m)
    (h : ∀ k < m, W.polyIntegral (X ^ k * q) = 0) : W.polyIntegral (p * q) = 0 := by
  rw [p.as_sum_range' m hp, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, C_mul', map_smul, h k (Finset.mem_range.mp hk),
    smul_zero]

private theorem isOrthogonalUpTo_iff_polyIntegral {q : ℝ[X]} {n : ℕ} :
    W.IsOrthogonalUpTo q n ↔ ∀ k ≤ n, W.polyIntegral (X ^ k * q) = 0 := by
  constructor
  · intro h k hk
    rw [polyIntegral_mul]
    exact h _ ((natDegree_X_pow k).trans_le hk)
  · intro h p hp
    rw [← polyIntegral_mul]
    exact W.polyIntegral_mul_eq_zero (Nat.lt_succ_of_le hp)
      fun k hk ↦ h k (Nat.le_of_lt_succ hk)

/-- Let $w$ be a weight on the open interval $(a, b)$ (`QuadratureWeight`) and $n \ge 0$. A real
polynomial $q$ is $w$-orthogonal to the polynomials of degree at most $n$ (`IsOrthogonalUpTo`) if
and only if
$$\int_{(a, b)} x^k\, q(x)\, w(x)\, dx = 0 \qquad \text{for every } k \le n.$$

Sources: [D. Levy, *Introduction to Numerical Analysis* (§6.7.1, Theorem 6.7,
p. 117)][levy2021numerical], for $w$-orthogonality to the polynomials of degree at most $n$. The
reduction to the monomials is derived here. -/
theorem isOrthogonalUpTo_iff {q : ℝ[X]} {n : ℕ} :
    W.IsOrthogonalUpTo q n ↔
      ∀ k ≤ n, W.weightedIntegral (fun x ↦ x ^ k * q.eval x) = 0 := by
  rw [isOrthogonalUpTo_iff_polyIntegral]
  simp only [polyIntegral_mul, eval_X_pow]

private theorem natDegree_lt_of_mem_degreeLT {p : ℝ[X]} {m : ℕ} (hp : p ∈ degreeLT ℝ m)
    (hm : 0 < m) : p.natDegree < m := by
  by_cases hp0 : p = 0
  · simpa [hp0] using hm
  · exact (natDegree_lt_iff_degree_lt hp0).mpr (mem_degreeLT.mp hp)

/-- Let $w$ be a weight on the open interval $(a, b)$ (`QuadratureWeight`). For every $n \ge 0$
there is a monic, hence nonzero, real polynomial $q$ of degree exactly $n + 1$ that is
$w$-orthogonal to the polynomials of degree at most $n$ (`IsOrthogonalUpTo`):
$$\int_{(a, b)} p(x)\, q(x)\, w(x)\, dx = 0$$
for every real polynomial $p$ of degree at most $n$.

Sources: [D. Levy, *Introduction to Numerical Analysis* (§4.3.5, pp. 76–77)][levy2021numerical],
which constructs such polynomials, with leading coefficient $1$, by Gram–Schmidt orthogonalization
of $1, x, x^2, \dots$, carries the construction out for the weight $1$ and states that it is the
same for every weight, and [D. Levy, *Introduction to Numerical Analysis* (§6.7.1, Theorem 6.7 and
the paragraph after it, p. 117)][levy2021numerical], for the orthogonal polynomial of degree
$n + 1$. The existence for every weight is derived here, from the positivity of
$\int_{(a, b)} r(x)^2\, w(x)\, dx$ for a nonzero polynomial $r$, which the source lists as
property 4 of the weighted inner product (§4.3.5, p. 76). -/
theorem exists_monic_isOrthogonalUpTo (n : ℕ) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n + 1 ∧ W.IsOrthogonalUpTo q n := by
  let e := (degreeLTEquiv ℝ (n + 1)).symm
  let M : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ := LinearMap.pi fun k : Fin (n + 1) ↦
    W.polyIntegral ∘ₗ LinearMap.mulLeft ℝ (X ^ (k : ℕ)) ∘ₗ (degreeLT ℝ (n + 1)).subtype ∘ₗ
      e.toLinearMap
  have hM (c : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
      M c k = W.polyIntegral (X ^ (k : ℕ) * (e c : ℝ[X])) := rfl
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hv : (e c : ℝ[X]) = 0 := by
      refine W.eq_zero_of_polyIntegral_mul_self (W.polyIntegral_mul_eq_zero
        (natDegree_lt_of_mem_degreeLT (e c).2 n.succ_pos) fun k hk ↦ ?_)
      rw [← hM c ⟨k, hk⟩, hc]
      rfl
    exact e.injective (Subtype.ext (by simpa using hv))
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hinj)
    fun k : Fin (n + 1) ↦ W.polyIntegral (X ^ (k : ℕ) * X ^ (n + 1))
  have hv_deg : (e c : ℝ[X]).natDegree < n + 1 := natDegree_lt_of_mem_degreeLT (e c).2 n.succ_pos
  refine ⟨X ^ (n + 1) - (e c : ℝ[X]), ?_, ?_, ?_⟩
  · exact (monic_X_pow (n + 1)).sub_of_left (by
      rw [degree_X_pow]
      exact mem_degreeLT.mp (e c).2)
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
  · rw [isOrthogonalUpTo_iff_polyIntegral]
    intro k hk
    have := congrFun hc ⟨k, Nat.lt_succ_of_le hk⟩
    rw [hM] at this
    rw [mul_sub, map_sub, ← this, sub_self]

end MetaMathlibExt.QuadratureWeight
