/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection

For $K \ge 2$ alleles, the simplex $\Delta_{K-1} = \{x \in [0, 1]^K : \sum_i x_i = 1\}$ is
represented by `StdSimplex ℝ (Fin K)`, and `C2SimplexFunction K` is the type of the functions on
it that are restrictions $f|_\Delta$ of twice continuously differentiable functions $f$ on
$\mathbb R^K$. For a rate matrix $Q$, with nonnegative off-diagonal entries $Q_{ij}$ and zero row
sums, and real genic selection coefficients $\sigma_1, \dots, \sigma_K$, the drift at
$x \in \Delta_{K-1}$ is $b_i(x) = \sum_j x_j Q_{ji} + x_i (\sigma_i - \sum_j \sigma_j x_j)$
(`wrightFisherDrift`).

`wrightFisherGenerator` gives an operator $L$ on these restrictions with
$L(f|_\Delta)(x) = \frac12 \sum_{i, j} x_i (\delta_{ij} - x_j) \partial_i \partial_j f(x) +
\sum_i b_i(x) \partial_i f(x)$ for every $C^2$ function $f$ on $\mathbb R^K$ and every
$x \in \Delta_{K-1}$. Here $\delta_{ij}$ is $1$ if $i = j$ and $0$ otherwise, $\partial_i f$ is the
partial derivative of $f$ along the $i$-th coordinate, and $\partial_i \partial_j f$ is the partial
derivative of $\partial_j f$ along the $i$-th coordinate. The right side depends only on the
restriction $f|_\Delta$, not on the extension $f$.

## Implementation notes

The value of $L$ at a restriction is the right side for one chosen extension. The right side is
linear in $f$, so it is enough that it vanishes, at each $x$ in the simplex, for the difference
$d$ of two $C^2$ functions that agree on the simplex. Such a $d$ vanishes on the simplex, so at
each point $y$ of the simplex its derivative $Dd(y)$ vanishes on the direction of every segment
from $y$ to another point of the simplex (`HasFDerivWithinAt.unique_on`,
`mem_tangentConeAt_of_segment_subset`). These directions span the vectors $v$ with
$\sum_i v_i = 0$, because the simplex contains every point of the hyperplane $\sum_i z_i = 1$ near
its barycenter, so $Dd(y) v = 0$ for every such $v$. The same argument, applied to the function
$y \mapsto Dd(y) v$, which thus vanishes on the simplex, gives $D(Dd(\cdot) v)(x) u = 0$ for all
such $u$ and $v$. Fix an index $k$ and write $e_i$ for the $i$-th standard basis vector. Taking
$v = e_i - e_k$, then $u = e_i - e_k$ and $v = e_j - e_k$, shows that $\partial_i d(x)$ is the same
for every $i$ and that $\partial_i \partial_j d(x) = \alpha_j + \beta_i - \gamma$, where
$\alpha_j = \partial_k \partial_j d(x)$, $\beta_i = \partial_i \partial_k d(x)$ and
$\gamma = \partial_k \partial_k d(x)$. The drift sums to $0$ on the simplex, by the zero row sums
of $Q$ and $\sum_i x_i = 1$, and
$\sum_j x_i (\delta_{ij} - x_j) = \sum_i x_i (\delta_{ij} - x_j) = 0$, so both terms of the right
side vanish for $d$. The value of `wrightFisherGenerator` is not exposed: its condition specifies
it.
-/

@[expose] public section

set_option autoImplicit false

open Convexity ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Biology.WrightFisherGeneratorWanted

abbrev C2SimplexFunction (K : ℕ) :=
  {g : StdSimplex ℝ (Fin K) → ℝ //
    ∃ f : (Fin K → ℝ) → ℝ, ContDiff ℝ 2 f ∧ g = fun x => f x.weights}

noncomputable def wrightFisherDrift (K : ℕ) (Q : Matrix (Fin K) (Fin K) ℝ)
    (σ : Fin K → ℝ) (x : StdSimplex ℝ (Fin K)) (i : Fin K) : ℝ :=
  (∑ j, x.weights j * Q j i) +
    x.weights i * (σ i - ∑ j, σ j * x.weights j)

end WantedExt.Biology.WrightFisherGeneratorWanted

end

public section

set_option autoImplicit false

open Convexity ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Biology.WrightFisherGeneratorWanted

section Helpers

-- A differentiable function vanishing on the simplex has zero derivative, at every point of the
-- simplex, along every direction whose coordinates sum to zero.
private lemma fderiv_apply_eq_zero {K : ℕ} (hK : 1 ≤ K) {g : (Fin K → ℝ) → ℝ}
    (hg : Differentiable ℝ g) (h0 : ∀ w : StdSimplex ℝ (Fin K), g w.weights = 0)
    (x : StdSimplex ℝ (Fin K)) {v : Fin K → ℝ} (hv : ∑ i, v i = 0) :
    fderiv ℝ g x.weights v = 0 := by
  set S : Set (Fin K → ℝ) := Set.range fun t : StdSimplex ℝ (Fin K) => ⇑t.weights with hS_def
  have hS : ∀ w, w ∈ S ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := by
    intro w
    rw [hS_def, StdSimplex.range_toFun_comp_weights]
    simp
  have h0' : ∀ w ∈ S, g w = 0 := by
    rintro _ ⟨t, rfl⟩
    exact h0 t
  have hx : ⇑x.weights ∈ S := ⟨x, rfl⟩
  have h1 : HasFDerivWithinAt g (fderiv ℝ g x.weights) S x.weights :=
    (hg _).hasFDerivAt.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt g (0 : (Fin K → ℝ) →L[ℝ] ℝ) S x.weights :=
    (hasFDerivWithinAt_const (0 : ℝ) _ S).congr (fun w hw => h0' w hw) (h0' _ hx)
  have key : ∀ y ∈ S, fderiv ℝ g x.weights (y - x.weights) = 0 := by
    intro y hy
    have hseg : segment ℝ (⇑x.weights) y ⊆ S := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have hx' := (hS _).1 hx
      have hy' := (hS _).1 hy
      refine (hS _).2 ⟨fun i => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx'.1 i)) (mul_nonneg hb (hy'.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx'.2, hy'.2, mul_one,
          mul_one, hab]
    simpa using h1.unique_on h2 (mem_tangentConeAt_of_segment_subset hseg)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  let b : Fin K → ℝ := fun _ => 1 / K
  have hb : b ∈ S := by
    refine (hS _).2 ⟨fun i => by positivity, ?_⟩
    simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  set T : ℝ := ∑ i, |v i| with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => abs_nonneg _
  set ε : ℝ := 1 / (K * (T + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hbv : b + ε • v ∈ S := by
    refine (hS _).2 ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b]
      have hvi : |v i| ≤ T := Finset.single_le_sum (f := fun i => |v i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      have hεv : ε * |v i| ≤ 1 / K := by
        rw [hε, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hKpos]
        nlinarith
      have hneg : -(ε * |v i|) ≤ ε * v i := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hεpos.le
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv, mul_zero, add_zero]
      exact ((hS _).1 hb).2
  have h3 : fderiv ℝ g x.weights (ε • v) = 0 := by
    have : ε • v = (b + ε • v - x.weights) - (b - x.weights) := by abel
    rw [this, map_sub, key _ hbv, key _ hb, sub_zero]
  rw [map_smul, smul_eq_mul] at h3
  exact (mul_eq_zero.1 h3).resolve_left hεpos.ne'

-- The second derivative of a `C²` function vanishing on the simplex, in two directions whose
-- coordinates sum to zero, is zero at every point of the simplex.
private lemma fderiv_fderiv_apply_eq_zero {K : ℕ} (hK : 1 ≤ K) {d : (Fin K → ℝ) → ℝ}
    (hd : ContDiff ℝ 2 d) (h0 : ∀ w : StdSimplex ℝ (Fin K), d w.weights = 0)
    (x : StdSimplex ℝ (Fin K)) {u v : Fin K → ℝ} (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) :
    fderiv ℝ (fun y => fderiv ℝ d y v) x.weights u = 0 := by
  have hd1 : Differentiable ℝ d := hd.differentiable (by norm_num)
  have hdv : Differentiable ℝ (fun y => fderiv ℝ d y v) :=
    ((hd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero
  exact fderiv_apply_eq_zero hK hdv (fun w => fderiv_apply_eq_zero hK hd1 h0 w hv) x hu

-- The drift coefficients sum to zero on the simplex.
private lemma sum_wrightFisherDrift {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : IsRateMatrix Q)
    (σ : Fin K → ℝ) (x : StdSimplex ℝ (Fin K)) : ∑ i, wrightFisherDrift K Q σ x i = 0 := by
  have hx := x.total_of_fintype
  simp only [wrightFisherDrift, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, ← Finset.sum_mul, hx, one_mul]
  simp only [← Finset.mul_sum, hQ.sum_row, mul_zero, Finset.sum_const_zero, zero_add]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

-- The multinomial covariance annihilates every function of `i` plus a function of `j` plus a
-- constant.
private lemma sum_cov_mul_eq_zero {K : ℕ} (x : Fin K → ℝ) (hx : ∑ i, x i = 1)
    (α β : Fin K → ℝ) (γ : ℝ) :
    ∑ i, ∑ j, x i * ((if i = j then 1 else 0) - x j) * (α j + β i - γ) = 0 := by
  have hrow : ∀ i, ∑ j, x i * ((if i = j then 1 else 0) - x j) * (α j + β i - γ) =
      x i * α i - x i * ∑ j, x j * α j := by
    intro i
    have hterm : ∀ j, x i * ((if i = j then 1 else 0) - x j) * (α j + β i - γ) =
        (if i = j then x i * (α j + β i - γ) else 0) - x i * (x j * α j) -
          x j * (x i * (β i - γ)) := by
      intro j; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, ← Finset.sum_mul, hx]
    ring
  simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.sum_mul, hx]
  ring

-- The generator's formula does not depend on the `C²` extension of a function on the simplex.
private lemma formula_eq {K : ℕ} (hK : 2 ≤ K) {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : IsRateMatrix Q) (σ : Fin K → ℝ) {f f' : (Fin K → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hf' : ContDiff ℝ 2 f') (heq : ∀ x : StdSimplex ℝ (Fin K), f x.weights = f' x.weights)
    (x : StdSimplex ℝ (Fin K)) :
    (1 / 2 : ℝ) *
        (∑ i, ∑ j, x.weights i * ((if i = j then 1 else 0) - x.weights j) *
          fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x.weights (Pi.single i 1)) +
      ∑ i, wrightFisherDrift K Q σ x i * fderiv ℝ f x.weights (Pi.single i 1) =
    (1 / 2 : ℝ) *
        (∑ i, ∑ j, x.weights i * ((if i = j then 1 else 0) - x.weights j) *
          fderiv ℝ (fun y => fderiv ℝ f' y (Pi.single j 1)) x.weights (Pi.single i 1)) +
      ∑ i, wrightFisherDrift K Q σ x i * fderiv ℝ f' x.weights (Pi.single i 1) := by
  have hK1 : 1 ≤ K := by omega
  set d : (Fin K → ℝ) → ℝ := fun y => f y - f' y
  have hd : ContDiff ℝ 2 d := hf.sub hf'
  have h0 : ∀ w : StdSimplex ℝ (Fin K), d w.weights = 0 := fun w => by simp [d, heq w]
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'd : Differentiable ℝ f' := hf'.differentiable (by norm_num)
  have hdd : Differentiable ℝ d := hd.differentiable (by norm_num)
  have hD1 : ∀ y v, fderiv ℝ f y v = fderiv ℝ f' y v + fderiv ℝ d y v := by
    intro y v
    have : fderiv ℝ d y = fderiv ℝ f y - fderiv ℝ f' y := fderiv_sub (hfd y) (hf'd y)
    rw [this, sub_apply]; ring
  have hf'v : ∀ v, Differentiable ℝ (fun y => fderiv ℝ f' y v) := fun v =>
    ((hf'.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  have hdv : ∀ v, Differentiable ℝ (fun y => fderiv ℝ d y v) := fun v =>
    ((hd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  have hD2 : ∀ y u v, fderiv ℝ (fun y => fderiv ℝ f y v) y u =
      fderiv ℝ (fun y => fderiv ℝ f' y v) y u + fderiv ℝ (fun y => fderiv ℝ d y v) y u := by
    intro y u v
    have hfun : (fun y => fderiv ℝ f y v) = fun y => fderiv ℝ f' y v + fderiv ℝ d y v :=
      funext fun y => hD1 y v
    rw [hfun, fderiv_fun_add (hf'v v y) (hdv v y), add_apply]
  clear_value d
  let i₀ : Fin K := ⟨0, by omega⟩
  have he : ∀ i : Fin K,
      ∑ k, ((Pi.single i (1 : ℝ) : Fin K → ℝ) - (Pi.single i₀ (1 : ℝ) : Fin K → ℝ)) k = 0 := by
    intro i
    simp [Finset.sum_sub_distrib]
  have hc : ∀ i, fderiv ℝ d x.weights (Pi.single i 1) =
      fderiv ℝ d x.weights (Pi.single i₀ 1) := by
    intro i
    have := fderiv_apply_eq_zero hK1 hdd h0 x (he i)
    rw [map_sub] at this
    linarith
  have hB : ∀ i j, fderiv ℝ (fun y => fderiv ℝ d y (Pi.single j 1)) x.weights (Pi.single i 1) =
      fderiv ℝ (fun y => fderiv ℝ d y (Pi.single j 1)) x.weights (Pi.single i₀ 1) +
        fderiv ℝ (fun y => fderiv ℝ d y (Pi.single i₀ 1)) x.weights (Pi.single i 1) -
        fderiv ℝ (fun y => fderiv ℝ d y (Pi.single i₀ 1)) x.weights (Pi.single i₀ 1) := by
    intro i j
    have h := fderiv_fderiv_apply_eq_zero hK1 hd h0 x (he i) (he j)
    have hfun : (fun y => fderiv ℝ d y
        ((Pi.single j (1 : ℝ) : Fin K → ℝ) - (Pi.single i₀ (1 : ℝ) : Fin K → ℝ))) =
        fun y => fderiv ℝ d y (Pi.single j 1) - fderiv ℝ d y (Pi.single i₀ 1) :=
      funext fun y => map_sub _ _ _
    rw [hfun, fderiv_fun_sub (hdv _ _) (hdv _ _), sub_apply, map_sub,
      map_sub] at h
    linarith
  have hsum1 : ∑ i, wrightFisherDrift K Q σ x i * fderiv ℝ d x.weights (Pi.single i 1) = 0 := by
    rw [Finset.sum_congr rfl fun i _ => by rw [hc i], ← Finset.sum_mul,
      sum_wrightFisherDrift hQ σ x, zero_mul]
  have hsum2 : ∑ i, ∑ j, x.weights i * ((if i = j then 1 else 0) - x.weights j) *
      fderiv ℝ (fun y => fderiv ℝ d y (Pi.single j 1)) x.weights (Pi.single i 1) = 0 := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hB i j]]
    exact sum_cov_mul_eq_zero _ x.total_of_fintype _ _ _
  have hrw2 : ∀ i j, fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x.weights (Pi.single i 1) =
      fderiv ℝ (fun y => fderiv ℝ f' y (Pi.single j 1)) x.weights (Pi.single i 1) +
        fderiv ℝ (fun y => fderiv ℝ d y (Pi.single j 1)) x.weights (Pi.single i 1) :=
    fun i j => hD2 _ _ _
  have hrw1 : ∀ i, fderiv ℝ f x.weights (Pi.single i 1) =
      fderiv ℝ f' x.weights (Pi.single i 1) + fderiv ℝ d x.weights (Pi.single i 1) :=
    fun i => hD1 _ _
  simp only [hrw2, hrw1, mul_add, Finset.sum_add_distrib, hsum1, hsum2]
  ring

end Helpers

/-- **Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection.**
For `K ≥ 2`, a real rate matrix `Q`, and real genic selection coefficients `σ`, the generator
is an operator on restrictions of ambient `C²` functions to
`Δ_{K-1} = {x ∈ [0, 1]^K : ∑ i, x_i = 1}`, represented by `StdSimplex ℝ (Fin K)`.
The entry `Q i j` for `i ≠ j` is the scaled mutation rate from type `i` to type `j`;
`IsRateMatrix Q` requires nonnegative off-diagonal entries and zero row sums.

Its defining condition, for every ambient `C²` function `f` and every `x ∈ Δ_{K-1}`, is
`L(f|Δ)(x) = (1/2) ∑ i,j, x_i (δ_ij - x_j) ∂_i∂_j f(x) + ∑ i, b_i(x) ∂_i f(x)`,
where `b_i(x) = ∑ j, x_j Q j i + x_i (σ_i - ∑ j, σ_j x_j)` and `δ_ij` is `1` if `i = j`
and `0` otherwise. Partial derivatives of a restriction are evaluated using its ambient
extension: `∂_i f(x) = fderiv ℝ f x (Pi.single i 1)` and
`∂_i∂_j f(x) = fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1)`.
The operator's domain consists of functions admitting such an extension; the defining
condition is required for every extension of each restriction.

Sources: R. Durrett, *Probability Models for DNA Sequence Evolution*, second edition,
Springer (2008), §8.1, pp. 313–315; proof of Theorem 8.5, p. 321; Examples 7.4–7.5,
pp. 252–254, https://doi.org/10.1007/978-0-387-78168-6.
A. D. Barbour, S. N. Ethier and R. C. Griffiths, "A transition function expansion for a diffusion
model with selection", *Annals of Applied Probability* 10 (2000), 123–162, §1, (1.1)–(1.2)
and the subsequent domain and derivative convention,
https://doi.org/10.1214/aoap/1019737667. -/
noncomputable def wrightFisherGenerator (K : ℕ) (hK : 2 ≤ K)
    (Q : Matrix (Fin K) (Fin K) ℝ) (hQ : IsRateMatrix Q) (σ : Fin K → ℝ) :
    {L : C2SimplexFunction K → StdSimplex ℝ (Fin K) → ℝ //
      ∀ (f : (Fin K → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : StdSimplex ℝ (Fin K)),
        L ⟨fun y => f y.weights, ⟨f, hf, rfl⟩⟩ x =
          (1 / 2 : ℝ) *
            (∑ i, ∑ j, x.weights i * ((if i = j then 1 else 0) - x.weights j) *
              fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1))
                x.weights (Pi.single i 1)) +
          ∑ i, wrightFisherDrift K Q σ x i * fderiv ℝ f x.weights (Pi.single i 1)} :=
  ⟨fun g x =>
      (1 / 2 : ℝ) *
          (∑ i, ∑ j, x.weights i * ((if i = j then 1 else 0) - x.weights j) *
            fderiv ℝ (fun y => fderiv ℝ g.2.choose y (Pi.single j 1))
              x.weights (Pi.single i 1)) +
        ∑ i, wrightFisherDrift K Q σ x i * fderiv ℝ g.2.choose x.weights (Pi.single i 1),
    fun f hf x => by
      obtain ⟨hc, heq⟩ := Classical.choose_spec (⟨f, hf, rfl⟩ :
        ∃ f' : (Fin K → ℝ) → ℝ, ContDiff ℝ 2 f' ∧
          (fun y : StdSimplex ℝ (Fin K) => f y.weights) = fun y => f' y.weights)
      exact formula_eq hK hQ σ hc hf (fun y => (congrFun heq y).symm) x⟩

end WantedExt.Biology.WrightFisherGeneratorWanted

end
