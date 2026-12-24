/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.WrightFisherChain
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Neutral Wright–Fisher migration between two patches

The one-step law on pairs of counts preserves the expected frequency in the combined
population. Both extinction states are absorbing. For the two-patch differential operator,
the merged-patch entropy profile satisfies the pointwise subsolution inequality.

## References

* ATLAS, *Migration between patches slows neutral extinction in a two-patch Wright–Fisher
  metacommunity*, model, differential operator, item 3 and its expansion.
-/

@[expose] public noncomputable section

open Finset ProbabilityTheory Set.Icc
open scoped unitInterval Topology
open MathlibExt.Biology.PopulationGenetics.WrightFisherChain

namespace Domains.Biology.PopulationGenetics.TwoPatchWrightFisher

/-- **Combined frequency.** For real frequencies $x,y$ and relative second-patch size $d$,
the weighted frequency is $(x+dy)/(1+d)$. The model uses $0<d\le 1$; the formula returns
zero at $d=-1$. -/
def pooled (d x y : ℝ) : ℝ := (x + d * y) / (1 + d)

/-- **Two-patch exchange.** For size ratio $d$ and exchange fraction $s$ in $[0,1]$, the
frequencies $x,y\in[0,1]$ become $((1-ds)x+dsy,(1-s)y+sx)$. -/
def migrate (d s x y : I) : I × I := (convexComb x y (d * s), convexComb y x s)

/-- For $d,s,x,y\in[0,1]$, exchange preserves the combined frequency $(x+dy)/(1+d)$. -/
theorem pooled_migrate (d s x y : I) :
    pooled d (migrate d s x y).1 (migrate d s x y).2 = pooled d x y := by
  simp only [pooled, migrate, coe_convexComb, Set.Icc.coe_mul]
  ring

/-- **Finite two-patch parameters.** Patch sizes $N,M$ are positive integers with $M=dN$
for $d\in[0,1]$. The exchange rate satisfies $0<\kappa\le N$, the range in which the
exchange fraction $\kappa/N$ for a time step $1/N$ is at most one. -/
structure Chain where
  N : ℕ
  M : ℕ
  d : I
  κ : ℝ
  size : (M : ℝ) = d * N
  pos : 0 < M
  rate : κ ∈ Set.Ioc 0 (N : ℝ)

namespace Chain

variable (c : Chain)

private lemma first_pos : 0 < c.N := by
  exact_mod_cast c.rate.1.trans_le c.rate.2

/-- **One step of the two-patch chain.** Starting at any frequencies $x,y\in[0,1]$, let
$(p,q)$ be their exchange with size ratio $d=M/N$ and fraction $\kappa/N$. The probability
of counts $(i,j)$ after time $1/N$ is the product of the masses at $i$ and $j$ of
$\mathrm{Bin}(N,p)$ and $\mathrm{Bin}(M,q)$ respectively. The next frequencies are
$i/N,j/M$. -/
def transition (x y : I) (ij : Fin (c.N + 1) × Fin (c.M + 1)) : ℝ :=
  let s : I := ⟨c.κ / c.N, div_nonneg c.rate.1.le (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast c.first_pos : (0 : ℝ) < c.N)).mpr c.rate.2⟩
  let p := migrate c.d s x y
  bernstein c.N ij.1 p.1 * bernstein c.M ij.2 p.2

/-- From any pair of frequencies in the unit square the one-step count probabilities
are nonnegative and sum to one. -/
theorem stochastic (x y : I) :
    (∀ ij, 0 ≤ c.transition x y ij) ∧ ∑ ij, c.transition x y ij = 1 := by
  refine ⟨fun _ ↦ mul_nonneg bernstein_nonneg bernstein_nonneg, ?_⟩
  simp only [transition, Fintype.sum_prod_type, ← mul_sum, bernstein.probability, mul_one]

/-- **Absorbing extinction states.** At frequencies $(0,0)$ the next counts are $(0,0)$
with probability one. At $(1,1)$ they are the two patch sizes with probability one. -/
theorem absorbing :
    c.transition 0 0 (0, 0) = 1 ∧ c.transition 1 1 (Fin.last c.N, Fin.last c.M) = 1 := by
  have h (n : ℕ) (hn : 0 < n) : bernstein n (Fin.last n) 1 = 1 := by
    simpa [wrightFisher, bernstein.z_last hn.ne'] using wrightFisher_prob_last_last n
  have h₀ (n : ℕ) : bernstein n (0 : Fin (n + 1)) 0 = 1 := by
    simpa [wrightFisher] using wrightFisher_prob_zero_zero n
  simp only [transition, migrate, convexComb_eq, h₀, h c.N c.first_pos, h c.M c.pos, one_mul,
    and_self]

private lemma mean_grid {n : ℕ} (hn : 0 < n) (p : I) :
    ∑ i : Fin (n + 1), bernstein n i p * (bernstein.z i : ℝ) = p := by
  have h := integral_of_hasLaw_binomial (n := n) (p := p) HasLaw.id
  rw [integral_map_cast_binomial, ← Nat.range_succ_eq_Iic] at h
  simp only [id_eq, smul_eq_mul] at h
  simp only [coe_z, ← mul_div_assoc, ← sum_div, bernstein_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (n.choose i : ℝ) * (p : ℝ) ^ i *
    (1 - (p : ℝ)) ^ (n - i) * i), h, mul_div_cancel_right₀ _ (by positivity)]

/-- **Conservation in expectation.** For initial frequencies $x,y\in[0,1]$ and next counts
$i,j$, the mean of $(i/N+d j/M)/(1+d)$ after exchange and independent resampling equals
$(x+dy)/(1+d)$. -/
theorem mean_pooled (x y : I) :
    ∑ ij, c.transition x y ij * pooled c.d (bernstein.z ij.1) (bernstein.z ij.2) =
      pooled c.d x y := by
  have h (p q : I) : ∑ ij : Fin (c.N + 1) × Fin (c.M + 1),
      bernstein c.N ij.1 p * bernstein c.M ij.2 q *
        pooled c.d (bernstein.z ij.1) (bernstein.z ij.2) = pooled c.d p q := by
    simp only [pooled, ← mul_div_assoc, ← sum_div, Fintype.sum_prod_type]
    congr 1
    simp only [mul_add, sum_add_distrib, mul_assoc, ← mul_sum, ← sum_mul,
      bernstein.probability, one_mul, mul_left_comm (bernstein c.M _ q) (c.d : ℝ),
      mean_grid c.pos, mean_grid c.first_pos]
  unfold transition
  dsimp only
  rw [h, pooled_migrate]

end Chain

/-- **Two-patch differential operator.** For real $d,\kappa$ and $u:\mathbb R^2\to\mathbb R$,
its value at $(x,y)$ is

$$\frac{x(1-x)}2 u_{xx}+\frac{y(1-y)}{2d}u_{yy}
-\kappa\big(d(x-y)u_x+(y-x)u_y\big).$$

The model uses $0<d\le 1$ and $\kappa>0$. Partial derivatives use coordinate lines in the
ambient plane; undefined derivatives and division by zero have value zero. -/
def generator (d κ : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  x * (1 - x) / 2 * deriv (deriv (fun t ↦ u t y)) x +
    y * (1 - y) / (2 * d) * deriv (deriv (u x)) y -
    κ * (d * (x - y) * deriv (fun t ↦ u t y) x + (y - x) * deriv (u x) y)

/-- **Merged-patch profile.** At real arguments $d,x,y$, put $z=(x+dy)/(1+d)$.
The profile is $-2(1+d)(z\log z+(1-z)\log(1-z))$, with natural logarithms of absolute
values, $\log 0=0$ and division by zero equal to zero. -/
def merged (d x y : ℝ) : ℝ := 2 * (1 + d) * Real.binEntropy (pooled d x y)

/-- For every positive size ratio $d$, the merged-patch profile vanishes at both
extinction states. -/
theorem merged_corners {d : ℝ} (hd : 0 < d) : merged d 0 0 = 0 ∧ merged d 1 1 = 0 := by
  simp [merged, pooled, div_self (by positivity : 1 + d ≠ 0)]

private lemma entropy_slice {g : ℝ → ℝ} {a t : ℝ} (b : ℝ)
    (hg : ∀ r, HasDerivAt g a r) (ht : g t ∈ Set.Ioo 0 1) :
    deriv (fun r ↦ b * Real.binEntropy (g r)) t =
      b * ((Real.log (1 - g t) - Real.log (g t)) * a) ∧
    deriv (deriv (fun r ↦ b * Real.binEntropy (g r))) t =
      b * ((-a / (1 - g t) - a / g t) * a) := by
  have heq : deriv (fun r ↦ b * Real.binEntropy (g r)) =ᶠ[𝓝 t]
      fun r ↦ b * ((Real.log (1 - g r) - Real.log (g r)) * a) := by
    filter_upwards [(hg t).continuousAt.eventually (isOpen_Ioo.mem_nhds ht)] with r hr
    exact (((Real.hasDerivAt_binEntropy hr.1.ne' hr.2.ne).comp r (hg r)).const_mul b).deriv
  refine ⟨heq.eq_of_nhds, heq.deriv_eq.trans ?_⟩
  exact (((((hg t).const_sub 1).log (sub_pos.mpr ht.2).ne').sub
    ((hg t).log ht.1.ne')).mul_const a |>.const_mul b).deriv

/-- **Generator on the merged-patch profile.** For $d>0$, any real $\kappa$ and real $x,y$
with $0<z=(x+dy)/(1+d)<1$, the negative generator on the merged profile equals
$[x(1-x)+dy(1-y)]/[(1+d)z(1-z)]$. -/
theorem neg_generator_merged {d x y : ℝ} (hd : 0 < d) (κ : ℝ)
    (hz : pooled d x y ∈ Set.Ioo 0 1) :
    -generator d κ (merged d) x y =
      (x * (1 - x) + d * y * (1 - y)) / ((1 + d) * pooled d x y * (1 - pooled d x y)) := by
  have hx : ∀ t, HasDerivAt (fun r ↦ pooled d r y) (1 / (1 + d)) t := fun t ↦
    ((hasDerivAt_id' t).add_const (d * y)).div_const _
  have hy : ∀ t, HasDerivAt (pooled d x) (d / (1 + d)) t := fun t ↦ by
    have h := (((hasDerivAt_id' t).const_mul d).const_add x).div_const (1 + d)
    rw [mul_one] at h
    exact h
  obtain ⟨hx₁, hx₂⟩ := entropy_slice (2 * (1 + d)) hx (t := x) hz
  obtain ⟨hy₁, hy₂⟩ := entropy_slice (2 * (1 + d)) hy (t := y) hz
  unfold generator merged
  rw [hx₁, hx₂, hy₁, hy₂]
  have h₀ := hz.1
  have h₁ := sub_pos.mpr hz.2
  field_simp
  ring

/-- **Merged-patch subsolution inequality.** For $d>0$ and any real $\kappa$, the negative
generator on the merged profile is at most one everywhere in the closed unit square
except $(0,0)$ and $(1,1)$. -/
theorem merged_subsolution {d x y : ℝ} (hd : 0 < d) (κ : ℝ)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (h₀ : (x, y) ≠ (0, 0)) (h₁ : (x, y) ≠ (1, 1)) :
    -generator d κ (merged d) x y ≤ 1 := by
  have hz : pooled d x y ∈ Set.Ioo 0 1 := by
    have h : 0 < 1 + d := by positivity
    constructor
    · apply div_pos _ h
      rcases hx.1.eq_or_lt with e | e
      · have : 0 < y := hy.1.lt_of_ne fun f ↦ h₀ (Prod.ext e.symm f.symm)
        exact add_pos_of_nonneg_of_pos hx.1 (mul_pos hd this)
      exact add_pos_of_pos_of_nonneg e (mul_nonneg hd.le hy.1)
    · apply (div_lt_one h).mpr
      rcases hx.2.eq_or_lt with e | e
      · have : y < 1 := hy.2.lt_of_ne fun f ↦ h₁ (Prod.ext e f)
        exact add_lt_add_of_le_of_lt hx.2 (by simpa using mul_lt_mul_of_pos_left this hd)
      exact add_lt_add_of_lt_of_le e (by simpa using mul_le_mul_of_nonneg_left hy.2 hd.le)
  have hden := mul_pos (mul_pos (by positivity : 0 < 1 + d) hz.1) (sub_pos.mpr hz.2)
  rw [neg_generator_merged hd κ hz, div_le_one hden]
  unfold pooled
  field_simp
  nlinarith [mul_nonneg hd.le (sq_nonneg (x - y))]

end Domains.Biology.PopulationGenetics.TwoPatchWrightFisher
