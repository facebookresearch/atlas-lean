/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Excess degree at a random edge end

A vertex of degree zero contributes no half-edges. Each vertex of degree $k+1$ contributes
$k+1$ half-edges, all leaving $k$ other ends at the vertex. The size-biased shifted law is a
probability mass function even for an unbounded degree distribution with finite positive mean.
On the closed unit interval its generating function gives the derivative of the original one,
with a one-sided interpretation at the boundary.
-/

public noncomputable section

namespace MathlibExt.Probability

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

private abbrev mass (p : PMF ℕ) (k : ℕ) := (p k).toReal

private theorem mass_sum (p : PMF ℕ) : HasSum (mass p) 1 := by
  have h := (ENNReal.summable_toReal p.tsum_coe_ne_top).hasSum
  simpa only [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one] using h

private theorem mass_pgf (p : PMF ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    HasSum (fun k ↦ x ^ k * mass p k) (pgf id p.toMeasure x) := by
  have sum := (mass_sum p).summable.of_norm_bounded (f := fun k ↦ x ^ k * mass p k) (fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg (pow_le_one₀ (abs_nonneg x) hx))
  rw [pgf_eq_tsum _ _ measurable_id hx]
  apply sum.hasSum_iff.mpr
  apply tsum_congr; intro k
  have eq : {ω : ℕ | id ω = k} = {k} := rfl
  rw [eq, Measure.real_def, p.toMeasure_apply_singleton _ (measurableSet_singleton _)]

private def ofRealMass (f : ℕ → ℝ) (hn : ∀ k, 0 ≤ f k) (hs : HasSum f 1) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (f k), by
    apply CompleteLattice.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hs.summable, hs.tsum_eq, ENNReal.ofReal_one]⟩

private theorem ofRealMass_apply (f : ℕ → ℝ) (hn hs) (k) : mass (ofRealMass f hn hs) k = f k :=
  ENNReal.toReal_ofReal (hn k)

private theorem shifted {p : PMF ℕ} {μ : ℝ} (mean : HasSum (fun k ↦ k * mass p k) μ) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * mass p (k + 1)) μ := by
  apply (hasSum_nat_add_iff (f := fun k ↦ k * mass p k) 1).mpr
  simpa using mean

/-- **Excess-degree distribution.** Given a degree law $p$ on the natural numbers with
finite positive mean $\mu$, the remaining degree after arriving along a uniformly sampled
half-edge has mass $(k+1)p_{k+1}/\mu$ at $k$. Isolates contribute no half-edges.

Source: M. E. J. Newman, S. H. Strogatz and D. J. Watts, *Random graphs with arbitrary degree
distributions and their applications*, [§II A, equations (8)–(9), pp. 3–4](https://arxiv.org/pdf/cond-mat/0007235v2#page=3). -/
def excessDegreeLaw (p : PMF ℕ) (μ : ℝ) (pos : 0 < μ)
    (mean : HasSum (fun k : ℕ ↦ (k : ℝ) * (p k).toReal) μ) : PMF ℕ :=
  ofRealMass (fun k ↦ ((k + 1 : ℕ) : ℝ) * (p (k + 1)).toReal / μ)
    (fun _ ↦ by positivity) (by simpa [pos.ne'] using (shifted mean).div_const μ)

private theorem excess_mass {p : PMF ℕ} {μ : ℝ} (pos mean) (k : ℕ) :
    mass (excessDegreeLaw p μ pos mean) k = ((k + 1 : ℕ) : ℝ) * mass p (k + 1) / μ :=
  ofRealMass_apply ..

-- On the entire closed interval the secant of z^k is bounded by k. This allows the first
-- moment alone to dominate the difference quotients, also when the series has radius one.
private theorem slope_bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ne : y ≠ x) (k : ℕ) :
    |slope (fun z : ℝ ↦ z ^ k) x y| ≤ k := by
  rw [slope_def_field, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))]
  have h := abs_pow_sub_pow_le y x k
  have pow := pow_le_one₀ (le_max_of_le_left (abs_nonneg y)) (max_le hy hx) (n := k - 1)
  calc
    |y ^ k - x ^ k| ≤ |y - x| * k * max |y| |x| ^ (k - 1) := h
    _ ≤ |y - x| * k * 1 := mul_le_mul_of_nonneg_left pow (by positivity)
    _ = _ := by ring

private theorem pgf_deriv_raw (p : PMF ℕ) {μ : ℝ} (mean : HasSum (fun k ↦ k * mass p k) μ)
    (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (pgf id p.toMeasure) (∑' k : ℕ, (k * x ^ (k - 1)) * mass p k)
      (Icc (-1 : ℝ) 1) x := by
  let S := Icc (-1 : ℝ) 1 \ {x}
  let f := fun y k ↦ slope (fun z : ℝ ↦ z ^ k) x y * mass p k
  have absx : |x| ≤ 1 := abs_le.mpr hx
  have limits (k : ℕ) : Tendsto (fun y ↦ f y k) (𝓝[S] x) (𝓝 ((k * x ^ (k - 1)) * mass p k)) :=
    ((hasDerivAt_pow k x).tendsto_slope.mono_left
      (nhdsWithin_mono _ (sdiff_subset_compl _ _))).mul_const _
  have dom : ∀ᶠ y in 𝓝[S] x, ∀ k, ‖f y k‖ ≤ k * mass p k := by
    filter_upwards [self_mem_nhdsWithin] with y hy k
    dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right (slope_bound absx (abs_le.mpr hy.1) hy.2 k)
      ENNReal.toReal_nonneg
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine (tendsto_tsum_of_dominated_convergence mean.summable limits dom).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have sy := mass_pgf p y (abs_le.mpr hy.1)
  have sx := mass_pgf p x absx
  change (∑' k, f y k) = slope (pgf id p.toMeasure) x y
  rw [slope_def_field]
  rw [← ((sy.sub sx).div_const (y - x)).tsum_eq]
  apply tsum_congr; intro k; simp only [f, slope_def_field]; ring

/-- **Derivative formula for the excess-degree generating function.** Let $p$ be a probability
law on the natural numbers with finite positive mean $\mu=\sum_k k\,p_k$, and let $q$ be its
excess law
([Excess-degree distribution](../../not-yet-classified/excess-degree-law/excess-degree-law.md)):
the probability law on the natural numbers with mass $q_k=(k+1)p_{k+1}/\mu$ at $k$, so that
$\sum_k q_k=1$. Write $G_0(x)=\sum_k p_k x^k$ and $G_1(x)=\sum_k q_k x^k$ for the vertex and
excess generating functions, the probability generating functions of $p$ and of $q$. Then
$q_k=(k+1)p_{k+1}/\mu$ for every $k$, and $G_0(1)=G_1(1)=1$. For $x\in[0,1]$ the derivative of
$G_0$ at $x$ relative to $[0,1]$ equals $\mu\,G_1(x)$. At one this is the left derivative, hence
exactly $\mu$; for $x\in[0,1)$ the derivative is two-sided. No second moment is required.

For a finite degree sequence with positive total degree, the excess law of the degree law of a
uniformly chosen vertex is the law of the remaining degree $d(v)-1$ at a uniformly chosen
half-edge, as the page on uniform
[half-edge sampling](../../not-yet-classified/excess-degree-law/uniform-half-edge-excess-degree.md)
states.

Sources:
- [M. E. J. Newman, S. H. Strogatz and D. J. Watts, *Random graphs with arbitrary degree
  distributions and their applications*, arXiv version 2 (§II A, equations (2), (3), (5),
  (8)–(9), pp. 3–4)][newman2001randomv2], for the vertex generating function $G_0$, its value
  $G_0(1)=1$ and derivative $G_0'(1)=\mu$ at one, and the excess generating function
  $G_1=G_0'/\mu$; the mass $(k+1)p_{k+1}/\mu$ is read off from (9) here; published as
  [M. E. J. Newman, S. H. Strogatz and D. J. Watts, *Random graphs with arbitrary degree
  distributions and their applications*, Physical Review E 64 (2001), 026118
  (§II A)][newman2001random] (not read; unverified).
- [R. van der Hofstad, *Random Graphs and Complex Networks, Volume 1*, author's copy (§1.2,
  Theorem 1.1 and equations (1.2.2) and (1.2.4), pp. 2–3)][vanderhofstad2018online], for the
  size-biased law $kp_k/\mu$ of the degree at an end of a uniformly chosen edge, which the excess
  law shifts down by one; published as [R. van der Hofstad, *Random Graphs and Complex Networks,
  Volume 1*, Cambridge University Press, 2017][vanderhofstad2017random] (not read; unverified). -/
theorem excessDegree_generating_function (p : PMF ℕ) (μ : ℝ) (pos : 0 < μ)
    (mean : HasSum (fun k : ℕ ↦ (k : ℝ) * (p k).toReal) μ) :
    let q := excessDegreeLaw p μ pos mean
    let G₀ := pgf id p.toMeasure
    let G₁ := pgf id q.toMeasure
    (∀ k : ℕ, (q k).toReal = ((k + 1 : ℕ) : ℝ) * (p (k + 1)).toReal / μ) ∧
      G₀ 1 = 1 ∧ G₁ 1 = 1 ∧ HasDerivWithinAt G₀ μ (Iic 1) 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G₀ (μ * G₁ x) (Icc 0 1) x) ∧
      ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt G₀ (μ * G₁ x) x := by
  intro q G₀ G₁
  have bounds (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have d (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt G₀ (μ * G₁ x) (Icc (-1) 1) x := by
    have sq := (mass_pgf q x (abs_le.mpr (bounds x hx))).mul_left μ
    have tail : HasSum (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) * x ^ k) * mass p (k + 1)) (μ * G₁ x) := by
      convert sq using 1; funext k
      change _ = μ * (x ^ k * mass (excessDegreeLaw p μ pos mean) k)
      rw [excess_mass]; field_simp
    have total : HasSum (fun k : ℕ ↦ (k * x ^ (k - 1)) * mass p k) (μ * G₁ x) := by
      have h := (hasSum_nat_add_iff (f := fun k : ℕ ↦ (k * x ^ (k - 1)) * mass p k) 1).mp
        (by simpa using tail)
      simpa using h
    rw [← total.tsum_eq]; exact pgf_deriv_raw p mean x (bounds x hx)
  refine ⟨excess_mass pos mean, pgf_one .., pgf_one .., ?_,
    fun x hx ↦ (d x hx).mono (fun y ↦ bounds y), ?_⟩
  · have endpoint := (d 1 (by constructor <;> norm_num)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 1))
    simpa [G₁] using endpoint
  · intro x hx; exact (d x ⟨hx.1, hx.2.le⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [hx.1]) hx.2)

private abbrev reciprocal (q : PMF ℕ) (k : ℕ) := mass q k / ((k + 1 : ℕ) : ℝ)

private theorem reciprocal_summable (q : PMF ℕ) : Summable (reciprocal q) :=
  (mass_sum q).summable.of_nonneg_of_le (fun k ↦ div_nonneg ENNReal.toReal_nonneg (by positivity))
    (fun k ↦ div_le_self ENNReal.toReal_nonneg (by exact_mod_cast Nat.succ_pos k))

private theorem reciprocal_pos (q : PMF ℕ) : 0 < ∑' k, reciprocal q k := by
  have ex : ∃ k, 0 < mass q k := by
    by_contra! no
    have zero : mass q = fun _ ↦ 0 := funext fun k ↦ le_antisymm (no k) ENNReal.toReal_nonneg
    have eq := (mass_sum q).tsum_eq; simp [zero] at eq
  obtain ⟨k, hk⟩ := ex
  exact (reciprocal_summable q).tsum_pos (fun i ↦ div_nonneg ENNReal.toReal_nonneg (by positivity))
    k (div_pos hk (by positivity))

private theorem mass_ext {p r : PMF ℕ} (h : ∀ k, mass p k = mass r k) : p = r := by
  apply PMF.ext; intro k
  simpa [p.apply_ne_top k, r.apply_ne_top k] using (ENNReal.toReal_eq_toReal_iff ..).mp (h k)

private theorem invert_tail {p q : PMF ℕ} {μ : ℝ} (pos mean) (h : excessDegreeLaw p μ pos mean = q)
    (k : ℕ) : mass p (k + 1) = μ * reciprocal q k := by
  rw [← h, reciprocal, excess_mass]; field_simp

private theorem invert_mean {p q : PMF ℕ} {μ : ℝ} (pos mean)
    (h : excessDegreeLaw p μ pos mean = q) :
    μ = (1 - mass p 0) / (∑' k, reciprocal q k) := by
  apply (eq_div_iff (reciprocal_pos q).ne').mpr
  have tot := (mass_sum p).summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, (mass_sum p).tsum_eq, invert_tail pos mean h,
    (reciprocal_summable q).tsum_mul_left] at tot
  linarith

/-- **Recovering a degree distribution from its excess law and isolate mass.** Fix any
probability law $q$ on the natural numbers and any isolate probability $0\le a<1$. There is
exactly one finite positive mean $\mu$ and degree law $p$ with $p_0=a$ and excess law $q$.
Writing $h=\sum_{k\ge0}q_k/(k+1)$, one has $h>0$, $\mu=(1 - a)/h$, and
$p_{k+1}=\mu q_k/(k+1)$. No moment assumption on $q$ is needed.

Source: M. E. J. Newman, S. H. Strogatz and D. J. Watts, *Random graphs with arbitrary degree
distributions and their applications*, [§II A, equations (8)–(9), pp. 3–4](https://arxiv.org/pdf/cond-mat/0007235v2#page=3),
for the forward size bias. The inverse characterization is not stated in the source and is
proved here. -/
theorem excessDegree_inverse (q : PMF ℕ) (a : ℝ) (ha : a ∈ Ico (0 : ℝ) 1) :
    let h := ∑' k : ℕ, (q k).toReal / ((k + 1 : ℕ) : ℝ)
    let realizes := fun P : ℝ × PMF ℕ ↦ (P.2 0).toReal = a ∧
      ∃ pos mean, excessDegreeLaw P.2 P.1 pos mean = q
    0 < h ∧ (∃! P, realizes P) ∧ ∀ P, realizes P →
      P.1 = (1 - a) / h ∧
      ∀ k : ℕ, (P.2 (k + 1)).toReal = P.1 * ((q k).toReal / ((k + 1 : ℕ) : ℝ)) := by
  intro h realizes
  let μ := (1 - a) / h
  have hpos : 0 < h := reciprocal_pos q
  have pos : 0 < μ := div_pos (sub_pos.mpr ha.2) hpos
  let f : ℕ → ℝ := fun n ↦ Nat.casesOn n a (fun k ↦ μ * reciprocal q k)
  have fn (n : ℕ) : 0 ≤ f n := by
    cases n with
    | zero => exact ha.1
    | succ k => exact mul_nonneg pos.le (div_nonneg ENNReal.toReal_nonneg (by positivity))
  have tail : HasSum (fun k ↦ f (k + 1)) (1 - a) := by
    have eq : μ * h = 1 - a := div_mul_cancel₀ _ hpos.ne'
    exact eq ▸ (reciprocal_summable q).hasSum.mul_left μ
  have prob : HasSum f 1 := by
    have hs := (hasSum_nat_add_iff (f := f) 1).mp tail
    simpa only [Finset.sum_range_one, show f 0 = a from rfl, sub_add_cancel] using hs
  let p := ofRealMass f fn prob
  have pm (n : ℕ) : mass p n = f n := ofRealMass_apply ..
  have cancel (k : ℕ) : ((k + 1 : ℕ) : ℝ) * mass p (k + 1) = μ * mass q k := by
    rw [pm]; change _ * (μ * (mass q k / _)) = _; field_simp
  have mean : HasSum (fun k : ℕ ↦ k * mass p k) μ := by
    have hs : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * mass p (k + 1)) μ := by
      simp only [cancel]; simpa using (mass_sum q).mul_left μ
    simpa using (hasSum_nat_add_iff (f := fun k : ℕ ↦ k * mass p k) 1).mp hs
  have ex : realizes (μ, p) := by
    refine ⟨pm 0, pos, mean, mass_ext (fun k ↦ ?_)⟩
    rw [excess_mass, cancel]; field_simp
  have formula (P : ℝ × PMF ℕ) (r : realizes P) : P.1 = μ ∧
      ∀ k : ℕ, mass P.2 (k + 1) = P.1 * reciprocal q k := by
    obtain ⟨h0, hp, hm, eq⟩ := r
    exact ⟨(invert_mean hp hm eq).trans (by rw [show mass P.2 0 = a from h0]), invert_tail hp hm eq⟩
  refine ⟨hpos, ⟨(μ, p), ex, ?_⟩, formula⟩
  intro P hP; obtain ⟨eq, coeff⟩ := formula P hP
  apply Prod.ext eq; apply mass_ext; intro n; cases n with
  | zero => exact hP.1.trans ex.1.symm
  | succ k => rw [coeff, eq, pm]

/-- **Excess degree of a uniformly sampled half-edge.** Give each vertex $v$ of a finite
degree sequence $d$ exactly $d(v)$ distinct half-edges. If the total $D$ of all degrees is
positive, the distribution of the degree of a uniform vertex has mean $D/|V|$. Its excess
law is exactly the distribution of $d(v)-1$ at a uniformly chosen half-edge. This identity
is independent of how the half-edges are paired; isolated vertices are retained in the
vertex sample but never reached in the half-edge sample.

Source: M. E. J. Newman, S. H. Strogatz and D. J. Watts, *Random graphs with arbitrary degree
distributions and their applications*, [§II A, equations (8)–(9), pp. 3–4](https://arxiv.org/pdf/cond-mat/0007235v2#page=3),
for the sampling bias and the subtraction of the incoming edge, argued there for large random
graphs. The exact identity for a finite degree sequence is proved here. -/
theorem uniformHalfEdge_excessDegree {V : Type*} [Fintype V] (d : V → ℕ) (nonzero : 0 < ∑ v, d v) :
    let μ := ((∑ v, d v : ℕ) : ℝ) / Fintype.card V
    ∃ (p : PMF ℕ) (pos : 0 < μ) (mean : HasSum (fun k : ℕ ↦ (k : ℝ) * (p k).toReal) μ),
      (∀ k, (p k).toReal = ((Finset.univ.filter (fun v ↦ d v = k)).card : ℝ) / Fintype.card V) ∧
      ∀ k, (excessDegreeLaw p μ pos mean k).toReal =
        ((Finset.univ.filter (fun e : Σ v, Fin (d v) ↦ d e.1 - 1 = k)).card : ℝ) /
          Fintype.card (Σ v, Fin (d v)) := by
  classical
  intro μ
  have nv : 0 < Fintype.card V := by
    by_contra! zero; have := Fintype.card_eq_zero_iff.mp (by omega : Fintype.card V = 0)
    simp at nonzero
  have tot : Fintype.card (Σ v, Fin (d v)) = ∑ v, d v := by simp [Fintype.card_sigma]
  have pos : 0 < μ := div_pos (by exact_mod_cast nonzero) (by exact_mod_cast nv)
  let J := fun k ↦ (Finset.univ.filter (fun v ↦ d v = k)).card
  have group (w : ℕ → ℝ) : HasSum (fun k ↦ (J k : ℝ) * w k) (∑ v, w (d v)) := by
    have hs := hasSum_sum (s := (Finset.univ : Finset V)) (fun v _ ↦ hasSum_ite_eq (d v) (w (d v)))
    refine hs.congr_fun (fun k ↦ ?_)
    dsimp only [J]
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro v _
    by_cases h : d v = k
    · simp [h]
    · simp [h, Ne.symm h]
  let f := fun k ↦ (J k : ℝ) / Fintype.card V
  have prob : HasSum f 1 := by
    simpa [f, ne_of_gt (show (0 : ℝ) < Fintype.card V by exact_mod_cast nv)] using
      (group (fun _ ↦ 1)).div_const (Fintype.card V : ℝ)
  let p := ofRealMass f (fun k ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) prob
  have pval (k) : mass p k = f k := ofRealMass_apply ..
  have mean : HasSum (fun k : ℕ ↦ k * mass p k) μ := by
    have hs := (group (fun k ↦ (k : ℝ))).div_const (Fintype.card V : ℝ)
    rw [← Nat.cast_sum] at hs
    exact hs.congr_fun (fun k ↦ by rw [pval]; dsimp [f]; ring)
  refine ⟨p, pos, mean, pval, fun k ↦ ?_⟩
  have count : (Finset.univ.filter (fun e : Σ v, Fin (d v) ↦ d e.1 - 1 = k)).card =
      (k + 1) * J (k + 1) := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    rw [show J (k + 1) = ∑ v, if d v = k + 1 then 1 else 0 from Finset.card_filter ..,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    by_cases h : d v = 0
    · simp [h]
    · have iff : d v - 1 = k ↔ d v = k + 1 := by omega
      by_cases eq : d v = k + 1 <;> simp [iff, eq]
  rw [count, tot, show (excessDegreeLaw p μ pos mean k).toReal = _ from excess_mass pos mean k,
    pval]; dsimp [μ, f]; push_cast; field_simp

/-- **Poisson laws are precisely the fixed degree laws under excess sampling.** For a
probability law on the natural numbers with finite mean $\mu>0$, following a half-edge and
subtracting the incoming edge leaves the degree law unchanged exactly when it is Poisson
with parameter $\mu$.

Source: M. E. J. Newman, S. H. Strogatz and D. J. Watts, *Random graphs with arbitrary degree
distributions and their applications*, [§II B(a), equation (12) and the Poisson example, p. 4](https://arxiv.org/pdf/cond-mat/0007235v2#page=4),
for $G_1=G_0$ in the Poisson case. That only Poisson laws are fixed points is not stated in the
source and is proved here, among laws with finite positive mean. -/
theorem excessDegree_eq_self_iff_poisson (p : PMF ℕ) (rate : NNReal) (pos : 0 < (rate : ℝ))
    (mean : HasSum (fun k : ℕ ↦ (k : ℝ) * (p k).toReal) (rate : ℝ)) :
    excessDegreeLaw p rate pos mean = p ↔ p = (poissonMeasure rate).toPMF := by
  let μ : ℝ := rate
  let r := (poissonMeasure rate).toPMF
  have coeff (n : ℕ) : mass r n = Real.exp (-μ) * μ ^ n / n.factorial := by
    dsimp only [mass, r]
    rw [Measure.toPMF_apply]
    exact poissonMeasure_real_singleton rate n
  constructor
  · intro fixed
    have expn (n : ℕ) : mass p n = mass p 0 * (μ ^ n / n.factorial) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [invert_tail pos mean fixed n, reciprocal, ih, pow_succ, Nat.factorial_succ]
        push_cast; field_simp; dsimp [μ]; ring
    have normalized := (NormedSpace.expSeries_div_hasSum_exp μ).mul_left (mass p 0)
    have eq : mass p 0 * Real.exp μ = 1 := by
      rw [Real.exp_eq_exp_ℝ]
      exact normalized.unique ((mass_sum p).congr_fun (fun n ↦ (expn n).symm))
    have zero : mass p 0 = Real.exp (-μ) := by
      rw [Real.exp_neg, ← one_div]; exact (eq_div_iff (Real.exp_pos μ).ne').mpr eq
    apply mass_ext; intro n; change mass p n = mass r n
    rw [expn n, zero, coeff]; ring
  · intro eq; apply mass_ext; intro n
    change p = r at eq
    have pm (k : ℕ) : mass p k = _ := eq.symm ▸ coeff k
    rw [excess_mass, pm, pm, pow_succ, Nat.factorial_succ]; push_cast; field_simp; dsimp [μ]; ring

/-- **Mean excess degree and the second factorial moment.** A degree law $p$ on the natural
numbers with finite positive mean $\mu$ has excess law of finite mean $b$ exactly when the
second factorial moment of $p$ exists and equals $\mu b$. Both assertions are statements of
convergence, so equality of formal sums is not mistaken for finiteness of either moment.

Source: M. E. J. Newman, S. H. Strogatz and D. J. Watts, *Random graphs with arbitrary degree
distributions and their applications*, [§II A, equations (9) and (11), p. 4](https://arxiv.org/pdf/cond-mat/0007235v2#page=4),
for the formula $G_0'(1)G_1'(1)=G_0''(1)$. The equivalence of the two finiteness conditions is
proved here. -/
theorem excessDegree_mean_iff_factorialMoment (p : PMF ℕ) (μ : ℝ) (pos : 0 < μ)
    (mean : HasSum (fun k : ℕ ↦ (k : ℝ) * (p k).toReal) μ) (b : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * (excessDegreeLaw p μ pos mean k).toReal) b ↔
      HasSum (fun k : ℕ ↦ (k : ℝ) * (k - 1 : ℕ) * (p k).toReal) (μ * b) := by
  let q := excessDegreeLaw p μ pos mean
  let f := fun k : ℕ ↦ (k : ℝ) * (k - 1 : ℕ) * (p k).toReal
  have step (k : ℕ) : f (k + 1) = μ * (k * mass q k) := by
    dsimp only [f, q]; rw [excess_mass]; simp only [Nat.add_sub_cancel]; field_simp
  have shift : HasSum f (μ * b) ↔ HasSum (fun k ↦ f (k + 1)) (μ * b) := by
    simpa [f] using (hasSum_nat_add_iff (f := f) (g := μ * b) 1).symm
  change HasSum (fun k : ℕ ↦ k * mass q k) b ↔ HasSum f (μ * b)
  rw [shift]; simp only [step]; constructor
  · exact fun hs ↦ hs.mul_left μ
  · intro hs; simpa only [← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul] using hs.mul_left μ⁻¹

end MathlibExt.Probability
