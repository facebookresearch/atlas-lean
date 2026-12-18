/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Discriminative.ExponentialFamily
public import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Fitting finite exponential families with counting measure

For the existing exponential-family `density` with unit base weights, moment matching is
both necessary and sufficient for maximum mean log-likelihood and minimum KL divergence.
Normalizing log scores puts a full-support likelihood superlevel set in a compact box,
so a fit exists even when parameter redundancy makes the raw parameter set unbounded.
-/

@[expose] public section

namespace Cslib.MachineLearning.ExponentialFamily

open Finset

variable {X ι : Type*} [Fintype X] [Fintype ι]

/-- For finite sample and statistic index sets, real base weights $h$, statistics $f$ and
parameter $g$, coordinate $i$ of the model mean is the dot product of that statistic and the
density. This finite-sum identity requires neither positivity nor normalization of $h$.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eq. (4); the algebraic
identity for the general base is derived here; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem mean_apply_eq_dotProduct (h : X → ℝ) (f : X → ι → ℝ) (g : ι → ℝ) (i : ι) :
    mean h f g i = (fun x => f x i) ⬝ᵥ density h f g := by
  simp only [mean, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- For a nonempty finite sample space, finitely many real statistics $f$ and real parameters $g$,
the density with unit base weights is the softmax of the scores $g \cdot f(x)$.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(3);
finite counting-measure formulation derived here; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem density_one_eq_softmax [Nonempty X] (f : X → ι → ℝ) (g : ι → ℝ) :
    density 1 f g = Real.softmax (fun x => g ⬝ᵥ f x) := by
  funext x
  simp [density, logPartition, Real.softmax, Real.exp_sub,
    Real.exp_log (Real.sum_exp_pos (fun y => g ⬝ᵥ f y))]

private theorem entropy_of_matching_score {α : Type*} [Fintype α] [Nonempty α] (z p : α → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hm : ∑ s, p s * z s = ∑ s, Real.softmax z s * z s) :
    (∑ s, Real.negMulLog (p s)) ≤ ∑ s, Real.negMulLog (Real.softmax z s) ∧
      ((∑ s, Real.negMulLog (p s)) = ∑ s, Real.negMulLog (Real.softmax z s) ↔
        p = Real.softmax z) := by
  have h := Real.softmax_minimizes_entropyRegularizedCost zero_lt_one (fun s => -z s) p hp hs
  simp only [neg_neg, div_one, Real.entropyRegularizedCost, one_mul, mul_neg,
    sum_add_distrib, sum_neg_distrib, hm] at h
  simp only [Real.negMulLog_eq_neg, sum_neg_distrib]
  exact ⟨by linarith [h.1], fun he => h.2.mp (by linarith), fun he => by rw [he]⟩

-- Shorthand for scores in the proofs; the public fitting API uses `density` and `mean`.
local notation "soft[" f ", " g "]" => Real.softmax (fun s => g ⬝ᵥ f s)

private noncomputable def criterion (p z : X → ℝ) : ℝ := z ⬝ᵥ p - Real.logSumExp z

private theorem criterion_eq [Nonempty X] (p z : X → ℝ) (hp : ∑ s, p s = 1) :
    criterion p z = ∑ s, p s * Real.log (Real.softmax z s) := by
  simp only [criterion, Real.log_softmax, mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul]
  rw [dotProduct_comm]; rfl

private theorem criterion_shift [Nonempty X] (p z : X → ℝ) (hp : ∑ s, p s = 1) (c : ℝ) :
    criterion p (fun s => z s + c) = criterion p z := by
  simp only [criterion_eq _ _ hp, Real.softmax_add_const]

private theorem mean_score (f : X → ι → ℝ) (g : ι → ℝ) (p : X → ℝ) :
    (fun s => g ⬝ᵥ f s) ⬝ᵥ p = g ⬝ᵥ fun i => (fun s => f s i) ⬝ᵥ p := by
  simp only [dotProduct, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem criterion_gap [Nonempty X] (f : X → ι → ℝ) (p : X → ℝ) (g v : ι → ℝ)
    (hm : ∀ i, (fun s => f s i) ⬝ᵥ p = (fun s => f s i) ⬝ᵥ soft[f, g]) :
    criterion p (fun s => g ⬝ᵥ f s) - criterion p (fun s => v ⬝ᵥ f s) =
      ∑ s, soft[f, g] s * Real.log (soft[f, g] s / soft[f, v] s) := by
  let q := soft[f, g]
  have transfer (w : ι → ℝ) : criterion p (fun s => w ⬝ᵥ f s) =
      criterion q (fun s => w ⬝ᵥ f s) := by simp only [criterion, mean_score, hm, q]
  rw [transfer g, transfer v, criterion_eq q _ (Real.sum_softmax _),
    criterion_eq q _ (Real.sum_softmax _)]
  have hlog (s : X) : Real.log (soft[f, g] s / soft[f, v] s) =
      Real.log (soft[f, g] s) - Real.log (soft[f, v] s) :=
    Real.log_div (Real.softmax_pos (fun t => g ⬝ᵥ f t) s).ne'
      (Real.softmax_pos (fun t => v ⬝ᵥ f t) s).ne'
  simp only [hlog, mul_sub, sum_sub_distrib]
  rfl

private theorem modelKL [Nonempty X] (f : X → ι → ℝ) (g v : ι → ℝ) :
    0 ≤ ∑ s, soft[f, g] s * Real.log (soft[f, g] s / soft[f, v] s) ∧
      ((∑ s, soft[f, g] s * Real.log (soft[f, g] s / soft[f, v] s)) = 0 ↔
        ∀ s, soft[f, g] s = soft[f, v] s) :=
  Real.sum_mul_log_div_nonneg_eq_zero_iff _ _ (fun _ => (Real.softmax_pos _ _).le)
    (fun _ => (Real.softmax_pos _ _).le) (fun _ he => ((Real.softmax_pos _ _).ne' he).elim)
    ((Real.sum_softmax _).trans (Real.sum_softmax _).symm)

/-- For a nonempty finite sample space $X$, finitely many real statistics $f$, parameter $g$,
and real weights $p$ of sum one, write $q_v$ for the unit-base exponential-family density
with parameter $v$. Then $g$ maximizes $\sum_x p(x) \log q_v(x)$ over all parameters $v$
exactly when every empirical statistic equals its model mean under $q_g$.
For probability weights this is mean log-likelihood, even when some data weights vanish.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4) and Methods,
“Learning maximum entropy models from data”; finite counting-measure formulation derived here;
https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem likelihood_max_iff_match [Nonempty X] (f : X → ι → ℝ) (g : ι → ℝ) (p : X → ℝ)
    (hp : ∑ s, p s = 1) :
    (∀ v, (∑ s, p s * Real.log (density 1 f v s)) ≤ ∑ s, p s * Real.log (density 1 f g s)) ↔
      ∀ i, (fun s => f s i) ⬝ᵥ p = mean 1 f g i := by
  classical
  simp only [mean_apply_eq_dotProduct, density_one_eq_softmax, ← criterion_eq _ _ hp]
  constructor
  · intro h i
    let z := fun s => g ⬝ᵥ f s
    let v := fun s => f s i
    have line (t : ℝ) : (fun s => (g + t • Pi.single i 1) ⬝ᵥ f s) = z + t • v := by
      funext s; simp [z, v, add_dotProduct, smul_dotProduct, single_dotProduct]
    have hloc : IsLocalMax (fun t : ℝ => criterion p (z + t • v)) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      change criterion p (z + t • v) ≤ criterion p (z + (0 : ℝ) • v)
      rw [zero_smul, add_zero, ← line t]
      exact h (g + t • Pi.single i 1)
    have hlin := Real.hasDerivAt_line_of_hasFDerivAt (Real.hasFDerivAt_dotProduct p z) v
    exact sub_eq_zero.mp (hloc.hasDerivAt_eq_zero (hlin.sub (Real.hasDerivAt_logSumExp_line z v)))
  · intro hm v
    exact sub_nonneg.mp ((criterion_gap f p g v hm).symm ▸ (modelKL f g v).1)

/-- For a nonempty finite sample space and finitely many real statistics $f$, a parameter $g$
minimizes the KL divergence from nonnegative data weights $p$ of sum one to the unit-base
exponential family exactly when every statistic has the same empirical and model means.
Zero data masses contribute zero; every model mass is positive.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4);
KL formulation derived from mean log-likelihood; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem kl_min_iff_match [Nonempty X] (f : X → ι → ℝ) (g : ι → ℝ) (p : X → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) :
    (∀ v, (∑ s, p s * Real.log (p s / density 1 f g s)) ≤
      ∑ s, p s * Real.log (p s / density 1 f v s)) ↔
      ∀ i, (fun s => f s i) ⬝ᵥ p = mean 1 f g i := by
  have term (v : ι → ℝ) (s : X) : p s * Real.log (p s / density 1 f v s) =
      p s * Real.log (p s) - p s * Real.log (density 1 f v s) := by
    rcases (hp s).eq_or_lt with he | hpos
    · simp [← he]
    · have hv : 0 < density 1 f v s := by
        rw [density_one_eq_softmax]; exact Real.softmax_pos _ _
      rw [Real.log_div hpos.ne' hv.ne', mul_sub]
  simpa only [term, sum_sub_distrib, sub_le_sub_iff_left] using likelihood_max_iff_match f g p hs

/-- On a nonempty finite sample space, let $f$ be a finite family of real statistics such that
a linear combination constant across all outcomes has only zero coefficients. Two parameter
vectors of the unit-base exponential family with the same mean vector must then coincide.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, after Eq. (4); the
independence-modulo-constants criterion is made explicit and the result derived here;
https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem parameters_eq_of_match [Nonempty X] (f : X → ι → ℝ)
    (hmin : ∀ (u : ι → ℝ) (c : ℝ), (∀ s, u ⬝ᵥ f s = c) → u = 0) (g v : ι → ℝ)
    (hm : mean 1 f g = mean 1 f v) :
    g = v := by
  let p := soft[f, g]
  have hs : ∑ s, p s = 1 := Real.sum_softmax _
  have own (i : ι) : (fun s => f s i) ⬝ᵥ p = mean 1 f g i := by
    rw [mean_apply_eq_dotProduct, density_one_eq_softmax]
  have a := (likelihood_max_iff_match f g p hs).2 own v
  have b := (likelihood_max_iff_match f v p hs).2 (fun i => (own i).trans (congrFun hm i)) g
  have equal := le_antisymm b a
  simp only [density_one_eq_softmax, ← criterion_eq _ _ hs] at equal
  have gap := criterion_gap f p g v (fun _ => rfl)
  have he := (modelKL f g v).2.mp (gap.symm.trans (sub_eq_zero.mpr equal))
  apply sub_eq_zero.mp
  apply hmin (g - v) (Real.logSumExp (fun s => g ⬝ᵥ f s) - Real.logSumExp (fun s => v ⬝ᵥ f s))
  intro s
  have hl := congrArg Real.log (he s)
  simp only [Real.log_softmax] at hl
  rw [sub_dotProduct]; linarith

-- Normalize the log scores before applying compactness. Even if the raw parameters can
-- drift along a gauge, log probabilities at least as good as the uniform baseline stay in a box.
private theorem exists_max_criterion [Nonempty X] (f : X → ι → ℝ) (p : X → ℝ)
    (hp : ∀ s, 0 < p s) (hs : ∑ s, p s = 1) :
    ∃ g : ι → ℝ, ∀ v : ι → ℝ,
      criterion p (fun s => v ⬝ᵥ f s) ≤ criterion p (fun s => g ⬝ᵥ f s) := by
  classical
  let A : ((ι → ℝ) × ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun t s => t.1 ⬝ᵥ f s + t.2
      map_add' := fun x y => by ext s; simp [add_dotProduct]; ring
      map_smul' := fun c x => by ext s; simp [smul_dotProduct, mul_add] }
  let z (g : ι → ℝ) := fun s => g ⬝ᵥ f s
  let u (g : ι → ℝ) := fun s => Real.log (soft[f, g] s)
  let c := criterion p (z 0)
  let B : Set (X → ℝ) := Set.Icc (fun s => c / p s) 0 ∩ A.range
  have repr (g : ι → ℝ) : u g = A (g, -Real.logSumExp (z g)) := by
    funext s; simp [A, z, u, Real.log_softmax, sub_eq_add_neg]
  have same (g : ι → ℝ) : criterion p (u g) = criterion p (z g) := by
    rw [repr]; exact criterion_shift _ _ hs _
  have inBox (g : ι → ℝ) (hc : c ≤ criterion p (z g)) : u g ∈ B := by
    have hn (s : X) : u g s ≤ 0 := by
      apply Real.log_nonpos (Real.softmax_pos _ _).le
      exact (single_le_sum (f := soft[f, g]) (fun t _ => (Real.softmax_pos _ t).le)
        (mem_univ s)).trans (Real.sum_softmax _).le
    refine ⟨⟨fun s => (div_le_iff₀ (hp s)).2 ?_, hn⟩, ⟨_, (repr g).symm⟩⟩
    rw [criterion_eq _ _ hs] at hc
    have bound := single_le_sum (f := fun t => -(p t * u g t))
      (fun t _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp t).le (hn t))) (mem_univ s)
    simp only [sum_neg_distrib, neg_le_neg_iff] at bound
    simpa only [mul_comm (u g s)] using hc.trans bound
  have hcompact : IsCompact B := isCompact_Icc.inter_right A.range.isClosed_of_finiteDimensional
  have hcont : Continuous (criterion p) := by
    exact (Real.dotL p).continuous.sub (continuous_iff_continuousAt.mpr
      fun x => (Real.hasFDerivAt_logSumExp x).continuousAt) |>.congr (fun x => by
        simp [criterion])
  obtain ⟨x, hx, hbest⟩ := hcompact.exists_isMaxOn ⟨_, inBox 0 le_rfl⟩ hcont.continuousOn
  obtain ⟨⟨g,b⟩, rfl⟩ := hx.2
  have best (v : ι → ℝ) (hv : c ≤ criterion p (z v)) : criterion p (z v) ≤ criterion p (z g) := by
    have h : criterion p (u v) ≤ criterion p (A (g, b)) := hbest (inBox v hv)
    rwa [same, show criterion p (A (g,b)) = criterion p (z g) from criterion_shift _ _ hs _] at h
  refine ⟨g, fun v => ?_⟩
  by_cases hv : c ≤ criterion p (z v)
  · exact best v hv
  · exact (le_of_not_ge hv).trans (best 0 le_rfl)

/-- For a nonempty finite sample space and finitely many real statistics $f$, every mean vector
realized by strictly positive probability masses $p$ is also the mean vector of a unit-base
exponential-family density with finite real parameters. The statistics need not be independent.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4);
full-support finite formulation derived by compactness;
https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem exists_density_fit [Nonempty X] (f : X → ι → ℝ) (p : X → ℝ)
    (hp : ∀ s, 0 < p s) (hs : ∑ s, p s = 1) :
    ∃ g, ∀ i, (fun s => f s i) ⬝ᵥ p = mean 1 f g i := by
  obtain ⟨g, hg⟩ := exists_max_criterion f p hp hs
  refine ⟨g, (likelihood_max_iff_match f g p hs).1 fun v => ?_⟩
  simpa only [density_one_eq_softmax, ← criterion_eq _ _ hs] using hg v

/-- On a nonempty finite sample space, let $q$ be the unit-base exponential-family density
for finitely many real statistics $f$ and parameters $g$. If nonnegative weights $p$ of mass
one match all the model means, then $H(p) \le H(q)$, with equality exactly when $p = q$.
Here $H(r) = -\sum_x r(x) \log r(x)$ is the Shannon entropy in nats, with $0 \log 0 = 0$;
zero masses are allowed in $p$. Independence of $f$ is not required.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4);
strict optimality derived by Gibbs' inequality; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem density_maxEntropy [Nonempty X] (f : X → ι → ℝ) (g : ι → ℝ) (p : X → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hm : ∀ i, (fun s => f s i) ⬝ᵥ p = mean 1 f g i) :
    (∑ s, Real.negMulLog (p s)) ≤ ∑ s, Real.negMulLog (density 1 f g s) ∧
      ((∑ s, Real.negMulLog (p s)) = ∑ s, Real.negMulLog (density 1 f g s) ↔
        p = density 1 f g) := by
  simp only [density_one_eq_softmax, mean_apply_eq_dotProduct] at hm ⊢
  apply entropy_of_matching_score _ _ hp hs
  have he : (fun s => g ⬝ᵥ f s) ⬝ᵥ p = (fun s => g ⬝ᵥ f s) ⬝ᵥ soft[f, g] := by
    simp only [mean_score, hm]
  change p ⬝ᵥ (fun s => g ⬝ᵥ f s) = soft[f, g] ⬝ᵥ (fun s => g ⬝ᵥ f s)
  rwa [dotProduct_comm p, dotProduct_comm (soft[f, g])]

/-- On a nonempty finite sample space with finitely many real statistics $f$, if every linear
combination that is constant across the sample space has only zero coefficients, the unit-base
log-partition function is strictly convex on the entire real parameter space.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, after Eq. (4); strictness
under minimality derived here from Gibbs' inequality;
https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem strictConvexOn_logPartition [Nonempty X] (f : X → ι → ℝ)
    (hmin : ∀ (u : ι → ℝ) (c : ℝ), (∀ s, u ⬝ᵥ f s = c) → u = 0) :
    StrictConvexOn ℝ Set.univ (logPartition (1 : X → ℝ) f) := by
  have hz : logPartition (1 : X → ℝ) f = (fun g => Real.logSumExp (fun s => g ⬝ᵥ f s)) := by
    funext g; simp [logPartition, Real.logSumExp]
  rw [hz]
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  let r := a • x + b • y
  let q := soft[f, r]
  let z (v : ι → ℝ) := fun s => v ⬝ᵥ f s
  have gap (v : ι → ℝ) := criterion_gap f q r v (fun _ => rfl)
  have opt (v : ι → ℝ) : criterion q (z v) ≤ criterion q (z r) :=
    sub_nonneg.mp ((gap v).symm ▸ (modelKL f r v).1)
  have unique (v : ι → ℝ) (hv : criterion q (z v) = criterion q (z r)) : r = v := by
    have he := (modelKL f r v).2.mp ((gap v).symm.trans (sub_eq_zero.mpr hv.symm))
    apply parameters_eq_of_match f hmin r v
    funext i
    simp only [mean_apply_eq_dotProduct, density_one_eq_softmax, funext he]
  have strict : a * criterion q (z x) + b * criterion q (z y) < criterion q (z r) := by
    calc a * criterion q (z x) + b * criterion q (z y)
        < a * criterion q (z r) + b * criterion q (z r) := by
          by_cases hx : criterion q (z x) = criterion q (z r)
          · have hy := lt_of_le_of_ne (opt y)
              (fun he => hxy ((unique x hx).symm.trans (unique y he)))
            rw [hx]; exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hy hb)
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_le_of_ne (opt x) hx) ha)
              (mul_le_mul_of_nonneg_left (opt y) hb.le)
      _ = _ := by rw [← add_mul, hab, one_mul]
  have wz : z r = a • z x + b • z y := by ext s; simp [z, r, add_dotProduct, smul_dotProduct]
  have lin : z r ⬝ᵥ q = a * (z x ⬝ᵥ q) + b * (z y ⬝ᵥ q) := by
    rw [wz, add_dotProduct, smul_dotProduct, smul_dotProduct]; rfl
  change Real.logSumExp (z r) < a * Real.logSumExp (z x) + b * Real.logSumExp (z y)
  simp only [criterion, lin] at strict
  linarith

end Cslib.MachineLearning.ExponentialFamily
