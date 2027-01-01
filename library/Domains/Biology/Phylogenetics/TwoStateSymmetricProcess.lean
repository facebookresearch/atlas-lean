/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.MarkovRandomField
public import Domains.Biology.Phylogenetics.CavenderFarrisNeymanFlip
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Combinatorics.SimpleGraph.WeightedDistance
import Mathlib.Tactic.NormNum

/-!
# Moments of the two-state symmetric process on a phylogenetic tree

`cov_eq_and_variance_cond_eq`: for a law on $0,1$ assignments whose coordinates are
$\mathrm{Bern}(1/2)$ and whose pairs of coordinates agree with probability $(1 + e^{-\ell})/2$, the
covariance of two coordinates is $e^{-\ell}/4$ and the variance of one coordinate given another is
$(1 - e^{-2\ell})/4$. `leaf_covariance_and_conditional_variance` is the case of the two-state
symmetric process on a phylogenetic tree with two marked points.
-/

namespace Domains.Biology.Phylogenetics.TwoStateSymmetricProcess

open MeasureTheory ProbabilityTheory

variable {V : Type*}

-- Each coordinate's 0,1 value is the indicator of the event that it equals 1. The two
-- Bern(1/2) marginals and the agreement probability fix the probability that both coordinates
-- equal 1; the covariance and the conditional variances are computed from it.

private theorem measurableSet_coord (t : V) (c : Fin 2) :
    MeasurableSet {x : V → Fin 2 | x t = c} :=
  (measurableSet_singleton c).preimage (measurable_pi_apply t)

private theorem coord_zero_eq_compl (t : V) :
    {x : V → Fin 2 | x t = 0} = {x : V → Fin 2 | x t = 1}ᶜ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
  generalize x t = c
  fin_cases c <;> simp

private theorem val_eq_indicator (t : V) :
    (fun x : V → Fin 2 => ((x t).val : ℝ)) = {x : V → Fin 2 | x t = 1}.indicator 1 := by
  funext x
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  generalize x t = c
  fin_cases c <;> simp

private theorem real_coord_one {P : Measure (V → Fin 2)} {t : V}
    (h : HasLaw (fun x : V → Fin 2 => x t) (bernoulliMeasure 1 0 ⟨1 / 2, by norm_num⟩) P) :
    P.real {x | x t = 1} = 1 / 2 := by
  have hm : P.real {x : V → Fin 2 | x t = 1} = (P.map fun x : V → Fin 2 => x t).real {1} :=
    (map_measureReal_apply (measurable_pi_apply t) (measurableSet_singleton 1)).symm
  rw [hm, h.map_eq, bernoulliMeasure_def]
  simp [Measure.real]

private theorem real_both_one {P : Measure (V → Fin 2)} [IsProbabilityMeasure P] {s t : V}
    {a : ℝ} (hs : P.real {x | x s = 1} = 1 / 2) (ht : P.real {x | x t = 1} = 1 / 2)
    (hag : P.real {x | x t = x s} = a) :
    P.real ({x | x s = 1} ∩ {x | x t = 1}) = a / 2 := by
  have hA := measurableSet_coord s 1
  have hB := measurableSet_coord t 1
  have hset : {x : V → Fin 2 | x t = x s} =
      ({x | x s = 1} ∩ {x | x t = 1}) ∪ ({x | x s = 1} ∪ {x | x t = 1})ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    generalize x s = c
    generalize x t = d
    fin_cases c <;> fin_cases d <;> simp
  have hdisj : Disjoint ({x : V → Fin 2 | x s = 1} ∩ {x | x t = 1})
      ({x | x s = 1} ∪ {x | x t = 1})ᶜ :=
    Set.disjoint_left.mpr fun x hx hx' => hx' (Or.inl hx.1)
  have hunion := measureReal_union_add_inter (μ := P) (s := {x : V → Fin 2 | x s = 1}) hB
  have hc := probReal_compl_eq_one_sub (μ := P) (hA.union hB)
  rw [hset, measureReal_union hdisj (hA.union hB).compl, hc] at hag
  linarith

private theorem variance_cond_indicator {P : Measure (V → Fin 2)} [IsProbabilityMeasure P]
    {A B : Set (V → Fin 2)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hPB : P.real B = 1 / 2) :
    Var[A.indicator 1; P[|B]] = 2 * P.real (B ∩ A) - 4 * P.real (B ∩ A) ^ 2 := by
  have hPB0 : P B ≠ 0 := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at hPB
    norm_num at hPB
  have := cond_isProbabilityMeasure (μ := P) hPB0
  have hq : (P[|B]).real A = 2 * P.real (B ∩ A) := by
    rw [measureReal_def, cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
      ← measureReal_def, hPB]
    norm_num
  have hsq : (A.indicator (1 : (V → Fin 2) → ℝ)) ^ 2 = A.indicator 1 := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hmem : MemLp (A.indicator (1 : (V → Fin 2) → ℝ)) 2 (P[|B]) :=
    memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _))
  rw [variance_eq_sub hmem, hsq,
    integral_indicator_one hA, hq]
  ring

/-- **Moments of a two-state law from its agreement probabilities.** Let $P$ be a probability law
on assignments $x : V \to \{0, 1\}$ whose coordinates $x_t$ are $\mathrm{Bern}(1/2)$, and let
$\ell : V \to V \to \mathbb{R}$ be such that, for all $s, t$, the probability that $x_s$ and $x_t$
agree is $(1 + e^{-\ell(s, t)})/2$. Write $X_t$ for the $0,1$ value of $x_t$. Then for all $u, v$
the covariance of $X_u$ and $X_v$ is $e^{-\ell(u, v)}/4$, and for all $t_1, t_2$ and
$b \in \{0, 1\}$ the variance of $X_{t_2}$ under $P$ conditioned on $x_{t_1} = b$ is
$(1 - e^{-2\ell(t_1, t_2)})/4$.

Replacing the path lengths of a marked tree by an arbitrary function $\ell$ and dropping the Markov
property is introduced here; the page's setting is the intended one.

Source: as stated on the repository page
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`phylogenetic-network-identifiability-and-geometry/wald-space-information-geometry/`
`two-state-leaf-covariance-and-conditional-variance.md`, which credits [M. K. Garba,
T. M. W. Nye, J. Lueg and S. F. Huckemann, *Information geometry for phylogenetic trees*
(Sections 2.1 and 2.3, Equation (2.1) and Lemma 2.1)][garba2021information] (not read;
unverified). -/
public theorem cov_eq_and_variance_cond_eq (P : Measure (V → Fin 2)) [IsProbabilityMeasure P]
    (ℓ : V → V → ℝ)
    (hstat : ∀ t, HasLaw (fun x : V → Fin 2 => x t) (bernoulliMeasure 1 0 ⟨1 / 2, by norm_num⟩) P)
    (hagree : ∀ s t, P.real {x | x t = x s} = (1 + Real.exp (-ℓ s t)) / 2) :
    let X : V → (V → Fin 2) → ℝ := fun t x => (x t).val
    (∀ u v, cov[X u, X v; P] = Real.exp (-ℓ u v) / 4) ∧
    ∀ t₁ t₂ b, Var[X t₂; P[|{x | x t₁ = b}]] = (1 - Real.exp (-2 * ℓ t₁ t₂)) / 4 := by
  intro X
  have hX (t : V) : X t = {x : V → Fin 2 | x t = 1}.indicator 1 := val_eq_indicator t
  have h11 (s t : V) :
      P.real ({x | x s = 1} ∩ {x | x t = 1}) = (1 + Real.exp (-ℓ s t)) / 4 := by
    rw [real_both_one (real_coord_one (hstat s)) (real_coord_one (hstat t)) (hagree s t)]
    ring
  have hexp (r : ℝ) : Real.exp (-2 * r) = Real.exp (-r) * Real.exp (-r) := by
    rw [← Real.exp_add]
    ring_nf
  refine ⟨fun u v => ?_, fun t₁ t₂ b => ?_⟩
  · have hmem (t : V) : MemLp (X t) 2 P := by
      rw [hX t]
      exact memLp_indicator_const 2 (measurableSet_coord t 1).nullMeasurableSet (1 : ℝ)
        (Or.inr (measure_ne_top _ _))
    have hprod : X u * X v = ({x : V → Fin 2 | x u = 1} ∩ {x | x v = 1}).indicator 1 := by
      rw [hX u, hX v, Set.inter_indicator_one]
    rw [covariance_eq_sub (hmem u) (hmem v), hprod, hX u, hX v,
      integral_indicator_one ((measurableSet_coord u 1).inter (measurableSet_coord v 1)),
      integral_indicator_one (measurableSet_coord u 1),
      integral_indicator_one (measurableSet_coord v 1), h11, real_coord_one (hstat u),
      real_coord_one (hstat v)]
    ring
  · rw [hX t₂]
    fin_cases b
    · have hPB : P.real {x : V → Fin 2 | x t₁ = 0} = 1 / 2 := by
        rw [coord_zero_eq_compl, probReal_compl_eq_one_sub (measurableSet_coord t₁ 1),
          real_coord_one (hstat t₁)]
        norm_num
      have hr : P.real ({x : V → Fin 2 | x t₁ = 0} ∩ {x | x t₂ = 1}) =
          (1 - Real.exp (-ℓ t₁ t₂)) / 4 := by
        have h := measureReal_inter_add_sdiff (μ := P) (s := {x : V → Fin 2 | x t₂ = 1})
          (measurableSet_coord t₁ 1)
        rw [Set.sdiff_eq, ← coord_zero_eq_compl, Set.inter_comm {x : V → Fin 2 | x t₂ = 1},
          h11 t₁ t₂, real_coord_one (hstat t₂)] at h
        rw [Set.inter_comm]
        linarith
      simp only [Fin.zero_eta, Fin.isValue]
      rw [variance_cond_indicator (measurableSet_coord t₂ 1) (measurableSet_coord t₁ 0) hPB, hr,
        hexp]
      ring
    · have hr := h11 t₁ t₂
      simp only [Fin.mk_one, Fin.isValue]
      rw [variance_cond_indicator (measurableSet_coord t₂ 1) (measurableSet_coord t₁ 1)
        (real_coord_one (hstat t₁)), hr, hexp]
      ring

end Domains.Biology.Phylogenetics.TwoStateSymmetricProcess

public section

namespace WantedExt.Biology.Phylogenetics.TwoStateSymmetricProcess

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.GraphicalModels
open WantedExt.Biology.KestenStigumMaxLikelihoodWanted (cfnFlip)
open scoped NNReal

-- The tree, its leaves and marks, the edge lengths' positivity and the Markov property are unused:
-- see `Domains.Biology.Phylogenetics.TwoStateSymmetricProcess.cov_eq_and_variance_cond_eq`.
set_option linter.unusedVariables false in
open Classical in
/-- **Leaf covariances and conditional variances.** Take a finite unrooted tree with $N \ge 2$
bijectively labelled leaves (the vertices of degree one), no degree-two vertices and
nonnegative edge lengths, positive on pendant edges. Mark any two points $t_1,t_2$, possibly
coincident. In the marked tree $T$ only marks may have degree two, and the segments incident
to such a subdivision point have positive length. Write $\ell_{st}$ for path length in $T$.

Let $P$ be a probability law on binary vertex assignments, Markov on $T$ (separated sets are
conditionally independent given the separating vertices). The coordinates $X_t$ have
$\mathrm{Bern}(1/2)$ marginals; for every $s,t$ the probabilities that $X_s,X_t$ agree and
differ are $(1+e^{-\ell_{st}})/2$ and $(1-e^{-\ell_{st}})/2$, respectively.

Then for all leaves $u,v$, including $u=v$, the covariance of their $0,1$ values is
$e^{-\ell_{uv}}/4$. For either $b \in \{0,1\}$ the variance of $X_{t_2}$ under $P$ conditioned
on $X_{t_1}=b$ is $(1-e^{-2\ell_{t_1t_2}})/4$.

Source: [M. K. Garba, T. M. W. Nye, J. Lueg and S. F. Huckemann, *Information geometry for
phylogenetic trees* (§§2.1 and 2.3, equation (2.1) and Lemma 2.1)][garba2021information]. -/
@[nolint unusedArguments]
public theorem leaf_covariance_and_conditional_variance
    {N : ℕ} (hN : 2 ≤ N) {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (leaf : Fin N ≃ {v : V // (T.neighborSet v).ncard = 1}) (t₁ t₂ : V)
    (hmarks : ∀ v, (T.neighborSet v).ncard = 2 → v = t₁ ∨ v = t₂)
    (w : Sym2 V → ℝ≥0) (hw : ∀ u v, T.Adj u v → (T.neighborSet u).ncard ≤ 2 → 0 < w s(u, v))
    (P : Measure (V → Fin 2)) [IsProbabilityMeasure P]
    (hMarkov : GlobalMarkov T (fun x => P.real {x}))
    (hstat : ∀ t, HasLaw (fun x : V → Fin 2 => x t) (bernoulliMeasure 1 0 ⟨1 / 2, by norm_num⟩) P)
    (htrans : ∀ s t, let ℓ := (T.weightedDist w s t).toReal
      P.real {x | x t = x s} = (1 + Real.exp (-ℓ)) / 2 ∧ P.real {x | x t ≠ x s} = cfnFlip ℓ) :
    let X : V → (V → Fin 2) → ℝ := fun t x => (x t).val
    (∀ u v, cov[X (leaf u).val, X (leaf v).val; P] =
      Real.exp (-(T.weightedDist w (leaf u).val (leaf v).val).toReal) / 4) ∧
    ∀ b, Var[X t₂; P[|{x | x t₁ = b}]] =
      (1 - Real.exp (-2 * (T.weightedDist w t₁ t₂).toReal)) / 4 := by
  have h := Domains.Biology.Phylogenetics.TwoStateSymmetricProcess.cov_eq_and_variance_cond_eq P
    (fun s t => (T.weightedDist w s t).toReal) hstat (fun s t => (htrans s t).1)
  exact ⟨fun u v => h.1 (leaf u).val (leaf v).val, fun b => h.2 t₁ t₂ b⟩

end WantedExt.Biology.Phylogenetics.TwoStateSymmetricProcess

end
