/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.InternodeDistanceVarianceModel
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.Variance
import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.GetD
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Linear lower bounds for internode-distance variance

The original finite multispecies-coalescent moment model is unchanged. The theorem below
constructs labelled binary trees for every `n ≥ 4`, with nonnegative branches and shortest
actual branch `f`, and proves both the pairwise and maximum-variance lower bounds for every
positive gene count. It keeps the original theorem's full name, statement and docstring.

## Proof outline

Finite product weights give the exact `1 / m` variance reduction. Long population branches
converge to their one-lineage terms in the original Tavaré/random-joining law. The resulting
three-outcome blocks are independent; the odd base has a finite seventy-path expansion,
whose variance is positive uniformly near zero short-branch length. A recursive rooted-clade
count is proved equal to the original unrooted split distance, and its independent increments
yield pairwise ratio `1 / 108` and far-pair bound `n / 90`. Convergence simultaneously over the
finitely many species pairs then selects a finite long-branch length and constant `1 / 1000`.

The proof does not use the source's exact finite-long-branch conditional Bernoulli identity:
conditioning on complete coalescence changes the mixture of two and three entering lineages.
It instead proves the original-model long-branch limit and transfers its strict margin back
to finite branches. All auxiliary declarations are private.

## References

* [S. Roch, *On the Variance of Internode Distance Under the Multispecies Coalescent*
  (Theorem 1, Section 4, Lemmas 1–4)][roch2018internodeVariance].
-/

@[expose] public section

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open WantedExt.Biology.InternodeDistanceVarianceWanted
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

private lemma geneTreeProb_false {n : ℕ} (T : SpeciesTree n) :
    geneTreeProb T (fun _ => False) = 0 := by
  classical
  have hadd := geneTreeProb_or T (fun _ => False) (fun _ => True)
    (fun _ h => False.elim h)
  have hone := geneTreeProb_eq_one T (fun _ => False ∨ True)
    (fun _ => Or.inr trivial)
  rw [hone, geneTreeProb_true] at hadd
  linarith

private lemma geneTreeProb_mem_sum {n : ℕ} (T : SpeciesTree n)
    (s : Finset (Finset (Finset (Fin n)))) :
    geneTreeProb T (fun G => G ∈ s) = ∑ G ∈ s, geneTreeProb T (fun H => H = G) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using geneTreeProb_false T
  | @insert G s hGs ih =>
    have hdis : ∀ H, H = G → ¬ H ∈ s := by
      rintro H rfl
      exact hGs
    have he : geneTreeProb T (fun H => H ∈ insert G s) =
        geneTreeProb T (fun H => H = G ∨ H ∈ s) := by
      congr 1
      funext H
      exact propext Finset.mem_insert
    rw [he, geneTreeProb_or T (fun H => H = G) (fun H => H ∈ s) hdis,
      ih, Finset.sum_insert hGs]

private lemma sum_geneTreeProb {n : ℕ} (T : SpeciesTree n) :
    (∑ G : Finset (Finset (Fin n)), geneTreeProb T (fun H => H = G)) = 1 := by
  classical
  rw [← geneTreeProb_mem_sum T Finset.univ]
  exact geneTreeProb_eq_one T _ (fun _ => Finset.mem_univ _)

private lemma variance_average_pi {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    variance (fun sample : ι → Ω => (∑ i, X (sample i)) / (Fintype.card ι : ℝ))
      (Measure.pi (fun _ : ι => μ)) = variance X μ / (Fintype.card ι : ℝ) := by
  classical
  have hsum : variance (fun sample : ι → Ω => ∑ i, X (sample i))
      (Measure.pi (fun _ : ι => μ)) = (Fintype.card ι : ℝ) * variance X μ := by
    have heSum : (∑ i : ι, fun sample : ι → Ω => X (sample i)) =
        fun sample => ∑ i, X (sample i) := by
      funext sample
      simp only [Finset.sum_apply]
    have h := variance_sum_pi (μ := fun _ : ι => μ) (X := fun _ : ι => X)
      (fun _ => hX)
    rw [heSum] at h
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  have he : (fun sample : ι → Ω => (∑ i, X (sample i)) / (Fintype.card ι : ℝ)) =
      fun sample => (Fintype.card ι : ℝ)⁻¹ * (∑ i, X (sample i)) := by
    funext sample
    rw [div_eq_mul_inv, mul_comm]
  rw [he, variance_const_mul, hsum]
  by_cases hc : (Fintype.card ι : ℝ) = 0
  · simp [hc]
  · field_simp

-- The measure below is only a representation of the supplied exact finite weights.
-- Singleton masses and all integrals are proved to equal the finite sums.
private lemma finite_product_variance {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hws : ∑ a, w a = 1) (X : α → ℝ) :
    (∑ sample : ι → α, (∏ i, w (sample i)) *
      ((∑ i, X (sample i)) / (Fintype.card ι : ℝ) -
        ∑ s : ι → α, (∏ i, w (s i)) *
          ((∑ i, X (s i)) / (Fintype.card ι : ℝ))) ^ 2) =
      (∑ a, w a * (X a - ∑ b, w b * X b) ^ 2) / (Fintype.card ι : ℝ) := by
  classical
  let : MeasurableSpace α := ⊤
  let p : PMF α := PMF.ofFintype (fun a => ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw a), hws]
    simp)
  let μ : Measure α := p.toMeasure
  let ν : Measure (ι → α) := Measure.pi (fun _ : ι => μ)
  have hs : ∀ a : α, (μ {a}).toReal = w a := by
    intro a
    rw [PMF.toMeasure_apply_singleton p a (MeasurableSet.singleton a)]
    simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw a)]
  have hps : ∀ sample : ι → α, (ν {sample}).toReal = ∏ i, w (sample i) := by
    intro sample
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl (fun i _ => hs (sample i))
  have hint : ∀ F : (ι → α) → ℝ,
      (∫ s, F s ∂ν) = ∑ s : ι → α, (∏ i, w (s i)) * F s := by
    intro F
    rw [integral_fintype .of_finite]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [measureReal_def, hps, smul_eq_mul]
  have hint₁ : ∀ F : α → ℝ, (∫ a, F a ∂μ) = ∑ a, w a * F a := by
    intro F
    rw [integral_fintype .of_finite]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [measureReal_def, hs, smul_eq_mul]
  let avg : (ι → α) → ℝ := fun s => (∑ i, X (s i)) / (Fintype.card ι : ℝ)
  have hvar : variance avg ν =
      ∑ s : ι → α, (∏ i, w (s i)) *
        (avg s - ∑ t : ι → α, (∏ i, w (t i)) * avg t) ^ 2 := by
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hint avg]
    exact hint _
  have hvar₁ : variance X μ = ∑ a, w a * (X a - ∑ b, w b * X b) ^ 2 := by
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hint₁ X]
    exact hint₁ _
  have hscale := variance_average_pi μ X (MemLp.of_discrete (p := 2)) (ι := ι)
  rw [hvar₁] at hscale
  change variance avg ν = _ at hscale
  rw [hvar] at hscale
  exact hscale

private lemma internodeVariance_single_formula {n : ℕ} {T : SpeciesTree n}
    (hT : T.NonnegLengths) (m : ℕ) (x y : Fin n) :
    internodeVariance T m x y =
      (∑ G : Finset (Finset (Fin n)), geneTreeProb T (fun H => H = G) *
        ((internodeDistance G x y : ℝ) -
          ∑ H : Finset (Finset (Fin n)), geneTreeProb T (fun K => K = H) *
            (internodeDistance H x y : ℝ)) ^ 2) / (m : ℝ) := by
  classical
  simpa only [internodeVariance, internodeMean, geneSampleProb, internodeEstimator,
    Fintype.card_fin] using
      (finite_product_variance (ι := Fin m) (fun G => geneTreeProb T (fun H => H = G))
        (fun _ => geneTreeProb_nonneg hT _) (sum_geneTreeProb T)
        (fun G => (internodeDistance G x y : ℝ)))

private lemma internodeVariance_eq_single_div {n : ℕ} {T : SpeciesTree n}
    (hT : T.NonnegLengths) (m : ℕ) (x y : Fin n) :
    internodeVariance T m x y = internodeVariance T 1 x y / (m : ℝ) := by
  rw [internodeVariance_single_formula hT m x y,
    internodeVariance_single_formula hT 1 x y]
  norm_num

end MultispeciesCoalescent.InternodeVariance

open WantedExt.Biology.InternodeDistanceVarianceWanted

open MeasureTheory Finset Filter Topology
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

private lemma tendsto_tavareProb_zero (m j : ℕ) (hj : 2 ≤ j) :
    Tendsto (tavareProb m j) atTop (𝓝 0) := by
  classical
  unfold tavareProb
  have hterm : ∀ k ∈ Icc j m,
      Tendsto (fun t : ℝ =>
        Real.exp (-((k : ℝ) * (k - 1) * t / 2)) * (2 * k - 1) * (-1) ^ (k - j) *
          (j.ascFactorial (k - 1) : ℝ) * (m.descFactorial k : ℝ) /
          ((j.factorial : ℝ) * ((k - j).factorial : ℝ) * (m.ascFactorial k : ℝ)))
        atTop (𝓝 0) := by
    intro k hk
    have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast (hj.trans (mem_Icc.mp hk).1)
    have hc : 0 < (k : ℝ) * (k - 1) / 2 :=
      div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
    have he : (fun t : ℝ => Real.exp (-((k : ℝ) * (k - 1) * t / 2))) =
        fun t => Real.exp (-(((k : ℝ) * (k - 1) / 2) * t)) := by
      funext t
      congr 1
      ring
    have hExp : Tendsto (fun t : ℝ => Real.exp (-((k : ℝ) * (k - 1) * t / 2)))
        atTop (𝓝 0) := by
      rw [he]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    simpa only [zero_mul, zero_div] using
      (((((hExp.mul_const (2 * (k : ℝ) - 1)).mul_const ((-1 : ℝ) ^ (k - j))).mul_const
        (j.ascFactorial (k - 1) : ℝ)).mul_const (m.descFactorial k : ℝ)).div_const
        ((j.factorial : ℝ) * ((k - j).factorial : ℝ) * (m.ascFactorial k : ℝ)))
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Icc j m) hterm

private lemma tendsto_tavareProb_one {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (tavareProb m 1) atTop (𝓝 1) := by
  classical
  have h₁ : 1 ∈ Icc 1 m := mem_Icc.mpr ⟨le_rfl, hm⟩
  have hr : Tendsto (fun t => ∑ j ∈ (Icc 1 m).erase 1, tavareProb m j t)
      atTop (𝓝 0) := by
    have hrest : ∀ j ∈ (Icc 1 m).erase 1,
        Tendsto (tavareProb m j) atTop (𝓝 0) := by
      intro j hj
      have h := mem_erase.mp hj
      exact tendsto_tavareProb_zero m j (by have := (mem_Icc.mp h.2).1; omega)
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum ((Icc 1 m).erase 1) hrest
  have he : (fun t => tavareProb m 1 t) =
      fun t => 1 - ∑ j ∈ (Icc 1 m).erase 1, tavareProb m j t := by
    funext t
    have hsum : (∑ j ∈ (Icc 1 m).erase 1, tavareProb m j t) + tavareProb m 1 t = 1 := by
      rw [Finset.sum_erase_add _ _ h₁, sum_tavareProb hm]
    linarith
  change Tendsto (fun t => tavareProb m 1 t) atTop (𝓝 1)
  rw [he]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hr

private lemma continuous_tavareProb (m j : ℕ) : Continuous (tavareProb m j) := by
  unfold tavareProb
  fun_prop

variable {n : ℕ}

-- This is the one-lineage term of the original branchStep, not an assumed model.
private noncomputable def branchReset (m : ℕ) (bs : List (Finset (Fin n)))
    (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) : ℝ :=
  ∫ h, k 1 (mergeAlong bs h (m - 1)) (acc ∪ cladesAlong bs h (m - 1)) ∂randomJoining m

private lemma tendsto_branchStep_reset {m : ℕ} (hm : 1 ≤ m)
    (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    Tendsto (fun t => branchStep t m bs acc k) atTop (𝓝 (branchReset m bs acc k)) := by
  classical
  let A : ℕ → ℝ := fun j =>
    ∫ h, k j (mergeAlong bs h (m - j)) (acc ∪ cladesAlong bs h (m - j)) ∂randomJoining m
  have hterm : ∀ j ∈ Icc 1 m,
      Tendsto (fun t => tavareProb m j t * A j) atTop (𝓝 (if j = 1 then A 1 else 0)) := by
    intro j hj
    by_cases h₁ : j = 1
    · subst j
      simpa using (tendsto_tavareProb_one hm).mul_const (A 1)
    · have hj₂ : 2 ≤ j := by have := (mem_Icc.mp hj).1; omega
      simpa only [h₁, ite_false, zero_mul] using (tendsto_tavareProb_zero m j hj₂).mul_const (A j)
  have h := tendsto_finsetSum (Icc 1 m) hterm
  have h₁ : 1 ∈ Icc 1 m := mem_Icc.mpr ⟨le_rfl, hm⟩
  simpa [branchStep, branchReset, A, h₁] using h

private lemma tendsto_integral_randomJoining (m : ℕ) (F : ℝ → RankedHistory m → ℝ)
    (F₀ : RankedHistory m → ℝ)
    (hF : ∀ h, Tendsto (fun t => F t h) atTop (𝓝 (F₀ h))) :
    Tendsto (fun t => ∫ h, F t h ∂randomJoining m) atTop
      (𝓝 (∫ h, F₀ h ∂randomJoining m)) := by
  classical
  simp only [integral_randomJoining]
  exact (tendsto_finsetSum univ (fun h _ => hF h)).div_const _

private lemma tendsto_branchStep_fixed (t : ℝ) (m : ℕ)
    (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n)))
    (k : ℝ → ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ)
    (k₀ : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ)
    (hk : ∀ j bs acc, 1 ≤ j → Tendsto (fun g => k g j bs acc) atTop (𝓝 (k₀ j bs acc))) :
    Tendsto (fun g => branchStep t m bs acc (k g)) atTop
      (𝓝 (branchStep t m bs acc k₀)) := by
  classical
  unfold branchStep
  apply tendsto_finsetSum
  intro j hj
  exact (tendsto_integral_randomJoining m
    (fun g h => k g j (mergeAlong bs h (m - j)) (acc ∪ cladesAlong bs h (m - j)))
    (fun h => k₀ j (mergeAlong bs h (m - j)) (acc ∪ cladesAlong bs h (m - j)))
    (fun h => hk j _ _ (mem_Icc.mp hj).1)).const_mul _

private lemma tendsto_branchStep_reset_variable {m : ℕ} (hm : 1 ≤ m)
    (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n)))
    (k : ℝ → ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ)
    (k₀ : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ)
    (hk : ∀ j bs acc, 1 ≤ j → Tendsto (fun g => k g j bs acc) atTop (𝓝 (k₀ j bs acc))) :
    Tendsto (fun g => branchStep g m bs acc (k g)) atTop
      (𝓝 (branchReset m bs acc k₀)) := by
  classical
  let A : ℝ → ℕ → ℝ := fun g j =>
    ∫ h, k g j (mergeAlong bs h (m - j)) (acc ∪ cladesAlong bs h (m - j)) ∂randomJoining m
  let A₀ : ℕ → ℝ := fun j =>
    ∫ h, k₀ j (mergeAlong bs h (m - j)) (acc ∪ cladesAlong bs h (m - j)) ∂randomJoining m
  have hA : ∀ j ∈ Icc 1 m, Tendsto (fun g => A g j) atTop (𝓝 (A₀ j)) := by
    intro j hj
    exact tendsto_integral_randomJoining m _ _ (fun h => hk j _ _ (mem_Icc.mp hj).1)
  have hterm : ∀ j ∈ Icc 1 m,
      Tendsto (fun g => tavareProb m j g * A g j) atTop
        (𝓝 (if j = 1 then A₀ 1 else 0)) := by
    intro j hj
    by_cases h₁ : j = 1
    · subst j
      simpa using (tendsto_tavareProb_one hm).mul (hA 1 hj)
    · have hj₂ : 2 ≤ j := by have := (mem_Icc.mp hj).1; omega
      simpa only [h₁, ite_false, zero_mul] using
        (tendsto_tavareProb_zero m j hj₂).mul (hA j hj)
  have h := tendsto_finsetSum (Icc 1 m) hterm
  have h₁ : 1 ∈ Icc 1 m := mem_Icc.mpr ⟨le_rfl, hm⟩
  simpa [branchStep, branchReset, A, A₀, h₁] using h

-- A syntax for an actual family of species trees: some t is fixed, none tends to infinity.
-- No probability model is assumed from this syntax; the convergence is proved below.
private inductive Scheme (n : ℕ) where
  | leaf : Fin n → Scheme n
  | node : Scheme n → Scheme n → Option ℝ → Scheme n

namespace Scheme

private def realize : Scheme n → ℝ → SpeciesTree n
  | .leaf i, _ => .leaf i
  | .node l r t, g => .node (realize l g) (realize r g) (t.getD g)

private noncomputable def limitingBranch (t : Option ℝ) (m : ℕ)
    (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) : ℝ :=
  match t with
  | .some f => branchStep f m bs acc k
  | .none => branchReset m bs acc k

private noncomputable def exit : Scheme n →
    (ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) → ℝ
  | .leaf i, k => k 1 [{i}] {{i}}
  | .node l r t, k => exit l fun ml bl al => exit r fun mr br ar =>
      limitingBranch t (ml + mr) (bl ++ br) (al ∪ ar) k

private lemma tendsto_limitingBranch (t : Option ℝ) {m : ℕ} (hm : 1 ≤ m)
    (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n)))
    (k : ℝ → ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ)
    (k₀ : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ)
    (hk : ∀ j bs acc, 1 ≤ j → Tendsto (fun g => k g j bs acc) atTop (𝓝 (k₀ j bs acc))) :
    Tendsto (fun g => branchStep (t.getD g) m bs acc (k g)) atTop
      (𝓝 (limitingBranch t m bs acc k₀)) := by
  cases t with
  | none => simpa [limitingBranch] using tendsto_branchStep_reset_variable hm bs acc k k₀ hk
  | some f => simpa [limitingBranch] using tendsto_branchStep_fixed f m bs acc k k₀ hk

private lemma tendsto_exit (S : Scheme n)
    (k : ℝ → ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ)
    (k₀ : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ)
    (hk : ∀ m bs acc, 1 ≤ m → Tendsto (fun g => k g m bs acc) atTop (𝓝 (k₀ m bs acc))) :
    Tendsto (fun g => exitLaw (S.realize g) (k g)) atTop (𝓝 (S.exit k₀)) := by
  induction S generalizing k k₀ with
  | leaf i => exact hk 1 _ _ le_rfl
  | node l r t ihl ihr =>
    simp only [realize, exitLaw, exit]
    apply ihl
    intro ml bl al hml
    apply ihr
    intro mr br ar hmr
    exact tendsto_limitingBranch t (by omega) _ _ k k₀ hk

private noncomputable def geneWeight (S : Scheme n)
    (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E] : ℝ :=
  match S with
  | .leaf i => if E {{i}} then 1 else 0
  | .node l r _ => exit l fun ml bl al => exit r fun mr br ar =>
      ∫ h, (if E (al ∪ ar ∪ cladesAlong (bl ++ br) h (ml + mr - 1)) then 1 else 0)
        ∂randomJoining (ml + mr)

private lemma tendsto_geneWeight (S : Scheme n)
    (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E] :
    Tendsto (fun g => geneTreeProb (S.realize g) E) atTop (𝓝 (S.geneWeight E)) := by
  cases S with
  | leaf i => exact tendsto_const_nhds
  | node l r t =>
    simp only [realize, geneTreeProb, geneWeight]
    apply l.tendsto_exit
    intro ml bl al hml
    apply r.tendsto_exit
    intro mr br ar hmr
    exact tendsto_const_nhds

private noncomputable def sampleWeight {m : ℕ} (S : Scheme n)
    (sample : Fin m → Finset (Finset (Fin n))) : ℝ :=
  ∏ j, S.geneWeight (· = sample j)

private lemma tendsto_sampleWeight {m : ℕ} (S : Scheme n)
    (sample : Fin m → Finset (Finset (Fin n))) :
    Tendsto (fun g => geneSampleProb (S.realize g) sample) atTop
      (𝓝 (S.sampleWeight sample)) := by
  classical
  unfold geneSampleProb sampleWeight
  exact tendsto_finsetProd univ (fun j _ => S.tendsto_geneWeight (· = sample j))

private noncomputable def mean (S : Scheme n) (m : ℕ) (x y : Fin n) : ℝ :=
  ∑ sample : Fin m → Finset (Finset (Fin n)),
    S.sampleWeight sample * internodeEstimator sample x y

private lemma tendsto_mean (S : Scheme n) (m : ℕ) (x y : Fin n) :
    Tendsto (fun g => internodeMean (S.realize g) m x y) atTop (𝓝 (S.mean m x y)) := by
  classical
  unfold internodeMean mean
  exact tendsto_finsetSum univ (fun sample _ =>
    (S.tendsto_sampleWeight sample).mul_const (internodeEstimator sample x y))

private noncomputable def variance (S : Scheme n) (m : ℕ) (x y : Fin n) : ℝ :=
  ∑ sample : Fin m → Finset (Finset (Fin n)),
    S.sampleWeight sample * (internodeEstimator sample x y - S.mean m x y) ^ 2

private lemma tendsto_variance (S : Scheme n) (m : ℕ) (x y : Fin n) :
    Tendsto (fun g => internodeVariance (S.realize g) m x y) atTop
      (𝓝 (S.variance m x y)) := by
  classical
  have hMean := S.tendsto_mean m x y
  unfold internodeVariance variance
  exact tendsto_finsetSum univ (fun sample _ => (S.tendsto_sampleWeight sample).mul
    ((tendsto_const_nhds.sub hMean).pow 2))

private def map {N : ℕ} (f : Fin n → Fin N) : Scheme n → Scheme N
  | .leaf i => .leaf (f i)
  | .node l r t => .node (map f l) (map f r) t

private def leaves : Scheme n → Multiset (Fin n)
  | .leaf i => {i}
  | .node l r _ => leaves l + leaves r

private lemma realize_leaves (S : Scheme n) (g : ℝ) :
    (S.realize g).shape.leaves = S.leaves := by
  induction S with
  | leaf i => rfl
  | node l r t ihl ihr =>
    simp only [realize, SpeciesTree.shape,
      MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves,
      leaves, ihl, ihr]

private lemma map_leaves {N : ℕ} (f : Fin n → Fin N) (S : Scheme n) :
    (S.map f).leaves = S.leaves.map f := by
  induction S with
  | leaf i => simp [map, leaves]
  | node l r t ihl ihr => simp [map, leaves, Multiset.map_add, ihl, ihr]

private lemma all_fin_succ (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))).val =
      {0} + (Finset.univ : Finset (Fin n)).val.map Fin.succ := by
  rw [Fin.univ_succ]
  rfl

private def prependTwo (S : Scheme n) (f : ℝ) : Scheme (n + 2) :=
  .node (.node (S.map (fun i => i.succ.succ)) (.leaf 0) (.some f)) (.leaf 1) .none

private lemma prependTwo_leaves (S : Scheme n) (f : ℝ)
    (hS : S.leaves = (Finset.univ : Finset (Fin n)).val) :
    (S.prependTwo f).leaves = (Finset.univ : Finset (Fin (n + 2))).val := by
  simp only [prependTwo, leaves, map_leaves, hS]
  rw [all_fin_succ (n + 1), all_fin_succ n, Multiset.map_add, Multiset.map_singleton,
    Multiset.map_map]
  simp only [Function.comp_def]
  have hzero : Fin.succ (0 : Fin (n + 1)) = (1 : Fin (n + 2)) := by
    apply Fin.ext
    change 1 = 1 % (n + 2)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [hzero]
  simpa only [add_assoc] using
    (add_comm (Multiset.map (fun i : Fin n => i.succ.succ)
      (Finset.univ : Finset (Fin n)).val) ({0} + {1} : Multiset (Fin (n + 2))))

private def prefixEven (f : ℝ) : (k : ℕ) → Scheme (2 * k + 3)
  | 0 => .node (.node (.leaf 2) (.leaf 0) (.some f)) (.leaf 1) .none
  | k + 1 => (prefixEven f k).prependTwo f

private def prefixOdd (f : ℝ) : (k : ℕ) → Scheme (2 * k + 4)
  | 0 => .node (.node (.node (.leaf 3) (.leaf 0) (.some f)) (.leaf 1) (.some f))
      (.leaf 2) .none
  | k + 1 => (prefixOdd f k).prependTwo f

private lemma prefixEven_leaves (f : ℝ) (k : ℕ) :
    (prefixEven f k).leaves = (Finset.univ : Finset (Fin (2 * k + 3))).val := by
  induction k with
  | zero => change ({2} + {0} + {1} : Multiset (Fin 3)) = _; decide
  | succ k ih => exact prependTwo_leaves _ f ih

private lemma prefixOdd_leaves (f : ℝ) (k : ℕ) :
    (prefixOdd f k).leaves = (Finset.univ : Finset (Fin (2 * k + 4))).val := by
  induction k with
  | zero => change ({3} + {0} + {1} + {2} : Multiset (Fin 4)) = _; decide
  | succ k ih => exact prependTwo_leaves _ f ih

private def addRoot (S : Scheme n) : Scheme (n + 1) :=
  .node (S.map Fin.succ) (.leaf 0) (.some 0)

private lemma addRoot_leaves (S : Scheme n)
    (hS : S.leaves = (Finset.univ : Finset (Fin n)).val) :
    S.addRoot.leaves = (Finset.univ : Finset (Fin (n + 1))).val := by
  simp only [addRoot, leaves, map_leaves, hS]
  rw [all_fin_succ]
  exact add_comm _ _

private lemma even_tree_wellFormed (f g : ℝ) (k : ℕ) :
    WellFormed ((prefixEven f k).addRoot.realize g) := by
  rw [WellFormed, realize_leaves]
  exact addRoot_leaves _ (prefixEven_leaves f k)

private lemma odd_tree_wellFormed (f g : ℝ) (k : ℕ) :
    WellFormed ((prefixOdd f k).addRoot.realize g) := by
  rw [WellFormed, realize_leaves]
  exact addRoot_leaves _ (prefixOdd_leaves f k)

private def FixedAtLeast (f : ℝ) : Scheme n → Prop
  | .leaf _ => True
  | .node l r t => l.FixedAtLeast f ∧ r.FixedAtLeast f ∧ (t.elim True (fun x => f ≤ x))

private lemma fixedAtLeast_map {N : ℕ} (a : Fin n → Fin N) (S : Scheme n) (f : ℝ) :
    (S.map a).FixedAtLeast f ↔ S.FixedAtLeast f := by
  induction S with
  | leaf i => rfl
  | node l r t ihl ihr => simp [map, FixedAtLeast, ihl, ihr]

private lemma fixedAtLeast_prependTwo (S : Scheme n) (f : ℝ) (hS : S.FixedAtLeast f) :
    (S.prependTwo f).FixedAtLeast f := by
  simpa [prependTwo, FixedAtLeast, fixedAtLeast_map] using hS

private lemma prefixEven_fixedAtLeast (f : ℝ) (k : ℕ) : (prefixEven f k).FixedAtLeast f := by
  induction k with
  | zero => simp [prefixEven, FixedAtLeast]
  | succ k ih => exact fixedAtLeast_prependTwo _ f ih

private lemma prefixOdd_fixedAtLeast (f : ℝ) (k : ℕ) : (prefixOdd f k).FixedAtLeast f := by
  induction k with
  | zero => simp [prefixOdd, FixedAtLeast]
  | succ k ih => exact fixedAtLeast_prependTwo _ f ih

private lemma subtree_lower (S : Scheme n) (f g : ℝ) (hS : S.FixedAtLeast f) (hg : f ≤ g) :
    ∀ t ∈ subtreeLengths (fun _ => f) (S.realize g), f ≤ t := by
  induction S with
  | leaf i => simp [realize, subtreeLengths]
  | node l r t ihl ihr =>
    rcases hS with ⟨hl, hr, ht⟩
    have htop : f ≤ t.getD g := by
      cases t with
      | none => exact hg
      | some a => exact ht
    simp only [realize, subtreeLengths, List.mem_cons, List.mem_append]
    rintro x (rfl | hx | hx)
    · exact htop
    · exact ihl hl x hx
    · exact ihr hr x hx

private lemma realize_nonneg (S : Scheme n) (f g : ℝ) (hS : S.FixedAtLeast f)
    (hf : 0 ≤ f) (hg : f ≤ g) : (S.realize g).NonnegLengths := by
  induction S with
  | leaf i => trivial
  | node l r t ihl ihr =>
    rcases hS with ⟨hl, hr, ht⟩
    have htop : f ≤ t.getD g := by
      cases t with
      | none => exact hg
      | some a => exact ht
    exact ⟨ihl hl, ihr hr, hf.trans htop⟩

private lemma addRoot_shortest (S : Scheme n) (f g : ℝ) (hS : S.FixedAtLeast f) (hg : f ≤ g) :
    ShortestBranchLength (S.addRoot.realize g) (fun _ => f) f := by
  have hmap : (S.map Fin.succ).FixedAtLeast f := (fixedAtLeast_map _ _ _).mpr hS
  have hlow := subtree_lower (S.map Fin.succ) f g hmap hg
  constructor
  · simp [addRoot, realize, branchLengths, subtreeLengths]
  · simp only [addRoot, realize, branchLengths, subtreeLengths, List.mem_append,
      List.mem_singleton]
    rintro t (ht | rfl)
    · exact hlow t ht
    · exact le_rfl

private lemma addRoot_nonneg (S : Scheme n) (f g : ℝ) (hS : S.FixedAtLeast f)
    (hf : 0 ≤ f) (hg : f ≤ g) : (S.addRoot.realize g).NonnegLengths := by
  exact ⟨realize_nonneg _ f g ((fixedAtLeast_map _ _ _).mpr hS) hf hg, trivial, le_rfl⟩

private lemma exists_tree_conditions (n : ℕ) (hn : 4 ≤ n) (f g : ℝ)
    (hf : 0 < f) (hg : f ≤ g) :
    ∃ (T : SpeciesTree n) (pendant : Fin n → ℝ),
      WellFormed T ∧ T.NonnegLengths ∧ ShortestBranchLength T pendant f := by
  have hpar : ∃ k : ℕ, n = 2 * k + 4 ∨ n = 2 * k + 5 := by
    refine ⟨(n - 4) / 2, ?_⟩
    have hdiv := Nat.mod_add_div (n - 4) 2
    have hmod := Nat.mod_lt (n - 4) (by decide : 0 < 2)
    omega
  obtain ⟨k, h | h⟩ := hpar
  · subst n
    exact ⟨(prefixEven f k).addRoot.realize g, (fun _ => f), even_tree_wellFormed f g k,
      addRoot_nonneg _ f g (prefixEven_fixedAtLeast f k) hf.le hg,
      addRoot_shortest _ f g (prefixEven_fixedAtLeast f k) hg⟩
  · subst n
    exact ⟨(prefixOdd f k).addRoot.realize g, (fun _ => f), odd_tree_wellFormed f g k,
      addRoot_nonneg _ f g (prefixOdd_fixedAtLeast f k) hf.le hg,
      addRoot_shortest _ f g (prefixOdd_fixedAtLeast f k) hg⟩

end Scheme


end MultispeciesCoalescent.InternodeVariance

open MeasureTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

variable {n : ℕ}

private lemma pair_two (p : LineagePair 2) : p.val = {0, 1} := by
  classical
  fin_cases p
  rfl

private lemma pair_three_cases (p : LineagePair 3) :
    p.val = {0, 1} ∨ p.val = {0, 2} ∨ p.val = {1, 2} := by
  classical
  fin_cases p
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma mergeAlong_zero {m : ℕ} (bs : List (Finset (Fin n))) (h : RankedHistory m) :
    mergeAlong bs h 0 = bs := rfl

private lemma mergeAlong_two (A B : Finset (Fin n)) (h : RankedHistory 2) :
    mergeAlong [A, B] h 1 = [A ∪ B] := by
  classical
  have hp := pair_two (h 0)
  simp [mergeAlong, mergeBlocks, List.finRange, hp]; rfl

private lemma mergeAlong_three (A B C : Finset (Fin n)) (h : RankedHistory 3) :
    mergeAlong [A, B, C] h 2 = [A ∪ B ∪ C] := by
  classical
  have hp₁ := pair_two (h 1)
  rcases pair_three_cases (h 0) with hp₀ | hp₀ | hp₀
  all_goals
    change mergeBlocks
      (mergeBlocks [A, B, C] (((h 0).val.map Fin.valEmbedding).min.getD 0)
        (((h 0).val.map Fin.valEmbedding).max.getD 0))
      (((h 1).val.map Fin.valEmbedding).min.getD 0)
      (((h 1).val.map Fin.valEmbedding).max.getD 0) = [A ∪ B ∪ C]
    rw [hp₀, hp₁]
  · rfl
  · change [(A ∪ C) ∪ B] = [A ∪ B ∪ C]
    simp only [union_comm, union_left_comm]
  · change [A ∪ (B ∪ C)] = [A ∪ B ∪ C]
    rw [union_assoc]

private def tripleAfterOne (A B C : Finset (Fin n)) (p : Finset (Fin 3)) : List (Finset (Fin n)) :=
  if p = {0, 1} then [A ∪ B, C]
  else if p = {0, 2} then [A ∪ C, B]
  else [A, B ∪ C]

private lemma mergeAlong_three_first (A B C : Finset (Fin n)) (h : RankedHistory 3) :
    mergeAlong [A, B, C] h 1 = tripleAfterOne A B C (h 0).val := by
  classical
  rcases pair_three_cases (h 0) with hp | hp | hp
  all_goals
    change mergeBlocks [A, B, C] (((h 0).val.map Fin.valEmbedding).min.getD 0)
      (((h 0).val.map Fin.valEmbedding).max.getD 0) = tripleAfterOne A B C (h 0).val
    rw [hp]
  · change [A ∪ B, C] = _
    simp [tripleAfterOne]
  · change [A ∪ C, B] = _
    simp [tripleAfterOne, show ({0, 2} : Finset (Fin 3)) ≠ {0, 1} by decide]
  · change [A, B ∪ C] = _
    simp [tripleAfterOne, show ({1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
      show ({1, 2} : Finset (Fin 3)) ≠ {0, 2} by decide]

private def tripleClades (A B C : Finset (Fin n)) (p : Finset (Fin 3)) : Finset (Finset (Fin n)) :=
  if p = {0, 1} then {A, B, C, A ∪ B, A ∪ B ∪ C}
  else if p = {0, 2} then {A, B, C, A ∪ C, A ∪ B ∪ C}
  else {A, B, C, B ∪ C, A ∪ B ∪ C}

private lemma cladesAlong_three (A B C : Finset (Fin n)) (h : RankedHistory 3) :
    cladesAlong [A, B, C] h 2 = tripleClades A B C (h 0).val := by
  classical
  unfold cladesAlong
  rw [show range (2 + 1) = {0, 1, 2} by decide]
  simp only [Finset.biUnion_insert, mergeAlong_three_first, mergeAlong_zero]
  rcases pair_three_cases (h 0) with hp | hp | hp
  all_goals
    rw [hp]
    ext D
    simp [tripleClades, tripleAfterOne, mergeAlong_three,
      show ({0, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
      show ({1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
      show ({1, 2} : Finset (Fin 3)) ≠ {0, 2} by decide,
      or_comm, or_left_comm]

private lemma card_histories_three_first01 :
    #{h : RankedHistory 3 | (h 0).val = {0, 1}} = 1 := by decide +kernel

private lemma card_histories_three_first02 :
    #{h : RankedHistory 3 | (h 0).val = {0, 2}} = 1 := by decide +kernel

private lemma card_histories_three_first12 :
    #{h : RankedHistory 3 | (h 0).val = {1, 2}} = 1 := by decide +kernel

private lemma cladesAlong_zero {m : ℕ} (bs : List (Finset (Fin n))) (h : RankedHistory m) :
    cladesAlong bs h 0 = bs.toFinset := by
  simp [cladesAlong, mergeAlong_zero]

private lemma cladesAlong_two (A B : Finset (Fin n)) (h : RankedHistory 2) :
    cladesAlong [A, B] h 1 = {A, B, A ∪ B} := by
  classical
  unfold cladesAlong
  rw [show range (1 + 1) = {0, 1} by decide]
  ext D
  simp [mergeAlong_zero, mergeAlong_two]

private lemma sum_indicator_unique {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (hc : #{a | P a} = 1) (v : ℝ) : (∑ a, if P a then v else 0) = v := by
  classical
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_zero, add_zero, hc, one_nsmul]

private lemma integral_completed_two (A B : Finset (Fin n)) (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    (∫ h, k 1 (mergeAlong [A, B] h 1) (acc ∪ cladesAlong [A, B] h 1) ∂randomJoining 2) =
      k 1 [A ∪ B] (acc ∪ {A, B, A ∪ B}) := by
  simp only [mergeAlong_two, cladesAlong_two, integral_const, probReal_univ, one_smul]

private lemma integral_completed_three (A B C : Finset (Fin n)) (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    (∫ h, k 1 (mergeAlong [A, B, C] h 2) (acc ∪ cladesAlong [A, B, C] h 2)
      ∂randomJoining 3) =
      (k 1 [A ∪ B ∪ C] (acc ∪ tripleClades A B C {0, 1}) +
        k 1 [A ∪ B ∪ C] (acc ∪ tripleClades A B C {0, 2}) +
        k 1 [A ∪ B ∪ C] (acc ∪ tripleClades A B C {1, 2})) / 3 := by
  classical
  have h01_02 : ({0, 1} : Finset (Fin 3)) ≠ {0, 2} := by decide
  have h01_12 : ({0, 1} : Finset (Fin 3)) ≠ {1, 2} := by decide
  have h02_12 : ({0, 2} : Finset (Fin 3)) ≠ {1, 2} := by decide
  let a := k 1 [A ∪ B ∪ C] (acc ∪ tripleClades A B C {0, 1})
  let b := k 1 [A ∪ B ∪ C] (acc ∪ tripleClades A B C {0, 2})
  let c := k 1 [A ∪ B ∪ C] (acc ∪ tripleClades A B C {1, 2})
  have hf : ∀ h : RankedHistory 3,
      k 1 (mergeAlong [A, B, C] h 2) (acc ∪ cladesAlong [A, B, C] h 2) =
        (if (h 0).val = {0, 1} then a else 0) +
          (if (h 0).val = {0, 2} then b else 0) +
          (if (h 0).val = {1, 2} then c else 0) := by
    intro h
    rw [mergeAlong_three, cladesAlong_three]
    rcases pair_three_cases (h 0) with hp | hp | hp
    all_goals
      rw [hp]
      simp [a, b, c, tripleClades, h01_02, h01_12, h02_12,
        Ne.symm h01_02, Ne.symm h01_12, Ne.symm h02_12]
  rw [integral_randomJoining,
    show (∏ j ∈ Icc 2 3, (j.choose 2 : ℝ)) = 3 by
      rw [show Icc 2 3 = {2, 3} by decide]
      norm_num]
  change (∑ h : RankedHistory 3, _) / 3 = (a + b + c) / 3
  congr 1
  rw [Finset.sum_congr rfl (fun h _ => hf h), Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_indicator_unique _ card_histories_three_first01,
    sum_indicator_unique _ card_histories_three_first02,
    sum_indicator_unique _ card_histories_three_first12]

private lemma branchStep_two (f : ℝ) (A B : Finset (Fin n)) (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    branchStep f 2 [A, B] acc k =
      (1 - Real.exp (-f)) * k 1 [A ∪ B] (acc ∪ {A, B, A ∪ B}) +
        Real.exp (-f) * k 2 [A, B] (acc ∪ {A, B}) := by
  classical
  rw [branchStep, show Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [Nat.reduceSub, integral_completed_two, mergeAlong_zero, cladesAlong_zero,
    integral_const, probReal_univ, one_smul, tavareProb_two_one, tavareProb_two_two]
  simp

-- The original one-lineage term: this is connected to actual branchStep limits in SchemeLimit.
private noncomputable def completedPopulation (m : ℕ) (bs : List (Finset (Fin n)))
    (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) : ℝ :=
  ∫ h, k 1 (mergeAlong bs h (m - 1)) (acc ∪ cladesAlong bs h (m - 1)) ∂randomJoining m

private lemma completedPopulation_two (A B : Finset (Fin n)) (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    completedPopulation 2 [A, B] acc k = k 1 [A ∪ B] (acc ∪ {A, B, A ∪ B}) := by
  simpa only [completedPopulation, Nat.reduceSub] using integral_completed_two A B acc k

private lemma completedPopulation_three (A B C : Finset (Fin n))
    (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    completedPopulation 3 [A, B, C] acc k =
      (k 1 [A ∪ B ∪ C] (acc ∪ tripleClades A B C {0, 1}) +
        k 1 [A ∪ B ∪ C] (acc ∪ tripleClades A B C {0, 2}) +
        k 1 [A ∪ B ∪ C] (acc ∪ tripleClades A B C {1, 2})) / 3 := by
  simpa only [completedPopulation, Nat.reduceSub] using integral_completed_three A B C acc k

private lemma triple_initial_absorb (A B C : Finset (Fin n)) (acc : Finset (Finset (Fin n)))
    (p : Finset (Fin 3)) :
    ((acc ∪ {A, B}) ∪ {C}) ∪ tripleClades A B C p = acc ∪ tripleClades A B C p := by
  unfold tripleClades
  split_ifs <;> ext D <;> simp [or_comm, or_left_comm]

private lemma triple_matching_absorb (A B C : Finset (Fin n)) (acc : Finset (Finset (Fin n))) :
    ((acc ∪ {A, B, A ∪ B}) ∪ {C}) ∪ {A ∪ B, C, A ∪ B ∪ C} =
      acc ∪ tripleClades A B C {0, 1} := by
  ext D
  simp [tripleClades, or_comm, or_left_comm]

private lemma short_then_completed_three (f : ℝ) (A B C : Finset (Fin n))
    (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    branchStep f 2 [A, B] acc
      (fun j bs ac => completedPopulation (j + 1) (bs ++ [C]) (ac ∪ {C}) k) =
      (1 - 2 / 3 * Real.exp (-f)) * k 1 [A ∪ B ∪ C] (acc ∪ tripleClades A B C {0, 1}) +
        (Real.exp (-f) / 3) * k 1 [A ∪ B ∪ C] (acc ∪ tripleClades A B C {0, 2}) +
        (Real.exp (-f) / 3) * k 1 [A ∪ B ∪ C] (acc ∪ tripleClades A B C {1, 2}) := by
  rw [branchStep_two]
  simp only [Nat.reduceAdd, List.cons_append, List.nil_append]
  rw [completedPopulation_two, completedPopulation_three, triple_matching_absorb]
  simp only [triple_initial_absorb]
  ring


end MultispeciesCoalescent.InternodeVariance

open WantedExt.Biology.InternodeDistanceVarianceWanted
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

variable {n : ℕ}

private def edgeSplit (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  {A, Finset.univ \ A}

private abbrev Separated (A : Finset (Fin n)) (x y : Fin n) : Prop :=
  (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)

private lemma edgeSplit_separates (A : Finset (Fin n)) (x y : Fin n) :
    (∃ B ∈ edgeSplit A, x ∈ B ∧ y ∉ B) ↔ Separated A x y := by
  classical
  constructor
  · rintro ⟨B, hB, hx, hy⟩
    have hcases : B = A ∨ B = Finset.univ \ A := by simpa [edgeSplit] using hB
    rcases hcases with rfl | rfl
    · exact Or.inl ⟨hx, hy⟩
    · have hyA : y ∈ A := by
        by_contra hyA
        exact hy (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyA⟩)
      exact Or.inr ⟨hyA, (Finset.mem_sdiff.mp hx).2⟩
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact ⟨A, by simp [edgeSplit], hx, hy⟩
    · refine ⟨Finset.univ \ A, by simp [edgeSplit],
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, ?_⟩
      intro h
      exact (Finset.mem_sdiff.mp h).2 hy

private lemma edgeSplit_injective (b : Fin n) {A B : Finset (Fin n)}
    (hA : b ∉ A) (hB : b ∉ B) (h : edgeSplit A = edgeSplit B) : A = B := by
  classical
  have ha : A ∈ edgeSplit B := by rw [← h]; simp [edgeSplit]
  have hab : A = B ∨ A = Finset.univ \ B := by simpa [edgeSplit] using ha
  rcases hab with hab | hab
  · exact hab
  · exfalso
    apply hA
    rw [hab]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hB⟩

private lemma edgeSplit_root_complement (b : Fin n) :
    edgeSplit (Finset.univ \ {b}) = edgeSplit {b} := by
  classical
  have hc : Finset.univ \ (Finset.univ \ {b}) = {b} := by ext x; simp
  unfold edgeSplit
  rw [hc]
  exact Finset.pair_comm _ _

private lemma unrootedSplits_core (hn : 2 ≤ n) (b : Fin n)
    (F : Finset (Finset (Fin n))) (hF : ∀ A ∈ F, b ∉ A)
    (hfull : Finset.univ \ {b} ∈ F) :
    unrootedSplits (insert Finset.univ (insert {b} F)) = F.image edgeSplit := by
  classical
  have hU : (Finset.univ : Finset (Fin n)) ∉ F := by
    intro h
    exact hF _ h (Finset.mem_univ b)
  have hbu : ({b} : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega
  have hx : edgeSplit {b} ∈ F.image edgeSplit :=
    Finset.mem_image.mpr ⟨Finset.univ \ {b}, hfull, edgeSplit_root_complement b⟩
  have herase : (insert Finset.univ (insert {b} F)).erase Finset.univ = insert {b} F := by
    ext A
    by_cases hA : A = (Finset.univ : Finset (Fin n))
    · subst A
      simp [hU, Ne.symm hbu]
    · simp [hA]
  change ((insert Finset.univ (insert {b} F)).erase Finset.univ).image edgeSplit =
    F.image edgeSplit
  rw [herase, Finset.image_insert]
  exact Finset.insert_eq_of_mem hx

private lemma internodeDistance_core (hn : 2 ≤ n) (b : Fin n)
    (F : Finset (Finset (Fin n))) (hF : ∀ A ∈ F, b ∉ A)
    (hfull : Finset.univ \ {b} ∈ F) (x y : Fin n) :
    internodeDistance (insert Finset.univ (insert {b} F)) x y =
      (F.filter fun A => Separated A x y).card := by
  classical
  unfold internodeDistance
  rw [unrootedSplits_core hn b F hF hfull, Finset.filter_image]
  have hfilt : (F.filter fun A => ∃ B ∈ edgeSplit A, x ∈ B ∧ y ∉ B) =
      F.filter (fun A => Separated A x y) := by
    apply Finset.filter_congr
    intro A _
    exact edgeSplit_separates A x y
  rw [hfilt]
  apply Finset.card_image_of_injOn
  intro A hA B hB hAB
  exact edgeSplit_injective b (hF A (Finset.mem_filter.mp hA).1)
    (hF B (Finset.mem_filter.mp hB).1) hAB


end MultispeciesCoalescent.InternodeVariance

open MeasureTheory Finset Filter Topology
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open WantedExt.Biology.InternodeDistanceVarianceWanted
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

private lemma integral_histories_sum {ι : Type*} (m : ℕ) (s : Finset ι)
    (F : ι → RankedHistory m → ℝ) :
    (∫ h, ∑ i ∈ s, F i h ∂randomJoining m) =
      ∑ i ∈ s, ∫ h, F i h ∂randomJoining m :=
  integral_finsetSum _ (fun _ _ => .of_finite)

namespace Scheme

variable {n : ℕ}

private lemma limitingBranch_const_mul (t : Option ℝ) (m : ℕ)
    (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n))) (a : ℝ)
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    limitingBranch t m bs acc (fun j bs ac => a * k j bs ac) =
      a * limitingBranch t m bs acc k := by
  cases t with
  | none => simp only [limitingBranch, branchReset, integral_const_mul]
  | some f =>
    simp only [limitingBranch, branchStep, integral_const_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private lemma limitingBranch_finsetSum {ι : Type*} (t : Option ℝ) (m : ℕ)
    (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n))) (s : Finset ι)
    (k : ι → ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    limitingBranch t m bs acc (fun j bs ac => ∑ i ∈ s, k i j bs ac) =
      ∑ i ∈ s, limitingBranch t m bs acc (k i) := by
  cases t with
  | none => exact integral_histories_sum m s _
  | some f =>
    simp only [limitingBranch, branchStep, integral_histories_sum, Finset.mul_sum]
    rw [Finset.sum_comm]

private lemma exit_const_mul (S : Scheme n) (a : ℝ)
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    S.exit (fun m bs acc => a * k m bs acc) = a * S.exit k := by
  induction S generalizing k with
  | leaf i => rfl
  | node l r t ihl ihr =>
    simp only [exit, limitingBranch_const_mul, ihr, ihl]

private lemma exit_finsetSum {ι : Type*} (S : Scheme n) (s : Finset ι)
    (k : ι → ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    S.exit (fun m bs ac => ∑ i ∈ s, k i m bs ac) = ∑ i ∈ s, S.exit (k i) := by
  induction S generalizing k with
  | leaf j => rfl
  | node l r t ihl ihr =>
    simp only [exit, limitingBranch_finsetSum, ihr, ihl]

private noncomputable def expectation (S : Scheme n) (F : Finset (Finset (Fin n)) → ℝ) : ℝ :=
  match S with
  | .leaf i => F {{i}}
  | .node l r _ => l.exit fun ml bl al => r.exit fun mr br ar =>
      ∫ h, F (al ∪ ar ∪ cladesAlong (bl ++ br) h (ml + mr - 1)) ∂randomJoining (ml + mr)

private lemma expectation_const_mul (S : Scheme n) (a : ℝ) (F : Finset (Finset (Fin n)) → ℝ) :
    S.expectation (fun G => a * F G) = a * S.expectation F := by
  cases S with
  | leaf i => rfl
  | node l r t => simp only [expectation, integral_const_mul, exit_const_mul]

private lemma expectation_mul_const (S : Scheme n) (a : ℝ) (F : Finset (Finset (Fin n)) → ℝ) :
    S.expectation (fun G => F G * a) = S.expectation F * a := by
  simp_rw [mul_comm _ a]
  rw [expectation_const_mul]

private lemma expectation_finsetSum {ι : Type*} (S : Scheme n) (s : Finset ι)
    (F : ι → Finset (Finset (Fin n)) → ℝ) :
    S.expectation (fun G => ∑ i ∈ s, F i G) = ∑ i ∈ s, S.expectation (F i) := by
  cases S with
  | leaf j => rfl
  | node l r t => simp only [expectation, integral_histories_sum, exit_finsetSum]

private lemma expectation_indicator (S : Scheme n) (E : Finset (Finset (Fin n)) → Prop)
    [DecidablePred E] :
    S.expectation (fun G => if E G then 1 else 0) = S.geneWeight E := by
  cases S <;> rfl

private lemma expectation_eq_weighted_sum (S : Scheme n) (F : Finset (Finset (Fin n)) → ℝ) :
    S.expectation F = ∑ G : Finset (Finset (Fin n)), S.geneWeight (· = G) * F G := by
  classical
  have he : F = fun H => ∑ G : Finset (Finset (Fin n)),
      (if H = G then (1 : ℝ) else 0) * F G := by
    funext H
    simp [ite_mul]
  calc
    S.expectation F = S.expectation (fun H => ∑ G : Finset (Finset (Fin n)),
        (if H = G then (1 : ℝ) else 0) * F G) := congrArg S.expectation he
    _ = ∑ G : Finset (Finset (Fin n)), S.expectation
        (fun H => (if H = G then (1 : ℝ) else 0) * F G) :=
      expectation_finsetSum S univ _
    _ = ∑ G : Finset (Finset (Fin n)), S.geneWeight (· = G) * F G := by
      apply Finset.sum_congr rfl
      intro G _
      rw [expectation_mul_const, expectation_indicator]

private lemma geneWeight_true (S : Scheme n) : S.geneWeight (fun _ => True) = 1 := by
  have h := S.tendsto_geneWeight (fun _ => True)
  simp only [geneTreeProb_true] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

private lemma expectation_const (S : Scheme n) (a : ℝ) : S.expectation (fun _ => a) = a := by
  have hOne : S.expectation (fun _ => 1) = 1 := by
    simpa only [ite_true, geneWeight_true] using S.expectation_indicator (fun _ => True)
  simpa only [mul_one, hOne] using S.expectation_const_mul a (fun _ => 1)

private lemma sum_geneWeight (S : Scheme n) :
    (∑ G : Finset (Finset (Fin n)), S.geneWeight (· = G)) = 1 := by
  have h := S.expectation_eq_weighted_sum (fun _ => 1)
  rw [expectation_const] at h
  simpa only [mul_one] using h.symm

private lemma mean_one_eq_expectation (S : Scheme n) (x y : Fin n) :
    S.mean 1 x y = S.expectation (fun G => (internodeDistance G x y : ℝ)) := by
  classical
  calc
    S.mean 1 x y = ∑ sample : Fin 1 → Finset (Finset (Fin n)),
        S.geneWeight (· = sample 0) * (internodeDistance (sample 0) x y : ℝ) := by
      simp [mean, sampleWeight, internodeEstimator]
    _ = ∑ G : Finset (Finset (Fin n)),
        S.geneWeight (· = G) * (internodeDistance G x y : ℝ) := by
      simpa using (Equiv.funUnique (Fin 1) (Finset (Finset (Fin n)))).sum_comp
        (fun G => S.geneWeight (· = G) * (internodeDistance G x y : ℝ))
    _ = S.expectation (fun G => (internodeDistance G x y : ℝ)) :=
      (S.expectation_eq_weighted_sum _).symm

private lemma variance_one_eq_expectation (S : Scheme n) (x y : Fin n) :
    S.variance 1 x y = S.expectation (fun G =>
      ((internodeDistance G x y : ℝ) - S.expectation
        (fun H => (internodeDistance H x y : ℝ))) ^ 2) := by
  classical
  calc
    S.variance 1 x y = ∑ sample : Fin 1 → Finset (Finset (Fin n)),
        S.geneWeight (· = sample 0) *
          ((internodeDistance (sample 0) x y : ℝ) - S.expectation
            (fun H => (internodeDistance H x y : ℝ))) ^ 2 := by
      rw [variance, S.mean_one_eq_expectation]
      simp [sampleWeight, internodeEstimator]
    _ = ∑ G : Finset (Finset (Fin n)), S.geneWeight (· = G) *
        ((internodeDistance G x y : ℝ) - S.expectation
          (fun H => (internodeDistance H x y : ℝ))) ^ 2 := by
      simpa using (Equiv.funUnique (Fin 1) (Finset (Finset (Fin n)))).sum_comp
        (fun G => S.geneWeight (· = G) *
          ((internodeDistance G x y : ℝ) - S.expectation
            (fun H => (internodeDistance H x y : ℝ))) ^ 2)
    _ = S.expectation (fun G => ((internodeDistance G x y : ℝ) - S.expectation
        (fun H => (internodeDistance H x y : ℝ))) ^ 2) :=
      (S.expectation_eq_weighted_sum _).symm

end Scheme


end MultispeciesCoalescent.InternodeVariance

open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance.ThreeVariance

private noncomputable def weight (q : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 1 - 2 * q / 3 else q / 3

private noncomputable def channel (r i : Fin 3) : ℝ := if i = r then 0 else 1

private noncomputable def variance (q : ℝ) (F : Fin 3 → ℝ) : ℝ :=
  ∑ i, weight q i * (F i - ∑ j, weight q j * F j) ^ 2

private lemma sum_weight (q : ℝ) : (∑ i, weight q i) = 1 := by
  simp [weight, Fin.sum_univ_three]
  ring

private lemma variance_channel (q : ℝ) (r : Fin 3) :
    variance q (channel r) = weight q r * (1 - weight q r) := by
  fin_cases r <;> simp [variance, channel, weight, Fin.sum_univ_three] <;> ring

private lemma weight_bounds {q : ℝ} (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) (r : Fin 3) :
    1 / 6 ≤ weight q r ∧ weight q r ≤ 2 / 3 := by
  fin_cases r <;> simp [weight] <;> constructor <;> linarith

private lemma variance_channel_lower {q : ℝ} (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) (r : Fin 3) :
    1 / 18 ≤ variance q (channel r) := by
  rw [variance_channel]
  rcases weight_bounds hq hq₁ r with ⟨hp, hp₁⟩
  have hc : (1 : ℝ) / 3 ≤ 1 - weight q r := by linarith
  have hm := mul_le_mul hp hc (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by linarith : 0 ≤ weight q r)
  norm_num at hm
  exact hm


end MultispeciesCoalescent.InternodeVariance.ThreeVariance

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open WantedExt.Biology.InternodeDistanceVarianceWanted
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance.FourKernel

private noncomputable def bs : List (Finset (Fin 5)) := [{4}, {1}, {2}, {3}]

private noncomputable def core (h : RankedHistory 4) : Finset (Finset (Fin 5)) :=
  cladesAlong bs h 3

private noncomputable def tree (h : RankedHistory 4) : Finset (Finset (Fin 5)) :=
  insert Finset.univ (insert {0} (core h))

private noncomputable def distance (h : RankedHistory 4) (x y : Fin 5) : ℕ :=
  ((core h).filter fun A => Separated A x y).card

private lemma core_excludes_root : ∀ h : RankedHistory 4, ∀ A ∈ core h, (0 : Fin 5) ∉ A := by
  decide +kernel

private lemma core_has_full : ∀ h : RankedHistory 4,
    (Finset.univ \ {0} : Finset (Fin 5)) ∈ core h := by
  decide +kernel

private lemma merged_full : ∀ h : RankedHistory 4,
    mergeAlong bs h 3 = [Finset.univ \ {0}] := by
  decide +kernel

private lemma distance_eq_original (h : RankedHistory 4) (x y : Fin 5) :
    distance h x y = internodeDistance (tree h) x y := by
  exact (internodeDistance_core (by decide) 0 (core h) (core_excludes_root h)
    (core_has_full h) x y).symm

private noncomputable def meanQ (x y : Fin 5) : ℚ :=
  (∑ h : RankedHistory 4, (distance h x y : ℚ)) / 18

private noncomputable def varianceQ (x y : Fin 5) : ℚ :=
  (∑ h : RankedHistory 4, ((distance h x y : ℚ) - meanQ x y) ^ 2) / 18

private lemma varianceQ_one_two : varianceQ 1 2 = 50 / 81 := by
  decide +kernel

private lemma varianceQ_one_root : varianceQ 1 0 = 17 / 36 := by
  decide +kernel

private lemma varianceQ_lower : ∀ x y : Fin 5, x ≠ y → (1 : ℚ) / 9 ≤ varianceQ x y := by
  decide +kernel

private lemma joining_denominator_four : (∏ k ∈ Finset.Icc 2 4, (k.choose 2 : ℚ)) = 18 := by
  rw [show Finset.Icc 2 4 = {2, 3, 4} by decide]
  norm_num [Nat.choose]

private lemma integral_mean (x y : Fin 5) :
    (∫ h, (distance h x y : ℝ) ∂randomJoining 4) = (meanQ x y : ℝ) := by
  have hf : (fun h : RankedHistory 4 => (distance h x y : ℝ)) =
      fun h => ((distance h x y : ℚ) : ℝ) := by
    funext h
    norm_cast
  rw [hf, integral_randomJoining_ratCast, joining_denominator_four]
  rfl

private lemma integral_variance (x y : Fin 5) :
    (∫ h, ((distance h x y : ℝ) - (meanQ x y : ℝ)) ^ 2 ∂randomJoining 4) =
      (varianceQ x y : ℝ) := by
  have hf : (fun h : RankedHistory 4 => ((distance h x y : ℝ) - (meanQ x y : ℝ)) ^ 2) =
      fun h => ((((distance h x y : ℚ) - meanQ x y) ^ 2 : ℚ) : ℝ) := by
    funext h
    push_cast
    rfl
  rw [hf, integral_randomJoining_ratCast, joining_denominator_four]
  rfl


end MultispeciesCoalescent.InternodeVariance.FourKernel

open MeasureTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open WantedExt.Biology.InternodeDistanceVarianceWanted
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

private lemma branchStep_two_zero {n : ℕ} (A B : Finset (Fin n)) (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    branchStep 0 2 [A, B] acc k = k 2 [A, B] (acc ∪ {A, B}) := by
  rw [branchStep_two]
  simp

private lemma branchStep_three_zero {n : ℕ} (bs : List (Finset (Fin n)))
    (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    branchStep 0 3 bs acc k = k 3 bs (acc ∪ bs.toFinset) := by
  classical
  unfold branchStep
  rw [show Icc 1 3 = {1, 2, 3} by decide]
  norm_num [tavareProb_three_one, tavareProb_three_two, tavareProb_three_three,
    mergeAlong_zero, cladesAlong_zero, integral_const, probReal_univ]

namespace FourKernel

private lemma initial_in_core : ∀ h : RankedHistory 4,
    ({{4}, {1}, {2}, {3}} : Finset (Finset (Fin 5))) ⊆ core h := by
  decide +kernel

private lemma root_completed (h : RankedHistory 4) (F : Finset (Finset (Fin 5)) → ℝ) :
    (∫ r, F (core h ∪ {{0}} ∪ cladesAlong [Finset.univ \ {0}, {0}] r 1)
      ∂randomJoining 2) = F (tree h) := by
  have hi := integral_completed_two (Finset.univ \ {0} : Finset (Fin 5)) {0}
    (core h ∪ {{0}}) (fun _ _ ac => F ac)
  rw [hi]
  have hu : (Finset.univ \ {0} : Finset (Fin 5)) ∪ {0} = Finset.univ := by
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  rw [hu]
  have hset : ∀ C : Finset (Finset (Fin 5)),
      (Finset.univ \ {0} : Finset (Fin 5)) ∈ C →
      (C ∪ {{0}}) ∪ {Finset.univ \ {0}, {0}, Finset.univ} =
        insert Finset.univ (insert {0} C) := by
    intro C hC
    ext A
    by_cases hA : A = (Finset.univ \ {0} : Finset (Fin 5))
    · subst A
      simp [hC]
    · simp [hA, or_comm, or_assoc]
  exact congrArg F (hset (core h) (core_has_full h))

private lemma odd_zero_expectation (F : Finset (Finset (Fin 5)) → ℝ) :
    (Scheme.prefixOdd 0 0).addRoot.expectation F =
      ∫ h, F (tree h) ∂randomJoining 4 := by
  change branchStep 0 2 [{4}, {1}] ({{4}} ∪ {{1}})
    (fun ml bl al => branchStep 0 (ml + 1) (bl ++ [{2}]) (al ∪ {{2}})
      (fun mr br ar => branchReset (mr + 1) (br ++ [{3}]) (ar ∪ {{3}})
        (fun mn bn an => ∫ r,
          F (an ∪ {{0}} ∪ cladesAlong (bn ++ [{0}]) r (mn + 1 - 1))
            ∂randomJoining (mn + 1)))) = _
  rw [branchStep_two_zero]
  simp only [Nat.reduceAdd, List.cons_append, List.nil_append]
  rw [branchStep_three_zero]
  simp only [Nat.reduceAdd, List.cons_append, List.nil_append, branchReset, Nat.reduceSub]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro h
  change (∫ r, F ((({{4}} ∪ {{1}} ∪ {{4}, {1}}) ∪ {{2}} ∪
      ([{4}, {1}, {2}] : List (Finset (Fin 5))).toFinset) ∪ {{3}} ∪ core h ∪ {{0}} ∪
      cladesAlong (mergeAlong bs h 3 ++ [{0}]) r 1) ∂randomJoining 2) = F (tree h)
  rw [merged_full]
  have hinit : ((({{4}} ∪ {{1}} ∪ {{4}, {1}}) ∪ {{2}} ∪
      ([{4}, {1}, {2}] : List (Finset (Fin 5))).toFinset) ∪ {{3}}) =
      {{4}, {1}, {2}, {3}} := by decide +kernel
  rw [hinit, Finset.union_eq_right.mpr (initial_in_core h)]
  simp only [List.cons_append, List.nil_append]
  exact root_completed h F

private lemma odd_zero_mean (x y : Fin 5) :
    (Scheme.prefixOdd 0 0).addRoot.mean 1 x y = (meanQ x y : ℝ) := by
  rw [Scheme.mean_one_eq_expectation, odd_zero_expectation]
  simp_rw [← distance_eq_original]
  exact integral_mean x y

private lemma odd_zero_variance (x y : Fin 5) :
    (Scheme.prefixOdd 0 0).addRoot.variance 1 x y = (varianceQ x y : ℝ) := by
  have hmean : (Scheme.prefixOdd 0 0).addRoot.expectation
      (fun G => (internodeDistance G x y : ℝ)) = (meanQ x y : ℝ) := by
    rw [odd_zero_expectation]
    simp_rw [← distance_eq_original]
    exact integral_mean x y
  rw [Scheme.variance_one_eq_expectation, hmean, odd_zero_expectation]
  simp_rw [← distance_eq_original]
  exact integral_variance x y

private lemma odd_zero_variance_lower (x y : Fin 5) (hxy : x ≠ y) :
    (1 : ℝ) / 9 ≤ (Scheme.prefixOdd 0 0).addRoot.variance 1 x y := by
  rw [odd_zero_variance]
  have hcast : (((1 : ℚ) / 9 : ℚ) : ℝ) ≤ (varianceQ x y : ℝ) :=
    Rat.cast_le.mpr (varianceQ_lower x y hxy)
  simpa using hcast

end FourKernel


end MultispeciesCoalescent.InternodeVariance

namespace MultispeciesCoalescent.InternodeVariance.RegionChannels

-- 0: ancestral clade; 1: newly introduced left leaf; 2: right leaf; 3: outside.
private abbrev Included (r : Fin 4) (c : Fin 3) : Prop :=
  (r = 0 ∧ c ≠ 2) ∨ (r = 1 ∧ c ≠ 1) ∨ (r = 2 ∧ c ≠ 0)

private noncomputable def signal (r s : Fin 4) (c : Fin 3) : ℝ :=
  if (Included r c ∧ ¬ Included s c) ∨ (Included s c ∧ ¬ Included r c) then 1 else 0

private def channelIndex (r s : Fin 4) : Fin 3 :=
  if r.val + s.val = 1 ∨ r.val + s.val = 5 then 0
  else if r.val + s.val = 2 ∨ r.val + s.val = 4 then 1 else 2

private lemma signal_equal (r : Fin 4) : signal r r = 0 := by
  funext c
  have hfalse : ¬ ((Included r c ∧ ¬ Included r c) ∨
      (Included r c ∧ ¬ Included r c)) := by
    rintro (h | h) <;> exact h.2 h.1
  simp only [signal, ite_eq_right hfalse, Pi.zero_apply]

private lemma signal_channel (r s : Fin 4) (h : r ≠ s) :
    signal r s = ThreeVariance.channel (channelIndex r s) := by
  funext c
  fin_cases r <;> fin_cases s <;> fin_cases c <;>
    norm_num [signal, Included, channelIndex, ThreeVariance.channel] at *

private lemma variance_lower (q : ℝ) (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) (r s : Fin 4) (h : r ≠ s) :
    1 / 18 ≤ ThreeVariance.variance q (signal r s) := by
  rw [signal_channel r s h]
  exact ThreeVariance.variance_channel_lower hq hq₁ _

private def fullSignal (r s : Fin 4) : ℕ :=
  if (r ≠ 3 ∧ s = 3) ∨ (s ≠ 3 ∧ r = 3) then 1 else 0

private def pairSignal (r s : Fin 4) (c : Fin 3) : ℕ :=
  if (Included r c ∧ ¬ Included s c) ∨ (Included s c ∧ ¬ Included r c) then 1 else 0

private lemma species_contribution_bound (r s : Fin 4) :
    fullSignal r s + pairSignal r s 0 ≤ 2 * (if r = s then 0 else 1) := by
  fin_cases r <;> fin_cases s <;> decide +kernel


end MultispeciesCoalescent.InternodeVariance.RegionChannels

open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance.NumericGeometry

variable {n : ℕ}

private def region (i : ℕ) (x : Fin n) : Fin 4 :=
  if 2 * i + 3 ≤ x.val then 0
  else if x.val = 2 * i + 1 then 1
  else if x.val = 2 * i + 2 then 2 else 3

private lemma region_old (i : ℕ) (x : Fin n) : region i x = 0 ↔ 2 * i + 3 ≤ x.val := by
  unfold region
  split_ifs <;> simp_all

private lemma region_left (i : ℕ) (x : Fin n) : region i x = 1 ↔ x.val = 2 * i + 1 := by
  unfold region
  split_ifs <;> simp_all; omega

private lemma region_right (i : ℕ) (x : Fin n) : region i x = 2 ↔ x.val = 2 * i + 2 := by
  unfold region
  split_ifs <;> simp_all; omega

private lemma region_outside (i : ℕ) (x : Fin n) : region i x = 3 ↔ x.val < 2 * i + 1 := by
  unfold region
  split_ifs <;> simp_all <;> omega

private def ancestorSet (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => region i x = 0

private def fullSet (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => region i x ≠ 3

private def pairSet (i : ℕ) (c : Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun x => RegionChannels.Included (region i x) c

private lemma mem_ancestorSet (i : ℕ) (x : Fin n) : x ∈ ancestorSet i ↔ 2 * i + 3 ≤ x.val := by
  simp [ancestorSet, region_old]

private lemma mem_fullSet (i : ℕ) (x : Fin n) : x ∈ fullSet i ↔ 2 * i + 1 ≤ x.val := by
  simp [fullSet, region_outside]

private lemma mem_pairSet (i : ℕ) (c : Fin 3) (x : Fin n) :
    x ∈ pairSet i c ↔ RegionChannels.Included (region i x) c := by
  simp [pairSet]

private lemma root_outside (i : ℕ) (b : Fin n) (hb : b.val = 0) : region i b = 3 := by
  rw [region_outside, hb]
  omega

private lemma pairSet_excludes_root (i : ℕ) (c : Fin 3) (b : Fin n) (hb : b.val = 0) :
    b ∉ pairSet i c := by
  rw [mem_pairSet, root_outside i b hb]
  simp [RegionChannels.Included]

private lemma fullSet_excludes_root (i : ℕ) (b : Fin n) (hb : b.val = 0) : b ∉ fullSet i := by
  rw [mem_fullSet, hb]
  omega

private noncomputable def feature (i : ℕ) (x y : Fin n) (c : Fin 3) : ℝ :=
  if Separated (pairSet i c) x y then 1 else 0

private lemma feature_eq_signal (i : ℕ) (x y : Fin n) :
    feature i x y = RegionChannels.signal (region i x) (region i y) := by
  funext c
  simp [feature, RegionChannels.signal, Separated, pairSet]

private lemma feature_variance_lower (i : ℕ) (x y : Fin n) (q : ℝ)
    (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) (h : region i x ≠ region i y) :
    1 / 18 ≤ ThreeVariance.variance q (feature i x y) := by
  rw [feature_eq_signal]
  exact RegionChannels.variance_lower q hq hq₁ _ _ h

private lemma species_contribution_bound (i : ℕ) (x y : Fin n) :
    (if Separated (fullSet i) x y then (1 : ℕ) else 0) +
      (if Separated (pairSet i 0) x y then 1 else 0) ≤
        2 * (if region i x = region i y then 0 else 1) := by
  simpa [RegionChannels.fullSignal, RegionChannels.pairSignal, Separated, fullSet, pairSet] using
    RegionChannels.species_contribution_bound (region i x) (region i y)


end MultispeciesCoalescent.InternodeVariance.NumericGeometry

open MeasureTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance.OddBasePaths

private abbrev Path := Σ j₁ : Fin 2, Σ j₂ : Fin (j₁.val + 2),
  RankedHistory (j₁.val + 2) × RankedHistory (j₂.val + 2)

private noncomputable def firstBlocks (j : Fin 2) : List (Finset (Fin 5)) :=
  if j = 0 then [{4, 1}] else [{4}, {1}]

private noncomputable def firstClades (j : Fin 2) : Finset (Finset (Fin 5)) :=
  if j = 0 then {{4}, {1}, {4, 1}} else {{4}, {1}}

private noncomputable def secondBlocks (p : Path) : List (Finset (Fin 5)) :=
  mergeAlong (m := p.1.val + 2) (firstBlocks p.1 ++ [{2}]) p.2.2.1
    (p.1.val + 2 - (p.2.1.val + 1))

private noncomputable def secondClades (p : Path) : Finset (Finset (Fin 5)) :=
  firstClades p.1 ∪ {{2}} ∪
    cladesAlong (m := p.1.val + 2) (firstBlocks p.1 ++ [{2}]) p.2.2.1
      (p.1.val + 2 - (p.2.1.val + 1))

private noncomputable def core (p : Path) : Finset (Finset (Fin 5)) :=
  secondClades p ∪ {{3}} ∪ cladesAlong (m := p.2.1.val + 2)
    (secondBlocks p ++ [{3}]) p.2.2.2 (p.2.1.val + 1)

private noncomputable def exitingBlocks (p : Path) : List (Finset (Fin 5)) :=
  mergeAlong (m := p.2.1.val + 2) (secondBlocks p ++ [{3}]) p.2.2.2 (p.2.1.val + 1)

private noncomputable def tree (p : Path) : Finset (Finset (Fin 5)) :=
  insert Finset.univ (insert {0} (core p))

private noncomputable def weight (f : ℝ) (p : Path) : ℝ :=
  tavareProb 2 (p.1.val + 1) f * tavareProb (p.1.val + 2) (p.2.1.val + 1) f /
    ((Fintype.card (RankedHistory (p.1.val + 2)) : ℝ) *
      (Fintype.card (RankedHistory (p.2.1.val + 2)) : ℝ))

private noncomputable def expectation (f : ℝ) (F : Finset (Finset (Fin 5)) → ℝ) : ℝ :=
  ∑ p : Path, weight f p * F (tree p)

private lemma card_path : Fintype.card Path = 70 := by decide +kernel

private lemma exitingBlocks_full : ∀ p : Path, exitingBlocks p = [Finset.univ \ {0}] := by
  decide +kernel

private lemma core_excludes_root : ∀ p : Path, ∀ A ∈ core p, (0 : Fin 5) ∉ A := by
  decide +kernel

private lemma core_has_full : ∀ p : Path, (Finset.univ \ {0} : Finset (Fin 5)) ∈ core p := by
  decide +kernel

private lemma core_has_singletons : ∀ p : Path, ∀ x : Fin 5, x ≠ 0 → {x} ∈ core p := by
  decide +kernel

private lemma core_proper_count : ∀ p : Path,
    ((core p).filter fun A => 2 ≤ A.card ∧ A ≠ (Finset.univ \ {0} : Finset (Fin 5))).card = 2 := by
  decide +kernel

private lemma continuous_weight (p : Path) : Continuous (fun f => weight f p) := by
  unfold weight
  exact ((continuous_tavareProb 2 (p.1.val + 1)).mul
    (continuous_tavareProb (p.1.val + 2) (p.2.1.val + 1))).div_const _

private lemma weight_nonneg {f : ℝ} (hf : 0 ≤ f) (p : Path) : 0 ≤ weight f p := by
  unfold weight
  apply div_nonneg
  · apply mul_nonneg
    · exact tavareProb_nonneg (mem_Icc.mpr ⟨by omega, by have := p.1.isLt; omega⟩) hf
    · exact tavareProb_nonneg (mem_Icc.mpr ⟨by omega, by have := p.2.1.isLt; omega⟩) hf
  · positivity


end MultispeciesCoalescent.InternodeVariance.OddBasePaths

open MeasureTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance.OddBasePaths

private noncomputable def rootContinuation (F : Finset (Finset (Fin 5)) → ℝ)
    (m : ℕ) (bs : List (Finset (Fin 5))) (acc : Finset (Finset (Fin 5))) : ℝ :=
  ∫ h, F (acc ∪ {{0}} ∪ cladesAlong (bs ++ [{0}]) h (m + 1 - 1)) ∂randomJoining (m + 1)

private noncomputable def secondProgram (f : ℝ) (j : Fin 2)
    (F : Finset (Finset (Fin 5)) → ℝ) : ℝ :=
  branchStep f (j.val + 2) (firstBlocks j ++ [{2}]) (firstClades j ∪ {{2}})
    (fun m bs acc => completedPopulation (m + 1) (bs ++ [{3}]) (acc ∪ {{3}})
      (rootContinuation F))

private lemma raw_expectation (f : ℝ) (F : Finset (Finset (Fin 5)) → ℝ) :
    (Scheme.prefixOdd f 0).addRoot.expectation F =
      branchStep f 2 [{4}, {1}] ({{4}} ∪ {{1}})
        (fun ml bl al => branchStep f (ml + 1) (bl ++ [{2}]) (al ∪ {{2}})
          (fun mr br ar => completedPopulation (mr + 1) (br ++ [{3}]) (ar ∪ {{3}})
            (rootContinuation F))) := by
  rfl

private lemma expectation_first (f : ℝ) (F : Finset (Finset (Fin 5)) → ℝ) :
    (Scheme.prefixOdd f 0).addRoot.expectation F =
      ∑ j : Fin 2, tavareProb 2 (j.val + 1) f * secondProgram f j F := by
  rw [raw_expectation, branchStep_two, Fin.sum_univ_two]
  simp [secondProgram, firstBlocks, firstClades, tavareProb_two_one, tavareProb_two_two]

private lemma sum_Icc_one_fin (m : ℕ) (F : ℕ → ℝ) :
    (∑ j ∈ Icc 1 m, F j) = ∑ j : Fin m, F (j.val + 1) := by
  have hi : Icc 1 m = (range m).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro h
      exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hi, Finset.sum_map]
  simpa using (Fin.sum_univ_eq_sum_range (fun j => F (j + 1)) m).symm

private lemma integral_histories_card (m : ℕ) (F : RankedHistory m → ℝ) :
    (∫ h, F h ∂randomJoining m) =
      (∑ h : RankedHistory m, F h) / (Fintype.card (RankedHistory m) : ℝ) := by
  rw [integral_randomJoining, card_rankedHistory]
  push_cast
  rfl

private lemma root_absorb (C : Finset (Finset (Fin 5)))
    (hC : (Finset.univ \ {0} : Finset (Fin 5)) ∈ C)
    (F : Finset (Finset (Fin 5)) → ℝ) :
    rootContinuation F 1 [Finset.univ \ {0}] C =
      F (insert Finset.univ (insert {0} C)) := by
  unfold rootContinuation
  simp only [Nat.reduceAdd, Nat.reduceSub, List.cons_append, List.nil_append]
  rw [integral_completed_two (Finset.univ \ {0}) {0} (C ∪ {{0}}) (fun _ _ ac => F ac)]
  have hu : (Finset.univ \ {0} : Finset (Fin 5)) ∪ {0} = Finset.univ := by
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  rw [hu]
  have hset : (C ∪ {{0}}) ∪ {Finset.univ \ {0}, {0}, Finset.univ} =
      insert Finset.univ (insert {0} C) := by
    ext A
    by_cases hA : A = (Finset.univ \ {0} : Finset (Fin 5))
    · subst A
      simp [hC]
    · simp [hA, or_comm, or_assoc]
  exact congrArg F hset

private lemma root_path (p : Path) (F : Finset (Finset (Fin 5)) → ℝ) :
    rootContinuation F 1 (exitingBlocks p) (core p) = F (tree p) := by
  rw [exitingBlocks_full]
  exact root_absorb _ (core_has_full p) F

private lemma secondProgram_expanded (f : ℝ) (j : Fin 2)
    (F : Finset (Finset (Fin 5)) → ℝ) :
    secondProgram f j F = ∑ l : Fin (j.val + 2), tavareProb (j.val + 2) (l.val + 1) f *
      ∫ h₂, ∫ h₃, F (tree ⟨j, ⟨l, (h₂, h₃)⟩⟩) ∂randomJoining (l.val + 2)
        ∂randomJoining (j.val + 2) := by
  classical
  unfold secondProgram branchStep
  rw [sum_Icc_one_fin]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  unfold completedPopulation
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro h₂
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro h₃
  change rootContinuation F 1 (exitingBlocks ⟨j, ⟨l, (h₂, h₃)⟩⟩)
      (core ⟨j, ⟨l, (h₂, h₃)⟩⟩) = F (tree ⟨j, ⟨l, (h₂, h₃)⟩⟩)
  exact root_path _ F

private lemma expectation_eq_kernel (f : ℝ) (F : Finset (Finset (Fin 5)) → ℝ) :
    (Scheme.prefixOdd f 0).addRoot.expectation F = expectation f F := by
  classical
  rw [expectation_first]
  simp_rw [secondProgram_expanded, integral_histories_card]
  unfold expectation weight
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  simp only [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h₂ _
  apply Finset.sum_congr rfl
  intro h₃ _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma sum_weight (f : ℝ) : (∑ p : Path, weight f p) = 1 := by
  have h := expectation_eq_kernel f (fun _ => 1)
  rw [Scheme.expectation_const] at h
  simpa only [expectation, mul_one] using h.symm


end MultispeciesCoalescent.InternodeVariance.OddBasePaths

open MeasureTheory Finset Filter Topology
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open WantedExt.Biology.InternodeDistanceVarianceWanted
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance.OddBasePaths

private noncomputable def weightedVariance (f : ℝ) (X : Path → ℝ) : ℝ :=
  ∑ p : Path, weight f p * (X p - ∑ q : Path, weight f q * X q) ^ 2

private lemma variance_original (f : ℝ) (x y : Fin 5) :
    weightedVariance f (fun p => (internodeDistance (tree p) x y : ℝ)) =
      (Scheme.prefixOdd f 0).addRoot.variance 1 x y := by
  rw [Scheme.variance_one_eq_expectation,
    expectation_eq_kernel f (fun G => (internodeDistance G x y : ℝ)), expectation_eq_kernel]
  rfl

private lemma continuous_weightedVariance (X : Path → ℝ) :
    Continuous (fun f => weightedVariance f X) := by
  have hm : Continuous (fun f => ∑ q : Path, weight f q * X q) :=
    continuous_finsetSum univ (fun q _ => (continuous_weight q).mul_const (X q))
  unfold weightedVariance
  exact continuous_finsetSum univ (fun p _ => (continuous_weight p).mul
    ((continuous_const.sub hm).pow 2))

private lemma weightedVariance_zero_lower (x y : Fin 5) (hxy : x ≠ y) :
    (1 : ℝ) / 9 ≤ weightedVariance 0 (fun p => (internodeDistance (tree p) x y : ℝ)) := by
  rw [variance_original]
  exact FourKernel.odd_zero_variance_lower x y hxy

private lemma finite_continuous_neighbourhood {ι : Type*} [Finite ι]
    (V : ℝ → ι → ℝ) (c : ℝ) (hV : ∀ i, Continuous (fun f => V f i))
    (h₀ : ∀ i, c < V 0 i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : ℝ, 0 ≤ f → f ≤ δ → ∀ i, c < V f i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have heach : ∀ i, ∀ᶠ f in 𝓝 (0 : ℝ), c < V f i :=
    fun i => (hV i).continuousAt.eventually (lt_mem_nhds (h₀ i))
  have hs : ∀ s : Finset ι, ∀ᶠ f in 𝓝 (0 : ℝ), ∀ i ∈ s, c < V f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall (by simp)
    | @insert i s hi ih =>
      filter_upwards [heach i, ih] with f hcurrent hrest
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hcurrent
      · exact hrest j hj
  have hall : ∀ᶠ f in 𝓝 (0 : ℝ), ∀ i : ι, c < V f i :=
    (hs univ).mono (fun _ h i => h i (Finset.mem_univ i))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨ε / 2, by linarith, ?_⟩
  intro f hf hsmall i
  have hball : f ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [sub_zero, abs_of_nonneg hf]
    linarith
  exact (hsub hball) i

set_option maxRecDepth 2048 in
private lemma exists_small_length_variance :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : ℝ, 0 < f → f ≤ δ →
      ∀ x y : Fin 5, x ≠ y → (1 : ℝ) / 18 ≤
        weightedVariance f (fun p => (internodeDistance (tree p) x y : ℝ)) := by
  classical
  let I := {p : Fin 5 × Fin 5 // p.1 ≠ p.2}
  let V : ℝ → I → ℝ := fun f p => weightedVariance f
    (fun q => (internodeDistance (tree q) p.1.1 p.1.2 : ℝ))
  have hV : ∀ i, Continuous (fun f => V f i) :=
    fun i => continuous_weightedVariance _
  have h₀ : ∀ i, (1 : ℝ) / 18 < V 0 i := by
    intro i
    have hz := weightedVariance_zero_lower i.1.1 i.1.2 i.2
    change (1 : ℝ) / 18 < weightedVariance 0
      (fun q => (internodeDistance (tree q) i.1.1 i.1.2 : ℝ))
    exact (by norm_num : (1 : ℝ) / 18 < 1 / 9).trans_le hz
  obtain ⟨δ, hδ, h⟩ := finite_continuous_neighbourhood V (1 / 18) hV h₀
  exact ⟨δ, hδ, fun f hf hsmall x y hxy => (h f hf.le hsmall ⟨(x, y), hxy⟩).le⟩


end MultispeciesCoalescent.InternodeVariance.OddBasePaths

open MeasureTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

namespace MultispeciesCoalescent.InternodeVariance

variable {n N : ℕ}

private noncomputable def cladeMap (φ : Fin n → Fin N) (A : Finset (Fin n)) : Finset (Fin N) :=
  A.image φ

private lemma map_eraseIdx {α β : Type*} (φ : α → β) (xs : List α) (i : ℕ) :
    (xs.eraseIdx i).map φ = (xs.map φ).eraseIdx i := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih => cases i <;> simp_all

private lemma map_mergeBlocks (φ : Fin n → Fin N) (bs : List (Finset (Fin n))) (a b : ℕ) :
    (mergeBlocks bs a b).map (cladeMap φ) = mergeBlocks (bs.map (cladeMap φ)) a b := by
  classical
  have hget : ∀ i, (bs.map (cladeMap φ)).getD i ∅ = cladeMap φ (bs.getD i ∅) := by
    intro i
    simpa only [cladeMap, Finset.image_empty] using
      (List.getD_map bs ∅ (n := i) (cladeMap φ))
  unfold mergeBlocks
  rw [map_eraseIdx, List.map_set]
  rw [hget a, hget b]
  simp only [cladeMap, Finset.image_union]

private lemma map_mergeAlong (φ : Fin n → Fin N) {m : ℕ} (bs : List (Finset (Fin n)))
    (h : RankedHistory m) (t : ℕ) :
    (mergeAlong bs h t).map (cladeMap φ) = mergeAlong (bs.map (cladeMap φ)) h t := by
  classical
  unfold mergeAlong
  generalize ((List.finRange (m - 1)).take t) = L
  induction L generalizing bs with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldl_cons]
    rw [ih, map_mergeBlocks]

private lemma map_cladesAlong (φ : Fin n → Fin N) {m : ℕ} (bs : List (Finset (Fin n)))
    (h : RankedHistory m) (t : ℕ) :
    (cladesAlong bs h t).image (cladeMap φ) = cladesAlong (bs.map (cladeMap φ)) h t := by
  classical
  unfold cladesAlong
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro u _
  rw [← map_mergeAlong φ bs h u]
  ext A
  simp

private lemma branchStep_map (φ : Fin n → Fin N) (t : ℝ) (m : ℕ)
    (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin N)) → Finset (Finset (Fin N)) → ℝ) :
    branchStep t m (bs.map (cladeMap φ)) (acc.image (cladeMap φ)) k =
      branchStep t m bs acc (fun j bs ac => k j (bs.map (cladeMap φ))
        (ac.image (cladeMap φ))) := by
  classical
  simp only [branchStep, ← map_mergeAlong, ← map_cladesAlong, Finset.image_union]

private lemma branchReset_map (φ : Fin n → Fin N) (m : ℕ)
    (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin N)) → Finset (Finset (Fin N)) → ℝ) :
    branchReset m (bs.map (cladeMap φ)) (acc.image (cladeMap φ)) k =
      branchReset m bs acc (fun j bs ac => k j (bs.map (cladeMap φ))
        (ac.image (cladeMap φ))) := by
  classical
  simp only [branchReset, ← map_mergeAlong, ← map_cladesAlong, Finset.image_union]

namespace Scheme

private lemma limitingBranch_map (φ : Fin n → Fin N) (t : Option ℝ) (m : ℕ)
    (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin N)) → Finset (Finset (Fin N)) → ℝ) :
    limitingBranch t m (bs.map (cladeMap φ)) (acc.image (cladeMap φ)) k =
      limitingBranch t m bs acc (fun j bs ac => k j (bs.map (cladeMap φ))
        (ac.image (cladeMap φ))) := by
  cases t with
  | none => exact branchReset_map φ m bs acc k
  | some f => exact branchStep_map φ f m bs acc k

private lemma exit_map (φ : Fin n → Fin N) (S : Scheme n)
    (k : ℕ → List (Finset (Fin N)) → Finset (Finset (Fin N)) → ℝ) :
    (S.map φ).exit k = S.exit (fun m bs acc => k m (bs.map (cladeMap φ))
      (acc.image (cladeMap φ))) := by
  classical
  induction S generalizing k with
  | leaf i => simp [map, exit, cladeMap]
  | node l r t ihl ihr =>
    simp only [map, exit, ihl, ihr, ← List.map_append, ← Finset.image_union,
      limitingBranch_map]

end Scheme


end MultispeciesCoalescent.InternodeVariance

open MeasureTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance.OddBasePaths

private noncomputable def exitSecondProgram (f : ℝ) (j : Fin 2)
    (k : ℕ → List (Finset (Fin 5)) → Finset (Finset (Fin 5)) → ℝ) : ℝ :=
  branchStep f (j.val + 2) (firstBlocks j ++ [{2}]) (firstClades j ∪ {{2}})
    (fun m bs acc => completedPopulation (m + 1) (bs ++ [{3}]) (acc ∪ {{3}}) k)

private lemma exit_first (f : ℝ)
    (k : ℕ → List (Finset (Fin 5)) → Finset (Finset (Fin 5)) → ℝ) :
    ((Scheme.prefixOdd f 0).map Fin.succ).exit k =
      ∑ j : Fin 2, tavareProb 2 (j.val + 1) f * exitSecondProgram f j k := by
  change branchStep f 2 [{4}, {1}] ({{4}} ∪ {{1}})
    (fun ml bl al => branchStep f (ml + 1) (bl ++ [{2}]) (al ∪ {{2}})
      (fun mr br ar => completedPopulation (mr + 1) (br ++ [{3}]) (ar ∪ {{3}}) k)) = _
  rw [branchStep_two, Fin.sum_univ_two]
  simp [exitSecondProgram, firstBlocks, firstClades, tavareProb_two_one, tavareProb_two_two]

private lemma exit_second (f : ℝ) (j : Fin 2)
    (k : ℕ → List (Finset (Fin 5)) → Finset (Finset (Fin 5)) → ℝ) :
    exitSecondProgram f j k = ∑ l : Fin (j.val + 2), tavareProb (j.val + 2) (l.val + 1) f *
      ∫ h₂, ∫ h₃, k 1 [Finset.univ \ {0}] (core ⟨j, ⟨l, (h₂, h₃)⟩⟩)
        ∂randomJoining (l.val + 2) ∂randomJoining (j.val + 2) := by
  classical
  unfold exitSecondProgram branchStep
  rw [sum_Icc_one_fin]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  unfold completedPopulation
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro h₂
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro h₃
  change k 1 (exitingBlocks ⟨j, ⟨l, (h₂, h₃)⟩⟩) (core ⟨j, ⟨l, (h₂, h₃)⟩⟩) = _
  rw [exitingBlocks_full]

private lemma exit_eq_paths (f : ℝ)
    (k : ℕ → List (Finset (Fin 5)) → Finset (Finset (Fin 5)) → ℝ) :
    ((Scheme.prefixOdd f 0).map Fin.succ).exit k =
      ∑ p : Path, weight f p * k 1 [Finset.univ \ {0}] (core p) := by
  classical
  rw [exit_first]
  simp_rw [exit_second, integral_histories_card]
  unfold weight
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  simp only [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h₂ _
  apply Finset.sum_congr rfl
  intro h₃ _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma exit_relabelled {n : ℕ} (φ : Fin 5 → Fin n) (f : ℝ)
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    (((Scheme.prefixOdd f 0).map Fin.succ).map φ).exit k =
      ∑ p : Path, weight f p * k 1 [(Finset.univ \ {0}).image φ]
        ((core p).image (cladeMap φ)) := by
  rw [Scheme.exit_map, exit_eq_paths]
  simp only [List.map_cons, List.map_nil, cladeMap]


end MultispeciesCoalescent.InternodeVariance.OddBasePaths

open MeasureTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

private noncomputable def pairChoice (c : Fin 3) : Finset (Fin 3) :=
  if c = 0 then {0, 1} else if c = 1 then {0, 2} else {1, 2}

private lemma short_completed_choices {n : ℕ} (f : ℝ) (A B C : Finset (Fin n))
    (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    branchStep f 2 [A, B] acc
      (fun j bs ac => completedPopulation (j + 1) (bs ++ [C]) (ac ∪ {C}) k) =
      ∑ c : Fin 3, ThreeVariance.weight (Real.exp (-f)) c *
        k 1 [A ∪ B ∪ C] (acc ∪ tripleClades A B C (pairChoice c)) := by
  rw [short_then_completed_three, Fin.sum_univ_three]
  simp only [ThreeVariance.weight, pairChoice, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_true, ite_false]
  ring

private lemma triple_absorb_singleton {n : ℕ} (A B C : Finset (Fin n))
    (acc : Finset (Finset (Fin n))) (p : Finset (Fin 3)) :
    (acc ∪ {B}) ∪ tripleClades A B C p = acc ∪ tripleClades A B C p := by
  classical
  have hb : B ∈ tripleClades A B C p := by unfold tripleClades; split_ifs <;> simp
  rw [Finset.union_assoc, Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hb)]

namespace Scheme

variable {n : ℕ}

private def graft (S : Scheme n) (x y : Fin n) (f : ℝ) : Scheme n :=
  .node (.node S (.leaf x) (.some f)) (.leaf y) .none

private lemma graft_exit_raw (S : Scheme n) (x y : Fin n) (f : ℝ)
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    (S.graft x y f).exit k =
      S.exit (fun ml bl al => branchStep f (ml + 1) (bl ++ [{x}]) (al ∪ {{x}})
        (fun mr br ar => completedPopulation (mr + 1) (br ++ [{y}]) (ar ∪ {{y}}) k)) := by
  rfl

private lemma graft_exit {Ω : Type*} [Fintype Ω] (S : Scheme n)
    (A : Finset (Fin n)) (w : Ω → ℝ) (C : Ω → Finset (Finset (Fin n)))
    (hS : ∀ k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ,
      S.exit k = ∑ ω, w ω * k 1 [A] (C ω))
    (x y : Fin n) (f : ℝ)
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    (S.graft x y f).exit k =
      ∑ ω : Ω, ∑ c : Fin 3, w ω * ThreeVariance.weight (Real.exp (-f)) c *
        k 1 [A ∪ {x} ∪ {y}] (C ω ∪ tripleClades A {x} {y} (pairChoice c)) := by
  classical
  rw [graft_exit_raw, hS]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [Nat.reduceAdd, List.cons_append, List.nil_append]
  rw [short_completed_choices, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [triple_absorb_singleton]
  ring

end Scheme


end MultispeciesCoalescent.InternodeVariance

open MeasureTheory Finset
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

private lemma map_univ_two (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).image (fun i => i.succ.succ)) ∪ {0} ∪ {1} =
      (Finset.univ : Finset (Fin (n + 2))) := by
  classical
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton, iff_true]
  by_cases hx : x.val < 2
  · have hv : x.val = 0 ∨ x.val = 1 := by omega
    rcases hv with hv | hv
    · exact Or.inl (Or.inr (Fin.ext (by simpa using hv)))
    · exact Or.inr (Fin.ext (by simpa using hv))
  · refine Or.inl (Or.inl ⟨⟨x.val - 2, by have := x.isLt; omega⟩, ?_⟩)
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

private noncomputable def vectorWeight (q : ℝ) {k : ℕ} (v : Fin k → Fin 3) : ℝ :=
  ∏ i, ThreeVariance.weight q (v i)

private noncomputable def evenCore : (k : ℕ) → (Fin (k + 1) → Fin 3) →
    Finset (Finset (Fin (2 * k + 3)))
  | 0, v => tripleClades {2} {0} {1} (pairChoice (v 0))
  | k + 1, v => (evenCore k (Fin.tail v)).image (cladeMap (fun i => i.succ.succ)) ∪
      tripleClades ((Finset.univ : Finset (Fin (2 * k + 3))).image (fun i => i.succ.succ))
        {0} {1} (pairChoice (v 0))

private lemma even_exit_base (f : ℝ)
    (k : ℕ → List (Finset (Fin 3)) → Finset (Finset (Fin 3)) → ℝ) :
    (Scheme.prefixEven f 0).exit k = ∑ c : Fin 3, ThreeVariance.weight (Real.exp (-f)) c *
      k 1 [Finset.univ] (tripleClades {2} {0} {1} (pairChoice c)) := by
  classical
  have hs : ∀ K, (Scheme.leaf (2 : Fin 3)).exit K =
      ∑ _ : Unit, (1 : ℝ) * K 1 [{2}] {{2}} := by
    intro K
    simp [Scheme.exit]
  have h := Scheme.graft_exit (Scheme.leaf (2 : Fin 3)) {2} (fun _ : Unit => (1 : ℝ))
    (fun _ : Unit => ({{2}} : Finset (Finset (Fin 3)))) hs 0 1 f k
  have hu : ({2} : Finset (Fin 3)) ∪ {0} ∪ {1} = Finset.univ := by decide +kernel
  have hc : ∀ c : Fin 3, {{2}} ∪ tripleClades ({2} : Finset (Fin 3)) {0} {1} (pairChoice c) =
      tripleClades {2} {0} {1} (pairChoice c) := by
    intro c
    apply Finset.union_eq_right.mpr
    rw [Finset.singleton_subset_iff]
    unfold tripleClades
    split_ifs <;> simp
  rw [hu] at h
  simpa [Scheme.prefixEven, Scheme.graft, hc] using h

private lemma even_exit (f : ℝ) (k : ℕ)
    (K : ℕ → List (Finset (Fin (2 * k + 3))) → Finset (Finset (Fin (2 * k + 3))) → ℝ) :
    (Scheme.prefixEven f k).exit K = ∑ v : Fin (k + 1) → Fin 3,
      vectorWeight (Real.exp (-f)) v * K 1 [Finset.univ] (evenCore k v) := by
  classical
  induction k with
  | zero =>
    rw [even_exit_base]
    have h := (Equiv.funUnique (Fin 1) (Fin 3)).sum_comp
      (fun c => ThreeVariance.weight (Real.exp (-f)) c *
        K 1 [Finset.univ] (tripleClades {2} {0} {1} (pairChoice c)))
    have hw : ∀ v : Fin 1 → Fin 3, vectorWeight (Real.exp (-f)) v =
        ThreeVariance.weight (Real.exp (-f)) (v 0) := by
      intro v
      exact Fin.prod_univ_one (fun i => ThreeVariance.weight (Real.exp (-f)) (v i))
    simp only [hw, evenCore]
    simpa using h.symm
  | succ k ih =>
    let φ : Fin (2 * k + 3) → Fin (2 * (k + 1) + 3) := fun i => i.succ.succ
    have hm : ∀ L, ((Scheme.prefixEven f k).map φ).exit L =
        ∑ v : Fin (k + 1) → Fin 3, vectorWeight (Real.exp (-f)) v *
          L 1 [(Finset.univ : Finset (Fin (2 * k + 3))).image φ]
            ((evenCore k v).image (cladeMap φ)) := by
      intro L
      rw [Scheme.exit_map, ih]
      simp only [List.map_cons, List.map_nil, cladeMap]
    have hg := Scheme.graft_exit ((Scheme.prefixEven f k).map φ)
      ((Finset.univ : Finset (Fin (2 * k + 3))).image φ)
      (vectorWeight (Real.exp (-f))) (fun v => (evenCore k v).image (cladeMap φ)) hm 0 1 f K
    change (((Scheme.prefixEven f k).map φ).graft 0 1 f).exit K = _
    rw [hg, show ((Finset.univ : Finset (Fin (2 * k + 3))).image φ) ∪ {0} ∪ {1} =
      Finset.univ from map_univ_two (2 * k + 3), Finset.sum_comm]
    have he := (Fin.consEquiv (fun _ : Fin (k + 2) => Fin 3)).sum_comp
      (fun v => vectorWeight (Real.exp (-f)) v * K 1 [Finset.univ] (evenCore (k + 1) v))
    rw [Fintype.sum_prod_type] at he
    calc
      _ = ∑ c : Fin 3, ∑ v : Fin (k + 1) → Fin 3,
          vectorWeight (Real.exp (-f)) (Fin.cons c v) *
            K 1 [Finset.univ] (evenCore (k + 1) (Fin.cons c v)) := by
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro v _
        have hw : vectorWeight (Real.exp (-f)) (Fin.cons c v) =
            ThreeVariance.weight (Real.exp (-f)) c * vectorWeight (Real.exp (-f)) v := by
          unfold vectorWeight
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hw]
        simp only [evenCore, Fin.tail_cons, Fin.cons_zero]
        dsimp only [φ]
        rw [mul_comm (vectorWeight (Real.exp (-f)) v)
          (ThreeVariance.weight (Real.exp (-f)) c)]
        rfl
      _ = _ := by simpa only [Fin.consEquiv_apply] using he


end MultispeciesCoalescent.InternodeVariance

open MeasureTheory Finset
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

private noncomputable def lowerBase (x : Fin 5) : Fin 4 := ⟨x.val - 1, by have := x.isLt; omega⟩

private lemma lowerBase_succ : lowerBase ∘ (Fin.succ : Fin 4 → Fin 5) = id := by
  funext x
  apply Fin.ext
  simp [lowerBase]

namespace Scheme

private lemma map_comp {n N M : ℕ} (S : Scheme n) (φ : Fin n → Fin N) (ψ : Fin N → Fin M) :
    (S.map φ).map ψ = S.map (ψ ∘ φ) := by
  induction S with
  | leaf i => rfl
  | node l r t ihl ihr => simp only [map, ihl, ihr]

private lemma map_id {n : ℕ} (S : Scheme n) : S.map id = S := by
  induction S with
  | leaf i => rfl
  | node l r t ihl ihr => simp only [map, ihl, ihr]

end Scheme

private noncomputable def oddCore : (k : ℕ) → (Fin k → Fin 3) → OddBasePaths.Path →
    Finset (Finset (Fin (2 * k + 4)))
  | 0, _, p => (OddBasePaths.core p).image (cladeMap lowerBase)
  | k + 1, v, p => (oddCore k (Fin.tail v) p).image (cladeMap (fun i => i.succ.succ)) ∪
      tripleClades ((Finset.univ : Finset (Fin (2 * k + 4))).image (fun i => i.succ.succ))
        {0} {1} (pairChoice (v 0))

private lemma odd_exit_base (f : ℝ)
    (K : ℕ → List (Finset (Fin 4)) → Finset (Finset (Fin 4)) → ℝ) :
    (Scheme.prefixOdd f 0).exit K =
      ∑ p : OddBasePaths.Path, OddBasePaths.weight f p * K 1 [Finset.univ]
        ((OddBasePaths.core p).image (cladeMap lowerBase)) := by
  have h := OddBasePaths.exit_relabelled lowerBase f K
  have hu : ((Finset.univ : Finset (Fin 5)) \ {0}).image lowerBase = Finset.univ := by
    decide +kernel
  rw [Scheme.map_comp, lowerBase_succ, Scheme.map_id, hu] at h
  exact h

private lemma sum_three_comm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, F a b c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private lemma odd_exit (f : ℝ) (k : ℕ)
    (K : ℕ → List (Finset (Fin (2 * k + 4))) → Finset (Finset (Fin (2 * k + 4))) → ℝ) :
    (Scheme.prefixOdd f k).exit K = ∑ v : Fin k → Fin 3, ∑ p : OddBasePaths.Path,
      vectorWeight (Real.exp (-f)) v * OddBasePaths.weight f p *
        K 1 [Finset.univ] (oddCore k v p) := by
  classical
  induction k with
  | zero =>
    rw [odd_exit_base]
    simp [vectorWeight, oddCore]
  | succ k ih =>
    let φ : Fin (2 * k + 4) → Fin (2 * (k + 1) + 4) := fun i => i.succ.succ
    have hm : ∀ L, ((Scheme.prefixOdd f k).map φ).exit L =
        ∑ ω : (Fin k → Fin 3) × OddBasePaths.Path,
          (vectorWeight (Real.exp (-f)) ω.1 * OddBasePaths.weight f ω.2) *
            L 1 [(Finset.univ : Finset (Fin (2 * k + 4))).image φ]
              ((oddCore k ω.1 ω.2).image (cladeMap φ)) := by
      intro L
      rw [Scheme.exit_map, ih, Fintype.sum_prod_type]
      simp only [List.map_cons, List.map_nil, cladeMap]
    have hg := Scheme.graft_exit ((Scheme.prefixOdd f k).map φ)
      ((Finset.univ : Finset (Fin (2 * k + 4))).image φ)
      (fun ω : (Fin k → Fin 3) × OddBasePaths.Path =>
        vectorWeight (Real.exp (-f)) ω.1 * OddBasePaths.weight f ω.2)
      (fun ω => (oddCore k ω.1 ω.2).image (cladeMap φ)) hm 0 1 f K
    change (((Scheme.prefixOdd f k).map φ).graft 0 1 f).exit K = _
    rw [hg, show ((Finset.univ : Finset (Fin (2 * k + 4))).image φ) ∪ {0} ∪ {1} =
      Finset.univ from map_univ_two (2 * k + 4), Fintype.sum_prod_type, sum_three_comm]
    have he := (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 3)).sum_comp
      (fun v => ∑ p : OddBasePaths.Path, vectorWeight (Real.exp (-f)) v *
        OddBasePaths.weight f p * K 1 [Finset.univ] (oddCore (k + 1) v p))
    rw [Fintype.sum_prod_type] at he
    calc
      _ = ∑ c : Fin 3, ∑ v : Fin k → Fin 3, ∑ p : OddBasePaths.Path,
          vectorWeight (Real.exp (-f)) (Fin.cons c v) * OddBasePaths.weight f p *
            K 1 [Finset.univ] (oddCore (k + 1) (Fin.cons c v) p) := by
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro p _
        have hw : vectorWeight (Real.exp (-f)) (Fin.cons c v) =
            ThreeVariance.weight (Real.exp (-f)) c * vectorWeight (Real.exp (-f)) v := by
          unfold vectorWeight
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hw]
        simp only [oddCore, Fin.tail_cons, Fin.cons_zero]
        dsimp only [φ]
        have hc : (vectorWeight (Real.exp (-f)) v * OddBasePaths.weight f p) *
            ThreeVariance.weight (Real.exp (-f)) c =
              (ThreeVariance.weight (Real.exp (-f)) c * vectorWeight (Real.exp (-f)) v) *
                OddBasePaths.weight f p := by ring
        rw [hc]
        rfl
      _ = _ := by simpa only [Fin.consEquiv_apply] using he


end MultispeciesCoalescent.InternodeVariance

open WantedExt.Biology.InternodeDistanceVarianceWanted
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance.RootedClades

variable {n : ℕ}

private abbrev Present (A : Finset (Fin n)) (x : Option (Fin n)) : Prop :=
  x.elim False (fun i => i ∈ A)

private instance present_decidable (A : Finset (Fin n)) (x : Option (Fin n)) :
    Decidable (Present A x) := by
  cases x with
  | none => change Decidable False; infer_instance
  | some i => change Decidable (i ∈ A); infer_instance

private abbrev Separates (A : Finset (Fin n)) (x y : Option (Fin n)) : Prop :=
  (Present A x ∧ ¬ Present A y) ∨ (Present A y ∧ ¬ Present A x)

private noncomputable def distance (C : Finset (Finset (Fin n))) (x y : Option (Fin n)) : ℕ := by
  classical
  exact (C.filter fun A => Separates A x y).card

private noncomputable def endpoint (x : Fin (n + 1)) : Option (Fin n) :=
  if hx : x = 0 then none else some (x.pred hx)

private lemma present_shift (A : Finset (Fin n)) (x : Fin (n + 1)) :
    x ∈ A.image Fin.succ ↔ Present A (endpoint x) := by
  classical
  by_cases hx : x = 0
  · subst x
    simp [endpoint, Present]
  · have hp := Fin.succ_pred x hx
    simp only [endpoint, dite_eq_right hx, Present, Option.elim_some, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, hax⟩
      have he : a = x.pred hx := (Fin.succ_injective n) (hax.trans hp.symm)
      simpa only [← he] using ha
    · intro ha
      exact ⟨x.pred hx, ha, hp⟩

private lemma shift_injective : Function.Injective (cladeMap (Fin.succ : Fin n → Fin (n + 1))) := by
  classical
  intro A B h
  ext x
  have hmem := congrArg (fun C => x.succ ∈ C) h
  simpa [cladeMap] using hmem

private lemma distance_as_original (hn : 1 ≤ n) (C : Finset (Finset (Fin n)))
    (hU : Finset.univ ∈ C) (x y : Fin (n + 1)) :
    internodeDistance (insert Finset.univ (insert {0} (C.image (cladeMap Fin.succ)))) x y =
      distance C (endpoint x) (endpoint y) := by
  classical
  have hroot : ∀ A ∈ C.image (cladeMap Fin.succ), (0 : Fin (n + 1)) ∉ A := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨B, _, rfl⟩
    simp [cladeMap]
  have hfull : (Finset.univ \ {0} : Finset (Fin (n + 1))) ∈ C.image (cladeMap Fin.succ) := by
    have he : cladeMap Fin.succ (Finset.univ : Finset (Fin n)) = Finset.univ \ {0} := by
      ext i
      change i ∈ (Finset.univ : Finset (Fin n)).image Fin.succ ↔ i ∈ Finset.univ \ {0}
      rw [present_shift]
      unfold endpoint
      split_ifs with hi
      · simp [Present, hi]
      · simp [Present, hi]
    exact Finset.mem_image.mpr ⟨Finset.univ, hU, he⟩
  rw [internodeDistance_core (by omega) 0 _ hroot hfull]
  unfold distance
  rw [Finset.filter_image]
  have hf : (C.filter fun A => Separated (cladeMap Fin.succ A) x y) =
      C.filter (fun A => Separates A (endpoint x) (endpoint y)) := by
    apply Finset.filter_congr
    intro A _
    simp only [Separated, Separates, cladeMap, present_shift]
  rw [hf]
  exact Finset.card_image_of_injective _ shift_injective

private lemma distance_self (C : Finset (Finset (Fin n))) (x : Option (Fin n)) :
    distance C x x = 0 := by
  classical
  unfold distance
  simp [Separates]


end MultispeciesCoalescent.InternodeVariance.RootedClades

open Finset

namespace MultispeciesCoalescent.InternodeVariance.RootedClades

variable {n : ℕ}

private abbrev doubleSucc (i : Fin n) : Fin (n + 2) := i.succ.succ

private noncomputable def oldFull (n : ℕ) : Finset (Fin (n + 2)) :=
  (Finset.univ : Finset (Fin n)).image doubleSucc

private noncomputable def newPair (n : ℕ) (c : Fin 3) : Finset (Fin (n + 2)) :=
  if c = 0 then oldFull n ∪ {0} else if c = 1 then oldFull n ∪ {1} else {0, 1}

private lemma doubleSucc_ne_zero (i : Fin n) : doubleSucc i ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [doubleSucc, Fin.val_succ, Fin.val_zero] at hv
  omega

private lemma doubleSucc_ne_one (i : Fin n) : doubleSucc i ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  have hmod : 1 % (n + 2) = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [doubleSucc, Fin.val_succ, Fin.val_one] at hv
  omega

private lemma zero_ne_one : (0 : Fin (n + 2)) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  have hmod : 1 % (n + 2) = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [Fin.val_zero, Fin.val_one] at hv
  omega

private lemma doubleSucc_injective : Function.Injective (doubleSucc : Fin n → Fin (n + 2)) :=
  fun _ _ h => Fin.succ_injective n (Fin.succ_injective (n + 1) h)

private lemma zero_not_image (A : Finset (Fin n)) : (0 : Fin (n + 2)) ∉ A.image doubleSucc := by
  classical
  simp only [Finset.mem_image, not_exists, not_and]
  exact fun i _ => doubleSucc_ne_zero i

private lemma one_not_image (A : Finset (Fin n)) : (1 : Fin (n + 2)) ∉ A.image doubleSucc := by
  classical
  simp only [Finset.mem_image, not_exists, not_and]
  exact fun i _ => doubleSucc_ne_one i

private lemma oldFull_mem (i : Fin n) : doubleSucc i ∈ oldFull n :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private lemma newPair_zero (c : Fin 3) : (0 : Fin (n + 2)) ∈ newPair n c ↔ c ≠ 1 := by
  classical
  by_cases h0 : c = 0
  · subst c
    simp [newPair]
  · by_cases h1 : c = 1
    · subst c
      simp [newPair, h0,
        show (0 : Fin (n + 2)) ∉ oldFull n from zero_not_image Finset.univ]
    · simp [newPair, h0, h1]

private lemma newPair_one (c : Fin 3) : (1 : Fin (n + 2)) ∈ newPair n c ↔ c ≠ 0 := by
  classical
  by_cases hc : c = 0
  · simp [newPair, hc, show (1 : Fin (n + 2)) ∉ oldFull n from one_not_image Finset.univ,
      Ne.symm zero_ne_one]
  · by_cases h1 : c = 1
    · subst c
      simp [newPair, hc]
    · simp [newPair, hc, h1]

private lemma newPair_old (c : Fin 3) (i : Fin n) : doubleSucc i ∈ newPair n c ↔ c ≠ 2 := by
  classical
  fin_cases c <;> norm_num [newPair, oldFull_mem, doubleSucc_ne_zero, doubleSucc_ne_one]

private lemma newPair_ne_zero (hn : 1 ≤ n) (c : Fin 3) : newPair n c ≠ {0} := by
  classical
  intro h
  by_cases hc : c = 0
  · subst c
    let i : Fin n := ⟨0, by omega⟩
    have hm := (newPair_old 0 i).mpr (by decide)
    rw [h, Finset.mem_singleton] at hm
    exact doubleSucc_ne_zero i hm
  · have hm := (newPair_one (n := n) c).mpr hc
    rw [h, Finset.mem_singleton] at hm
    exact zero_ne_one hm.symm

private lemma newPair_ne_one (hn : 1 ≤ n) (c : Fin 3) : newPair n c ≠ {1} := by
  classical
  intro h
  by_cases hc : c = 1
  · subst c
    let i : Fin n := ⟨0, by omega⟩
    have hm := (newPair_old 1 i).mpr (by decide)
    rw [h, Finset.mem_singleton] at hm
    exact doubleSucc_ne_one i hm
  · have hm := (newPair_zero (n := n) c).mpr hc
    rw [h, Finset.mem_singleton] at hm
    exact zero_ne_one hm

private lemma newPair_ne_univ (hn : 1 ≤ n) (c : Fin 3) : newPair n c ≠ Finset.univ := by
  classical
  intro h
  have hzero : c ≠ 1 := (newPair_zero c).mp (by rw [h]; exact Finset.mem_univ _)
  have hone : c ≠ 0 := (newPair_one c).mp (by rw [h]; exact Finset.mem_univ _)
  let i : Fin n := ⟨0, by omega⟩
  have hold : c ≠ 2 := (newPair_old c i).mp (by rw [h]; exact Finset.mem_univ _)
  fin_cases c <;> simp_all

private lemma triple_new_clades (c : Fin 3) :
    tripleClades (oldFull n) ({0} : Finset (Fin (n + 2))) {1} (pairChoice c) =
      {oldFull n, {0}, {1}, newPair n c, Finset.univ} := by
  classical
  have hu : oldFull n ∪ {0} ∪ {1} = Finset.univ := map_univ_two n
  by_cases h0 : c = 0
  · subst c
    simp only [pairChoice, newPair, tripleClades, ite_true, hu]
  · by_cases h1 : c = 1
    · subst c
      simp only [pairChoice, newPair, tripleClades, h0, ite_false, ite_true,
        show ({0, 2} : Finset (Fin 3)) ≠ {0, 1} by decide, hu]
    · simp only [pairChoice, newPair, tripleClades, h0, h1, ite_false,
        show ({1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
        show ({1, 2} : Finset (Fin 3)) ≠ {0, 2} by decide, hu]
      simp only [Finset.singleton_union]

private noncomputable def extendCore (C : Finset (Finset (Fin n))) (c : Fin 3) :
    Finset (Finset (Fin (n + 2))) :=
  C.image (cladeMap doubleSucc) ∪ tripleClades (oldFull n) {0} {1} (pairChoice c)

private lemma extendCore_insert (C : Finset (Finset (Fin n))) (hC : Finset.univ ∈ C) (c : Fin 3) :
    extendCore C c = insert {0} (insert {1} (insert (newPair n c)
      (insert Finset.univ (C.image (cladeMap doubleSucc))))) := by
  classical
  have hp : oldFull n ∈ C.image (cladeMap doubleSucc) :=
    Finset.mem_image.mpr ⟨Finset.univ, hC, rfl⟩
  rw [extendCore, triple_new_clades]
  ext A
  by_cases hA : A = oldFull n
  · subst A
    simp [hp]
  · simp [hA, or_left_comm]

private lemma distance_insert (C : Finset (Finset (Fin n))) (A : Finset (Fin n)) (hA : A ∉ C)
    (x y : Option (Fin n)) :
    distance (insert A C) x y = distance C x y + if Separates A x y then 1 else 0 := by
  classical
  unfold distance
  by_cases hs : Separates A x y
  · rw [Finset.filter_insert, ite_eq_left hs, Finset.card_insert_of_notMem]
    · simp [hs]
    · intro h
      exact hA (Finset.mem_filter.mp h).1
  · rw [Finset.filter_insert, ite_eq_right hs]
    simp [hs]

private lemma not_old_image (C : Finset (Finset (Fin n))) (A : Finset (Fin (n + 2)))
    (hA : (0 : Fin (n + 2)) ∈ A ∨ (1 : Fin (n + 2)) ∈ A) :
    A ∉ C.image (cladeMap doubleSucc) := by
  classical
  intro hm
  rcases Finset.mem_image.mp hm with ⟨B, _, rfl⟩
  rcases hA with h0 | h1
  · exact zero_not_image B h0
  · exact one_not_image B h1

private lemma newPair_has_new (c : Fin 3) :
    (0 : Fin (n + 2)) ∈ newPair n c ∨ (1 : Fin (n + 2)) ∈ newPair n c := by
  by_cases hc : c = 1
  · exact Or.inr ((newPair_one c).mpr (by rw [hc]; decide))
  · exact Or.inl ((newPair_zero c).mpr hc)

private lemma univ_ne_zero : (Finset.univ : Finset (Fin (n + 2))) ≠ {0} := by
  classical
  intro h
  have h1 : (1 : Fin (n + 2)) ∈ Finset.univ := Finset.mem_univ _
  rw [h, Finset.mem_singleton] at h1
  exact zero_ne_one h1.symm

private lemma univ_ne_one : (Finset.univ : Finset (Fin (n + 2))) ≠ {1} := by
  classical
  intro h
  have h0 : (0 : Fin (n + 2)) ∈ Finset.univ := Finset.mem_univ _
  rw [h, Finset.mem_singleton] at h0
  exact zero_ne_one h0

private lemma singleton_zero_ne_one : ({0} : Finset (Fin (n + 2))) ≠ {1} := by
  classical
  intro h
  have h0 : (0 : Fin (n + 2)) ∈ ({0} : Finset (Fin (n + 2))) := by simp
  rw [h, Finset.mem_singleton] at h0
  exact zero_ne_one h0

private lemma distance_extend_raw (hn : 1 ≤ n) (C : Finset (Finset (Fin n)))
    (hC : Finset.univ ∈ C) (c : Fin 3) (x y : Option (Fin (n + 2))) :
    distance (extendCore C c) x y = distance (C.image (cladeMap doubleSucc)) x y +
      (if Separates ({0} : Finset (Fin (n + 2))) x y then 1 else 0) +
      (if Separates ({1} : Finset (Fin (n + 2))) x y then 1 else 0) +
      (if Separates Finset.univ x y then 1 else 0) +
      (if Separates (newPair n c) x y then 1 else 0) := by
  classical
  let D := C.image (cladeMap doubleSucc)
  have hu : (Finset.univ : Finset (Fin (n + 2))) ∉ D :=
    not_old_image C _ (Or.inl (Finset.mem_univ _))
  have hp : newPair n c ∉ insert Finset.univ D := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨newPair_ne_univ hn c, not_old_image C _ (newPair_has_new c)⟩
  have h1 : ({1} : Finset (Fin (n + 2))) ∉ insert (newPair n c) (insert Finset.univ D) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨Ne.symm (newPair_ne_one hn c), Ne.symm univ_ne_one,
      not_old_image C _ (Or.inr (by simp))⟩
  have h0 : ({0} : Finset (Fin (n + 2))) ∉
      insert {1} (insert (newPair n c) (insert Finset.univ D)) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨singleton_zero_ne_one, Ne.symm (newPair_ne_zero hn c), Ne.symm univ_ne_zero,
      not_old_image C _ (Or.inl (by simp))⟩
  rw [extendCore_insert C hC c]
  change distance (insert {0} (insert {1} (insert (newPair n c) (insert Finset.univ D)))) x y = _
  rw [distance_insert _ _ h0, distance_insert _ _ h1, distance_insert _ _ hp,
    distance_insert _ _ hu]
  dsimp only [D]
  omega

private noncomputable def drop (x : Option (Fin (n + 2))) : Option (Fin n) :=
  match x with
  | none => none
  | some i => if hi : 2 ≤ i.val then some ⟨i.val - 2, by have := i.isLt; omega⟩ else none

private lemma present_double (A : Finset (Fin n)) (x : Option (Fin (n + 2))) :
    Present (cladeMap doubleSucc A) x ↔ Present A (drop x) := by
  classical
  cases x with
  | none => simp [Present, drop]
  | some i =>
    by_cases hi : 2 ≤ i.val
    · simp only [Present, Option.elim_some, drop, dite_eq_left hi, cladeMap, Finset.mem_image]
      constructor
      · rintro ⟨j, hj, hji⟩
        have hv := congrArg Fin.val hji
        have he : j = (⟨i.val - 2, by have := i.isLt; omega⟩ : Fin n) := by
          apply Fin.ext
          change j.val = i.val - 2
          simp only [doubleSucc, Fin.val_succ] at hv
          omega
        simpa only [← he] using hj
      · intro hj
        refine ⟨⟨i.val - 2, by have := i.isLt; omega⟩, hj, ?_⟩
        apply Fin.ext
        simp only [doubleSucc, Fin.val_succ]
        omega
    · simp only [Present, Option.elim_some, drop, dite_eq_right hi, Option.elim_none,
        cladeMap, Finset.mem_image, iff_false, not_exists, not_and]
      intro j _ hji
      have hv := congrArg Fin.val hji
      simp only [doubleSucc, Fin.val_succ] at hv
      omega

private lemma distance_double (C : Finset (Finset (Fin n))) (x y : Option (Fin (n + 2))) :
    distance (C.image (cladeMap doubleSucc)) x y = distance C (drop x) (drop y) := by
  classical
  unfold distance
  rw [Finset.filter_image]
  have hf : (C.filter fun A => Separates (cladeMap doubleSucc A) x y) =
      C.filter (fun A => Separates A (drop x) (drop y)) := by
    apply Finset.filter_congr
    intro A _
    simp only [Separates, present_double]
  rw [hf]
  apply Finset.card_image_of_injective
  intro A B h
  ext i
  have hm := congrArg (fun E => doubleSucc i ∈ E) h
  simpa [cladeMap, doubleSucc] using hm

private lemma distance_extend (hn : 1 ≤ n) (C : Finset (Finset (Fin n)))
    (hC : Finset.univ ∈ C) (c : Fin 3) (x y : Option (Fin (n + 2))) :
    distance (extendCore C c) x y = distance C (drop x) (drop y) +
      (if Separates ({0} : Finset (Fin (n + 2))) x y then 1 else 0) +
      (if Separates ({1} : Finset (Fin (n + 2))) x y then 1 else 0) +
      (if Separates Finset.univ x y then 1 else 0) +
      (if Separates (newPair n c) x y then 1 else 0) := by
  rw [distance_extend_raw hn C hC, distance_double]

private lemma endpoints_cases (x : Option (Fin (n + 2))) :
    x = none ∨ x = some 0 ∨ x = some 1 ∨ ∃ i : Fin n, x = some (doubleSucc i) := by
  cases x with
  | none => exact Or.inl rfl
  | some i =>
    by_cases h0 : i = 0
    · exact Or.inr (Or.inl (congrArg some h0))
    · by_cases h1 : i = 1
      · exact Or.inr (Or.inr (Or.inl (congrArg some h1)))
      · have hval : 2 ≤ i.val := by
          have hz : i.val ≠ 0 := by intro h; exact h0 (Fin.ext h)
          have ho : i.val ≠ 1 := by intro h; exact h1 (Fin.ext (by simpa using h))
          omega
        refine Or.inr (Or.inr (Or.inr ⟨⟨i.val - 2, by have := i.isLt; omega⟩, ?_⟩))
        congr 1
        apply Fin.ext
        change i.val = i.val - 2 + 1 + 1
        omega

private noncomputable def region (x : Option (Fin (n + 2))) : Fin 4 :=
  match x with
  | none => 3
  | some i => if i = 0 then 1 else if i = 1 then 2 else 0

private lemma region_old (i : Fin n) : region (some (doubleSucc i)) = 0 := by
  simp only [region, doubleSucc_ne_zero, doubleSucc_ne_one, ite_false]

private lemma region_zero : region (some (0 : Fin (n + 2))) = 1 := by simp [region]
private lemma region_one : region (some (1 : Fin (n + 2))) = 2 := by
  simp [region, Ne.symm zero_ne_one]
private lemma region_none : region (none : Option (Fin (n + 2))) = 3 := rfl

private lemma present_pair_region (x : Option (Fin (n + 2))) (c : Fin 3) :
    Present (newPair n c) x ↔ RegionChannels.Included (region x) c := by
  classical
  rcases endpoints_cases x with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp [Present, region, RegionChannels.Included]
  · simp only [Present, Option.elim_some, newPair_zero, region_zero]
    simp [RegionChannels.Included]
  · simp only [Present, Option.elim_some, newPair_one, region_one]
    simp [RegionChannels.Included]
  · simp only [Present, Option.elim_some, newPair_old, region_old]
    simp [RegionChannels.Included]

private lemma present_zero_region (x : Option (Fin (n + 2))) :
    Present ({0} : Finset (Fin (n + 2))) x ↔ region x = 1 := by
  classical
  rcases endpoints_cases x with rfl | rfl | rfl | ⟨i, rfl⟩ <;>
    simp [Present, region_zero, region_one, region_none, region_old,
      Ne.symm zero_ne_one]

private lemma present_one_region (x : Option (Fin (n + 2))) :
    Present ({1} : Finset (Fin (n + 2))) x ↔ region x = 2 := by
  classical
  rcases endpoints_cases x with rfl | rfl | rfl | ⟨i, rfl⟩ <;>
    simp [Present, region_zero, region_one, region_none, region_old, doubleSucc_ne_one]

private lemma present_univ_region (x : Option (Fin (n + 2))) :
    Present (Finset.univ : Finset (Fin (n + 2))) x ↔ region x ≠ 3 := by
  classical
  rcases endpoints_cases x with rfl | rfl | rfl | ⟨i, rfl⟩ <;>
    simp [Present, region_zero, region_one, region_none, region_old]

private lemma pair_signal (x y : Option (Fin (n + 2))) (c : Fin 3) :
    (if Separates (newPair n c) x y then (1 : ℝ) else 0) =
      RegionChannels.signal (region x) (region y) c := by
  classical
  simp only [Separates, present_pair_region, RegionChannels.signal]

private noncomputable def fixedContribution (x y : Option (Fin (n + 2))) : ℕ :=
  (if Separates ({0} : Finset (Fin (n + 2))) x y then 1 else 0) +
    (if Separates ({1} : Finset (Fin (n + 2))) x y then 1 else 0) +
    (if Separates Finset.univ x y then 1 else 0)

private lemma fixed_and_species_pair_bound (x y : Option (Fin (n + 2))) :
    fixedContribution x y + (if Separates (newPair n 0) x y then 1 else 0) ≤
      3 * (if region x = region y then 0 else 1) := by
  classical
  simp only [fixedContribution, Separates, present_pair_region, present_zero_region,
    present_one_region, present_univ_region]
  generalize region x = r
  generalize region y = s
  fin_cases r <;> fin_cases s <;> decide +kernel

private lemma distance_extend_fixed (hn : 1 ≤ n) (C : Finset (Finset (Fin n)))
    (hC : Finset.univ ∈ C) (c : Fin 3) (x y : Option (Fin (n + 2))) :
    distance (extendCore C c) x y = distance C (drop x) (drop y) + fixedContribution x y +
      (if Separates (newPair n c) x y then 1 else 0) := by
  rw [distance_extend hn C hC]
  unfold fixedContribution
  omega

private lemma distance_extend_real (hn : 1 ≤ n) (C : Finset (Finset (Fin n)))
    (hC : Finset.univ ∈ C) (c : Fin 3) (x y : Option (Fin (n + 2))) :
    (distance (extendCore C c) x y : ℝ) = (distance C (drop x) (drop y) : ℝ) +
      (fixedContribution x y : ℝ) + RegionChannels.signal (region x) (region y) c := by
  rw [distance_extend_fixed hn C hC]
  simp only [Nat.cast_add]
  rw [← pair_signal]
  split_ifs <;> simp

private lemma species_distance_extend_bound (hn : 1 ≤ n) (C : Finset (Finset (Fin n)))
    (hC : Finset.univ ∈ C) (x y : Option (Fin (n + 2))) :
    distance (extendCore C 0) x y ≤ distance C (drop x) (drop y) +
      3 * (if region x = region y then 0 else 1) := by
  rw [distance_extend_fixed hn C hC]
  have h := fixed_and_species_pair_bound x y
  omega


end MultispeciesCoalescent.InternodeVariance.RootedClades

open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance.FiniteWeights

variable {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]

private noncomputable def mean (w X : Ω → ℝ) : ℝ := ∑ i, w i * X i
private noncomputable def variance (w X : Ω → ℝ) : ℝ := ∑ i, w i * (X i - mean w X) ^ 2

private lemma variance_eq_second (w X : Ω → ℝ) (hw : ∑ i, w i = 1) :
    variance w X = (∑ i, w i * (X i) ^ 2) - (mean w X) ^ 2 := by
  classical
  have h : variance w X =
      (∑ i, w i * (X i) ^ 2) - 2 * mean w X * (∑ i, w i * X i) +
        (mean w X) ^ 2 * (∑ i, w i) := by
    unfold variance
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, hw]
  change (∑ i, w i * X i ^ 2) - 2 * mean w X * mean w X + mean w X ^ 2 * 1 = _
  ring

private lemma variance_nonneg (w X : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) : 0 ≤ variance w X :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))

private lemma mean_product_fst (w : Ω → ℝ) (v : Λ → ℝ) (Y : Ω → ℝ) (hv : ∑ j, v j = 1) :
    mean (fun p : Ω × Λ => w p.1 * v p.2) (fun p => Y p.1) = mean w Y := by
  classical
  unfold mean
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_right_comm (w i) _ (Y i)]
  rw [← Finset.mul_sum, hv, mul_one]

private lemma mean_product_snd (w : Ω → ℝ) (v : Λ → ℝ) (Z : Λ → ℝ) (hw : ∑ i, w i = 1) :
    mean (fun p : Ω × Λ => w p.1 * v p.2) (fun p => Z p.2) = mean v Z := by
  classical
  unfold mean
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_assoc]
  rw [← Finset.sum_mul, hw, one_mul]

private lemma mean_product_cross (w : Ω → ℝ) (v : Λ → ℝ) (Y : Ω → ℝ) (Z : Λ → ℝ) :
    mean (fun p : Ω × Λ => w p.1 * v p.2) (fun p => Y p.1 * Z p.2) = mean w Y * mean v Z := by
  classical
  unfold mean
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma mean_add (w X Y : Ω → ℝ) : mean w (fun i => X i + Y i) = mean w X + mean w Y := by
  simp [mean, mul_add, Finset.sum_add_distrib]

private lemma mean_const_mul (w X : Ω → ℝ) (a : ℝ) : mean w (fun i => a * X i) = a * mean w X := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma mean_const (w : Ω → ℝ) (hw : ∑ i, w i = 1) (a : ℝ) : mean w (fun _ => a) = a := by
  rw [mean, ← Finset.sum_mul, hw, one_mul]

private lemma product_sum (w : Ω → ℝ) (v : Λ → ℝ) (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) :
    (∑ p : Ω × Λ, w p.1 * v p.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hv, mul_one, hw]

private lemma variance_product_add (w : Ω → ℝ) (v : Λ → ℝ) (Y : Ω → ℝ) (Z : Λ → ℝ)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) :
    variance (fun p : Ω × Λ => w p.1 * v p.2) (fun p => Y p.1 + Z p.2) =
      variance w Y + variance v Z := by
  classical
  let W : Ω × Λ → ℝ := fun p => w p.1 * v p.2
  have hW : ∑ p, W p = 1 := product_sum w v hw hv
  have hm : mean W (fun p => Y p.1 + Z p.2) = mean w Y + mean v Z := by
    rw [mean_add, mean_product_fst w v Y hv, mean_product_snd w v Z hw]
  have he : mean W (fun p => (Y p.1 + Z p.2) ^ 2) =
      (∑ i, w i * (Y i) ^ 2) + 2 * mean w Y * mean v Z + (∑ j, v j * (Z j) ^ 2) := by
    have hfun : (fun p : Ω × Λ => (Y p.1 + Z p.2) ^ 2) =
        fun p => (Y p.1) ^ 2 + 2 * (Y p.1 * Z p.2) + (Z p.2) ^ 2 := by
      funext p
      ring
    rw [hfun, mean_add, mean_add]
    dsimp only [W]
    rw [mean_product_fst w v (fun i => Y i ^ 2) hv, mean_const_mul,
      mean_product_cross w v Y Z, mean_product_snd w v (fun j => Z j ^ 2) hw]
    simp only [mean]
    ring
  rw [variance_eq_second _ _ hW, variance_eq_second w Y hw, variance_eq_second v Z hv, hm]
  change mean W (fun p => (Y p.1 + Z p.2) ^ 2) - (mean w Y + mean v Z) ^ 2 = _
  rw [he]
  ring

private lemma variance_add_const (w X : Ω → ℝ) (hw : ∑ i, w i = 1) (a : ℝ) :
    variance w (fun i => X i + a) = variance w X := by
  have hm : mean w (fun i => X i + a) = mean w X + a := by
    rw [mean_add, mean_const w hw]
  unfold variance
  rw [hm]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

private lemma variance_equiv {Λ : Type*} [Fintype Λ] (e : Ω ≃ Λ) (w X : Λ → ℝ) :
    variance (fun i => w (e i)) (fun i => X (e i)) = variance w X := by
  have hm : mean (fun i => w (e i)) (fun i => X (e i)) = mean w X := by
    exact e.sum_comp (fun j => w j * X j)
  unfold variance
  rw [hm]
  exact e.sum_comp (fun j => w j * (X j - mean w X) ^ 2)


end MultispeciesCoalescent.InternodeVariance.FiniteWeights

open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance.RootedClades

variable {n : ℕ} {Ω : Type*} [Fintype Ω]

private lemma three_weight_nonneg (q : ℝ) (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) (c : Fin 3) :
    0 ≤ ThreeVariance.weight q c := (by
  rcases ThreeVariance.weight_bounds hq hq₁ c with ⟨h, _⟩
  linarith)

private lemma variance_graft (hn : 1 ≤ n) (w : Ω → ℝ) (hw : ∑ ω, w ω = 1)
    (C : Ω → Finset (Finset (Fin n))) (hC : ∀ ω, Finset.univ ∈ C ω)
    (q : ℝ) (x y : Option (Fin (n + 2))) :
    FiniteWeights.variance (fun p : Ω × Fin 3 => w p.1 * ThreeVariance.weight q p.2)
      (fun p => (distance (extendCore (C p.1) p.2) x y : ℝ)) =
        FiniteWeights.variance w (fun ω => (distance (C ω) (drop x) (drop y) : ℝ)) +
          ThreeVariance.variance q (RegionChannels.signal (region x) (region y)) := by
  classical
  have he : (fun p : Ω × Fin 3 => (distance (extendCore (C p.1) p.2) x y : ℝ)) =
      fun p => ((distance (C p.1) (drop x) (drop y) : ℝ) +
        RegionChannels.signal (region x) (region y) p.2) + (fixedContribution x y : ℝ) := by
    funext p
    rw [distance_extend_real hn _ (hC p.1)]
    ring
  rw [he, FiniteWeights.variance_add_const _ _
    (FiniteWeights.product_sum w _ hw (ThreeVariance.sum_weight q))]
  rw [FiniteWeights.variance_product_add w (ThreeVariance.weight q)
    (fun ω => (distance (C ω) (drop x) (drop y) : ℝ))
    (RegionChannels.signal (region x) (region y)) hw (ThreeVariance.sum_weight q)]
  rfl

private lemma variance_graft_gain (hn : 1 ≤ n) (w : Ω → ℝ) (hw : ∑ ω, w ω = 1)
    (C : Ω → Finset (Finset (Fin n))) (hC : ∀ ω, Finset.univ ∈ C ω)
    (q : ℝ) (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) (x y : Option (Fin (n + 2))) :
    FiniteWeights.variance w (fun ω => (distance (C ω) (drop x) (drop y) : ℝ)) +
        (if region x = region y then (0 : ℝ) else 1) / 18 ≤
      FiniteWeights.variance (fun p : Ω × Fin 3 => w p.1 * ThreeVariance.weight q p.2)
        (fun p => (distance (extendCore (C p.1) p.2) x y : ℝ)) := by
  rw [variance_graft hn w hw C hC]
  by_cases h : region x = region y
  · rw [h, RegionChannels.signal_equal]
    simp [ThreeVariance.variance]
  · simp only [h, ite_false]
    exact add_le_add le_rfl (RegionChannels.variance_lower q hq hq₁ _ _ h)

private lemma variance_graft_ratio (hn : 1 ≤ n) (w : Ω → ℝ) (hw : ∑ ω, w ω = 1)
    (C : Ω → Finset (Finset (Fin n))) (hC : ∀ ω, Finset.univ ∈ C ω)
    (S : Finset (Finset (Fin n))) (hS : Finset.univ ∈ S)
    (q : ℝ) (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) (x y : Option (Fin (n + 2)))
    (hold : (distance S (drop x) (drop y) : ℝ) / 108 ≤
      FiniteWeights.variance w (fun ω => (distance (C ω) (drop x) (drop y) : ℝ))) :
    (distance (extendCore S 0) x y : ℝ) / 108 ≤
      FiniteWeights.variance (fun p : Ω × Fin 3 => w p.1 * ThreeVariance.weight q p.2)
        (fun p => (distance (extendCore (C p.1) p.2) x y : ℝ)) := by
  have hg := variance_graft_gain hn w hw C hC q hq hq₁ x y
  have hd := species_distance_extend_bound hn S hS x y
  by_cases h : region x = region y
  · simp only [h, ite_true, mul_zero, add_zero] at hd
    have hdr : (distance (extendCore S 0) x y : ℝ) ≤ (distance S (drop x) (drop y) : ℝ) :=
      Nat.cast_le.mpr hd
    simp only [h, ite_true, zero_div, add_zero] at hg
    linarith
  · simp only [h, ite_false, mul_one] at hd
    have hdr : (distance (extendCore S 0) x y : ℝ) ≤ (distance S (drop x) (drop y) : ℝ) + 3 := by
      exact_mod_cast hd
    simp only [h, ite_false] at hg
    linarith

private lemma far_graft_gain (hn : 1 ≤ n) (w : Ω → ℝ) (hw : ∑ ω, w ω = 1)
    (C : Ω → Finset (Finset (Fin n))) (hC : ∀ ω, Finset.univ ∈ C ω)
    (q : ℝ) (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) (i : Fin n) :
    FiniteWeights.variance w (fun ω => (distance (C ω) (some i) none : ℝ)) + 1 / 18 ≤
      FiniteWeights.variance (fun p : Ω × Fin 3 => w p.1 * ThreeVariance.weight q p.2)
        (fun p => (distance (extendCore (C p.1) p.2) (some (doubleSucc i)) none : ℝ)) := by
  have h := variance_graft_gain hn w hw C hC q hq hq₁ (some (doubleSucc i)) none
  have hd : drop (some (doubleSucc i)) = some i := by
    unfold drop
    simp only [doubleSucc, Fin.val_succ, show 2 ≤ i.val + 1 + 1 by omega,
      dite_eq_left, Option.some.injEq]
    congr 1
  have hnone : drop (none : Option (Fin (n + 2))) = none := rfl
  rw [hd, hnone] at h
  simpa only [region_old, region_none, show (0 : Fin 4) ≠ 3 by decide,
    ite_false] using h


end MultispeciesCoalescent.InternodeVariance.RootedClades

open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

private lemma vectorWeight_cons (q : ℝ) {k : ℕ} (c : Fin 3) (v : Fin k → Fin 3) :
    vectorWeight q (Fin.cons c v) = ThreeVariance.weight q c * vectorWeight q v := by
  unfold vectorWeight
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private lemma vectorWeight_sum (q : ℝ) (k : ℕ) : (∑ v : Fin k → Fin 3, vectorWeight q v) = 1 := by
  classical
  induction k with
  | zero => simp [vectorWeight]
  | succ k ih =>
    have he := (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 3)).sum_comp (vectorWeight q)
    rw [Fintype.sum_prod_type] at he
    simp only [Fin.consEquiv_apply, vectorWeight_cons] at he
    rw [← he]
    simp only [← Finset.mul_sum, ih, mul_one, ThreeVariance.sum_weight]

private lemma vectorWeight_nonneg (q : ℝ) (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1)
    {k : ℕ} (v : Fin k → Fin 3) : 0 ≤ vectorWeight q v :=
  Finset.prod_nonneg (fun i _ => RootedClades.three_weight_nonneg q hq hq₁ (v i))

namespace RootedClades

private lemma full_extendCore {n : ℕ} (C : Finset (Finset (Fin n))) (c : Fin 3) :
    Finset.univ ∈ extendCore C c := by
  rw [extendCore, triple_new_clades]
  simp

end RootedClades

private lemma evenCore_succ (k : ℕ) (v : Fin (k + 2) → Fin 3) :
    evenCore (k + 1) v = RootedClades.extendCore (evenCore k (Fin.tail v)) (v 0) := rfl

private lemma oddCore_succ (k : ℕ) (v : Fin (k + 1) → Fin 3) (p : OddBasePaths.Path) :
    oddCore (k + 1) v p = RootedClades.extendCore (oddCore k (Fin.tail v) p) (v 0) := rfl

private lemma evenCore_full (k : ℕ) (v : Fin (k + 1) → Fin 3) : Finset.univ ∈ evenCore k v := by
  cases k with
  | zero =>
    change Finset.univ ∈ tripleClades {2} {0} {1} (pairChoice (v 0))
    have hu : ({2} : Finset (Fin 3)) ∪ {0} ∪ {1} = Finset.univ := by decide +kernel
    have hf : ({2} : Finset (Fin 3)) ∪ {0} ∪ {1} ∈
        tripleClades {2} {0} {1} (pairChoice (v 0)) := by
      unfold tripleClades
      split_ifs <;> simp
    rw [hu] at hf
    exact hf
  | succ k => exact RootedClades.full_extendCore _ _

private lemma oddCore_zero_full : ∀ v : Fin 0 → Fin 3, ∀ p : OddBasePaths.Path,
    Finset.univ ∈ oddCore 0 v p := by
  decide +kernel

private lemma oddCore_full (k : ℕ) (v : Fin k → Fin 3) (p : OddBasePaths.Path) :
    Finset.univ ∈ oddCore k v p := by
  cases k with
  | zero => exact oddCore_zero_full v p
  | succ k => exact RootedClades.full_extendCore _ _

private noncomputable def evenSpeciesCore (k : ℕ) : Finset (Finset (Fin (2 * k + 3))) :=
  evenCore k (fun _ => 0)

private noncomputable def oddSpeciesCore : (k : ℕ) → Finset (Finset (Fin (2 * k + 4)))
  | 0 => {{3}, {0}, {1}, {2}, {3, 0}, {3, 0, 1}, Finset.univ}
  | k + 1 => RootedClades.extendCore (oddSpeciesCore k) 0

private lemma oddSpeciesCore_full (k : ℕ) : Finset.univ ∈ oddSpeciesCore k := by
  cases k with
  | zero => simp [oddSpeciesCore]
  | succ k => exact RootedClades.full_extendCore _ _


end MultispeciesCoalescent.InternodeVariance

open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

open RootedClades

private noncomputable def evenBase (c : Fin 3) : Finset (Finset (Fin 3)) :=
  tripleClades {2} {0} {1} (pairChoice c)

private lemma evenBase_extend : ∀ c : Fin 3,
    evenBase c = extendCore ({{0}} : Finset (Finset (Fin 1))) c := by
  decide +kernel

private lemma evenBase_distance_bound : ∀ x y : Option (Fin 3), distance (evenBase 0) x y ≤ 3 := by
  decide +kernel

private lemma evenBase_regions : ∀ x y : Option (Fin 3), x ≠ y → region x ≠ region y := by
  decide +kernel

private lemma evenBase_affine (x y : Option (Fin 3)) :
    (fun c : Fin 3 => (distance (evenBase c) x y : ℝ)) =
      fun c => RegionChannels.signal (region x) (region y) c +
        ((distance ({{0}} : Finset (Finset (Fin 1))) (drop x) (drop y) : ℝ) +
          (fixedContribution x y : ℝ)) := by
  funext c
  rw [evenBase_extend, distance_extend_real (by decide) _ (by decide)]
  ring

private lemma evenBase_variance (q : ℝ) (x y : Option (Fin 3)) :
    FiniteWeights.variance (ThreeVariance.weight q) (fun c => (distance (evenBase c) x y : ℝ)) =
      ThreeVariance.variance q (RegionChannels.signal (region x) (region y)) := by
  rw [evenBase_affine, FiniteWeights.variance_add_const _ _ (ThreeVariance.sum_weight q)]
  rfl

private lemma evenBase_ratio (q : ℝ) (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) (x y : Option (Fin 3)) :
    (distance (evenBase 0) x y : ℝ) / 108 ≤
      FiniteWeights.variance (ThreeVariance.weight q)
        (fun c => (distance (evenBase c) x y : ℝ)) := by
  by_cases hxy : x = y
  · subst y
    simp [distance_self, FiniteWeights.variance, FiniteWeights.mean]
  · have hvar := RegionChannels.variance_lower q hq hq₁ _ _ (evenBase_regions x y hxy)
    have hdist : (distance (evenBase 0) x y : ℝ) ≤ 3 := by
      exact_mod_cast evenBase_distance_bound x y
    rw [evenBase_variance]
    linarith

private lemma evenBase_far (q : ℝ) (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) :
    1 / 18 ≤ FiniteWeights.variance (ThreeVariance.weight q)
      (fun c => (distance (evenBase c) (some 2) none : ℝ)) := by
  rw [evenBase_variance]
  exact RegionChannels.variance_lower q hq hq₁ _ _ (by decide +kernel)

private lemma even_variance_base (q : ℝ) (x y : Option (Fin 3)) :
    FiniteWeights.variance (vectorWeight q)
      (fun v : Fin 1 → Fin 3 => (distance (evenCore 0 v) x y : ℝ)) =
        FiniteWeights.variance (ThreeVariance.weight q)
          (fun c => (distance (evenBase c) x y : ℝ)) := by
  have h := FiniteWeights.variance_equiv (Equiv.funUnique (Fin 1) (Fin 3))
    (ThreeVariance.weight q) (fun c => (distance (evenBase c) x y : ℝ))
  have hw : ∀ v : Fin 1 → Fin 3, vectorWeight q v = ThreeVariance.weight q (v 0) :=
    fun v => Fin.prod_univ_one _
  have hew : (vectorWeight q : (Fin 1 → Fin 3) → ℝ) =
      fun v => ThreeVariance.weight q (v 0) := funext hw
  rw [hew]
  simpa [evenCore, evenBase] using h


end MultispeciesCoalescent.InternodeVariance

open scoped BigOperators
open MultispeciesCoalescent.InternodeVariance.RootedClades

namespace MultispeciesCoalescent.InternodeVariance

private lemma even_variance_product (q : ℝ) (k : ℕ) (x y : Option (Fin (2 * (k + 1) + 3))) :
    FiniteWeights.variance (vectorWeight q)
      (fun v : Fin (k + 2) → Fin 3 => (distance (evenCore (k + 1) v) x y : ℝ)) =
    FiniteWeights.variance
      (fun p : (Fin (k + 1) → Fin 3) × Fin 3 => vectorWeight q p.1 * ThreeVariance.weight q p.2)
      (fun p => (distance (extendCore (evenCore k p.1) p.2) x y : ℝ)) := by
  let e : ((Fin (k + 1) → Fin 3) × Fin 3) ≃ (Fin (k + 2) → Fin 3) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Fin 3))
  have h := FiniteWeights.variance_equiv e (vectorWeight q)
    (fun v => (distance (evenCore (k + 1) v) x y : ℝ))
  rw [← h]
  apply congrArg₂ FiniteWeights.variance
  · funext p
    change vectorWeight q (Fin.cons p.2 p.1) = _
    rw [vectorWeight_cons, mul_comm]
  · funext p
    change (distance (evenCore (k + 1) (Fin.cons p.2 p.1)) x y : ℝ) = _
    simp only [evenCore_succ, Fin.tail_cons, Fin.cons_zero]

private lemma even_variance_ratio (q : ℝ) (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) (k : ℕ)
    (x y : Option (Fin (2 * k + 3))) :
    (distance (evenSpeciesCore k) x y : ℝ) / 108 ≤
      FiniteWeights.variance (vectorWeight q)
        (fun v : Fin (k + 1) → Fin 3 => (distance (evenCore k v) x y : ℝ)) := by
  classical
  induction k with
  | zero =>
    rw [even_variance_base]
    exact evenBase_ratio q hq hq₁ x y
  | succ k ih =>
    rw [even_variance_product]
    have h := variance_graft_ratio (by omega : 1 ≤ 2 * k + 3)
      (vectorWeight q) (vectorWeight_sum q (k + 1)) (evenCore k) (evenCore_full k)
      (evenSpeciesCore k) (evenCore_full k (fun _ => 0)) q hq hq₁ x y (ih (drop x) (drop y))
    have he : evenSpeciesCore (k + 1) = extendCore (evenSpeciesCore k) 0 := rfl
    rw [he]
    exact h

private lemma even_variance_far (q : ℝ) (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) (k : ℕ) :
    ((k : ℝ) + 1) / 18 ≤ FiniteWeights.variance (vectorWeight q)
      (fun v : Fin (k + 1) → Fin 3 =>
        (distance (evenCore k v) (some (Fin.last (2 * k + 2))) none : ℝ)) := by
  classical
  induction k with
  | zero =>
    rw [even_variance_base]
    have hlast : Fin.last (2 * 0 + 2) = (2 : Fin 3) := by decide
    simpa only [Nat.cast_zero, zero_add, hlast] using evenBase_far q hq hq₁
  | succ k ih =>
    rw [even_variance_product]
    have hlast : doubleSucc (Fin.last (2 * k + 2)) = Fin.last (2 * (k + 1) + 2) := by
      apply Fin.ext
      simp only [doubleSucc, Fin.val_succ, Fin.val_last]
      omega
    rw [← hlast]
    have h := far_graft_gain (by omega : 1 ≤ 2 * k + 3) (vectorWeight q)
      (vectorWeight_sum q (k + 1)) (evenCore k) (evenCore_full k) q hq hq₁
      (Fin.last (2 * k + 2))
    push_cast
    linarith


end MultispeciesCoalescent.InternodeVariance

open scoped BigOperators
open MultispeciesCoalescent.InternodeVariance.RootedClades

namespace MultispeciesCoalescent.InternodeVariance

private noncomputable def liftEndpoint (x : Option (Fin 4)) : Fin 5 :=
  match x with
  | none => 0
  | some i => i.succ

private lemma liftEndpoint_injective : Function.Injective liftEndpoint := by decide +kernel

private lemma odd_base_distance : ∀ p : OddBasePaths.Path, ∀ x y : Option (Fin 4),
    distance ((OddBasePaths.core p).image (cladeMap lowerBase)) x y =
      WantedExt.Biology.InternodeDistanceVarianceWanted.internodeDistance
        (OddBasePaths.tree p) (liftEndpoint x) (liftEndpoint y) := by
  decide +kernel

private lemma odd_species_base_bound :
    ∀ x y : Option (Fin 4), distance (oddSpeciesCore 0) x y ≤ 4 := by
  decide +kernel

private abbrev OddBaseGood (f : ℝ) : Prop := ∀ x y : Fin 5, x ≠ y → (1 : ℝ) / 18 ≤
  OddBasePaths.weightedVariance f
    (fun p => (WantedExt.Biology.InternodeDistanceVarianceWanted.internodeDistance
      (OddBasePaths.tree p) x y : ℝ))

private lemma odd_base_variance (f : ℝ) (x y : Option (Fin 4)) :
    FiniteWeights.variance (OddBasePaths.weight f)
      (fun p => (distance ((OddBasePaths.core p).image (cladeMap lowerBase)) x y : ℝ)) =
        OddBasePaths.weightedVariance f
          (fun p => (WantedExt.Biology.InternodeDistanceVarianceWanted.internodeDistance
            (OddBasePaths.tree p) (liftEndpoint x) (liftEndpoint y) : ℝ)) := by
  have he : (fun p => (distance ((OddBasePaths.core p).image (cladeMap lowerBase)) x y : ℝ)) =
      fun p => (WantedExt.Biology.InternodeDistanceVarianceWanted.internodeDistance
        (OddBasePaths.tree p) (liftEndpoint x) (liftEndpoint y) : ℝ) := by
    funext p
    rw [odd_base_distance]
  rw [he]
  rfl

private lemma odd_base_ratio (f : ℝ) (hb : OddBaseGood f) (x y : Option (Fin 4)) :
    (distance (oddSpeciesCore 0) x y : ℝ) / 108 ≤
      FiniteWeights.variance (OddBasePaths.weight f)
        (fun p => (distance ((OddBasePaths.core p).image (cladeMap lowerBase)) x y : ℝ)) := by
  by_cases hxy : x = y
  · subst y
    simp [distance_self, FiniteWeights.variance, FiniteWeights.mean]
  · have hneq : liftEndpoint x ≠ liftEndpoint y := fun h => hxy (liftEndpoint_injective h)
    have hv := hb _ _ hneq
    have hd : (distance (oddSpeciesCore 0) x y : ℝ) ≤ 4 := by
      exact_mod_cast odd_species_base_bound x y
    rw [odd_base_variance]
    linarith

private lemma odd_base_far (f : ℝ) (hb : OddBaseGood f) :
    (1 : ℝ) / 18 ≤ FiniteWeights.variance (OddBasePaths.weight f)
      (fun p =>
        (distance ((OddBasePaths.core p).image (cladeMap lowerBase)) (some 3) none : ℝ)) := by
  rw [odd_base_variance]
  exact hb _ _ (by decide +kernel)

private lemma odd_variance_base (f q : ℝ) (x y : Option (Fin 4)) :
    FiniteWeights.variance
      (fun p : (Fin 0 → Fin 3) × OddBasePaths.Path => vectorWeight q p.1 *
        OddBasePaths.weight f p.2)
      (fun p => (distance (oddCore 0 p.1 p.2) x y : ℝ)) =
      FiniteWeights.variance (OddBasePaths.weight f)
        (fun p => (distance ((OddBasePaths.core p).image (cladeMap lowerBase)) x y : ℝ)) := by
  classical
  simp [FiniteWeights.variance, FiniteWeights.mean, Fintype.sum_prod_type, vectorWeight, oddCore]


end MultispeciesCoalescent.InternodeVariance

open scoped BigOperators
open MultispeciesCoalescent.InternodeVariance.RootedClades

namespace MultispeciesCoalescent.InternodeVariance

private noncomputable def oddWeight (f q : ℝ) {k : ℕ}
    (p : (Fin k → Fin 3) × OddBasePaths.Path) : ℝ :=
  vectorWeight q p.1 * OddBasePaths.weight f p.2

private lemma oddWeight_sum (f q : ℝ) (k : ℕ) : (∑ p : (Fin k → Fin 3) × OddBasePaths.Path,
    oddWeight f q p) = 1 :=
  FiniteWeights.product_sum _ _ (vectorWeight_sum q k) (OddBasePaths.sum_weight f)

private lemma odd_variance_product (f q : ℝ) (k : ℕ) (x y : Option (Fin (2 * (k + 1) + 4))) :
    FiniteWeights.variance (oddWeight f q)
      (fun p : (Fin (k + 1) → Fin 3) × OddBasePaths.Path =>
        (distance (oddCore (k + 1) p.1 p.2) x y : ℝ)) =
      FiniteWeights.variance
        (fun p : ((Fin k → Fin 3) × OddBasePaths.Path) × Fin 3 =>
          oddWeight f q p.1 * ThreeVariance.weight q p.2)
        (fun p => (distance (extendCore (oddCore k p.1.1 p.1.2) p.2) x y : ℝ)) := by
  classical
  let e : (((Fin k → Fin 3) × OddBasePaths.Path) × Fin 3) ≃
      ((Fin (k + 1) → Fin 3) × OddBasePaths.Path) :=
    { toFun p := (Fin.cons p.2 p.1.1, p.1.2)
      invFun p := ((Fin.tail p.1, p.2), p.1 0)
      left_inv p := by simp
      right_inv p := by simp }
  have h := FiniteWeights.variance_equiv e (oddWeight f q)
    (fun p => (distance (oddCore (k + 1) p.1 p.2) x y : ℝ))
  rw [← h]
  apply congrArg₂ FiniteWeights.variance
  · funext p
    change vectorWeight q (Fin.cons p.2 p.1.1) * OddBasePaths.weight f p.1.2 =
      (vectorWeight q p.1.1 * OddBasePaths.weight f p.1.2) * ThreeVariance.weight q p.2
    rw [vectorWeight_cons]
    ring
  · funext p
    change (distance (oddCore (k + 1) (Fin.cons p.2 p.1.1) p.1.2) x y : ℝ) = _
    simp only [oddCore_succ, Fin.tail_cons, Fin.cons_zero]

private lemma odd_variance_ratio (f q : ℝ) (hb : OddBaseGood f) (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1)
    (k : ℕ) (x y : Option (Fin (2 * k + 4))) :
    (distance (oddSpeciesCore k) x y : ℝ) / 108 ≤
      FiniteWeights.variance (oddWeight f q)
        (fun p : (Fin k → Fin 3) × OddBasePaths.Path =>
          (distance (oddCore k p.1 p.2) x y : ℝ)) := by
  classical
  induction k with
  | zero =>
    rw [show (oddWeight f q : ((Fin 0 → Fin 3) × OddBasePaths.Path) → ℝ) =
        (fun p => vectorWeight q p.1 * OddBasePaths.weight f p.2) from rfl,
      odd_variance_base]
    exact odd_base_ratio f hb x y
  | succ k ih =>
    rw [odd_variance_product]
    have h := variance_graft_ratio (by omega : 1 ≤ 2 * k + 4) (oddWeight f q)
      (oddWeight_sum f q k) (fun p : (Fin k → Fin 3) × OddBasePaths.Path => oddCore k p.1 p.2)
      (fun p => oddCore_full k p.1 p.2) (oddSpeciesCore k) (oddSpeciesCore_full k)
      q hq hq₁ x y (ih (drop x) (drop y))
    exact h

private lemma odd_variance_far (f q : ℝ) (hb : OddBaseGood f)
    (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) (k : ℕ) :
    ((k : ℝ) + 1) / 18 ≤ FiniteWeights.variance (oddWeight f q)
      (fun p : (Fin k → Fin 3) × OddBasePaths.Path =>
        (distance (oddCore k p.1 p.2) (some (Fin.last (2 * k + 3))) none : ℝ)) := by
  classical
  induction k with
  | zero =>
    rw [show (oddWeight f q : ((Fin 0 → Fin 3) × OddBasePaths.Path) → ℝ) =
        (fun p => vectorWeight q p.1 * OddBasePaths.weight f p.2) from rfl,
      odd_variance_base]
    have hlast : Fin.last (2 * 0 + 3) = (3 : Fin 4) := by decide
    simpa only [Nat.cast_zero, zero_add, hlast] using odd_base_far f hb
  | succ k ih =>
    rw [odd_variance_product]
    have hlast : doubleSucc (Fin.last (2 * k + 3)) = Fin.last (2 * (k + 1) + 3) := by
      apply Fin.ext
      simp only [doubleSucc, Fin.val_succ, Fin.val_last]
      omega
    rw [← hlast]
    have h := far_graft_gain (by omega : 1 ≤ 2 * k + 4) (oddWeight f q)
      (oddWeight_sum f q k) (fun p : (Fin k → Fin 3) × OddBasePaths.Path => oddCore k p.1 p.2)
      (fun p => oddCore_full k p.1 p.2) q hq hq₁ (Fin.last (2 * k + 3))
    push_cast
    linarith


end MultispeciesCoalescent.InternodeVariance

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

namespace Scheme

variable {n N : ℕ}

private lemma realize_taxa_leaves (S : Scheme n) (g : ℝ) :
    (S.realize g).taxa = S.leaves.toFinset := by
  classical
  induction S with
  | leaf i => simp [realize, SpeciesTree.taxa, leaves]
  | node l r t ihl ihr =>
    simp [realize, SpeciesTree.taxa, leaves, ihl, ihr]

private lemma realize_taxa_map (S : Scheme n) (φ : Fin n → Fin N) (g : ℝ) :
    ((S.map φ).realize g).taxa = ((S.realize g).taxa).image φ := by
  classical
  induction S with
  | leaf i => simp [map, realize, SpeciesTree.taxa]
  | node l r t ihl ihr => simp [map, realize, SpeciesTree.taxa, ihl, ihr, Finset.image_union]

private lemma realize_clusters_map (S : Scheme n) (φ : Fin n → Fin N) (g : ℝ) :
    ((S.map φ).realize g).clusters = ((S.realize g).clusters).image (cladeMap φ) := by
  classical
  induction S with
  | leaf i => simp [map, realize, SpeciesTree.clusters, cladeMap]
  | node l r t ihl ihr =>
    simp only [map, realize, SpeciesTree.clusters, realize_taxa_map, ihl, ihr,
      Finset.image_insert, Finset.image_union, cladeMap]

private lemma prefixEven_taxa (f g : ℝ) (k : ℕ) :
    ((prefixEven f k).realize g).taxa = Finset.univ := by
  rw [realize_taxa_leaves, prefixEven_leaves]
  simp

private lemma prefixOdd_taxa (f g : ℝ) (k : ℕ) :
    ((prefixOdd f k).realize g).taxa = Finset.univ := by
  rw [realize_taxa_leaves, prefixOdd_leaves]
  simp

private lemma graft_clusters (S : Scheme n) (g f : ℝ) (hS : (S.realize g).taxa = Finset.univ) :
    (((S.map RootedClades.doubleSucc).graft 0 1 f).realize g).clusters =
      RootedClades.extendCore ((S.realize g).clusters) 0 := by
  classical
  have hC : (S.realize g).taxa ∈ (S.realize g).clusters := by
    cases S.realize g <;> simp [SpeciesTree.taxa, SpeciesTree.clusters]
  rw [hS] at hC
  simp only [graft, realize, SpeciesTree.clusters, SpeciesTree.taxa,
    realize_taxa_map, realize_clusters_map, hS]
  unfold RootedClades.extendCore RootedClades.oldFull
  simp only [tripleClades, pairChoice, ite_true]
  have hs : ∀ (D : Finset (Finset (Fin (n + 2)))) (A B C : Finset (Fin (n + 2))),
      A ∈ D → insert (A ∪ B ∪ C) (insert (A ∪ B) (D ∪ {B}) ∪ {C}) =
        D ∪ {A, B, C, A ∪ B, A ∪ B ∪ C} := by
    intro D A B C hD
    ext E
    by_cases hE : E = A
    · subst E
      simp [hD]
    · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
  have hm : Finset.image RootedClades.doubleSucc Finset.univ ∈
      Finset.image (cladeMap RootedClades.doubleSucc) (S.realize g).clusters :=
    Finset.mem_image.mpr ⟨Finset.univ, hC, rfl⟩
  exact hs _ _ _ _ hm

private lemma prefixEven_clusters (f g : ℝ) (k : ℕ) :
    ((prefixEven f k).realize g).clusters = evenSpeciesCore k := by
  classical
  induction k with
  | zero =>
    simp only [prefixEven, realize, SpeciesTree.clusters, SpeciesTree.taxa]
    decide +kernel
  | succ k ih =>
    change ((((prefixEven f k).map RootedClades.doubleSucc).graft 0 1 f).realize g).clusters = _
    rw [graft_clusters _ g f (prefixEven_taxa f g k), ih]
    rfl

private lemma prefixOdd_clusters (f g : ℝ) (k : ℕ) :
    ((prefixOdd f k).realize g).clusters = oddSpeciesCore k := by
  classical
  induction k with
  | zero =>
    simp only [prefixOdd, realize, SpeciesTree.clusters, SpeciesTree.taxa]
    decide +kernel
  | succ k ih =>
    change ((((prefixOdd f k).map RootedClades.doubleSucc).graft 0 1 f).realize g).clusters = _
    rw [graft_clusters _ g f (prefixOdd_taxa f g k), ih]
    rfl

private lemma shiftFull_root (n : ℕ) :
    (Finset.univ : Finset (Fin n)).image Fin.succ ∪ {0} =
      (Finset.univ : Finset (Fin (n + 1))) := by
  classical
  ext i
  cases i using Fin.cases <;> simp

private lemma addRoot_clusters (S : Scheme n) (g : ℝ) (hS : (S.realize g).taxa = Finset.univ) :
    (S.addRoot.realize g).clusters = insert Finset.univ
      (insert {0} (((S.realize g).clusters).image (cladeMap Fin.succ))) := by
  classical
  simp only [addRoot, realize, SpeciesTree.clusters, SpeciesTree.taxa,
    realize_taxa_map, realize_clusters_map, hS, shiftFull_root]
  ext A
  simp

end Scheme


end MultispeciesCoalescent.InternodeVariance

open MeasureTheory Finset
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

variable {n : ℕ}

private lemma completed_root_output (C : Finset (Finset (Fin n))) (hC : Finset.univ ∈ C)
    (F : Finset (Finset (Fin (n + 1))) → ℝ) :
    (∫ h, F ((C.image (cladeMap Fin.succ)) ∪ {{0}} ∪
      cladesAlong [(Finset.univ : Finset (Fin n)).image Fin.succ, {0}] h 1)
        ∂MathlibExt.Biology.PopulationGenetics.Coalescent.randomJoining 2) =
      F (insert Finset.univ (insert {0} (C.image (cladeMap Fin.succ)))) := by
  classical
  rw [integral_completed_two _ _ _ (fun _ _ ac => F ac)]
  rw [Scheme.shiftFull_root]
  have hm : (Finset.univ : Finset (Fin n)).image Fin.succ ∈ C.image (cladeMap Fin.succ) :=
    Finset.mem_image.mpr ⟨Finset.univ, hC, rfl⟩
  have hset : ∀ (D : Finset (Finset (Fin (n + 1)))) (A : Finset (Fin (n + 1))), A ∈ D →
      (D ∪ {{0}}) ∪ {A, {0}, Finset.univ} = insert Finset.univ (insert {0} D) := by
    intro D A hD
    ext E
    by_cases hE : E = A
    · subst E
      simp [hD]
    · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
  exact congrArg F (hset _ _ hm)

namespace Scheme

private lemma root_expectation_repr {Ω : Type*} [Fintype Ω] (S : Scheme n) (w : Ω → ℝ)
    (C : Ω → Finset (Finset (Fin n))) (hC : ∀ ω, Finset.univ ∈ C ω)
    (hS : ∀ K : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ,
      S.exit K = ∑ ω, w ω * K 1 [Finset.univ] (C ω))
    (F : Finset (Finset (Fin (n + 1))) → ℝ) :
    S.addRoot.expectation F = ∑ ω, w ω *
      F (insert Finset.univ (insert {0} ((C ω).image (cladeMap Fin.succ)))) := by
  classical
  change (S.map Fin.succ).exit (fun ml bl al =>
    ∫ r, F (al ∪ {{0}} ∪ cladesAlong (bl ++ [{0}]) r (ml + 1 - 1))
      ∂MathlibExt.Biology.PopulationGenetics.Coalescent.randomJoining (ml + 1)) = _
  rw [exit_map, hS]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [List.map_cons, List.map_nil, cladeMap, List.cons_append, List.nil_append,
    Nat.reduceAdd, Nat.reduceSub]
  rw [completed_root_output _ (hC ω)]

private lemma root_variance_repr {Ω : Type*} [Fintype Ω] (hn : 1 ≤ n) (S : Scheme n) (w : Ω → ℝ)
    (C : Ω → Finset (Finset (Fin n))) (hC : ∀ ω, Finset.univ ∈ C ω)
    (hS : ∀ K : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ,
      S.exit K = ∑ ω, w ω * K 1 [Finset.univ] (C ω)) (x y : Fin (n + 1)) :
    S.addRoot.variance 1 x y = FiniteWeights.variance w
      (fun ω => (RootedClades.distance (C ω) (RootedClades.endpoint x)
        (RootedClades.endpoint y) : ℝ)) := by
  classical
  have hmean : S.addRoot.expectation (fun G =>
      (WantedExt.Biology.InternodeDistanceVarianceWanted.internodeDistance G x y : ℝ)) =
      FiniteWeights.mean w (fun ω => (RootedClades.distance (C ω)
        (RootedClades.endpoint x) (RootedClades.endpoint y) : ℝ)) := by
    rw [root_expectation_repr S w C hC hS]
    simp_rw [RootedClades.distance_as_original hn _ (hC _)]
    rfl
  rw [variance_one_eq_expectation, hmean, root_expectation_repr S w C hC hS]
  simp_rw [RootedClades.distance_as_original hn _ (hC _)]
  rfl

end Scheme

private lemma even_limiting_variance_ratio (f : ℝ) (hq : 1 / 2 ≤ Real.exp (-f))
    (hq₁ : Real.exp (-f) ≤ 1) (k : ℕ) (x y : Fin (2 * k + 4)) :
    (RootedClades.distance (evenSpeciesCore k) (RootedClades.endpoint x)
      (RootedClades.endpoint y) : ℝ) / 108 ≤
      (Scheme.prefixEven f k).addRoot.variance 1 x y := by
  rw [Scheme.root_variance_repr (by omega : 1 ≤ 2 * k + 3) _ _ _
    (evenCore_full k) (even_exit f k)]
  exact even_variance_ratio (Real.exp (-f)) hq hq₁ k _ _

private lemma odd_limiting_variance_ratio (f : ℝ) (hb : OddBaseGood f)
    (hq : 1 / 2 ≤ Real.exp (-f)) (hq₁ : Real.exp (-f) ≤ 1)
    (k : ℕ) (x y : Fin (2 * k + 5)) :
    (RootedClades.distance (oddSpeciesCore k) (RootedClades.endpoint x)
      (RootedClades.endpoint y) : ℝ) / 108 ≤ (Scheme.prefixOdd f k).addRoot.variance 1 x y := by
  have hs : ∀ K, (Scheme.prefixOdd f k).exit K =
      ∑ ω : (Fin k → Fin 3) × OddBasePaths.Path, oddWeight f (Real.exp (-f)) ω *
        K 1 [Finset.univ] (oddCore k ω.1 ω.2) := by
    intro K
    simpa only [Fintype.sum_prod_type, oddWeight] using odd_exit f k K
  rw [Scheme.root_variance_repr (by omega : 1 ≤ 2 * k + 4) _ _
    (fun p : (Fin k → Fin 3) × OddBasePaths.Path => oddCore k p.1 p.2)
    (fun p => oddCore_full k p.1 p.2) hs]
  exact odd_variance_ratio f (Real.exp (-f)) hb hq hq₁ k _ _

private lemma endpoint_zero {n : ℕ} : RootedClades.endpoint (0 : Fin (n + 1)) = none := by
  simp [RootedClades.endpoint]

private lemma endpoint_succ {n : ℕ} (i : Fin n) : RootedClades.endpoint i.succ = some i := by
  have hi : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
  simp only [RootedClades.endpoint, dite_eq_right hi, Fin.pred_succ]

private lemma even_limiting_variance_far (f : ℝ) (hq : 1 / 2 ≤ Real.exp (-f))
    (hq₁ : Real.exp (-f) ≤ 1) (k : ℕ) :
    ((2 * k + 4 : ℕ) : ℝ) / 90 ≤
      (Scheme.prefixEven f k).addRoot.variance 1 (Fin.last (2 * k + 2)).succ 0 := by
  rw [Scheme.root_variance_repr (by omega : 1 ≤ 2 * k + 3) _ _ _
    (evenCore_full k) (even_exit f k), endpoint_succ, endpoint_zero]
  have h := even_variance_far (Real.exp (-f)) hq hq₁ k
  push_cast
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

private lemma odd_limiting_variance_far (f : ℝ) (hb : OddBaseGood f)
    (hq : 1 / 2 ≤ Real.exp (-f)) (hq₁ : Real.exp (-f) ≤ 1) (k : ℕ) :
    ((2 * k + 5 : ℕ) : ℝ) / 90 ≤
      (Scheme.prefixOdd f k).addRoot.variance 1 (Fin.last (2 * k + 3)).succ 0 := by
  have hs : ∀ K, (Scheme.prefixOdd f k).exit K =
      ∑ ω : (Fin k → Fin 3) × OddBasePaths.Path, oddWeight f (Real.exp (-f)) ω *
        K 1 [Finset.univ] (oddCore k ω.1 ω.2) := by
    intro K
    simpa only [Fintype.sum_prod_type, oddWeight] using odd_exit f k K
  rw [Scheme.root_variance_repr (by omega : 1 ≤ 2 * k + 4) _ _
    (fun p : (Fin k → Fin 3) × OddBasePaths.Path => oddCore k p.1 p.2)
    (fun p => oddCore_full k p.1 p.2) hs, endpoint_succ, endpoint_zero]
  have h := odd_variance_far f (Real.exp (-f)) hb hq hq₁ k
  push_cast
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith


end MultispeciesCoalescent.InternodeVariance

open MeasureTheory Finset Filter Topology
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open WantedExt.Biology.InternodeDistanceVarianceWanted
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

private lemma eventually_finite_lower {ι : Type*} [Finite ι] (V : ℝ → ι → ℝ) (L : ι → ℝ)
    (hV : ∀ i, Tendsto (fun g => V g i) atTop (𝓝 (L i))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∀ i, L i - ε < V g i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hi : ∀ i, ∀ᶠ g in atTop, L i - ε < V g i :=
    fun i => (hV i).eventually (lt_mem_nhds (by linarith : L i - ε < L i))
  have hs : ∀ s : Finset ι, ∀ᶠ g in atTop, ∀ i ∈ s, L i - ε < V g i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall (by simp)
    | @insert i s hmem ih =>
      filter_upwards [hi i, ih] with g hcurrent hrest
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hcurrent
      · exact hrest j hj
  exact (hs univ).mono (fun _ h i => h i (Finset.mem_univ _))

private lemma finite_branch_transfer {n : ℕ} (hn : 4 ≤ n) (S : Scheme n) (f : ℝ)
    (D : Fin n → Fin n → ℕ)
    (hbranch : ∀ g : ℝ, f ≤ g → WellFormed (S.realize g) ∧ (S.realize g).NonnegLengths ∧
      ShortestBranchLength (S.realize g) (fun _ => f) f)
    (hD : ∀ g : ℝ, ∀ x y, internodeDistance (S.realize g).clusters x y = D x y)
    (hpair : ∀ x y, (D x y : ℝ) / 108 ≤ S.variance 1 x y)
    (a b : Fin n) (hfar : (n : ℝ) / 90 ≤ S.variance 1 a b) :
    ∃ (T : SpeciesTree n) (pendant : Fin n → ℝ),
      WellFormed T ∧ T.NonnegLengths ∧ ShortestBranchLength T pendant f ∧
      ∀ m : ℕ, 1 ≤ m →
        (∀ x y : Fin n, (1 / 1000 : ℝ) * (internodeDistance T.clusters x y : ℝ) / (m : ℝ) ≤
          internodeVariance T m x y) ∧
        (1 / 1000 : ℝ) * (n : ℝ) / (m : ℝ) ≤
          sSup (Set.range fun p : Fin n × Fin n => internodeVariance T m p.1 p.2) := by
  classical
  have hp : ∀ᶠ g in atTop, ∀ p : Fin n × Fin n,
      S.variance 1 p.1 p.2 - 1 / 1000 < internodeVariance (S.realize g) 1 p.1 p.2 :=
    eventually_finite_lower
      (fun (g : ℝ) (p : Fin n × Fin n) => internodeVariance (S.realize g) 1 p.1 p.2)
      (fun p : Fin n × Fin n => S.variance 1 p.1 p.2)
      (fun p => S.tendsto_variance 1 p.1 p.2) (ε := 1 / 1000) (by norm_num)
  have hchoose : ∀ᶠ g : ℝ in atTop, f ≤ g ∧ ∀ p : Fin n × Fin n,
      S.variance 1 p.1 p.2 - 1 / 1000 < internodeVariance (S.realize g) 1 p.1 p.2 := by
    filter_upwards [hp, eventually_ge_atTop f] with g hgp hg
    exact ⟨hg, hgp⟩
  obtain ⟨g, hg, hgp⟩ := hchoose.exists
  rcases hbranch g hg with ⟨hWF, hNN, hshort⟩
  have hOne : ∀ x y : Fin n,
      (1 / 1000 : ℝ) * (internodeDistance (S.realize g).clusters x y : ℝ) ≤
        internodeVariance (S.realize g) 1 x y := by
    intro x y
    rw [hD]
    by_cases hd : D x y = 0
    · simp only [hd, Nat.cast_zero, mul_zero]
      unfold internodeVariance
      apply Finset.sum_nonneg
      intro sample _
      apply mul_nonneg
      · unfold geneSampleProb
        exact Finset.prod_nonneg (fun j _ => geneTreeProb_nonneg hNN _)
      · exact sq_nonneg _
    · have hd₁ : (1 : ℝ) ≤ D x y := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd)
      have hv := hgp (x, y)
      have hlim := hpair x y
      linarith
  have hFarOne : (1 / 1000 : ℝ) * (n : ℝ) ≤ internodeVariance (S.realize g) 1 a b := by
    have hv := hgp (a, b)
    have hn₄ : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨S.realize g, (fun _ => f), hWF, hNN, hshort, ?_⟩
  intro m hm
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast (Nat.zero_le 1).trans hm
  have hscale : ∀ x y, internodeVariance (S.realize g) m x y =
      internodeVariance (S.realize g) 1 x y / (m : ℝ) := internodeVariance_eq_single_div hNN m
  constructor
  · intro x y
    rw [hscale]
    exact div_le_div_of_nonneg_right (hOne x y) hmR
  · have hFarM : (1 / 1000 : ℝ) * (n : ℝ) / (m : ℝ) ≤
        internodeVariance (S.realize g) m a b := by
      rw [hscale]
      exact div_le_div_of_nonneg_right hFarOne hmR
    have hbound : BddAbove (Set.range fun p : Fin n × Fin n =>
        internodeVariance (S.realize g) m p.1 p.2) := Set.finite_range _ |>.bddAbove
    exact hFarM.trans (le_csSup hbound (Set.mem_range.mpr ⟨(a, b), rfl⟩))


end MultispeciesCoalescent.InternodeVariance

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open WantedExt.Biology.InternodeDistanceVarianceWanted
open scoped BigOperators

namespace MultispeciesCoalescent.InternodeVariance

private lemma small_length_exp {f : ℝ} (hf : 0 < f) (hlog : f ≤ Real.log 2) :
    1 / 2 ≤ Real.exp (-f) ∧ Real.exp (-f) ≤ 1 := by
  have hExp : Real.exp f ≤ 2 := by
    calc
      Real.exp f ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog
      _ = 2 := Real.exp_log (by norm_num)
  constructor
  · rw [Real.exp_neg, ← one_div]
    apply (le_div_iff₀ (Real.exp_pos f)).mpr
    linarith
  · calc
      Real.exp (-f) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero

-- A private proof of the unchanged original Wanted proposition.
private theorem complete_original_statement :
    ∃ C f₀ : ℝ, 0 < C ∧ 0 < f₀ ∧
      ∀ (n : ℕ), 4 ≤ n → ∀ (f : ℝ), 0 < f → f ≤ f₀ →
        ∃ (T : SpeciesTree n) (pendant : Fin n → ℝ),
          WellFormed T ∧ T.NonnegLengths ∧ ShortestBranchLength T pendant f ∧
          ∀ (m : ℕ), 1 ≤ m →
            (∀ x y : Fin n,
              C * (internodeDistance T.clusters x y : ℝ) / (m : ℝ) ≤
                internodeVariance T m x y) ∧
            C * (n : ℝ) / (m : ℝ) ≤
              sSup (Set.range fun p : Fin n × Fin n => internodeVariance T m p.1 p.2) := by
  obtain ⟨δ, hδ, hbase⟩ := OddBasePaths.exists_small_length_variance
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / 1000, min δ (Real.log 2), by norm_num, lt_min hδ hlog, ?_⟩
  intro n hn f hf hsmall
  have hδf : f ≤ δ := hsmall.trans (min_le_left _ _)
  have hlogf : f ≤ Real.log 2 := hsmall.trans (min_le_right _ _)
  rcases small_length_exp hf hlogf with ⟨hq, hq₁⟩
  have hb : OddBaseGood f := hbase f hf hδf
  have hpar : ∃ k : ℕ, n = 2 * k + 4 ∨ n = 2 * k + 5 := by
    refine ⟨(n - 4) / 2, ?_⟩
    have hdiv := Nat.mod_add_div (n - 4) 2
    have hmod := Nat.mod_lt (n - 4) (by decide : 0 < 2)
    omega
  obtain ⟨k, h | h⟩ := hpar
  · subst n
    let S := Scheme.prefixEven f k
    let D : Fin (2 * k + 4) → Fin (2 * k + 4) → ℕ := fun x y =>
      RootedClades.distance (evenSpeciesCore k) (RootedClades.endpoint x) (RootedClades.endpoint y)
    have hbranch : ∀ g : ℝ, f ≤ g → WellFormed (S.addRoot.realize g) ∧
        (S.addRoot.realize g).NonnegLengths ∧
          ShortestBranchLength (S.addRoot.realize g) (fun _ => f) f := by
      intro g hg
      exact ⟨Scheme.even_tree_wellFormed f g k,
        Scheme.addRoot_nonneg S f g (Scheme.prefixEven_fixedAtLeast f k) hf.le hg,
        Scheme.addRoot_shortest S f g (Scheme.prefixEven_fixedAtLeast f k) hg⟩
    have hD : ∀ g : ℝ, ∀ x y, internodeDistance (S.addRoot.realize g).clusters x y = D x y := by
      intro g x y
      rw [Scheme.addRoot_clusters S g (Scheme.prefixEven_taxa f g k), Scheme.prefixEven_clusters]
      exact RootedClades.distance_as_original (by omega) _ (evenCore_full k (fun _ => 0)) x y
    exact finite_branch_transfer hn S.addRoot f D hbranch hD
      (even_limiting_variance_ratio f hq hq₁ k) (Fin.last (2 * k + 2)).succ 0
      (even_limiting_variance_far f hq hq₁ k)
  · subst n
    let S := Scheme.prefixOdd f k
    let D : Fin (2 * k + 5) → Fin (2 * k + 5) → ℕ := fun x y =>
      RootedClades.distance (oddSpeciesCore k) (RootedClades.endpoint x) (RootedClades.endpoint y)
    have hbranch : ∀ g : ℝ, f ≤ g → WellFormed (S.addRoot.realize g) ∧
        (S.addRoot.realize g).NonnegLengths ∧
          ShortestBranchLength (S.addRoot.realize g) (fun _ => f) f := by
      intro g hg
      exact ⟨Scheme.odd_tree_wellFormed f g k,
        Scheme.addRoot_nonneg S f g (Scheme.prefixOdd_fixedAtLeast f k) hf.le hg,
        Scheme.addRoot_shortest S f g (Scheme.prefixOdd_fixedAtLeast f k) hg⟩
    have hD : ∀ g : ℝ, ∀ x y, internodeDistance (S.addRoot.realize g).clusters x y = D x y := by
      intro g x y
      rw [Scheme.addRoot_clusters S g (Scheme.prefixOdd_taxa f g k), Scheme.prefixOdd_clusters]
      exact RootedClades.distance_as_original (by omega) _ (oddSpeciesCore_full k) x y
    exact finite_branch_transfer hn S.addRoot f D hbranch hD
      (odd_limiting_variance_ratio f hb hq hq₁ k) (Fin.last (2 * k + 3)).succ 0
      (odd_limiting_variance_far f hb hq hq₁ k)


end MultispeciesCoalescent.InternodeVariance

namespace WantedExt.Biology.InternodeDistanceVarianceWanted

/-- There are universal positive constants `C` and `f₀` such that for every `n ≥ 4` and
`0 < f ≤ f₀` there is a rooted binary species tree on exactly `n` distinctly labelled leaves,
with nonnegative stored lengths and shortest branch length `f`, such that for every `m ≥ 1` and
every species pair the variance of the average internode distance from `m` independent MSC genes
is at least `C * d(x,y) / m`. Here `d` counts edges in the unrooted species topology. The maximum
variance over all pairs is also at least `C * n / m`; its supremum is a maximum because the set
of pairs is finite and nonempty.

The MSC prerequisite samples one lineage per species with pairwise coalescence rate one.
Pendant lengths are supplied separately, and the unused root value is excluded from the
minimum. No ultrametricity is assumed. All sums are finite, so no measurability or
square-integrability hypotheses are needed for these moments.

The sufficiently-small-`f` restriction follows the planned statement: the source prints
all `f > 0`, but the proof's per-block estimate is a small-`f` estimate.

Source: S. Roch, "On the Variance of Internode Distance Under the Multispecies Coalescent",
Lecture Notes in Computer Science (2018), 196–206,
https://doi.org/10.1007/978-3-030-00834-5_11; arXiv:1812.08357 (2018), Section 2,
Theorem 1, and Section 4, Lemmas 1–4, https://doi.org/10.48550/arXiv.1812.08357. -/
public theorem exists_speciesTree_internodeVariance_lower_bound :
    ∃ C f₀ : ℝ, 0 < C ∧ 0 < f₀ ∧
      ∀ (n : ℕ), 4 ≤ n → ∀ (f : ℝ), 0 < f → f ≤ f₀ →
        ∃ (T : SpeciesTree n) (pendant : Fin n → ℝ),
          WellFormed T ∧ T.NonnegLengths ∧ ShortestBranchLength T pendant f ∧
          ∀ (m : ℕ), 1 ≤ m →
            (∀ x y : Fin n,
              C * (internodeDistance T.clusters x y : ℝ) / (m : ℝ) ≤
                internodeVariance T m x y) ∧
            C * (n : ℝ) / (m : ℝ) ≤
              sSup (Set.range fun p : Fin n × Fin n => internodeVariance T m p.1 p.2) :=
  MultispeciesCoalescent.InternodeVariance.complete_original_statement

end WantedExt.Biology.InternodeDistanceVarianceWanted
