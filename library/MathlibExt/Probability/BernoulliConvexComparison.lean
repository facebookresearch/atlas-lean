/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Bernoulli variables maximize a convex function of a bounded sum

Let $f : Z \to [0, 1]$ be measurable, $D$ a probability law on $Z$ with $p = \mathbb{E}_D f$, and
$S$ a sample of $n$ independent draws from $D$. For every function $\psi$ convex and continuous
on $[0, n]$ (`integral_convex_sum_le`),

$$
\mathbb{E}\, \psi\Big(\sum_j f(S_j)\Big) \le
  \sum_{k=0}^{n} \binom{n}{k} p^k (1 - p)^{n - k} \psi(k),
$$

the expectation of $\psi$ at a binomial variable with $n$ trials and success probability $p$:
among variables with values in $[0, 1]$ and mean $p$, the Bernoulli variables make the
expectation of a convex function of the sum largest. The proof is by induction on $n$: for
$t \in [0, 1]$, $\psi(k + t) \le (1 - t)\psi(k) + t\psi(k + 1)$, and Pascal's rule collects the
terms.

## References

* A. Maurer, *A note on the PAC Bayesian theorem*, arXiv:cs/0411099 (2004).
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963).
-/

public section

open MeasureTheory Real Finset

namespace MathlibExt.Probability

/-! ### The convex comparison -/

-- Pascal's rule for the binomial weights against a function of the count.
private theorem sum_binomial_succ (n : ℕ) (p : ℝ) (ψ : ℝ → ℝ) :
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) *
        ((1 - p) * ψ j + p * ψ (j + 1)) =
      ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) * ψ j := by
  set q := 1 - p with hq
  have hL : ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ j * q ^ (n - j) *
        (q * ψ j + p * ψ (j + 1)) =
      ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ j * q ^ (n + 1 - j) * ψ j +
        ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ (j + 1) * q ^ (n - j) * ψ (j + 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show n + 1 - j = n - j + 1 by omega, pow_succ, pow_succ]
    ring
  have hR : ∑ j ∈ range (n + 2), ((n + 1).choose j : ℝ) * p ^ j * q ^ (n + 1 - j) * ψ j =
      ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ (j + 1) * q ^ (n - j) * ψ (j + 1) +
        (∑ j ∈ range (n + 1), (n.choose (j + 1) : ℝ) * p ^ (j + 1) * q ^ (n - j) * ψ (j + 1) +
          q ^ (n + 1) * ψ 0) := by
    rw [sum_range_succ', ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ', show n + 1 - (j + 1) = n - j by omega]
      push_cast
      ring
    · simp
  have hA : ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ j * q ^ (n + 1 - j) * ψ j =
      ∑ j ∈ range (n + 1), (n.choose (j + 1) : ℝ) * p ^ (j + 1) * q ^ (n - j) * ψ (j + 1) +
        q ^ (n + 1) * ψ 0 := by
    have h := sum_range_succ (fun j ↦ (n.choose j : ℝ) * p ^ j * q ^ (n + 1 - j) * ψ j) (n + 1)
    rw [Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero] at h
    rw [← h, sum_range_succ']
    congr 1
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [show n + 1 - (j + 1) = n - j by omega]
      push_cast
      ring
    · simp
  rw [hL, hR, hA]
  ring

-- The bound for one coordinate: `E ψ(f + k) ≤ (1 - p) ψ(k) + p ψ(k + 1)`.
private theorem integral_le_two_point {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    [IsProbabilityMeasure D] {f : Z → ℝ} (hf : Measurable f) (h01 : ∀ z, f z ∈ Set.Icc 0 1)
    {ψ : ℝ → ℝ} {a : ℝ} (hψ : ConvexOn ℝ (Set.Icc a (a + 1)) ψ)
    (hψc : ContinuousOn ψ (Set.Icc a (a + 1))) :
    ∫ z, ψ (a + f z) ∂D ≤ (1 - ∫ z, f z ∂D) * ψ a + (∫ z, f z ∂D) * ψ (a + 1) := by
  have hint1 : Integrable f D := Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ h01)
  have hcomp : Continuous fun x ↦ ψ (Set.projIcc a (a + 1) (by linarith) x) :=
    hψc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x ↦
      (Set.projIcc a (a + 1) _ x).2
  have heq : ∀ z, ψ (a + f z) = ψ (Set.projIcc a (a + 1) (by linarith) (a + f z)) := fun z ↦ by
    rw [Set.projIcc_of_mem _ ⟨by linarith [(h01 z).1], by linarith [(h01 z).2]⟩]
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hψc).isBounded.exists_norm_le
  have hm2 : Measurable fun z ↦ ψ (a + f z) := by
    rw [show (fun z ↦ ψ (a + f z)) = fun z ↦ ψ (Set.projIcc a (a + 1) (by linarith) (a + f z))
      from funext heq]
    exact hcomp.measurable.comp (measurable_const.add hf)
  have hint2 : Integrable (fun z ↦ ψ (a + f z)) D :=
    Integrable.of_bound hm2.aestronglyMeasurable C (ae_of_all _ fun z ↦
      hC _ ⟨a + f z, ⟨by linarith [(h01 z).1], by linarith [(h01 z).2]⟩, rfl⟩)
  have hpt : ∀ z, ψ (a + f z) ≤ (1 - f z) * ψ a + f z * ψ (a + 1) := fun z ↦ by
    have h := hψ.2 (show a ∈ Set.Icc a (a + 1) from ⟨le_rfl, by linarith⟩)
      (show a + 1 ∈ Set.Icc a (a + 1) from ⟨by linarith, le_rfl⟩)
      (show (0 : ℝ) ≤ 1 - f z by linarith [(h01 z).2]) (h01 z).1 (by ring)
    simp only [smul_eq_mul] at h
    rwa [show (1 - f z) * a + f z * (a + 1) = a + f z by ring] at h
  calc ∫ z, ψ (a + f z) ∂D ≤ ∫ z, ((1 - f z) * ψ a + f z * ψ (a + 1)) ∂D :=
        integral_mono hint2 (((integrable_const 1).sub hint1).mul_const _ |>.add
          (hint1.mul_const _)) hpt
    _ = (1 - ∫ z, f z ∂D) * ψ a + (∫ z, f z ∂D) * ψ (a + 1) := by
        rw [integral_add (f := fun z ↦ (1 - f z) * ψ a) (g := fun z ↦ f z * ψ (a + 1))
          (((integrable_const 1).sub hint1).mul_const _) (hint1.mul_const _),
          integral_mul_const, integral_mul_const,
          integral_sub (f := fun _ ↦ (1 : ℝ)) (g := f) (integrable_const 1) hint1,
          integral_const, probReal_univ, one_smul]

/-- **Bernoulli variables maximize the expectation of a convex function of a bounded sum: for a
probability law $D$ on $Z$, a measurable $f : Z \to [0, 1]$ with $p = \mathbb{E}_D f$, an integer
$n \ge 0$ and a function $\psi$ convex and continuous on $[0, n]$, a sample $S$ of $n$
independent draws from $D$ satisfies
$\mathbb{E}\, \psi(\sum_j f(S_j)) \le \sum_{k=0}^{n} \binom{n}{k} p^k (1 - p)^{n - k} \psi(k)$.**
The right-hand side is the expectation of $\psi$ at a binomial variable with $n$ trials and
success probability $p$.

Source: in substance, A. Maurer, *A note on the PAC Bayesian theorem*, arXiv:cs/0411099
(2004). -/
theorem integral_convex_sum_le {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    [IsProbabilityMeasure D] {f : Z → ℝ} (hf : Measurable f) (h01 : ∀ z, f z ∈ Set.Icc 0 1)
    (n : ℕ) {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Set.Icc (0 : ℝ) n) ψ)
    (hψc : ContinuousOn ψ (Set.Icc (0 : ℝ) n)) :
    ∫ S, ψ (∑ j, f (S j)) ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (∫ z, f z ∂D) ^ k *
        (1 - ∫ z, f z ∂D) ^ (n - k) * ψ k := by
  induction n generalizing ψ with
  | zero =>
    simp
  | succ n ih =>
    set p := ∫ z, f z ∂D with hp
    -- The integrand on the product of the first coordinate and the others.
    have hcomp : Continuous fun x ↦ ψ (Set.projIcc 0 ((n + 1 : ℕ) : ℝ) (by positivity) x) :=
      hψc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x ↦
        (Set.projIcc _ _ _ x).2
    have hsum01 : ∀ (k : ℕ) (T : Fin k → Z), ∑ j, f (T j) ∈ Set.Icc (0 : ℝ) k := fun k T ↦
      ⟨Finset.sum_nonneg fun j _ ↦ (h01 _).1, by
        calc ∑ j, f (T j) ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (h01 _).2
          _ = k := by simp⟩
    set g : Z × (Fin n → Z) → ℝ := fun q ↦ ψ (f q.1 + ∑ j, f (q.2 j)) with hg
    have hgeq : ∀ q : Z × (Fin n → Z), g q =
        ψ (Set.projIcc 0 ((n + 1 : ℕ) : ℝ) (by positivity) (f q.1 + ∑ j, f (q.2 j))) := fun q ↦ by
      have h1 := hsum01 n q.2
      rw [hg, Set.projIcc_of_mem]
      push_cast
      exact ⟨by linarith [(h01 q.1).1, h1.1], by linarith [(h01 q.1).2, h1.2]⟩
    have hgm : Measurable g := by
      have : Measurable fun q : Z × (Fin n → Z) ↦ f q.1 + ∑ j, f (q.2 j) :=
        (hf.comp measurable_fst).add (Finset.measurable_sum _ fun j _ ↦
          hf.comp ((measurable_pi_apply j).comp measurable_snd))
      rw [show g = fun q ↦ ψ (Set.projIcc 0 ((n + 1 : ℕ) : ℝ) (by positivity)
        (f q.1 + ∑ j, f (q.2 j))) from funext hgeq]
      exact hcomp.measurable.comp this
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hψc).isBounded.exists_norm_le
    have hgb : ∀ q, ‖g q‖ ≤ C := fun q ↦ by
      have h1 := hsum01 n q.2
      refine hC _ ⟨f q.1 + ∑ j, f (q.2 j), ⟨by linarith [(h01 q.1).1, h1.1], ?_⟩, rfl⟩
      push_cast
      linarith [(h01 q.1).2, h1.2]
    have hpres := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ D) 0
    have hsplit : ∫ S, ψ (∑ j, f (S j)) ∂(Measure.pi fun _ : Fin (n + 1) ↦ D) =
        ∫ q, g q ∂(D.prod (Measure.pi fun _ : Fin n ↦ D)) := by
      rw [← hpres.integral_comp' (g := g)]
      refine integral_congr_ae (ae_of_all _ fun S ↦ ?_)
      simp only [hg, Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth, Fin.succAbove_zero]
    rw [hsplit, integral_prod g (Integrable.of_bound hgm.aestronglyMeasurable C
      (ae_of_all _ hgb))]
    -- The inner integral, by the induction hypothesis.
    have hinner : ∀ z, ∫ T, g (z, T) ∂(Measure.pi fun _ : Fin n ↦ D) ≤
        ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * ψ (f z + k) :=
      fun z ↦ by
        have hz := h01 z
        have hsub : Set.Icc (0 : ℝ) n ⊆ (fun s ↦ f z + s) ⁻¹' Set.Icc 0 ((n + 1 : ℕ) : ℝ) :=
          fun s hs ↦ ⟨by simp only; linarith [hs.1, hz.1], by
            simp only
            push_cast
            linarith [hs.2, hz.2]⟩
        exact ih ((hψ.translate_right (f z)).subset hsub (convex_Icc (0 : ℝ) n))
          (hψc.comp (continuous_const.add continuous_id).continuousOn (fun s hs ↦ hsub hs))
    -- Each term, by convexity between `k` and `k + 1`.
    have hterm : ∀ k ∈ range (n + 1),
        ∫ z, ψ (f z + k) ∂D ≤ (1 - p) * ψ k + p * ψ (k + 1) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hk' : (k : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      have hsub : Set.Icc (k : ℝ) (k + 1) ⊆ Set.Icc 0 ((n + 1 : ℕ) : ℝ) := Set.Icc_subset_Icc
        (Nat.cast_nonneg k) hk'
      have h := integral_le_two_point D hf h01 (a := k) (hψ.subset hsub (convex_Icc _ _))
        (hψc.mono hsub)
      simpa only [add_comm] using h
    have hintk : ∀ k ∈ range (n + 1), Integrable (fun z ↦ ψ (f z + k)) D := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hk1 : (k : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hmem : ∀ z, f z + k ∈ Set.Icc 0 ((n + 1 : ℕ) : ℝ) := fun z ↦
        ⟨by linarith [(h01 z).1], by linarith [(h01 z).2]⟩
      have heq : (fun z ↦ ψ (f z + k)) = fun z ↦
          ψ (Set.projIcc 0 ((n + 1 : ℕ) : ℝ) (by positivity) (f z + k)) := funext fun z ↦ by
        rw [Set.projIcc_of_mem _ (hmem z)]
      refine Integrable.of_bound ?_ C (ae_of_all _ fun z ↦ hC _ ⟨f z + k, hmem z, rfl⟩)
      rw [heq]
      exact (hcomp.measurable.comp (hf.add measurable_const)).aestronglyMeasurable
    have hint_inner : Integrable (fun z ↦ ∫ T, g (z, T) ∂(Measure.pi fun _ : Fin n ↦ D)) D :=
      (Integrable.of_bound hgm.aestronglyMeasurable C (ae_of_all _ hgb)).integral_prod_left
    calc ∫ z, ∫ T, g (z, T) ∂(Measure.pi fun _ : Fin n ↦ D) ∂D
        ≤ ∫ z, ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
            ψ (f z + k) ∂D :=
          integral_mono hint_inner (integrable_finsetSum _ fun k hk ↦
            (hintk k hk).const_mul _) hinner
      _ = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
            ∫ z, ψ (f z + k) ∂D := by
          rw [integral_finsetSum _ fun k hk ↦ (hintk k hk).const_mul _]
          exact sum_congr rfl fun k _ ↦ integral_const_mul _ _
      _ ≤ ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
            ((1 - p) * ψ k + p * ψ (k + 1)) := by
          refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hterm k hk) ?_
          have hp1 : p ≤ 1 := by
            have h := integral_mono (μ := D)
              (Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ h01))
              (integrable_const (1 : ℝ)) fun z ↦ (h01 z).2
            simpa using h
          have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨integral_nonneg fun z ↦ (h01 z).1, hp1⟩
          have : (0 : ℝ) ≤ 1 - p := by linarith [hp01.2]
          have := hp01.1
          positivity
      _ = _ := by
          rw [sum_binomial_succ]

end MathlibExt.Probability
