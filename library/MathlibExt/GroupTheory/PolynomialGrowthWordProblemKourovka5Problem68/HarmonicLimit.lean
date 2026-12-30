/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.WalkEnergy

/-!
# Existence of a nonconstant Lipschitz harmonic function

Correlate translates of a test function with its largest edge increment. The normalized
correlations are uniformly Lipschitz, and the small defect gives harmonicity in the limit.
-/

noncomputable section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open Filter Topology

variable {G : Type} [Group G] {m : ℕ} (P : Group.Generators G (Fin m))

private lemma shifted_sub (x s : G) (f : G →₀ ℝ) :
    shift (x * s) f - shift x f = shift x (shift s f - f) := by
  ext y
  simp [mul_assoc]

private lemma shifted_defect (x : G) (f : G →₀ ℝ) :
    ∑ s ∈ ball P 1, (shift x f - shift (x * s) f) = shift x (defect P f) := by
  ext y
  simp [defect, mul_assoc]

private lemma correlation (x : G) (f v : G →₀ ℝ) {a : ℝ} (ha : 0 ≤ a) (hv : 0 < pairing v v)
    (hf : pairing f f ≤ a ^ 2 * pairing v v) :
    |pairing (shift x f) v / pairing v v| ≤ a := by
  rw [abs_div, abs_of_pos hv, div_le_iff₀ hv]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ha hv.le)).mp
  rw [sq_abs]
  have h := pairing_sq (shift x f) v
  rw [shift_sq] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hf hv.le).trans_eq (by ring))

variable [Infinite G]

private lemma approx_harmonic (hp : P.HasPolynomialGrowth) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : G → ℝ, u 1 = 0 ∧ (∃ s ∈ ball P 1, u s = 1) ∧
      (∀ x, ∀ s ∈ ball P 1, |u (x * s) - u x| ≤ 1) ∧ ∀ x, |laplace P u x| ≤ ε := by
  let S := ball P 1
  have hs : (0 : ℝ) < S.card := Nat.cast_pos.mpr (ball_pos P 1)
  obtain ⟨f, hf⟩ := small_defect P hp (show 0 < ε ^ 2 / (S.card : ℝ) by positivity)
  let d (s : G) := shift s f - f
  obtain ⟨s, hS, hmax⟩ := S.exists_max_image (fun t => pairing (d t) (d t))
    (Finset.card_pos.mp (ball_pos P 1))
  let v := d s
  let M := pairing v v
  have h : 2 * pairing f (defect P f) ≤ S.card * M := by
    rw [← energy, ← nsmul_eq_mul]
    exact S.sum_le_card_nsmul _ _ hmax
  have hz : 0 ≤ pairing (defect P f) (defect P f) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have he : 0 < pairing f (defect P f) := pos_of_mul_pos_right (hz.trans_lt hf) (by positivity)
  have hM : 0 < M := pos_of_mul_pos_right (by linarith : 0 < (S.card : ℝ) * M) hs.le
  have hD : pairing (defect P f) (defect P f) ≤ ε ^ 2 * M := by
    apply hf.le.trans
    rw [div_mul_eq_mul_div, div_le_iff₀ hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  let u (x : G) := pairing (shift x f - f) v / M
  have step (x t : G) : u (x * t) - u x = pairing (shift x (d t)) v / M := by
    unfold u d
    rw [← sub_div, ← pairing_sub, sub_sub_sub_cancel_right, shifted_sub]
  refine ⟨u, ?_, ⟨s, hS, div_self hM.ne'⟩, ?_, ?_⟩
  · have h1 : shift 1 f = f := by ext; simp
    simp [u, h1, pairing]
  · intro x t ht
    rw [step]
    exact correlation x (d t) v zero_le_one hM (by simpa using hmax t ht)
  · intro x
    have hx : laplace P u x = -(pairing (shift x (defect P f)) v / M) := by
      unfold laplace u
      simp_rw [← sub_div, ← pairing_sub, sub_sub_sub_cancel_right]
      rw [← Finset.sum_div, ← shifted_defect, ← neg_div]
      have heq : pairing (∑ t ∈ ball P 1, (shift x f - shift (x * t) f)) v =
          ∑ t ∈ ball P 1, pairing (shift x f - shift (x * t) f) v :=
        map_sum (Finsupp.linearCombination ℝ (⇑v)) _ _
      rw [heq, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      rw [pairing_sub, pairing_sub, neg_sub]
    rw [hx, abs_neg]
    exact correlation x _ v hε.le hM hD

/-- An infinite group of polynomial growth has a nonzero normalized Lipschitz harmonic function. -/
public theorem harmonic_nontrivial (hp : P.HasPolynomialGrowth) : Nontrivial (harmonic P) := by
  have : Countable G := Function.Surjective.countable P.wordProd_surjective
  let a (n : ℕ) := (1 : ℝ) / (n + 1)
  choose u h1 hn hl he using (fun n => approx_harmonic P hp (show 0 < a n by
    unfold a; positivity))
  let I (x : G) := Set.Icc (-(P.wordLength x : ℝ)) (P.wordLength x : ℝ)
  have hb (n : ℕ) : ∀ x, u n x ∈ I x := by
    intro x
    have h := along_word P (u n) (hl n) 1 x
    rw [one_mul, h1 n, sub_zero, mul_one] at h
    exact abs_le.mp h
  obtain ⟨v, _, σ, hσ, hv⟩ :=
    (isCompact_pi_infinite (s := I) (fun _ => isCompact_Icc)).tendsto_subseq (x := u) hb
  have ht (x : G) : Tendsto (fun n => u (σ n) x) atTop (𝓝 (v x)) := tendsto_pi_nhds.mp hv x
  have hv1 : v 1 = 0 := tendsto_nhds_unique (ht 1) (by simp [h1])
  have hvL (x : G) (s : G) (hs : s ∈ ball P 1) : |v (x * s) - v x| ≤ 1 :=
    le_of_tendsto ((ht (x * s)).sub (ht x)).abs (Eventually.of_forall fun n => hl (σ n) x s hs)
  have hvh (x : G) : laplace P v x = 0 := by
    have h : Tendsto (fun n => laplace P (u (σ n)) x) atTop (𝓝 (laplace P v x)) :=
      tendsto_finsetSum _ fun s _ => (ht (x * s)).sub (ht x)
    have ha : Tendsto (a ∘ σ) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
    exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto h.abs ha
      (Eventually.of_forall fun n => he (σ n) x))
  let F (s : G) := {w : G → ℝ | w s = 1}
  have hc : IsClosed (⋃ s ∈ ball P 1, F s) := isClosed_biUnion_finset fun s _ =>
    isClosed_eq (continuous_apply s) continuous_const
  have hvn := hc.mem_of_tendsto hv (Eventually.of_forall fun n => by
    obtain ⟨s, hs, heq⟩ := hn (σ n)
    exact Set.mem_iUnion₂.mpr ⟨s, hs, heq⟩)
  obtain ⟨s, _, hs⟩ := Set.mem_iUnion₂.mp hvn
  refine ⟨⟨⟨v, hv1, hvh, 1, zero_le_one, hvL⟩, 0, fun h => ?_⟩⟩
  exact one_ne_zero ((show v s = 1 from hs).symm.trans
    (congrArg (fun g : harmonic P => g.val s) h))

end MathlibExt.GroupTheory.PolynomialGrowth
