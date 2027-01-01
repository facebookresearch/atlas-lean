/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Cells
import MathlibExt.MeasureTheory.Measure.MomentDeterminacy
import Mathlib.Probability.Moments.Variance

/-!
# Moments as coordinates on the space of states

On the compact state space, finitely many positive moments detect any prescribed separation.
The same moments identify the initial law by independence and boundedness.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- Two states with equal moments of every positive integral order coincide, by
`MeasureTheory.measure_eq_of_forall_integral_pow_eq` and normalization. -/
public lemma state_ext {μ ν : State}
    (h : ∀ a : ℕ, pairing (fun z => z ^ (a + 1)) μ = pairing (fun z => z ^ (a + 1)) ν) :
    μ = ν := by
  apply LevyProkhorov.toMeasure_injective
  apply ProbabilityMeasure.toMeasure_injective
  refine measure_eq_of_forall_integral_pow_eq _ _ ?_
  rintro (_ | a)
  · simp
  · exact h a

private lemma finite_tests {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × {r : ℝ // 0 < r}), ∀ μ ν : State, ε < dist μ ν →
      ∃ i ∈ S, i.2.val < dist (pairing (fun z => z ^ (i.1 + 1)) μ)
        (pairing (fun z => z ^ (i.1 + 1)) ν) := by
  let M := fun a : ℕ => pairing (fun z => z ^ (a + 1))
  have hm (a) : Continuous (M a) := continuous_pairing (by fun_prop)
  let K := {p : State × State | ε ≤ dist p.1 p.2}
  let U := fun i : ℕ × {r : ℝ // 0 < r} =>
    {p : State × State | i.2.val < dist (M i.1 p.1) (M i.1 p.2)}
  have hc : IsCompact K :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  have ho (i) : IsOpen (U i) := isOpen_lt continuous_const
    (((hm i.1).comp continuous_fst).dist ((hm i.1).comp continuous_snd))
  have hcov : K ⊆ ⋃ i, U i := by
    rintro ⟨μ, ν⟩ hμν
    have hne : μ ≠ ν := dist_pos.mp (hε.trans_le hμν)
    have h : ¬ ∀ a : ℕ, M a μ = M a ν := fun he => hne (state_ext he)
    obtain ⟨a, ha⟩ := not_forall.mp h
    obtain ⟨r, hr, hr'⟩ := exists_between (dist_pos.mpr ha)
    exact mem_iUnion.mpr ⟨(a, ⟨r, hr⟩), hr'⟩
  obtain ⟨S, hS⟩ := hc.elim_finite_subcover U ho hcov
  refine ⟨S, fun μ ν h => ?_⟩
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hS (show (μ, ν) ∈ K from h.le))
  exact ⟨i, hi, hi'⟩

/-- If the initial positions are independent with common law `ν`, the squared error of
the empirical moment of positive order `a + 1` relative to the corresponding moment of `ν`
has expectation at most `1/m` under the given probability measure. -/
public theorem initial_mse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m n : ℕ+} (X : Ω → Configuration m n) (ν : State)
    (hi : iIndepFun (fun i ω => position n (X ω i)) P)
    (hl : ∀ i, HasLaw (fun ω => position n (X ω i)) ν.toMeasure P) (a : ℕ) :
    (∫ ω, (obs (fun z => z ^ (a + 1)) (X ω) - pairing (fun z => z ^ (a + 1)) ν) ^ 2 ∂P) ≤
      (m : ℝ)⁻¹ := by
  let F := fun x : unitInterval => (x : ℝ) ^ (a + 1)
  let V := fun i ω => F (position n (X ω i))
  have hm : 0 < (m : ℝ) := by exact_mod_cast m.pos
  have hF : Measurable F := (show Continuous F from continuous_subtype_val.pow _).measurable
  have hv (i ω) : V i ω ∈ Icc (0 : ℝ) 1 := by
    have hx := (position n (X ω i)).property
    exact ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
  have hvm (i) : AEMeasurable (V i) P := hF.comp_aemeasurable (hl i).aemeasurable
  have hmem (i) : MemLp (V i) 2 P := MemLp.of_bound (hvm i).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hv i ω).1]
      exact (hv i ω).2)
  have hmean (i) : (∫ ω, V i ω ∂P) = pairing (fun z => z ^ (a + 1)) ν :=
    (hl i).integral_comp hF.aestronglyMeasurable
  let Z := fun ω => (∑ i, V i) ω * (m : ℝ)⁻¹
  have hZ : AEMeasurable Z P := by
    unfold Z
    simp only [Finset.sum_apply]
    have hs := memLp_finsetSum Finset.univ (fun i _ => hmem i)
    exact hs.aestronglyMeasurable.aemeasurable.mul_const _
  have hE : (∫ ω, Z ω ∂P) = pairing (fun z => z ^ (a + 1)) ν := by
    simp only [Z, Finset.sum_apply]
    rw [integral_mul_const, integral_finsetSum _ (fun i _ => (hmem i).integrable (by norm_num))]
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have he (ω) : obs (fun z => z ^ (a + 1)) (X ω) = Z ω := by
    simp only [Z, Finset.sum_apply, V, F, obs_eq, Fintype.expect_eq_sum_div_card,
      Fintype.card_fin, div_eq_mul_inv]
  simp_rw [he, ← hE]
  rw [← variance_eq_integral hZ]
  unfold Z
  rw [variance_mul_const, IndepFun.variance_sum (fun i _ => hmem i)
    (fun _ _ _ _ hij => (hi.indepFun hij).comp hF hF)]
  have hvar (i) : variance (V i) P ≤ 1 :=
    (variance_le_sq_of_bounded (Eventually.of_forall (hv i)) (hvm i)).trans (by norm_num)
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun i _ => hvar i))
    (by positivity : 0 ≤ ((m : ℝ)⁻¹) ^ 2)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- For nonnegative `w, σ, ρ`, both sizes tending to infinity and `q/p → θ`, on each `[0,L]`
the empirical states have probability eventually at most `η > 0` of separating by more than
`ε > 0` at some two times less than `δ` apart, for a suitable `δ > 0`. -/
public theorem state_modulus {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {p q : ℕ → ℕ+} {w θ σ ρ : ℝ} (E : (k : ℕ) → Evolution (p k) (q k) w σ ρ (P k))
    (hw : 0 ≤ w) (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ)
    (hp : Tendsto (fun k => (p k : ℕ)) atTop atTop)
    (hq : Tendsto (fun k => (q k : ℕ)) atTop atTop)
    (hr : Tendsto (fun k => (q k : ℝ) / (p k : ℝ)) atTop (𝓝 θ))
    (L : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ k in atTop,
      (P k).real (oscillation (fun t ω => empirical (p k) (q k) ((E k).X t ω)) L δ ε) ≤ η := by
  obtain ⟨S, hS⟩ := finite_tests hε
  let B := fun (i : ℕ × {r : ℝ // 0 < r}) (k : ℕ) (δ : ℝ) =>
    oscillation (fun t ω => obs (fun z => z ^ (i.1 + 1)) ((E k).X t ω)) L δ i.2.val
  have aux (U : Finset (ℕ × {r : ℝ // 0 < r})) (b : ℝ) (hb : 0 < b) :
      ∃ δ > 0, ∀ᶠ k in atTop, (P k).real (⋃ i ∈ U, B i k δ) ≤ b := by
    classical
    induction U using Finset.induction_on generalizing b with
    | empty => exact ⟨1, zero_lt_one, Eventually.of_forall fun k => by simpa using hb.le⟩
    | @insert i U _ ih =>
      obtain ⟨d, hd, hu⟩ := ih (b / 2) (half_pos hb)
      obtain ⟨d', hd', hi⟩ := scalar_modulus E hw hσ hρ hp hq hr
        (f := fun z => z ^ (i.1 + 1)) (by fun_prop) L i.2.property (half_pos hb)
      refine ⟨min d d', lt_min hd hd', ?_⟩
      filter_upwards [hu, hi] with k hk hk'
      have mono (j) {x y : ℝ} (hxy : x ≤ y) : B j k x ⊆ B j k y := by
        rintro ω ⟨s, hs, t, ht, hst, hd⟩
        exact ⟨s, hs, t, ht, hst.trans_le hxy, hd⟩
      rw [Finset.set_biUnion_insert]
      refine (measureReal_union_le _ _).trans ((add_le_add
        ((measureReal_mono (mono i (min_le_right d d')) (measure_ne_top (P k) _)).trans hk')
        ((measureReal_mono ?_ (measure_ne_top (P k) _)).trans hk)).trans_eq (add_halves b))
      exact iUnion₂_mono fun j _ => mono j (min_le_left d d')
  obtain ⟨δ, hδ, hb⟩ := aux S η hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hb] with k hk
  refine (measureReal_mono ?_ (measure_ne_top (P k) _)).trans hk
  rintro ω ⟨s, hs, t, ht, hst, hd⟩
  obtain ⟨i, hi, h⟩ := hS _ _ hd
  exact mem_iUnion₂.mpr ⟨i, hi, s, hs, t, ht, hst, h⟩

end Domains.Biology.PopulationGenetics.TwoScaleSelection
