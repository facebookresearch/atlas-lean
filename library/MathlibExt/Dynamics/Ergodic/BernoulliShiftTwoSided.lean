/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.BernoulliShift
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.Tactic.Linarith

/-!
# Two-sided Bernoulli shifts are mixing

The two-sided Bernoulli scheme with distribution `p` is the left shift `x ↦ (n ↦ x (n + 1))` on
`ℤ → S` with the product measure `Measure.infinitePi (fun _ ↦ p)`. Unlike the one-sided shift it
is invertible, so it is a measure-preserving automorphism; it is mixing.

The proof follows the one-sided case. Two cylinder events `A` and `B` constrain finitely many
coordinates; the event `σ⁻ⁿ B` constrains the coordinates of `B` translated by `n`, disjoint from
those of `A` for `n` large, so `μ (A ∩ σ⁻ⁿ B) = μ A * μ B` exactly by independence of the
coordinates. General measurable sets are approximated in measure by cylinders.

## Main results

* `twoSidedShiftEquiv`: the two-sided shift as a measurable equivalence.
* `measurePreserving_twoSidedShift`: the shift preserves the product measure.
* `isMixing_twoSidedShift`: two-sided Bernoulli shifts are mixing.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, §1.5.3 and Proposition 1.7,
  https://www.weizmann.ac.il/math/sarigo/sites/math.sarigo/files/uploads/ergodicnotes.pdf
-/

@[expose] public section

namespace MathlibExt.Dynamics.Ergodic.BernoulliShift

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Dynamics.Ergodic.Mixing
open scoped ENNReal symmDiff

variable {S : Type*} [MeasurableSpace S]

omit [MeasurableSpace S] in
/-- **The two-sided shift reads the next symbol.** For $x \colon \mathbb{Z} \to S$ and
$n \in \mathbb{Z}$, $\sigma(x)(n) = x(n + 1)$. -/
theorem twoSidedShift_apply (x : ℤ → S) (n : ℤ) : twoSidedShift x n = x (n + 1) := by
  simp only [twoSidedShift, SymbolicDynamics.FullShift.shift_apply, Int.add_comm]

omit [MeasurableSpace S] in
/-- **Iterates of the two-sided shift.** For $x \colon \mathbb{Z} \to S$, $n \in \mathbb{N}$ and
$k \in \mathbb{Z}$, $\sigma^n(x)(k) = x(k + n)$. -/
theorem twoSidedShift_iterate_apply (n : ℕ) (x : ℤ → S) (k : ℤ) :
    twoSidedShift^[n] x k = x (k + n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, twoSidedShift_apply]
    congr 1
    push_cast
    ring

/-- **The two-sided shift is measurable** for the product σ-algebra. -/
theorem measurable_twoSidedShift : Measurable (twoSidedShift (S := S)) :=
  Measurable.of_eval fun n => measurable_pi_apply (1 + n)

/-- **The two-sided shift as a measurable equivalence.** The shift
$\sigma(x)(n) = x(n + 1)$ on $S^{\mathbb{Z}}$, with inverse $x \mapsto (n \mapsto x(n - 1))$;
both maps are measurable for the product σ-algebra. -/
def twoSidedShiftEquiv : (ℤ → S) ≃ᵐ (ℤ → S) where
  toFun := twoSidedShift
  invFun := SymbolicDynamics.FullShift.shift (-1 : ℤ)
  left_inv x := by
    funext n
    simp only [twoSidedShift, SymbolicDynamics.FullShift.shift_apply]
    congr 1
    ring
  right_inv x := by
    funext n
    simp only [twoSidedShift, SymbolicDynamics.FullShift.shift_apply]
    congr 1
    ring
  measurable_toFun := measurable_twoSidedShift
  measurable_invFun := Measurable.of_eval fun n => measurable_pi_apply (-1 + n)

@[simp]
theorem coe_twoSidedShiftEquiv : ⇑(twoSidedShiftEquiv (S := S)) = twoSidedShift := rfl

/-- **The two-sided shift preserves the product measure.** For a probability measure $p$ on
$S$, the shift on $S^{\mathbb{Z}}$ preserves the product measure $p^{\mathbb{Z}}$. -/
theorem measurePreserving_twoSidedShift (p : Measure S) [IsProbabilityMeasure p] :
    MeasurePreserving twoSidedShift (Measure.infinitePi fun _ : ℤ => p)
      (Measure.infinitePi fun _ : ℤ => p) :=
  ⟨measurable_twoSidedShift,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => p) (f := fun i => 1 + i)
      (add_right_injective 1)⟩

/-- **Far-apart cylinders are independent under the two-sided shift.** Let $\mu = p^{\mathbb{Z}}$,
let $A$ be a cylinder on the finite index set $s$ and $B$ a cylinder on the finite index set $t$.
If $i < j + n$ for all $i \in s$ and $j \in t$, then
$\mu(A \cap \sigma^{-n}(B)) = \mu(A) \mu(B)$. -/
theorem measure_cylinder_inter_preimage_iterate_cylinder (p : Measure S)
    [IsProbabilityMeasure p] {s t : Finset ℤ} {T : Set (s → S)} {U : Set (t → S)}
    (hT : MeasurableSet T) (hU : MeasurableSet U) {n : ℕ}
    (hn : ∀ i ∈ s, ∀ j ∈ t, i < j + n) :
    (Measure.infinitePi fun _ : ℤ => p) (cylinder s T ∩ twoSidedShift^[n] ⁻¹' cylinder t U) =
      (Measure.infinitePi fun _ : ℤ => p) (cylinder s T) *
        (Measure.infinitePi fun _ : ℤ => p) (cylinder t U) := by
  set μ := Measure.infinitePi fun _ : ℤ => p
  set m : ℤ → MeasurableSpace (ℤ → S) := fun i => MeasurableSpace.comap (fun ω => ω i) ‹_›
  have hind : iIndep m μ :=
    (iIndepFun_iff_iIndep _ _ _).1
      (iIndepFun_infinitePi (P := fun _ : ℤ => p) (X := fun _ (x : S) => x)
        fun _ => measurable_id)
  have hle : ∀ i, m i ≤ MeasurableSpace.pi := fun i => (measurable_pi_apply i).comap_le
  set u : Set ℤ := (fun j => j + (n : ℤ)) '' (t : Set ℤ)
  have hdisj : Disjoint (s : Set ℤ) u := by
    refine Set.disjoint_left.2 fun i hi hiu => ?_
    obtain ⟨j, hj, rfl⟩ := hiu
    exact (hn _ hi j hj).ne rfl
  have hI := indep_iSup_of_disjoint hle hind hdisj
  have hA : MeasurableSet[⨆ i ∈ (s : Set ℤ), m i] (cylinder s T) := by
    have hmeas : Measurable[⨆ i ∈ (s : Set ℤ), m i] (fun (ω : ℤ → S) (i : s) => ω i) := by
      refine @Measurable.of_eval _ _ _ (⨆ i ∈ (s : Set ℤ), m i) _ _ fun i => ?_
      exact measurable_iff_comap_le.2 (le_iSup₂_of_le (f := fun j (_ : j ∈ (s : Set ℤ)) => m j)
        (i : ℤ) (Finset.mem_coe.2 i.2) le_rfl)
    exact hmeas hT
  have hC : MeasurableSet[⨆ i ∈ u, m i] (twoSidedShift^[n] ⁻¹' cylinder t U) := by
    have hmeas : Measurable[⨆ i ∈ u, m i]
        (fun (ω : ℤ → S) (i : t) => twoSidedShift^[n] ω i) := by
      refine @Measurable.of_eval _ _ _ (⨆ i ∈ u, m i) _ _ fun k => ?_
      have hk : (fun ω : ℤ → S => twoSidedShift^[n] ω k) = fun ω => ω (k + n) :=
        funext fun ω => twoSidedShift_iterate_apply n ω k
      rw [hk]
      exact measurable_iff_comap_le.2 (le_iSup₂_of_le (f := fun j (_ : j ∈ u) => m j)
        ((k : ℤ) + n) ⟨k, Finset.mem_coe.2 k.2, rfl⟩ le_rfl)
    exact hmeas hU
  rw [(Indep_iff _ _ _).1 hI _ _ hA hC,
    ((measurePreserving_twoSidedShift p).iterate n).measure_preimage
      (MeasurableSet.cylinder (α := fun _ : ℤ => S) t hU).nullMeasurableSet]

-- For reals in `[0, 1]`, a product moves by at most the sum of the moves of its factors.
private theorem abs_mul_sub_mul_le {a b a' b' : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b')
    (hb1 : b' ≤ 1) : |a' * b' - a * b| ≤ |a' - a| + |b' - b| := by
  have h : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hb0]
    exact mul_le_of_le_one_right (abs_nonneg _) hb1
  · rw [abs_mul, abs_of_nonneg ha0]
    exact mul_le_of_le_one_left (abs_nonneg _) ha1

/-- **Two-sided Bernoulli shifts are mixing.** For every probability space $(S, p)$, the
two-sided shift on $S^{\mathbb{Z}}$ with the product measure $p^{\mathbb{Z}}$ is mixing. -/
theorem isMixing_twoSidedShift (p : Measure S) [IsProbabilityMeasure p] :
    IsMixing twoSidedShift (Measure.infinitePi fun _ : ℤ => p) where
  measurePreserving := measurePreserving_twoSidedShift p
  tendsto_measure_inter_preimage A B hA hB := by
    set μ := Measure.infinitePi fun _ : ℤ => p
    rw [← ENNReal.tendsto_toReal_iff (fun n => measure_ne_top μ _)
      (ENNReal.mul_ne_top (measure_ne_top μ A) (measure_ne_top μ B))]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε4 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.2 (by linarith)
    have hgen : ∃ D : Set (Set (ℤ → S)), D.Countable ∧ D ⊆ measurableCylinders _ ∧
        μ (⋃₀ D)ᶜ = 0 :=
      ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
    obtain ⟨A', hA'C, hA'⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
      isSetRing_measurableCylinders hgen generateFrom_measurableCylinders.symm hA hε4
    obtain ⟨B', hB'C, hB'⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
      isSetRing_measurableCylinders hgen generateFrom_measurableCylinders.symm hB hε4
    obtain ⟨s, T, hT, rfl⟩ := (mem_measurableCylinders _).1 hA'C
    obtain ⟨t, U, hU, rfl⟩ := (mem_measurableCylinders _).1 hB'C
    refine ⟨(s.sup fun i => i.natAbs) + (t.sup fun j => j.natAbs) + 1, fun n hn => ?_⟩
    have hn' : ∀ i ∈ s, ∀ j ∈ t, i < j + n := by
      intro i hi j hj
      have h1 : i.natAbs ≤ s.sup fun i => i.natAbs := Finset.le_sup (f := fun i => i.natAbs) hi
      have h2 : j.natAbs ≤ t.sup fun j => j.natAbs := Finset.le_sup (f := fun j => j.natAbs) hj
      omega
    have key : μ (cylinder s T ∩ twoSidedShift^[n] ⁻¹' cylinder t U) =
        μ (cylinder s T) * μ (cylinder t U) :=
      measure_cylinder_inter_preimage_iterate_cylinder p hT hU hn'
    have hμ : MeasurePreserving (twoSidedShift^[n]) μ μ :=
      (measurePreserving_twoSidedShift p).iterate n
    have hσn : Measurable (twoSidedShift^[n] : (ℤ → S) → ℤ → S) :=
      measurable_twoSidedShift.iterate n
    have hA'm : MeasurableSet (cylinder s T) := MeasurableSet.cylinder (α := fun _ : ℤ => S) s hT
    have hB'm : MeasurableSet (cylinder t U) := MeasurableSet.cylinder (α := fun _ : ℤ => S) t hU
    have hreal : ∀ {E : Set (ℤ → S)}, μ E < ENNReal.ofReal (ε / 4) → μ.real E < ε / 4 := by
      intro E hE
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hE
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    have hdA := hreal hA'
    have hdB := hreal hB'
    -- Replacing `A` and `B` by the cylinders moves `μ (A ∩ σ⁻ⁿ B)` by at most `dA + dB`.
    have h1 : |μ.real (cylinder s T ∩ twoSidedShift^[n] ⁻¹' cylinder t U) -
        μ.real (A ∩ twoSidedShift^[n] ⁻¹' B)| ≤
          μ.real (cylinder s T ∆ A) + μ.real (cylinder t U ∆ B) := by
      refine (abs_measureReal_sub_le_measureReal_symmDiff
        (hA'm.inter (hB'm.preimage hσn)).nullMeasurableSet
        (hA.inter (hB.preimage hσn)).nullMeasurableSet).trans ?_
      have hsub : (cylinder s T ∩ twoSidedShift^[n] ⁻¹' cylinder t U) ∆
          (A ∩ twoSidedShift^[n] ⁻¹' B) ⊆
            cylinder s T ∆ A ∪ twoSidedShift^[n] ⁻¹' (cylinder t U ∆ B) := by
        intro x
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage]
        tauto
      have hpre : μ.real (twoSidedShift^[n] ⁻¹' (cylinder t U ∆ B)) =
          μ.real (cylinder t U ∆ B) := by
        rw [measureReal_def, measureReal_def,
          hμ.measure_preimage (hB'm.symmDiff hB).nullMeasurableSet]
      refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
      rw [hpre]
    have h2 : |μ.real (cylinder s T) - μ.real A| ≤ μ.real (cylinder s T ∆ A) :=
      abs_measureReal_sub_le_measureReal_symmDiff hA'm.nullMeasurableSet hA.nullMeasurableSet
    have h3 : |μ.real (cylinder t U) - μ.real B| ≤ μ.real (cylinder t U ∆ B) :=
      abs_measureReal_sub_le_measureReal_symmDiff hB'm.nullMeasurableSet hB.nullMeasurableSet
    have hkey : μ.real (cylinder s T ∩ twoSidedShift^[n] ⁻¹' cylinder t U) =
        μ.real (cylinder s T) * μ.real (cylinder t U) := by
      simp only [measureReal_def, key, ENNReal.toReal_mul]
    have h4 := abs_mul_sub_mul_le (a' := μ.real (cylinder s T)) (b := μ.real B)
      (measureReal_nonneg (μ := μ) (s := A)) (measureReal_le_one (μ := μ) (s := A))
      (measureReal_nonneg (μ := μ) (s := cylinder t U))
      (measureReal_le_one (μ := μ) (s := cylinder t U))
    rw [Real.dist_eq, ENNReal.toReal_mul]
    change |μ.real (A ∩ twoSidedShift^[n] ⁻¹' B) - μ.real A * μ.real B| < ε
    rw [hkey] at h1
    calc |μ.real (A ∩ twoSidedShift^[n] ⁻¹' B) - μ.real A * μ.real B|
        ≤ |μ.real (A ∩ twoSidedShift^[n] ⁻¹' B) -
            μ.real (cylinder s T) * μ.real (cylinder t U)| +
          |μ.real (cylinder s T) * μ.real (cylinder t U) - μ.real A * μ.real B| :=
          abs_sub_le _ _ _
      _ ≤ (μ.real (cylinder s T ∆ A) + μ.real (cylinder t U ∆ B)) +
          (μ.real (cylinder s T ∆ A) + μ.real (cylinder t U ∆ B)) := by
          rw [abs_sub_comm] at h1
          exact add_le_add h1 (h4.trans (add_le_add h2 h3))
      _ < ε := by linarith

end MathlibExt.Dynamics.Ergodic.BernoulliShift
