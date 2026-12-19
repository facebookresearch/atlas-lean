/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# Khinchin's conjecture on strong uniform distribution

A box of divisors contains a large family of indices divisible by every orbit multiplier
under consideration. Coloring divisors by pairs of dyadic scales gives a small color class.
For each interior index, all quotients by the upper half of a suitable dyadic block lie
in that class. A randomly translated arc transfers these incidence relations to the circle:
distinct indices give pairwise independent markers on the product of two circles.
Taking a union over scales yields a single open counterexample.

Source: T. F. Bloom, Erdős Problems, Problem #994, https://www.erdosproblems.com/994 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30007115 (`EP-994`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Khinchin's conjecture fixes `E` first: with 'for almost every `α`, for all `E`' the statement fails
trivially, by removing the countable orbit `{{kα} : k ≥ 1}` from `(0, 1)`. Measurable means Lebesgue
measurable (`NullMeasurableSet E volume`) and `{kα}` is `Int.fract (k α)`. Compared with the
formal-conjectures statement `ErdosProblems/994.lean` (`erdos_994`, same quantifier order over Borel
sets; its refutation implies this one; no code imported).
-/

@[expose] public section

namespace MathlibExt.Analysis.KhinchinStrongUniformDistributionErdosProblem994Wanted

open MeasureTheory

/-- Erdős Problem 994 (Khinchin's conjecture): for every Lebesgue measurable `E ⊆ (0, 1)`, for
almost every `α`, `(1/n) #{k ≤ n : {kα} ∈ E} → λ(E)`. -/
def khinchinStrongUniformDistribution : Prop :=
  ∀ E : Set ℝ, NullMeasurableSet E volume → E ⊆ Set.Ioo 0 1 →
    ∀ᵐ (α : ℝ) ∂volume, Filter.Tendsto
      (fun n : ℕ => ({k : ℕ | 1 ≤ k ∧ k ≤ n ∧ Int.fract ((k : ℝ) * α) ∈ E}.ncard : ℝ) / n)
      Filter.atTop (nhds (volume E).toReal)

open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators

-- Shrinking each exponent range by a single factor costs at most half the box.
private lemma box_product (s : Finset ℕ) (a : ℕ → ℕ) (L b : ℕ) (h : b + s.card ≤ L) :
    b * ∏ p ∈ s, ((L + 1) * a p + 1) ≤ (b + s.card) * ∏ p ∈ s, (L * a p + 1) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.card_insert_of_notMem hp] at h ⊢
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hi := ih (b + 1) (by omega)
    have hb : b ≤ L := by omega
    have hh : b * ((L + 1) * a p + 1) ≤ (b + 1) * (L * a p + 1) := by
      nlinarith [Nat.mul_le_mul_right (a p) hb]
    calc
      _ = (b * ((L + 1) * a p + 1)) * (∏ x ∈ s, ((L + 1) * a x + 1)) := by ac_rfl
      _ ≤ ((b + 1) * (L * a p + 1)) * (∏ x ∈ s, ((L + 1) * a x + 1)) :=
        Nat.mul_le_mul_right _ hh
      _ = (L * a p + 1) * ((b + 1) * _) := by ac_rfl
      _ ≤ (L * a p + 1) * ((b + 1 + s.card) * _) := Nat.mul_le_mul_left _ hi
      _ = _ := by ring

private lemma divisor_box_size (M : ℕ) (hM : 0 < M) :
    ∃ L : ℕ, (M ^ (L + 1)).divisors.card ≤ 2 * (M ^ L).divisors.card := by
  let b := M.primeFactors.card + 1
  let L := 2 * b
  have hL : L ≠ 0 := by simp [L, b]
  have form (l : ℕ) (hl : l ≠ 0) : (M ^ l).divisors.card =
      ∏ p ∈ M.primeFactors, (l * M.factorization p + 1) := by
    rw [Nat.card_divisors (pow_ne_zero _ hM.ne'), Nat.primeFactors_pow M hl, Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  refine ⟨L, ?_⟩
  rw [form _ (by omega), form _ hL]
  have hb : b + M.primeFactors.card ≤ L := by dsimp [b, L]; omega
  have h := (box_product M.primeFactors M.factorization L b hb).trans
    (Nat.mul_le_mul_right _ hb)
  have hb' : 0 < b := by dsimp [b]; omega
  apply Nat.le_of_mul_le_mul_left _ hb'
  convert h using 1
  dsimp [L]
  ring

private lemma divisor_box (K : ℕ) :
    ∃ S F : Finset ℕ, S.Nonempty ∧ F.card ≤ 2 * S.card ∧ (∀ d ∈ F, 0 < d) ∧
      ∀ j ∈ S, K ≤ j ∧ ∀ k, 0 < k → k ≤ K → ∃ d ∈ F, k * d = j := by
  let M := K.factorial
  have hM : 0 < M := Nat.factorial_pos K
  obtain ⟨L, hL⟩ := divisor_box_size M hM
  let T := (M ^ L).divisors
  refine ⟨T.image (M * ·), (M ^ (L + 1)).divisors, ?_, ?_, ?_, ?_⟩
  · apply Finset.Nonempty.image
    exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, pow_ne_zero _ hM.ne'⟩⟩
  · rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hM h)]
  · exact fun d hd ↦ Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (pow_pos hM _)
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi', -⟩ := Nat.mem_divisors.mp hi
    have hi0 := Nat.pos_of_dvd_of_pos hi' (pow_pos hM L)
    refine ⟨(Nat.self_le_factorial K).trans (Nat.le_mul_of_pos_right M hi0), ?_⟩
    intro k hk hkK
    have hkM : k ∣ M := Nat.dvd_factorial hk hkK
    obtain ⟨v, hv⟩ := hkM
    refine ⟨v * i, Nat.mem_divisors.mpr ⟨?_, pow_ne_zero _ hM.ne'⟩, by rw [hv]; ac_rfl⟩
    rw [pow_succ']
    exact Nat.mul_dvd_mul (by exact ⟨k, hv.trans (Nat.mul_comm _ _)⟩) hi'

private def color (B d : ℕ) := (Nat.log 2 d / 2) % B

-- For a particular j choose the length 2^(s+1) of the average. Every k in its upper
-- half has the same color of j/k, since its dyadic logarithm can take just two values.
private lemma color_block {B N r j : ℕ} (hr : r < B) (hj : 2 ^ (N + 2 * B + 1) ≤ j) :
    ∃ s : ℕ, N ≤ s ∧ s < N + 2 * B ∧
      ∀ k, 2 ^ s < k → k ≤ 2 ^ (s + 1) → color B (j / k) = r := by
  let e := Nat.log 2 j
  have he : N + 2 * B + 1 ≤ e := by
    simpa [e, Nat.log_pow (b := 2) (by decide)] using (Nat.log_mono_right (b := 2) hj)
  let w := e - (N + 1 + 2 * r)
  let m := 2 * B
  let s := N + w % m
  have hm : 0 < m := by dsimp [m]; omega
  have hrem := Nat.mod_lt w hm
  have hw : w % m + m * (w / m) = w := Nat.mod_add_div ..
  have hbase : e = (s + 1) + (m * (w / m) + 2 * r) := by dsimp [w, s] at *; omega
  refine ⟨s, by dsimp [s]; omega, by dsimp [s, m] at *; omega, ?_⟩
  intro k hk hk'
  have h₁ := Nat.log_mono_right (b := 2) (Nat.div_le_div_left (a := j) hk' (by omega : 0 < k))
  have h₂ := Nat.log_mono_right (b := 2)
    (Nat.div_le_div_left (a := j) hk.le (by positivity : 0 < 2 ^ s))
  rw [Nat.log_div_base_pow] at h₁ h₂
  change e - (s + 1) ≤ Nat.log 2 (j / k) at h₁
  change Nat.log 2 (j / k) ≤ e - s at h₂
  have hh : Nat.log 2 (j / k) / 2 = B * (w / m) + r := by
    change e = (s + 1) + (2 * B * (w / m) + 2 * r) at hbase
    rw [Nat.mul_assoc] at hbase
    omega
  simp [color, hh, Nat.mod_eq_of_lt hr]

private lemma small_color (B : ℕ) (hB : 0 < B) (F : Finset ℕ) :
    ∃ r < B, B * (F.filter (fun j ↦ color B j = r)).card ≤ F.card := by
  have h := Nat.mod_lt F.card hB
  have h' := Nat.mod_add_div F.card B
  have hlt : F.card < (Finset.range B).card * (F.card / B + 1) := by
    rw [Finset.card_range, Nat.mul_add, Nat.mul_one]; omega
  obtain ⟨r, hr, hc⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (f := color B) hlt
  exact ⟨r, Finset.mem_range.mp hr, (Nat.mul_le_mul_left B (by omega :
    (F.filter (fun j ↦ color B j = r)).card ≤ F.card / B)).trans (Nat.mul_div_le _ _)⟩

open MeasureTheory.Measure

private abbrev C := UnitAddCircle
private noncomputable abbrev μ : Measure C := volume
private noncomputable abbrev ν : Measure (C × C) := μ.prod μ
private local instance : IsProbabilityMeasure μ := ⟨UnitAddCircle.measure_univ⟩

private def mark (j : ℕ) (z : C × C) : C := z.1 + j • z.2

private lemma continuous_mark (j : ℕ) : Continuous (mark j) := by unfold mark; fun_prop

-- Distinct markers are independent: the two coordinates form a surjective endomorphism
-- of the two-torus, hence carry its normalized Haar measure to itself.
private lemma mark_pair {i j : ℕ} (hij : i ≠ j) :
    MeasurePreserving (fun z ↦ (mark i z, mark j z)) ν ν := by
  let f : C × C →+ C × C :=
    { toFun := fun z ↦ (mark i z, mark j z)
      map_zero' := by simp [mark]
      map_add' := by intro a b; ext <;> simp [mark] <;> abel }
  change MeasurePreserving f ν ν
  refine AddMonoidHom.measurePreserving ((continuous_mark i).prodMk (continuous_mark j)) ?_ rfl
  rintro ⟨a, b⟩
  have h : (j : ℤ) - i ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast hij.symm)
  obtain ⟨x, hx⟩ := DivisibleBy.surjective_smul C ℤ h (b - a)
  change ((j : ℤ) - i) • x = b - a at hx
  simp only [sub_smul, natCast_zsmul] at hx
  refine ⟨(a - i • x, x), Prod.ext ?_ ?_⟩
  · change a - i • x + i • x = a; abel
  · change a - i • x + j • x = b
    calc
      _ = a + (j • x - i • x) := by abel
      _ = _ := by rw [hx]; abel

private def marks (S : Finset ℕ) (I : Set C) : Set (C × C) := ⋃ j ∈ S, mark j ⁻¹' I

private lemma open_marks (S : Finset ℕ) {I : Set C} (hI : IsOpen I) : IsOpen (marks S I) :=
  isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hI.preimage (continuous_mark j)

private lemma single_mark (j : ℕ) {I : Set C} (hI : MeasurableSet I) :
    ν.real (mark j ⁻¹' I) = μ.real I := by
  have mp : MeasurePreserving (mark j) ν μ :=
    measurePreserving_fst.comp (mark_pair (Nat.ne_of_lt (Nat.lt_succ_self j)))
  exact congrArg ENNReal.toReal (mp.measure_preimage hI.nullMeasurableSet)

private lemma double_mark {i j : ℕ} (hij : i ≠ j) {I : Set C} (hI : MeasurableSet I) :
    ν.real ((mark i ⁻¹' I) ∩ (mark j ⁻¹' I)) = μ.real I * μ.real I := by
  have h := (mark_pair hij).measure_preimage (hI.prod hI).nullMeasurableSet
  change ν ((mark i ⁻¹' I) ∩ (mark j ⁻¹' I)) = _ at h
  rw [measureReal_def, h, Measure.prod_prod, ENNReal.toReal_mul]; rfl

private lemma many_marks (S : Finset ℕ) {I : Set C} (hI : IsOpen I)
    (hsize : (S.card : ℝ) * μ.real I ≤ 1 / 2) :
    S.card * μ.real I / 2 ≤ ν.real (marks S I) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [marks]
  | @insert i S hi ih =>
    have hx := measureReal_nonneg (μ := μ) (s := I)
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at hsize ⊢
    have hsmall : (S.card : ℝ) * μ.real I ≤ 1 / 2 := by nlinarith
    have hprev := ih hsmall
    have heq : marks (insert i S) I = (mark i ⁻¹' I) ∪ marks S I := by ext; simp [marks]
    have hmeas := (open_marks S hI).measurableSet
    have hadd := measureReal_union_add_inter (μ := ν) (s := mark i ⁻¹' I) hmeas
    have heq' : (mark i ⁻¹' I) ∩ marks S I = ⋃ j ∈ S, ((mark i ⁻¹' I) ∩ (mark j ⁻¹' I)) := by
      simp [marks, inter_iUnion]
    have hb := measureReal_biUnion_finset_le (μ := ν) S (fun j ↦ (mark i ⁻¹' I) ∩ (mark j ⁻¹' I))
    rw [← heq'] at hb
    have hs : (∑ j ∈ S, ν.real ((mark i ⁻¹' I) ∩ (mark j ⁻¹' I))) =
        S.card * (μ.real I * μ.real I) := by
      calc
        _ = ∑ _j ∈ S, (μ.real I * μ.real I) := Finset.sum_congr rfl fun j hj ↦
          double_mark (i := i) (j := j) (fun e ↦ hi (e ▸ hj)) hI.measurableSet
        _ = _ := by simp
    rw [hs] at hb
    rw [single_mark _ hI.measurableSet] at hadd
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_right hsmall hx]

private lemma large_slice (A : Set (C × C)) (hA : MeasurableSet A) (h : 1 / 4 ≤ ν.real A) :
    ∃ t : C, 1 / 8 ≤ μ.real (Prod.mk t ⁻¹' A) := by
  by_contra! hbad
  have he (t : C) : μ (Prod.mk t ⁻¹' A) ≤ ENNReal.ofReal (1 / 8) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hbad t).le
  have hv : ν A ≤ ENNReal.ofReal (1 / 8) := by
    rw [Measure.prod_apply hA]
    calc
      _ ≤ ∫⁻ _t : C, ENNReal.ofReal (1 / 8) ∂μ := lintegral_mono he
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal (by norm_num)] at this
  change (1 : ℝ) / 4 ≤ (ν A).toReal at h
  linarith

private lemma sliced_mark_size {j : ℕ} (hj : 0 < j) (t : C) {I : Set C} (hI : IsOpen I) :
    μ.real (Prod.mk t ⁻¹' (mark j ⁻¹' I)) = μ.real I := by
  have mp := (measurePreserving_add_left μ t).comp (measurePreserving_zsmul μ
    (show (j : ℤ) ≠ 0 by exact_mod_cast hj.ne'))
  change (μ ((fun x : C ↦ t + j • x) ⁻¹' I)).toReal = (μ I).toReal
  simpa only [Function.comp_def, natCast_zsmul] using
    congrArg ENNReal.toReal (mp.measure_preimage hI.measurableSet.nullMeasurableSet)

private lemma slices_size (D : Finset ℕ) (hp : ∀ j ∈ D, 0 < j) (t : C) {I : Set C} (hI : IsOpen I) :
    μ.real (Prod.mk t ⁻¹' marks D I) ≤ D.card * μ.real I := by
  classical
  simp only [marks, preimage_iUnion]
  refine (measureReal_biUnion_finset_le (μ := μ) D _).trans_eq ?_
  calc
    _ = ∑ _j ∈ D, μ.real I := Finset.sum_congr rfl fun j hj ↦ sliced_mark_size (hp j hj) t hI
    _ = _ := by simp

private lemma finite_block (N B : ℕ) (hB : 0 < B) :
    ∃ A E : Set C, IsOpen A ∧ IsOpen E ∧ 1 / 8 ≤ μ.real A ∧ μ.real E ≤ 1 / B ∧
      ∀ x ∈ A, ∃ s ≥ N, ∀ k, 2 ^ s < k → k ≤ 2 ^ (s + 1) → k • x ∈ E := by
  classical
  let K := 2 ^ (N + 2 * B + 1)
  obtain ⟨S, F, hS, hF, hpos, hdiv⟩ := divisor_box K
  obtain ⟨r, hr, hD⟩ := small_color B hB F
  let D := F.filter (fun j ↦ color B j = r)
  let w : ℝ := 1 / (2 * S.card)
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hc1 : 1 ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hw : 0 < w := by dsimp [w]; positivity
  have hw1 : w ≤ 1 := by dsimp [w]; apply (div_le_one₀ (by positivity)).mpr; linarith
  have hcw : (S.card : ℝ) * w = 1 / 2 := by dsimp [w]; field_simp
  let I := Metric.ball (0 : C) (w / 2)
  have hI : IsOpen I := Metric.isOpen_ball
  have hmI : μ.real I = w := by
    change (volume (Metric.ball (0 : C) (w / 2))).toReal = w
    rw [measure_congr AddCircle.closedBall_ae_eq_ball.symm, AddCircle.volume_closedBall,
      show 2 * (w / 2) = w by ring, min_eq_right hw1, ENNReal.toReal_ofReal hw.le]
  have hmany := many_marks S hI (by rw [hmI, hcw])
  rw [hmI, hcw] at hmany
  obtain ⟨t, ht⟩ := large_slice (marks S I) (open_marks S hI).measurableSet (by linarith)
  let sec (T : Finset ℕ) := Prod.mk t ⁻¹' marks T I
  have hopen (T : Finset ℕ) : IsOpen (sec T) :=
    (open_marks T hI).preimage (continuous_const.prodMk continuous_id)
  refine ⟨sec S, sec D, hopen _, hopen _, ht, ?_, ?_⟩
  · have hmass := slices_size D (fun j hj ↦ hpos j (Finset.mem_filter.mp hj).1) t hI
    rw [hmI] at hmass
    have hratio : (D.card : ℝ) * B ≤ 2 * S.card := by
      exact_mod_cast (show D.card * B ≤ 2 * S.card by rw [Nat.mul_comm]; exact hD.trans hF)
    apply (le_div_iff₀ (by exact_mod_cast hB : (0 : ℝ) < B)).mpr
    calc
      μ.real (sec D) * ↑B ≤ ((D.card : ℝ) * w) * B := by gcongr
      _ = ((D.card : ℝ) * B) * w := by ring
      _ ≤ (2 * S.card) * w := mul_le_mul_of_nonneg_right hratio hw.le
      _ = 1 := by linarith [show (2 * (S.card : ℝ)) * w = 2 * (S.card * w) by ring]
  · intro x hx
    change (t, x) ∈ ⋃ j ∈ S, mark j ⁻¹' I at hx
    obtain ⟨j, hj, hmark⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hKj, hsplit⟩ := hdiv j hj
    obtain ⟨s, hs, hs', hcol⟩ := color_block hr hKj
    refine ⟨s, hs, ?_⟩
    intro k hk hk'
    have hk0 : 0 < k := by omega
    have hkK : k ≤ K := hk'.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : s + 1 ≤ N + 2 * B + 1))
    obtain ⟨d, hd, hkd⟩ := hsplit k hk0 hkK
    have hd' : j / k = d := by rw [← hkd, Nat.mul_div_cancel_left _ hk0]
    have hdD : d ∈ D := Finset.mem_filter.mpr ⟨hd, hd' ▸ hcol k hk hk'⟩
    change (t, k • x) ∈ ⋃ d ∈ D, mark d ⁻¹' I
    apply Set.mem_iUnion₂.mpr ⟨d, hdD, ?_⟩
    simpa only [Set.mem_preimage, mark, smul_smul, Nat.mul_comm d k, hkd] using
      (show t + j • x ∈ I from hmark)

private abbrev proj : ℝ → C := (↑)
private noncomputable abbrev ρ : Measure ℝ := volume.restrict (Ioc 0 1)

private lemma proj_mp : MeasurePreserving proj ρ μ := by
  simpa [ρ] using UnitAddCircle.measurePreserving_mk 0

private lemma proj_fract (α : ℝ) (k : ℕ) : proj (Int.fract ((k : ℝ) * α)) = k • proj α := by
  rw [← nsmul_eq_mul]
  exact AddCircle.coe_fract _

private lemma ae_nonzero : ∀ᵐ α ∂ρ, ∀ k : ℕ, 0 < k → k • proj α ≠ 0 := by
  suffices h : ∀ᵐ x ∂μ, ∀ k : ℕ, 0 < k → k • x ≠ 0 from proj_mp.quasiMeasurePreserving.ae h
  rw [ae_all_iff]
  intro k
  by_cases hk : 0 < k
  · have mp := Measure.measurePreserving_zsmul μ (show (k : ℤ) ≠ 0 by exact_mod_cast hk.ne')
    simpa [hk] using mp.quasiMeasurePreserving.ae (μ.ae_ne (0 : C))
  · simp [hk]

private lemma count_half (E : Set ℝ) (α : ℝ) (l : ℕ) (hl : 0 < l)
    (hh : ∀ k, l < k → k ≤ 2 * l → Int.fract ((k : ℝ) * α) ∈ E) :
    (1 : ℝ) / 2 ≤
      ({k : ℕ | 1 ≤ k ∧ k ≤ 2 * l ∧ Int.fract ((k : ℝ) * α) ∈ E}.ncard : ℝ) / (2 * l : ℕ) := by
  let T := {k : ℕ | 1 ≤ k ∧ k ≤ 2 * l ∧ Int.fract ((k : ℝ) * α) ∈ E}
  have hf : T.Finite := (finite_Iic (2 * l)).subset (fun _ h ↦ h.2.1)
  have hs : (Finset.Ioc l (2 * l) : Set ℕ) ⊆ T := by
    intro k hk
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hk
    exact ⟨by omega, h₂, hh k h₁ h₂⟩
  have hn := Set.ncard_le_ncard hs hf
  rw [Set.ncard_coe_finset, Nat.card_Ioc, show 2 * l - l = l by omega] at hn
  apply (le_div_iff₀ (by positivity)).mpr
  push_cast
  change 1 / 2 * (2 * (l : ℝ)) ≤ (T.ncard : ℝ)
  linarith [show (l : ℝ) ≤ T.ncard by exact_mod_cast hn]

private lemma union_bound (E : ℕ → Set C)
    (hs : ∀ m, μ.real (E m) ≤ 1 / (↑(8 * 2 ^ m : ℕ) : ℝ)) :
    μ (⋃ m, E m) ≤ ENNReal.ofReal (1 / 4) := by
  have he (m : ℕ) : μ (E m) ≤ (8 : ℝ≥0∞)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ m := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      one_div, mul_comm] using hs m
  calc
    _ ≤ ∑' m, μ (E m) := measure_iUnion_le _
    _ ≤ ∑' m : ℕ, (8 : ℝ≥0∞)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ m := tsum_le_tsum he
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
        ← ENNReal.ofReal_toReal (show (8 : ℝ≥0∞)⁻¹ * 2 ≠ ⊤ by finiteness)]
      norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

private lemma positive_tails (A : ℕ → Set C) (hA : ∀ m, IsOpen (A m))
    (hm : ∀ m, 1 / 8 ≤ μ.real (A m)) :
    let P := ⋂ N : ℕ, ⋃ m ≥ N, A m
    MeasurableSet P ∧ μ P ≠ 0 := by
  let T (N : ℕ) := ⋃ m ≥ N, A m
  have hT (N) : IsOpen (T N) := isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ hA m
  have hanti : Antitone T := fun a b hab x hx ↦ by
    obtain ⟨m, hmb, hm'⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨m, hab.trans hmb, hm'⟩
  change MeasurableSet (⋂ N, T N) ∧ μ (⋂ N, T N) ≠ 0
  refine ⟨MeasurableSet.iInter fun n ↦ (hT n).measurableSet, ?_⟩
  rw [hanti.measure_iInter (fun n ↦ (hT n).measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  apply ne_of_gt (lt_of_lt_of_le (by positivity : 0 < ENNReal.ofReal (1 / 8)) (le_iInf ?_))
  intro n
  calc
    _ ≤ μ (A n) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A n))]; exact ENNReal.ofReal_le_ofReal (hm n)
    _ ≤ μ (T n) := measure_mono (fun x hx ↦ mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩)

/--
**Negation of Khinchin's conjecture on strong uniform distribution, as a statement.**
This is the statement that there is a Lebesgue measurable set $E \subseteq (0, 1)$ for which it is
not true that, for almost every $\alpha$,
$\frac1n \#\{1 \le k \le n : \{k\alpha\} \in E\} \to \lambda(E)$ as $n \to \infty$, where
$\lambda(E)$ is the Lebesgue measure of $E$ and $\{k\alpha\}$ the fractional part of $k\alpha$.

Source claims: T. F. Bloom, *Erdős Problems*, Problem #994: "Let $E\subseteq (0,1)$ be a meaurable
subset with Lebesgue measure $\lambda(E)$. Is it true that, for almost all $\alpha$,
$\lim_{n\to \infty}\frac{1}{n}\sum_{1\leq k\leq n}1_{\{k\alpha \}\in E}=\lambda(E)$ for all $E$?" "A
conjecture of Khintchine [Kh23]." "In fact this is false, and was disproved by Marstrand [Ma70]."
The Erdős problem database, entry 994, records "Marstrand’s negative answer in the fixed-set
quantifier order: one Borel set fails for almost every parameter alpha".

Source: T. F. Bloom, *Erdős Problems*, Problem #994, <https://www.erdosproblems.com/994>; J. M.
Marstrand, On Khinchin's conjecture about strong uniform distribution, Proc. London Math. Soc. (3)
21 (1970), 540–556, as stated in K. Chan and R. Nair, Problems in strong uniform distribution, §1,
Theorem 2, p. 2 (a $G_\delta$ set $B \subseteq [0, 1)$ whose upper and lower averages are $1$ and
$0$ almost everywhere), <https://livrepository.liverpool.ac.uk/2018939/1/SUDSurvey.pdf>;
teorth/erdosproblems, data/problems.yaml at commit 5b5a9d2e7a22f04d66590a1a666d89fa15043d7c, entry
994, formal_status.note.
-/
public theorem khinchinStrongUniformDistribution_refuted :
    ¬ khinchinStrongUniformDistribution := by
  classical
  intro h
  choose A E hA hE hmass hsmall hhit using fun m : ℕ ↦ finite_block m (8 * 2 ^ m) (by positivity)
  let U := ⋃ m, E m
  let V := proj ⁻¹' U ∩ Ioo 0 1
  have hU : IsOpen U := isOpen_iUnion hE
  have hp : Measurable proj := proj_mp.measurable
  have hV : MeasurableSet V := (hU.measurableSet.preimage hp).inter measurableSet_Ioo
  have hμV : volume V ≤ ENNReal.ofReal (1 / 4) := by
    have heq := proj_mp.measure_preimage hU.measurableSet.nullMeasurableSet
    rw [show ρ = volume.restrict (Ioc 0 1) by rfl,
      Measure.restrict_apply (hU.measurableSet.preimage hp)] at heq
    exact (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self)).trans
      (heq.le.trans (union_bound E hsmall))
  have hlt : (volume V).toReal < 1 / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμV
    rw [ENNReal.toReal_ofReal (by norm_num)] at this
    linarith
  obtain ⟨hPm, hP⟩ := positive_tails A hA hmass
  let P := ⋂ N : ℕ, ⋃ m ≥ N, A m
  have hρ : ρ (proj ⁻¹' P) ≠ 0 := by rwa [proj_mp.measure_preimage hPm.nullMeasurableSet]
  obtain ⟨α, hα, hnz, hc⟩ := exists_mem_of_measure_ne_zero_of_ae hρ
    (ae_restrict_of_ae (ae_nonzero.and (ae_restrict_of_ae (h V hV.nullMeasurableSet
      inter_subset_right))))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hc.eventually_lt_const hlt)
  obtain ⟨m, hm, ha⟩ := mem_iUnion₂.mp (mem_iInter.mp (show proj α ∈ P from hα) M)
  obtain ⟨s, hs, hks⟩ := hhit m _ ha
  let l : ℕ := 2 ^ s
  have hpow : 2 ^ (s + 1) = 2 * l := by rw [pow_succ']
  have hh : ∀ k, l < k → k ≤ 2 * l → Int.fract ((k : ℝ) * α) ∈ V := by
    intro k hk hk'
    have hx := hks k hk (hpow ▸ hk')
    refine ⟨?_, ?_, Int.fract_lt_one _⟩
    · change proj (Int.fract ((k : ℝ) * α)) ∈ U
      rw [proj_fract]
      exact mem_iUnion.mpr ⟨m, hx⟩
    · apply lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm ?_)
      intro hz
      apply hnz k (by omega)
      rw [← proj_fract, hz]; rfl
  have hMl : M ≤ 2 * l := by
    have : s < l := Nat.lt_two_pow_self
    omega
  exact (not_lt_of_ge (count_half V α l (by dsimp [l]; positivity) hh)) (hM _ hMl)

end MathlibExt.Analysis.KhinchinStrongUniformDistributionErdosProblem994Wanted
