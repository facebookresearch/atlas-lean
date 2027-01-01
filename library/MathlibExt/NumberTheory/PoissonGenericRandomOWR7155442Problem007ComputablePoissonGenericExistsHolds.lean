/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PoissonGenericRandomOWR7155442Problem007Defs
public import Mathlib.Computability.RE
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.List.GetD
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Poisson generic sequences

This module proves `computablePoissonGenericExists_holds`: there is a computable binary sequence
that is Poisson generic. Becher asked for one (Oberwolfach Reports 18 (2021), no. 21, question (1));
Álvarez, Becher and Mereb proved that such sequences exist (IMRN 2023, Theorem 2).

The sequence is built explicitly, one bit at a time. For a word length `n`, a start `j` and a count
`k`, the *prediction* at time `t` is the fraction of ways to fill the window `j, …, j + n - 1`
(keeping the bits fixed before `t`) for which the word there has already occurred exactly `k` times
before `j`. The *debt* of `(n, k)` at time `t` adds up how far these predictions have moved since
each start `j` was reached, and the *energy* is the sum of the squared debts, weighted by `(2/3)^n`.
Each new bit is the one that gives the lower energy. Both choices are compared through an integer
score, so the bit rule, and hence the whole sequence, is primitive recursive.

The proof then runs as follows.

* The two possible next bits change each prediction by amounts that average to zero, so the greedy
  choice raises the energy by at most a fixed constant per bit. Hence the energy is at most linear
  in `t`.
* This bound makes the sequence *calibrated*: on scales `i ≤ L 2^n`, the indicator that the word at
  `j` has occurred exactly `k` times before stays, on average, close to its forecast.
* Calibration makes the sequence *balanced*: for each `k`, the share of words occurring more than
  `k` times among the first `i` starts follows the Euler scheme, with step `2^{-n}`, of the
  differential equations satisfied by the Poisson tails.
* A stability estimate for that scheme turns balance into the Poisson limits that
  `IsPoissonGeneric` asks for.

## References

* V. Becher, open problems session, in *Computability Theory*, Oberwolfach Reports **18** (2021),
  no. 21, pp. 1178–1179, question (1), DOI 10.4171/OWR/2021/21.
* N. Álvarez, V. Becher and M. Mereb, *Poisson generic sequences*, Int. Math. Res. Not. IMRN 2023,
  no. 24, 20970–20987, Theorem 2, DOI 10.1093/imrn/rnac234, arXiv:2202.01632.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PoissonGenericRandomOWR7155442Problem007Wanted

open Filter Topology

section Helpers

-- The helpers that are not private are shared with `PoissonGenericRandomOWR7155442Problem007`.
-- `mesh n` is the weight `2⁻ⁿ` of one word, `hit` and `forecast` are what `Calibrated` compares,
-- `cost` bounds the mean rise of `energy` per bit, `score x t` is `6 ^ t * energy x t`, and
-- `readBits l` continues the string `l` with `false`.

noncomputable section

private def mass (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * t ^ k / k.factorial

private def tail : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun t => tail k t - mass k t

private lemma mass_continuous (k : ℕ) : Continuous (mass k) := by
  unfold mass
  fun_prop

private lemma tail_initial (k : ℕ) : tail (k + 1) 0 = 0 := by
  induction k with
  | zero => simp [tail, mass]
  | succ k ih =>
    rw [tail]
    change tail (k + 1) 0 - mass (k + 1) 0 = 0
    rw [ih]
    simp [mass]

private lemma tail_deriv (k : ℕ) (t : ℝ) : HasDerivAt (tail (k + 1)) (mass k t) t := by
  have he := (hasDerivAt_id' t).neg.exp
  induction k with
  | zero =>
    simpa [tail, mass] using he.const_sub 1
  | succ k ih =>
    have hd := (he.mul ((hasDerivAt_id' t).pow (k + 1))).div_const
      ((k + 1).factorial : ℝ)
    rw [tail]
    convert ih.sub hd using 1
    · rfl
    simp [mass, Nat.factorial_succ]
    field_simp
    ring

def mesh (n : ℕ) : ℝ := 1 / 2 ^ n

private lemma mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

private lemma mesh_limit : Tendsto mesh atTop (𝓝 0) := by
  unfold mesh
  simpa [one_div] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
      (by norm_num : (2 : ℝ)⁻¹ < 1)

private def freq (x : ℕ → Bool) (n i k : ℕ) : ℝ :=
  ((Finset.univ.filter fun w : Fin n → Bool => occurrences x i n w = k).card : ℝ) / 2 ^ n

private def empirical (x : ℕ → Bool) (n i : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => empirical x n i k - freq x n i k

private lemma empirical_initial (x : ℕ → Bool) (n k : ℕ) : empirical x n 0 (k + 1) = 0 := by
  induction k with
  | zero =>
    simp [empirical, freq, occurrences]
  | succ k ih =>
    rw [empirical, ih]
    simp [freq, occurrences]

private def discrepancy (x : ℕ → Bool) (n i k : ℕ) : ℝ :=
  empirical x n i (k + 1) - mesh n * ∑ j ∈ Finset.range i, freq x n j k

@[no_expose] def Balanced (x : ℕ → Bool) : Prop :=
  ∀ k : ℕ, ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ i : ℕ, i * mesh n ≤ L → |discrepancy x n i k| ≤ ε

private lemma slope_bound (k : ℕ) (L ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : ℕ, (↑i + 1) * mesh n ≤ L →
      ∃ v : ℝ, |v - mass k (i * mesh n)| ≤ ε ∧
        tail (k + 1) ((↑i + 1) * mesh n) =
          tail (k + 1) (i * mesh n) + mesh n * v := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      ((mass_continuous k).continuousOn (s := Set.Icc 0 L))) ε hε
  filter_upwards [mesh_limit.eventually (gt_mem_nhds hδ)] with n hn
  intro i hi
  have hp := mesh_pos n
  have hab : i * mesh n < (↑i + 1) * mesh n := by linarith
  obtain ⟨c, ⟨hc, hc'⟩, eq⟩ := exists_hasDerivAt_eq_slope (tail (k + 1)) (mass k) hab
    (continuous_iff_continuousAt.mpr fun t => (tail_deriv k t).continuousAt).continuousOn
    (fun t _ => tail_deriv k t)
  refine ⟨mass k c, ?_, ?_⟩
  · have h₀ : 0 ≤ i * mesh n := by positivity
    rw [← Real.dist_eq]
    exact (hu c ⟨h₀.trans hc.le, hc'.le.trans hi⟩ _ ⟨h₀, hab.le.trans hi⟩
      (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc)]; linarith)).le
  · rw [eq_div_iff (sub_pos.mpr hab).ne'] at eq
    linarith

-- Removing the cumulative discrepancy turns the recurrence into a convex combination.
private lemma stability {a b d h ε : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1)
    (ha : |a| ≤ 3 * ε) (hb : |b| ≤ ε) (hd : |d| ≤ ε) {e : ℝ} (he : |e| ≤ ε) :
    |(1 - h) * a + h * (b - d - e)| ≤ 3 * ε := by
  have hbd : |b - d - e| ≤ 3 * ε := by
    linarith [abs_sub b d, abs_sub (b - d) e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg (sub_nonneg.mpr hh')]
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hh'),
    mul_le_mul_of_nonneg_left hbd hh]

private lemma tail_bound {x : ℕ → Bool} (hx : Balanced x) (L : ℝ) (hL : 0 < L)
    (k : ℕ) : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : ℕ, i * mesh n ≤ L →
      |empirical x n i k - tail k (i * mesh n)| ≤ ε := by
  induction k with
  | zero =>
    intro ε hε
    exact Eventually.of_forall fun n i _ => by simpa [empirical, tail] using hε.le
  | succ k ih =>
    intro ε hε
    have hp : 0 < ε / 4 := by positivity
    filter_upwards [ih _ hp, hx k L hL _ hp, slope_bound k L _ hp,
      mesh_limit.eventually (gt_mem_nhds zero_lt_one)] with n hprev hd hs hn
    have hm := mesh_pos n
    have aux : ∀ i : ℕ, i * mesh n ≤ L →
        |empirical x n i (k + 1) - tail (k + 1) (i * mesh n) - discrepancy x n i k| ≤
          3 * (ε / 4) := by
      intro i
      induction i with
      | zero =>
        intro _
        simp [discrepancy, empirical_initial, tail_initial, hp.le]
      | succ i hi =>
        rw [Nat.cast_succ]
        intro hil
        have hil' : i * mesh n ≤ L := by linarith
        obtain ⟨v, hv, eq⟩ := hs i hil
        have hb := stability hm.le hn.le (hi hil') (hprev i hil') (hd i hil') hv
        rw [eq]
        convert hb using 2
        unfold discrepancy
        simp only [Finset.sum_range_succ, empirical, tail]
        ring
    intro i hi
    have ha := abs_le.mp (aux i hi)
    have hb := abs_le.mp (hd i hi)
    rw [abs_le]
    constructor <;> linarith

private lemma grid_le (L : ℝ) (hL : 0 < L) (n : ℕ) :
    (⌊L * 2 ^ n⌋₊ : ℝ) * mesh n ≤ L := by
  rw [mesh, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

private lemma grid_limit (L : ℝ) (hL : 0 < L) :
    Tendsto (fun n : ℕ => (⌊L * 2 ^ n⌋₊ : ℝ) * mesh n) atTop (𝓝 L) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n => L - mesh n) atTop (𝓝 L) by
      simpa using (tendsto_const_nhds (x := L)).sub mesh_limit)
    tendsto_const_nhds ?_ (grid_le L hL)
  intro n
  change L - mesh n ≤ (⌊L * 2 ^ n⌋₊ : ℝ) * mesh n
  rw [sub_le_iff_le_add, ← add_one_mul, mesh, ← div_eq_mul_one_div,
    le_div_iff₀ (by positivity)]
  exact (Nat.lt_floor_add_one _).le

lemma generic_of_balanced {x : ℕ → Bool} (hx : Balanced x) : IsPoissonGeneric x := by
  intro L hL k
  have ht := ((mass_continuous k).tendsto L).comp (grid_limit L hL)
  change Tendsto (fun n => freq x n ⌊L * 2 ^ n⌋₊ k) atTop (𝓝 (mass k L))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε / 3 := by positivity
  filter_upwards [tail_bound hx L hL k _ hp, tail_bound hx L hL (k + 1) _ hp,
    Metric.tendsto_nhds.mp ht _ hp] with n ha hb hc
  specialize ha _ (grid_le L hL n)
  specialize hb _ (grid_le L hL n)
  simp only [empirical, tail] at hb
  rw [Function.comp_apply, Real.dist_eq, abs_lt] at hc
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [abs_le.mp ha, abs_le.mp hb]


private def block (x : ℕ → Bool) (n i : ℕ) : Fin n → Bool := fun j => x (i + j)

private lemma occurrences_step (x : ℕ → Bool) (n i : ℕ) (w : Fin n → Bool) :
    occurrences x (i + 1) n w =
      occurrences x i n w + if block x n i = w then 1 else 0 := by
  unfold occurrences
  rw [Finset.range_add_one, Finset.filter_insert]
  simp only [block, funext_iff]
  split <;> simp

private lemma empirical_eq (x : ℕ → Bool) (n i k : ℕ) :
    empirical x n i k =
      (∑ w : Fin n → Bool, if k ≤ occurrences x i n w then (1 : ℝ) else 0) * mesh n := by
  induction k with
  | zero =>
    simp [empirical, mesh]
  | succ k ih =>
    rw [empirical, ih]
    unfold freq
    rw [div_eq_mul_one_div, ← Finset.sum_boole, ← mesh, ← sub_mul, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> norm_num <;> omega

@[no_expose] def hit (x : ℕ → Bool) (n i k : ℕ) : ℝ :=
  if occurrences x i n (block x n i) = k then 1 else 0

private lemma empirical_sum (x : ℕ → Bool) (n i k : ℕ) :
    empirical x n i (k + 1) = mesh n * ∑ j ∈ Finset.range i, hit x n j k := by
  induction i with
  | zero => simp [empirical_initial]
  | succ i ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, ← sub_eq_iff_eq_add', empirical_eq,
      empirical_eq, ← sub_mul, ← Finset.sum_sub_distrib, mul_comm (mesh n)]
    congr 1
    rw [Finset.sum_eq_single (block x n i)]
    · rw [occurrences_step, ite_eq_left rfl]
      unfold hit
      split_ifs <;> norm_num <;> omega
    · intro w _ hw
      simp [occurrences_step, Ne.symm hw]
    · simp

-- Fill in a candidate next word before testing earlier starts that overlap it.
private def extend (x : ℕ → Bool) (i : ℕ) {n : ℕ} (w : Fin n → Bool) (j : ℕ) : Bool :=
  if j < i then x j else if h : j - i < n then w ⟨j - i, h⟩ else false

private lemma extend_match_unique (x : ℕ → Bool) {i j n : ℕ} (hj : j < i)
    {w v : Fin n → Bool} (hw : block (extend x i w) n j = w)
    (hv : block (extend x i v) n j = v) : w = v := by
  funext r
  suffices ∀ a : ℕ, ∀ ha : a < n, w ⟨a, ha⟩ = v ⟨a, ha⟩ from this r r.isLt
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    rw [← congrFun hw ⟨a, ha⟩, ← congrFun hv ⟨a, ha⟩]
    simp only [block, extend]
    split
    · rfl
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact ih _ (by omega) _

@[no_expose] def forecast (x : ℕ → Bool) (n i k : ℕ) : ℝ :=
  ((Finset.univ.filter fun w : Fin n → Bool =>
    occurrences (extend x i w) i n w = k).card : ℝ) / 2 ^ n

private lemma forecast_error (x : ℕ → Bool) (n i k : ℕ) :
    |forecast x n i k - freq x n i k| ≤ 2 * n * mesh n := by
  classical
  let S (j : ℕ) := insert (block x n j)
    (Finset.univ.filter fun w : Fin n → Bool => block (extend x i w) n j = w)
  let E := (Finset.Ico (i - n) i).biUnion S
  have hE : E.card ≤ n * 2 := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.Ico (i - n) i, 2 := by
        apply Finset.sum_le_sum
        intro j hj
        refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
        apply Finset.card_le_one.mpr
        intro w hw v hv
        exact extend_match_unique x (Finset.mem_Ico.mp hj).2
          (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hv).2
      _ ≤ _ := by simp; omega
  have heq (w : Fin n → Bool) (hw : w ∉ E) :
      occurrences (extend x i w) i n w = occurrences x i n w := by
    unfold occurrences
    congr 1
    apply Finset.filter_congr
    intro j hj
    by_cases h : i - n ≤ j
    · have hn : w ∉ S j := fun hm => hw (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_Ico.mpr ⟨h, Finset.mem_range.mp hj⟩, hm⟩)
      constructor
      · intro he
        exact (hn (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, funext he⟩))).elim
      · intro he
        exact (hn (Finset.mem_insert.mpr (Or.inl (funext he).symm))).elim
    · have hl (r : Fin n) : j + r.val < i := by omega
      simp [extend, hl]
  let A := Finset.univ.filter fun w : Fin n → Bool => occurrences (extend x i w) i n w = k
  let B := Finset.univ.filter fun w : Fin n → Bool => occurrences x i n w = k
  have ha : A ⊆ B ∪ E := by
    intro w hw
    by_cases h : w ∈ E
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (by simpa [A, B, heq w h] using hw)
  have hb : B ⊆ A ∪ E := by
    intro w hw
    by_cases h : w ∈ E
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (by simpa [A, B, heq w h] using hw)
  have hab := (Finset.card_le_card ha).trans (Finset.card_union_le _ _)
  have hba := (Finset.card_le_card hb).trans (Finset.card_union_le _ _)
  change |(A.card : ℝ) / 2 ^ n - B.card / 2 ^ n| ≤ _
  rw [← sub_div, div_eq_mul_one_div, abs_mul, ← mesh, abs_of_pos (mesh_pos n)]
  apply mul_le_mul_of_nonneg_right _ (mesh_pos n).le
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast (show B.card ≤ A.card + 2 * n by omega)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show A.card ≤ 2 * n + B.card by omega)

def Calibrated (x : ℕ → Bool) : Prop :=
  ∀ k : ℕ, ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ i : ℕ, i * mesh n ≤ L →
      |mesh n * ∑ j ∈ Finset.range i, (hit x n j k - forecast x n j k)| ≤ ε

lemma balanced_of_calibrated {x : ℕ → Bool} (hx : Calibrated x) : Balanced x := by
  intro k L hL ε hε
  have ht : Tendsto (fun n : ℕ => L * (2 * n * mesh n)) atTop (𝓝 0) := by
    simp only [mul_assoc, mesh, one_div, ← inv_pow]
    simpa using ((tendsto_pow_const_mul_const_pow_of_lt_one 1
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).const_mul 2).const_mul L
  filter_upwards [hx k L hL _ (half_pos hε),
    ht.eventually (gt_mem_nhds (half_pos hε))] with n hc hn
  intro i hi
  have hf : |mesh n * ∑ j ∈ Finset.range i, (forecast x n j k - freq x n j k)| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos (mesh_pos n)]
    apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (mesh_pos n).le)
    have hs := Finset.sum_le_sum (s := Finset.range i)
      (fun j _ => forecast_error x n j k)
    refine (mul_le_mul_of_nonneg_left hs (mesh_pos n).le).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc, mul_comm (mesh n)]
    exact (mul_le_mul_of_nonneg_right hi (by have := mesh_pos n; positivity)).trans hn.le
  have ha := (abs_add_le _ _).trans (add_le_add (hc i hi) hf)
  rw [add_halves, ← mul_add, ← Finset.sum_add_distrib] at ha
  simp only [sub_add_sub_cancel, Finset.sum_sub_distrib, mul_sub] at ha
  rw [discrepancy, empirical_sum]
  exact ha

-- Average the hit indicator over the still unknown bits of the word starting at j.
private def fill (x : ℕ → Bool) (j t : ℕ) {n : ℕ} (w : Fin n → Bool) (a : ℕ) : Bool :=
  if a < t then x a else if h : a - j < n then w ⟨a - j, h⟩ else false

private def count (x : ℕ → Bool) (n j k t : ℕ) : ℕ :=
  ∑ w : Fin n → Bool,
    if occurrences (fill x j t w) j n (block (fill x j t w) n j) = k then 1 else 0

private def prediction (x : ℕ → Bool) (n j k t : ℕ) : ℝ :=
  count x n j k t * mesh n

private lemma prediction_sum (x : ℕ → Bool) (n j k t : ℕ) :
    prediction x n j k t =
      (∑ w : Fin n → Bool, hit (fill x j t w) n j k) * mesh n := by
  simp [prediction, count, hit]

private lemma prediction_bounds (x : ℕ → Bool) (n j k t : ℕ) :
    prediction x n j k t ∈ Set.Icc (0 : ℝ) 1 := by
  have hc : count x n j k t ≤ 2 ^ n := by
    unfold count
    rw [Finset.sum_boole]
    exact (Finset.card_filter_le _ _).trans (by simp)
  rw [prediction, mesh, ← div_eq_mul_one_div]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hc)⟩

private lemma prediction_start (x : ℕ → Bool) (n j k : ℕ) :
    prediction x n j k j = forecast x n j k := by
  have he (w : Fin n → Bool) : block (fill x j j w) n j = w := by
    funext a
    simp [block, fill]
  simp only [prediction, count, he, Finset.sum_boole, mesh, ← div_eq_mul_one_div]
  rfl

private lemma hit_congr {x y : ℕ → Bool} {n j : ℕ} (k : ℕ)
    (h : ∀ a < j + n, x a = y a) : hit x n j k = hit y n j k := by
  have hb : block x n j = block y n j := funext fun a => h _ (by omega)
  have ho : occurrences x j n (block y n j) = occurrences y j n (block y n j) := by
    unfold occurrences
    congr 1
    apply Finset.filter_congr
    intro i hi
    replace hi := Finset.mem_range.mp hi
    exact forall_congr' fun a => by rw [h _ (by omega)]
  rw [hit, hit, hb, ho]

private lemma prediction_end (x : ℕ → Bool) (n j k t : ℕ) (h : j + n ≤ t) :
    prediction x n j k t = hit x n j k := by
  have he (w : Fin n → Bool) : hit (fill x j t w) n j k = hit x n j k :=
    hit_congr k fun a ha => by simp [fill, ha.trans_le h]
  rw [prediction_sum]
  simp [he, mesh, mul_comm]

private lemma prediction_congr {x y : ℕ → Bool} {t : ℕ} (h : ∀ a < t, x a = y a)
    (n j k : ℕ) : prediction x n j k t = prediction y n j k t := by
  have he (w : Fin n → Bool) : fill x j t w = fill y j t w := by
    funext a
    unfold fill
    split
    · exact h _ ‹_›
    · rfl
  simp only [prediction_sum, he]

private lemma prediction_step {x y z : ℕ → Bool} {t : ℕ} (hy : ∀ a < t, y a = x a)
    (hz : ∀ a < t, z a = x a) (hne : y t ≠ z t) (n j k : ℕ) (hj : j ≤ t) :
    prediction y n j k (t + 1) + prediction z n j k (t + 1) =
      2 * prediction x n j k t := by
  by_cases ht : j + n ≤ t
  · rw [prediction_end _ _ _ _ _ (by omega), prediction_end _ _ _ _ _ (by omega),
      prediction_end _ _ _ _ _ ht, hit_congr (x := y) (y := x) k (fun a ha => hy a (by omega)),
      hit_congr (x := z) (y := x) k (fun a ha => hz a (by omega)), two_mul]
  let r : Fin n := ⟨t - j, by omega⟩
  let flip (w : Fin n → Bool) := fun b => if b = r then !w b else w b
  have inv : Function.Involutive flip := by
    intro w
    funext b
    by_cases h : b = r <;> simp [flip, h]
  let f (w : Fin n → Bool) := hit (fill x j t w) n j k
  have hm (u : ℕ → Bool) (hu : ∀ a < t, u a = x a) (w v : Fin n → Bool)
      (hr : u t = v r) (hv : ∀ b ≠ r, w b = v b) :
      fill u j (t + 1) w = fill x j t v := by
    funext a
    unfold fill
    rcases lt_trichotomy a t with ha | ha | ha
    · simp [ha, hu a ha, ha.trans (Nat.lt_succ_self t)]
    · subst a
      simpa [r, show t - j < n by omega] using hr
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      split
      · exact hv _ (by intro he; have := congrArg Fin.val he; simp [r] at this; omega)
      · rfl
  have hd (w : Fin n → Bool) :
      hit (fill y j (t + 1) w) n j k + hit (fill z j (t + 1) w) n j k = f w + f (flip w) := by
    have he (b : Fin n) (hb : b ≠ r) : w b = flip w b := by simp [flip, hb]
    unfold f
    have hn (a b : Bool) (h : a ≠ b) : a = !b := by
      cases a <;> cases b <;> trivial
    have heq (a b c : Bool) (h : a ≠ b) (h' : a ≠ c) : b = c := by
      cases a <;> cases b <;> cases c <;> trivial
    by_cases hw : y t = w r
    · rw [hm y hy w w hw (fun _ _ => rfl),
        hm z hz w (flip w) (by simpa [flip, ← hw] using hn _ _ (Ne.symm hne)) he]
    · rw [hm z hz w w (heq _ _ _ hne hw) (fun _ _ => rfl),
        hm y hy w (flip w) (by simpa [flip] using hn _ _ hw) he, add_comm]
  simp only [prediction_sum, ← add_mul, ← Finset.sum_add_distrib, hd]
  rw [Finset.sum_add_distrib, show (∑ w, f (flip w)) = ∑ w, f w from Equiv.sum_comp inv.toPerm f]
  change _ = 2 * ((∑ w, f w) * mesh n)
  ring

@[no_expose] def debt (x : ℕ → Bool) (t n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t, if n ≤ j then
    prediction x n j k t - prediction x n j k j else 0

lemma debt_inactive (x : ℕ → Bool) (t n k : ℕ) (h : t ≤ n) :
    debt x t n k = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  rw [ite_eq_right (not_le.mpr ((Finset.mem_range.mp hj).trans_le h))]

private lemma debt_step {x y : ℕ → Bool} {t : ℕ} (hy : ∀ a < t, y a = x a) (n k : ℕ) :
    debt y (t + 1) n k - debt x t n k =
      ∑ j ∈ Finset.range (t + 1), if n ≤ j then
        prediction y n j k (t + 1) - prediction x n j k t else 0 := by
  have he : debt x t n k = ∑ j ∈ Finset.range (t + 1), if n ≤ j then
      prediction x n j k t - prediction x n j k j else 0 := by
    simp [Finset.sum_range_succ, debt]
  rw [he, debt, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [prediction_congr (x := y) (y := x) (t := j) (fun a ha => hy a (by omega))]
  split <;> ring

private lemma unit_diff {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a - b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private lemma sum_last_bound (t n : ℕ) (f : ℕ → ℝ)
    (hb : ∀ j < t, |f j| ≤ 1) (hz : ∀ j < t, j + n ≤ t → f j = 0) :
    |∑ j ∈ Finset.range t, f j| ≤ n := by
  rw [← Finset.sum_subset (show Finset.Ico (t - n) t ⊆ Finset.range t from
    fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) (by
      intro j hj hn
      simp only [Finset.mem_Ico, Finset.mem_range] at hj hn
      exact hz j hj (by omega))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun j hj => hb j (Finset.mem_Ico.mp hj).2)).trans ?_)
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  exact_mod_cast (show t - (t - n) ≤ n by omega)

private lemma debt_square {x y z : ℕ → Bool} {t : ℕ} (hy : ∀ a < t, y a = x a)
    (hz : ∀ a < t, z a = x a) (hne : y t ≠ z t) (n k : ℕ) (hkn : k < n) :
    debt y (t + 1) n k ^ 2 + debt z (t + 1) n k ^ 2 ≤
      2 * (debt x t n k ^ 2 + (2 * n : ℝ) ^ 2) := by
  have ha : debt y (t + 1) n k - debt x t n k +
      (debt z (t + 1) n k - debt x t n k) = 0 := by
    rw [debt_step hy, debt_step hz, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    split
    · linarith [prediction_step hy hz hne n j k (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    · simp
  have hb : |debt y (t + 1) n k - debt x t n k| ≤ (↑(2 * n : ℕ) : ℝ) := by
    rw [debt_step hy]
    apply sum_last_bound
    · intro j _
      split
      · exact unit_diff (prediction_bounds ..) (prediction_bounds ..)
      · norm_num
    · intro j _ hj
      have hj' : j + n ≤ t + 1 := by omega
      by_cases h : j + n ≤ t
      · rw [prediction_end _ _ _ _ _ hj', prediction_end _ _ _ _ _ h,
          hit_congr (x := y) (y := x) k (fun a ha => hy a (by omega))]
        simp
      · rw [ite_eq_right (by omega)]
  have hc : debt z (t + 1) n k = 2 * debt x t n k - debt y (t + 1) n k := by linarith
  rw [hc]
  push_cast at hb
  nlinarith [sq_le_sq.mpr (hb.trans (le_abs_self _))]

def energy (x : ℕ → Bool) (t : ℕ) : ℝ :=
  ∑ n ∈ Finset.range t, (2 / 3 : ℝ) ^ n * ∑ k ∈ Finset.range n, debt x t n k ^ 2

@[no_expose] def cost : ℝ := 4 * ∑' n : ℕ, (n : ℝ) ^ 3 * (2 / 3 : ℝ) ^ n

private lemma cost_nonneg : 0 ≤ cost := by
  unfold cost
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

lemma energy_step {x y z : ℕ → Bool} {t : ℕ} (hy : ∀ a < t, y a = x a)
    (hz : ∀ a < t, z a = x a) (hne : y t ≠ z t) :
    energy y (t + 1) + energy z (t + 1) ≤ 2 * (energy x t + cost) := by
  have hc := (summable_pow_mul_geometric_of_norm_lt_one 3
    (show ‖(2 / 3 : ℝ)‖ < 1 by norm_num)).sum_le_tsum
      (Finset.range (t + 1)) (fun _ _ => by positivity)
  have he : energy x t = ∑ n ∈ Finset.range (t + 1),
      (2 / 3 : ℝ) ^ n * ∑ k ∈ Finset.range n, debt x t n k ^ 2 := by
    simp [energy, Finset.sum_range_succ, debt_inactive x t t _ le_rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4)) (energy x t))
    (by norm_num : (0 : ℝ) ≤ 2))
  rw [he, energy, energy, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k hk =>
    debt_square hy hz hne n k (Finset.mem_range.mp hk)))
    (by positivity : 0 ≤ (2 / 3 : ℝ) ^ n)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma debt_approx (x : ℕ → Bool) (i n k : ℕ) :
    |(∑ j ∈ Finset.range i, (hit x n j k - forecast x n j k)) - debt x i n k| ≤ 2 * n := by
  have h₁ : |∑ j ∈ Finset.range i, (hit x n j k - prediction x n j k i)| ≤ n := by
    apply sum_last_bound
    · intro j _
      exact unit_diff (by unfold hit; split <;> simp) (prediction_bounds ..)
    · intro j _ hj
      rw [prediction_end _ _ _ _ _ hj, sub_self]
  have h₂ : |∑ j ∈ Finset.range i, if n ≤ j then (0 : ℝ) else
      prediction x n j k i - prediction x n j k j| ≤ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range i, if j < n then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : j < n
        · simpa [h, not_le.mpr h] using unit_diff (prediction_bounds x n j k i)
            (prediction_bounds x n j k j)
        · simp [h, le_of_not_gt h]
      _ ≤ _ := by
        rw [Finset.sum_boole]
        exact_mod_cast (Finset.card_le_card (show
          (Finset.range i).filter (· < n) ⊆ Finset.range n from
            fun _ hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)).trans
              (Finset.card_range n).le
  have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [← Finset.sum_add_distrib, ← two_mul] at h
  rw [debt, ← Finset.sum_sub_distrib]
  convert h using 2
  apply Finset.sum_congr rfl
  intro j _
  rw [← prediction_start]
  split <;> ring

private lemma debt_le {x : ℕ → Bool} (he : ∀ t : ℕ, energy x t ≤ t * cost)
    (i n k : ℕ) (hk : k < n) :
    (2 / 3 : ℝ) ^ n * debt x i n k ^ 2 ≤ i * cost := by
  by_cases h : n < i
  · apply le_trans _ (he i)
    have ha : debt x i n k ^ 2 ≤ ∑ l ∈ Finset.range n, debt x i n l ^ 2 :=
      Finset.single_le_sum (f := fun l => debt x i n l ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_range.mpr hk)
    refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (2 / 3 : ℝ) ^ n)).trans ?_
    unfold energy
    exact Finset.single_le_sum (f := fun m => (2 / 3 : ℝ) ^ m *
      ∑ l ∈ Finset.range m, debt x i m l ^ 2) (fun _ _ => by positivity)
      (Finset.mem_range.mpr h)
  · rw [debt_inactive x i n k (le_of_not_gt h)]
    simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) i) cost_nonneg

private lemma calibrated_of_energy {x : ℕ → Bool} (he : ∀ t : ℕ, energy x t ≤ t * cost) :
    Calibrated x := by
  intro k L hL ε hε
  have ht : Tendsto (fun n : ℕ => 2 * n * mesh n) atTop (𝓝 0) := by
    simp only [mul_assoc, mesh, one_div, ← inv_pow]
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 1
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).const_mul 2
  have hu : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n * (L * cost)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)).mul_const (L * cost)
  filter_upwards [eventually_gt_atTop k, ht.eventually (gt_mem_nhds (half_pos hε)),
    hu.eventually (gt_mem_nhds (pow_pos (half_pos hε) 2))] with n hk hn hu'
  intro i hi
  have hd : |mesh n * debt x i n k| ≤ ε / 2 := by
    apply le_of_sq_le_sq _ (half_pos hε).le
    rw [sq_abs]
    have hm := mesh_pos n
    calc
      _ = ((3 / 4 : ℝ) ^ n * mesh n) * ((2 / 3 : ℝ) ^ n * debt x i n k ^ 2) := by
        have hr : (3 / 4 : ℝ) ^ n * (2 / 3 : ℝ) ^ n = mesh n := by
          rw [← mul_pow, mesh, one_div, ← inv_pow]
          norm_num
        rw [mul_pow, ← hr]
        ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (debt_le he i n k hk) (by positivity :
          0 ≤ (3 / 4 : ℝ) ^ n * mesh n)).trans (le_trans ?_ hu'.le)
        calc
          _ = (3 / 4 : ℝ) ^ n * (i * mesh n * cost) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi cost_nonneg)
            (by positivity)
  have ha := mul_le_mul_of_nonneg_left (debt_approx x i n k) (mesh_pos n).le
  rw [mul_comm _ (2 * n : ℝ), ← abs_of_pos (mesh_pos n)] at ha
  rw [← abs_mul, mul_sub, abs_of_pos (mesh_pos n)] at ha
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hd, abs_le.mp ha]

-- The integer score clears the common denominator of the two candidate energies.
private def total (x : ℕ → Bool) (t n k : ℕ) (b : Bool) : ℕ :=
  ∑ j ∈ Finset.range t, if n ≤ j then count x n j k (if b then t else j) else 0

private def squareDiff (a b : ℕ) := (a - b + (b - a)) ^ 2

@[no_expose] def score (x : ℕ → Bool) (t : ℕ) : ℕ :=
  ∑ n ∈ Finset.range t, 6 ^ (t - n) * ∑ k ∈ Finset.range n,
    squareDiff (total x t n k true) (total x t n k false)

private lemma cast_squareDiff (a b : ℕ) : (squareDiff a b : ℝ) = ((a : ℝ) - b) ^ 2 := by
  unfold squareDiff
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_pow, Nat.cast_sub h, sub_sq_comm]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_pow, Nat.cast_sub h]

private lemma debt_total (x : ℕ → Bool) (t n k : ℕ) :
    debt x t n k = ((total x t n k true : ℝ) - total x t n k false) * mesh n := by
  simp only [total, Nat.cast_sum, Bool.false_eq_true, ↓reduceIte]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [prediction, sub_mul]

lemma score_eq (x : ℕ → Bool) (t : ℕ) : (score x t : ℝ) = 6 ^ t * energy x t := by
  unfold score energy
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have he : (6 : ℝ) ^ (t - n) = 6 ^ t * ((2 / 3 : ℝ) ^ n * mesh n ^ 2) := by
    have hp : (6 : ℝ) ^ t = 6 ^ (t - n) * 6 ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hn).le]
    rw [hp, mul_assoc, mesh, one_div, ← inv_pow, ← pow_mul, mul_comm n 2, pow_mul,
      ← mul_pow, ← mul_pow]
    norm_num
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, he, Nat.cast_sum, Finset.mul_sum,
    ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [cast_squareDiff, debt_total, mul_pow]
  ring

private def words : ℕ → List (List Bool) :=
  Nat.rec [[]] fun _ l => l.map (false :: ·) ++ l.map (true :: ·)

private lemma words_sum (n : ℕ) (f : List Bool → ℕ) :
    ((words n).map f).sum = ∑ w : Fin n → Bool, f (List.ofFn w) := by
  induction n generalizing f with
  | zero => simp [words]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => Bool),
      Fintype.sum_prod_type, Fintype.sum_bool]
    change (((words n).map (false :: ·) ++ (words n).map (true :: ·)).map f).sum = _
    simp only [List.map_append, List.sum_append, List.map_map, ih, Fin.consEquiv_apply,
      List.ofFn_cons, Function.comp_apply]
    exact add_comm _ _

open Primrec

private lemma words_prim : Primrec words := by
  have h (b : Bool) : Primrec fun l : List (List Bool) => l.map (b :: ·) :=
    list_map .id (to₂ (list_cons.comp (const b) snd))
  exact nat_rec₁ [[]] (to₂ (list_append.comp ((h false).comp snd) ((h true).comp snd)))

variable {α : Type} [Primcodable α]

private lemma range_prim {m : α → ℕ} {f : α → ℕ → ℕ}
    (hm : Primrec m) (hf : Primrec₂ f) :
    Primrec fun a => ∑ i ∈ Finset.range (m a), f a i := by
  refine (list_sum (list_map (list_range.comp hm) hf)).of_eq ?_
  intro a
  induction m a with
  | zero => simp
  | succ i ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma matches_prim {x : α → ℕ → Bool} {j n : α → ℕ}
    (hx : Primrec₂ x) (hj : Primrec j) (hn : Primrec n) :
    Primrec fun a => occurrences (x a) (j a) (n a) (block (x a) (n a) (j a)) := by
  let test (a : α) (i : ℕ) :=
    (List.range (n a)).all fun r => x a (i + r) == x a (j a + r)
  have ht : Primrec₂ test := by
    change Primrec fun p : α × ℕ => test p.1 p.2
    exact list_all (list_range.comp (hn.comp fst)) (to₂ (Primrec.beq.comp
      (hx.comp (fst.comp fst) (nat_add.comp (snd.comp fst) snd))
      (hx.comp (fst.comp fst) (nat_add.comp ((hj.comp fst).comp fst) snd))))
  have hs : Primrec fun a => ∑ i ∈ Finset.range (j a), if test a i then 1 else 0 := by
    apply range_prim hj
    exact to₂ (Primrec.ite (Primrec.eq.comp (ht.comp fst snd) (const true))
      (const 1) (const 0))
  apply hs.of_eq
  intro a
  rw [Finset.sum_boole, Nat.cast_id]
  unfold occurrences
  congr 1
  apply Finset.filter_congr
  intro i _
  simp [test, block, Fin.forall_iff]

private lemma count_prim {x : α → ℕ → Bool} {j n k t : α → ℕ}
    (hx : Primrec₂ x) (hn : Primrec n) (hj : Primrec j) (hk : Primrec k) (ht : Primrec t) :
    Primrec fun a => count (x a) (n a) (j a) (k a) (t a) := by
  let g (p : α × List Bool) (r : ℕ) :=
    if r < t p.1 then x p.1 r else p.2.getD (r - j p.1) false
  have hg : Primrec₂ g := by
    exact to₂ (Primrec.ite (nat_lt.comp snd (ht.comp (fst.comp fst)))
      (hx.comp (fst.comp fst) snd) ((list_getD false).comp (snd.comp fst)
        (nat_sub.comp snd (hj.comp (fst.comp fst)))))
  let f (a : α) (l : List Bool) :=
    if occurrences (g (a, l)) (j a) (n a) (block (g (a, l)) (n a) (j a)) = k a then 1 else 0
  have hf : Primrec₂ f := by
    exact to₂ (Primrec.ite (Primrec.eq.comp (matches_prim hg (hj.comp fst) (hn.comp fst))
      (hk.comp fst)) (const 1) (const 0))
  apply (list_sum (list_map (words_prim.comp hn) hf)).of_eq
  intro a
  rw [words_sum, count]
  apply Finset.sum_congr rfl
  intro w _
  have he : g (a, List.ofFn w) = fill (x a) (j a) (t a) w := by
    funext r
    simp only [g, fill]
    split
    · rfl
    · split
      · rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; assumption)]
        simp
      · rw [List.getD_eq_default _ _ (by simp; omega)]
  unfold f
  rw [he]

private lemma total_prim {x : α → ℕ → Bool} {t n k : α → ℕ} (b : Bool)
    (hx : Primrec₂ x) (ht : Primrec t) (hn : Primrec n) (hk : Primrec k) :
    Primrec fun a => total (x a) (t a) (n a) (k a) b := by
  unfold total
  apply range_prim ht
  have hu : Primrec fun p : α × ℕ => if b then t p.1 else p.2 := by
    cases b
    · exact snd
    · exact ht.comp fst
  exact to₂ (Primrec.ite (nat_le.comp (hn.comp fst) snd)
    (count_prim (to₂ (hx.comp (fst.comp fst) snd)) (hn.comp fst) snd
      (hk.comp fst) hu) (const 0))

private lemma squareDiff_prim : Primrec₂ squareDiff := by
  have h : Primrec₂ (fun a b : ℕ => a - b + (b - a)) :=
    to₂ (nat_add.comp (nat_sub.comp fst snd) (nat_sub.comp snd fst))
  unfold squareDiff
  simp only [sq]
  exact nat_mul.comp₂ h h

private lemma powSix_prim : Primrec fun m : ℕ => 6 ^ m := by
  have hp : Primrec₂ (fun _ b : ℕ => b * 6) := to₂ (nat_mul.comp snd (const 6))
  apply (nat_rec₁ 1 hp).of_eq
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, ← ih]

def readBits (l : List Bool) (i : ℕ) := l.getD i false

lemma score_prim : Primrec fun l : List Bool => score (readBits l) l.length := by
  unfold score
  apply range_prim list_length
  change Primrec fun p : List Bool × ℕ => 6 ^ (p.1.length - p.2) *
    ∑ k ∈ Finset.range p.2, squareDiff (total (readBits p.1) p.1.length p.2 k true)
      (total (readBits p.1) p.1.length p.2 k false)
  apply nat_mul.comp (powSix_prim.comp (nat_sub.comp (list_length.comp fst) snd))
  apply range_prim snd
  have h (b : Bool) : Primrec fun p : (List Bool × ℕ) × ℕ =>
      total (readBits p.1.1) p.1.1.length p.1.2 p.2 b :=
    total_prim b (to₂ ((list_getD false).comp (fst.comp (fst.comp fst)) snd))
      (list_length.comp (fst.comp fst)) (snd.comp fst) snd
  exact to₂ (squareDiff_prim.comp (h true) (h false))

private def candidate (l : List Bool) (b : Bool) : ℕ :=
  score (readBits (l ++ [b])) (l ++ [b]).length

private def nextBit (l : List Bool) : Bool :=
  decide (candidate l true ≤ candidate l false)

private def build : ℕ → List Bool :=
  Nat.rec [] fun _ l => l ++ [nextBit l]

private def sequence (t : ℕ) := nextBit (build t)

private lemma sequence_computable : Computable sequence := by
  have hc (b : Bool) : Primrec (fun l => candidate l b) :=
    score_prim.comp (list_concat.comp .id (const b))
  have hn : Primrec nextBit := (nat_le.comp (hc true) (hc false)).decide
  have hb : Primrec build := nat_rec₁ [] (to₂ (list_concat.comp snd (hn.comp snd)))
  exact (hn.comp hb).to_comp

private lemma build_step (t : ℕ) : build (t + 1) = build t ++ [sequence t] := rfl

private lemma build_length (t : ℕ) : (build t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [build_step, ih]

private lemma build_agrees (t : ℕ) : ∀ a < t, readBits (build t) a = sequence a := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro a ha
    rw [build_step, readBits]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with h | h
    · subst a
      rw [List.getD_append_right _ _ _ _ (build_length t).le, build_length]
      simp
    · rw [List.getD_append _ _ _ _ (by rwa [build_length])]
      exact ih _ h

lemma energy_congr {x y : ℕ → Bool} {t : ℕ} (h : ∀ a < t, x a = y a) :
    energy x t = energy y t := by
  have hd (n k : ℕ) : debt x t n k = debt y t n k := by
    apply Finset.sum_congr rfl
    intro j hj
    have h' : ∀ a < j, x a = y a := fun a ha => h a (ha.trans (Finset.mem_range.mp hj))
    rw [prediction_congr h, prediction_congr h']
  simp only [energy, hd]

private lemma energy_bound (t : ℕ) : energy sequence t ≤ t * cost := by
  induction t with
  | zero => simp [energy]
  | succ t ih =>
    let z := readBits (build t ++ [!sequence t])
    have hz : ∀ a < t, z a = sequence a := by
      intro a ha
      unfold z readBits
      rw [List.getD_append _ _ _ _ (by rwa [build_length])]
      exact build_agrees t a ha
    have hne : sequence t ≠ z t := by
      unfold z readBits
      rw [List.getD_append_right _ _ _ _ (build_length t).le, build_length]
      simp
    have hs := energy_step (x := sequence) (y := sequence) (fun _ _ => rfl) hz hne
    have hc : candidate (build t) (sequence t) ≤ candidate (build t) (!sequence t) := by
      unfold sequence nextBit
      by_cases h : candidate (build t) true ≤ candidate (build t) false
      · simp [h]
      · simp [h, (lt_of_not_ge h).le]
    unfold candidate at hc
    rw [← build_step, build_length, List.length_append, build_length, List.length_singleton] at hc
    have hr : (score (readBits (build (t + 1))) (t + 1) : ℝ) ≤ score z (t + 1) :=
      Nat.cast_le.mpr hc
    rw [score_eq, score_eq, energy_congr (build_agrees (t + 1))] at hr
    have hl := le_of_mul_le_mul_left hr (by positivity)
    rw [Nat.cast_succ]
    linarith

end

end Helpers

/--
Resolved true: Álvarez, Becher and Mereb (Theorem 2) construct computable Poisson generic sequences
(countably many) over every finite alphabet, in particular binary ones. Source: V. Becher, open
problems session, in Computability Theory, Oberwolfach Reports 18 (2021), no. 21, pp. 1178-1179,
questions (1) and (2), DOI 10.4171/OWR/2021/21; resolution: N. Álvarez, V. Becher and M. Mereb,
Poisson generic sequences, Int. Math. Res. Not. IMRN 2023, no. 24, 20970-20987, DOI
10.1093/imrn/rnac234, arXiv:2202.01632, Theorem 2: there are countably many computable Poisson
generic elements of Ω^ℕ; Theorem 3: all Martin-Löf random elements of Ω^ℕ are Poisson generic (Ω an
alphabet of b ≥ 2 symbols, Poisson genericity as in Definition 1), https://arxiv.org/abs/2202.01632.
-/
public theorem computablePoissonGenericExists_holds : computablePoissonGenericExists
    := by
  exact ⟨sequence, sequence_computable,
    generic_of_balanced (balanced_of_calibrated (calibrated_of_energy energy_bound))⟩

end MathlibExt.NumberTheory.PoissonGenericRandomOWR7155442Problem007Wanted
