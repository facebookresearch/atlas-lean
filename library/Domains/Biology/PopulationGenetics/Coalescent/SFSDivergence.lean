/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
public import MathlibExt.Probability.WeightLaw
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# A segregating site's frequency under a deterministic size history

Terhorst and Song, *Fundamental limits on the accuracy of demographic inference based on the
sample frequency spectrum*, PNAS 112 (2015), 7677–7682, doi:10.1073/pnas.1503717112;
arXiv:1505.04228v1, §§2, 3.1–3.2. Time is backwards from the present. Kingman's homogeneous
block-counting process runs for `cumRate η t` units by physical time `t`. In the neutral
infinite-sites model with known ancestral type, the law at **one segregating site** weights
classes by their expected branch lengths, then normalizes. It is not an expectation of a
within-tree fraction, nor a law on count vectors from a fixed number of sites.

The analytic domain `Admissible`, the occupation integrals `epochMean`, the class lengths
`classLength` and the first-wait coefficients `classWeight` are those of `SFSClassLength`,
which the spectrum-geometry module `PiecewiseSpectra` also builds on. The one-site law is the
finite law `MathlibExt.Probability.weightLaw` of the normalized class lengths.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open VariableSFS KingmanBlockCounting
open Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength

namespace Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence

/-- The total `Lₙ(η) = ∑_{b=1}^{n-1} classLength η n b` of the class lengths over the
segregating classes. The index `b : Fin (n - 1)` stands for derived count `b + 1`, so neither
fixed class occurs. -/
def totalLength (η : ℝ → ℝ) (n : ℕ) : ℝ := ∑ b : Fin (n - 1), classLength η n (b.val + 1)

/-- The normalized class length `q_b = classLength η n (b + 1) / totalLength η n` of derived
count `b + 1`. The masses sum to one whenever the total is nonzero (`sum_siteMass`); a zero
total makes every mass zero. No sign of the class lengths is assumed or proved here. -/
def siteMass (η : ℝ → ℝ) (n : ℕ) (b : Fin (n - 1)) : ℝ :=
  classLength η n (b.val + 1) / totalLength η n

/-- The finite law `weightLaw (siteMass η n)`, that is `∑_b ofReal (q_b) • δ_b` on
`Fin (n - 1)` with `q_b = siteMass η n b`; `ENNReal.ofReal` sends a negative mass to zero. It is
a probability measure when `n ≥ 2` and every class length is positive
(`isProbabilityMeasure_siteLaw_of_pos`). -/
def siteLaw (η : ℝ → ℝ) (n : ℕ) : Measure (Fin (n - 1)) :=
  MathlibExt.Probability.weightLaw (siteMass η n)

/-- Summing the site masses gives one whenever the total length is nonzero. -/
theorem sum_siteMass {η : ℝ → ℝ} {n : ℕ} (h : totalLength η n ≠ 0) :
    ∑ b, siteMass η n b = 1 := by
  simp only [siteMass, ← sum_div]
  exact div_self h

/-- The mass of a segregating class in the discrete measure is its normalized length
(as an extended nonnegative real). -/
theorem siteLaw_singleton (η : ℝ → ℝ) (n : ℕ) (b : Fin (n - 1)) :
    siteLaw η n {b} = ENNReal.ofReal (siteMass η n b) := by
  classical
  simp [siteLaw, MathlibExt.Probability.weightLaw, Measure.dirac_apply', Set.indicator_apply]

/-- For `n ≥ 2`, if every class length `classLength η n (b + 1)` is positive, then
`siteLaw η n` is a probability measure: no negative mass is clipped. -/
theorem isProbabilityMeasure_siteLaw_of_pos {η : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hc : ∀ b : Fin (n - 1), 0 < classLength η n (b.val + 1)) :
    IsProbabilityMeasure (siteLaw η n) := by
  let b : Fin (n - 1) := ⟨0, by omega⟩
  have ht : 0 < totalLength η n := sum_pos' (fun i _ => (hc i).le) ⟨b, mem_univ b, hc b⟩
  have hq (i : Fin (n - 1)) : 0 ≤ siteMass η n i := (div_pos (hc i) ht).le
  exact MathlibExt.Probability.isProbabilityMeasure_weightLaw _ hq (sum_siteMass ht.ne')

/-- `classLength η 2 1 = 2 * firstCoalMean η 2`: in a two-leaf tree both branches subtend one
leaf and last until the first coalescence. -/
theorem classLength_two (η : ℝ → ℝ) : classLength η 2 1 = 2 * firstCoalMean η 2 := by
  have epoch : epochMean η 2 2 = firstCoalMean η 2 := by
    rw [epochMean, firstCoalMean_eq_integral]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    norm_num [tavareProb, Nat.choose, Nat.descFactorial, Nat.ascFactorial, Nat.factorial]
    ring_nf
  norm_num [classLength, variableSFS, sfsKernel, epoch, Nat.choose]

/-- `0 < firstCoalMean η 2` for an admissible `η`: integrable pair survival makes the
two-lineage survival integral strictly positive, not the zero value of an undefined integral. -/
theorem firstCoalMean_two_pos {η : ℝ → ℝ} (h : Admissible η) : 0 < firstCoalMean η 2 := by
  rw [firstCoalMean_eq_integral]
  norm_num [Nat.choose]
  exact (integral_pos_iff_support_of_nonneg (fun t => (Real.exp_pos (-cumRate η t)).le)
    h.pairSurvival).2 (by simp [Function.support, Real.exp_ne_zero])

/-- `siteMass η 2 b = 1` for an admissible `η`: with two sampled leaves the sole segregating
class has mass one, not twice the mean pair waiting time. -/
theorem siteMass_two {η : ℝ → ℝ} (h : Admissible η) (b : Fin (2 - 1)) : siteMass η 2 b = 1 := by
  have hpos := firstCoalMean_two_pos h
  simp [siteMass, totalLength, classLength_two, hpos.ne']

/-- The total-length coefficient `V[n,m] = ∑_{b=1}^{n-1} classWeight n b m`, the sum of the
first-wait coefficients `W[n,b,m]` over the segregating classes. -/
def treeWeight (n : ℕ) (m : Fin (n + 1)) : ℝ := ∑ b : Fin (n - 1), classWeight n (b.val + 1) m

/-- The inner product `∑_{m=2}^{n} c m * w m` over the first-wait states `m = 2,…,n`; the
entries of both inputs below index two are ignored. -/
def pairSum (n : ℕ) (c : ℕ → ℝ) (w : Fin (n + 1) → ℝ) : ℝ :=
  ∑ m : Fin (n + 1), if 2 ≤ m.val then c m * w m else 0

/-- The Kullback–Leibler divergence `klDiv (siteLaw η n) (siteLaw ζ n)` in nats, from the law
of `η` to that of `ζ`, as an extended real, so that an infinite divergence stays infinite. -/
def siteDivergence (η ζ : ℝ → ℝ) (n : ℕ) : EReal :=
  (InformationTheory.klDiv (siteLaw η n) (siteLaw ζ n)).toEReal

/-- The right side of equation (6),
`pairSum n (fun m => firstCoalMean ζ m - firstCoalMean η m) (treeWeight n) / totalLength η n`:
the first-wait change `⟨c^ζ − c^η, Vₙ⟩` over the first history's total `Lₙ(η)`. A zero
denominator gives zero. -/
def relativeFirstWaitLength (η ζ : ℝ → ℝ) (n : ℕ) : ℝ :=
  pairSum n (fun m => firstCoalMean ζ m - firstCoalMean η m) (treeWeight n) / totalLength η n

/-- The common grid and sizes for Terhorst and Song's family `F_{I,J}`. There are `I`
recent epochs and `J` older epochs, numbered starting at zero. Only starts below `I+J`
and recent sizes below `I` are used. The final epoch is infinite. -/
structure BottleneckFamily (I J : ℕ) where
  /-- `0 < I`: there is a recent epoch, so the bottleneck index `I - 1` exists. -/
  recent_pos : 0 < I
  /-- `0 < J`: there is an older epoch, hence at least one binary jump choice. -/
  older_pos : 0 < J
  /-- The shared left endpoints in physical time; only `start j` for `j < I + J` is used. -/
  start : ℕ → ℝ
  /-- `start 0 = 0`: the first epoch begins at the present. -/
  start_zero : start 0 = 0
  /-- `start j < start (j + 1)` whenever `j + 1 < I + J`; the last epoch has no right end. -/
  start_lt : ∀ j, j + 1 < I + J → start j < start (j + 1)
  /-- The shared sizes of the recent epochs; only `recentSize j` for `j < I` is used. -/
  recentSize : ℕ → ℝ
  /-- `0 < recentSize j` for every `j < I`. -/
  size_pos : ∀ j < I, 0 < recentSize j
  /-- `recentSize (I - 1) ≤ recentSize j` for every `j < I`: the bottleneck size `ε` is the
  smallest recent size. -/
  smallest : ∀ j < I, recentSize (I - 1) ≤ recentSize j
  /-- The older baseline size `h`; epoch `I` has size `h` or `h + δ`. -/
  height : ℝ
  /-- `recentSize (I - 1) < height`: the baseline older size exceeds the bottleneck size. -/
  above : recentSize (I - 1) < height
  /-- The jump size `δ`: a true bit adds `δ` to the size of its older epoch and of every
  later one. -/
  delta : ℝ
  /-- `0 < delta`. -/
  delta_pos : 0 < delta

namespace BottleneckFamily

variable {I J : ℕ}

/-- The auxiliary equal-spacing convention in §3.2 of Terhorst and Song: all *finite*
older epochs have the same positive duration. The final epoch is infinite. The clock and
first-wait estimates below do not require this convention. -/
def EquallySpaced (F : BottleneckFamily I J) : Prop :=
  ∃ spacing : ℝ, 0 < spacing ∧
    ∀ j, I ≤ j → j + 1 < I + J → F.start (j + 1) - F.start j = spacing

/-- The bottleneck size `ε = recentSize (I - 1)`, the size of the last recent epoch. -/
def epsilon (F : BottleneckFamily I J) : ℝ := F.recentSize (I - 1)

/-- The bottleneck duration `τ_B = start I - start (I - 1)` in physical time, not the time
elapsed on the coalescent clock. -/
def duration (F : BottleneckFamily I J) : ℝ := F.start I - F.start (I - 1)

/-- The number `∑_{j ≤ r, j < J} (bits j).toNat` of upward jumps through the zero-based older
epoch `r`, including the choice at the first post-bottleneck epoch. -/
def jumpsThrough (bits : Fin J → Bool) (r : ℕ) : ℕ :=
  ∑ j ∈ range (r + 1), if hj : j < J then (bits ⟨j, hj⟩).toNat else 0

/-- The member of the family indexed by `J` binary choices: epoch `j` has size `recentSize j`
for `j < I` and `height + jumpsThrough bits (j - I) * delta` for `j ≥ I`. The inherited
`PiecewiseHistory.sizeFn` uses left-closed intervals, with no finite end for the last. -/
def history (F : BottleneckFamily I J) (bits : Fin J → Bool) : PiecewiseHistory (I + J) where
  size j := if j < I then F.recentSize j else F.height + jumpsThrough bits (j - I) * F.delta
  start := F.start
  start_zero := F.start_zero
  start_lt := F.start_lt
  size_pos j _ := by
    split_ifs with h
    · exact F.size_pos j h
    · have hI := F.recent_pos
      have hh := (F.size_pos (I - 1) (by omega)).trans F.above
      exact add_pos_of_pos_of_nonneg hh (mul_nonneg (Nat.cast_nonneg _) F.delta_pos.le)

/-- On the coalescent clock the common bottleneck contributes exactly `duration / epsilon`
to the cumulative rate, regardless of any older jumps. -/
theorem cumRate_start_eq_add_duration_div (F : BottleneckFamily I J) (bits : Fin J → Bool) :
    cumRate (F.history bits).sizeFn (F.start I) =
      cumRate (F.history bits).sizeFn (F.start (I - 1)) + F.duration / F.epsilon := by
  have hI := F.recent_pos
  have hJ := F.older_pos
  have he : I - 1 + 1 = I := by omega
  have ht := F.start_lt (I - 1) (by omega)
  rw [he] at ht
  have h := ((F.history bits).cumRate_piece (I - 1) (by omega) (F.start I) ht.le
    (fun _ => by simp [history, he])).2
  simpa only [history, ite_eq_left (show I - 1 < I by omega), duration, epsilon] using h

/-- Conditional on no coalescence before the bottleneck, the `m`-lineage first-wait
survival across it is exactly `exp(-C(m,2) duration/epsilon)`: this is a ratio of survival
probabilities, not the unconditional survival from the present. -/
theorem survival_ratio (F : BottleneckFamily I J) (bits : Fin J → Bool) (m : ℕ) :
    Real.exp (-(m.choose 2 : ℝ) * cumRate (F.history bits).sizeFn (F.start I)) /
      Real.exp (-(m.choose 2 : ℝ) * cumRate (F.history bits).sizeFn (F.start (I - 1))) =
      Real.exp (-(m.choose 2 : ℝ) * F.duration / F.epsilon) := by
  rw [← Real.exp_sub, F.cumRate_start_eq_add_duration_div]
  congr 1
  ring

/-- Every bit affects the physical size history: different jump strings are not duplicate
parametrizations, even when two neighboring epoch sizes coincide. -/
theorem history_injective (F : BottleneckFamily I J) :
    Function.Injective (fun bits => (F.history bits).sizeFn) := by
  intro x y hxy
  have counts (r : ℕ) (hr : r < J) : jumpsThrough x r = jumpsThrough y r := by
    have hx (b : Fin J → Bool) := (F.history b).sizeFn_eq (j := I + r) (s := F.start (I + r))
      (by omega) le_rfl (fun h => F.start_lt _ h)
    have e : (F.history x).sizeFn (F.start (I + r)) = (F.history y).sizeFn (F.start (I + r)) :=
      congrFun hxy _
    rw [hx x, hx y] at e
    simp only [history, ite_eq_right (show ¬ I + r < I by omega), Nat.add_sub_cancel_left,
      add_right_inj, mul_left_inj' F.delta_pos.ne', Nat.cast_inj] at e
    exact e
  have inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
    cases a <;> cases b <;> simp_all
  funext ⟨j, hj⟩
  apply inj
  cases j with
  | zero => simpa [jumpsThrough, hj] using counts 0 hj
  | succ r =>
    have step (b : Fin J → Bool) : jumpsThrough b (r + 1) =
        jumpsThrough b r + (b ⟨r + 1, hj⟩).toNat := by
      unfold jumpsThrough
      rw [sum_range_succ, dite_eq_left hj]
    have h := counts (r + 1) hj
    rw [step x, step y, counts r (by omega)] at h
    exact Nat.add_left_cancel h

/-- The set of physical size functions in the family has exactly `2 ^ J` elements. -/
theorem card_range_sizeFn (F : BottleneckFamily I J) :
    Nat.card (Set.range (fun bits => (F.history bits).sizeFn)) = 2 ^ J := by
  rw [Nat.card_congr (Equiv.ofInjective _ F.history_injective).symm, Nat.card_eq_fintype_card]
  simp

private theorem rate_at_shared_start (F : BottleneckFamily I J) (x y : Fin J → Bool)
    {j : ℕ} (hj : j ≤ I) : cumRate (F.history x).sizeFn (F.start j) =
      cumRate (F.history y).sizeFn (F.start j) := by
  induction j with
  | zero => simp [F.start_zero, cumRate]
  | succ j ih =>
    have hJ := F.older_pos
    have hjI : j < I := by omega
    have step (b : Fin J → Bool) : cumRate (F.history b).sizeFn (F.start (j + 1)) =
        cumRate (F.history b).sizeFn (F.start j) +
          (F.start (j + 1) - F.start j) / F.recentSize j := by
      have hs : (F.history b).size j = F.recentSize j := by simp [history, hjI]
      rw [← hs]
      exact ((F.history b).cumRate_piece j (by omega) _ (F.start_lt j (by omega)).le
        (fun _ => le_rfl)).2
    rw [step x, step y, ih (by omega)]

private theorem jumps_step (F : BottleneckFamily I J) (x : Fin J → Bool) {r : ℕ} (hr : r + 1 < J) :
    (F.history x).size (I + (r + 1)) - (F.history x).size (I + r) =
      if x ⟨r + 1, hr⟩ then F.delta else 0 := by
  have step : jumpsThrough x (r + 1) = jumpsThrough x r + (x ⟨r + 1, hr⟩).toNat := by
    unfold jumpsThrough
    rw [sum_range_succ, dite_eq_left hr]
  simp only [history, ite_eq_right (show ¬ I + (r + 1) < I by omega),
    ite_eq_right (show ¬ I + r < I by omega), Nat.add_sub_cancel_left, step, Nat.cast_add]
  cases x ⟨r + 1, hr⟩ <;> simp
  ring

/-- Lemma 2 of Terhorst and Song. For any two choices of older jumps the absolute difference
of the first-coalescence means is at most `J δ exp(-a_m τ_B/ε) / a_m`, `a_m = C(m,2)`.
The common prefix cancels; no ordering of the two histories is needed. -/
theorem abs_firstCoalMean_sub_le (F : BottleneckFamily I J) (x y : Fin J → Bool)
    {m : ℕ} (hm : 2 ≤ m) :
    |firstCoalMean (F.history x).sizeFn m - firstCoalMean (F.history y).sizeFn m| ≤
      J * (F.delta / (m.choose 2 : ℝ)) * Real.exp (-(m.choose 2 : ℝ) * F.duration / F.epsilon) := by
  have hI := F.recent_pos
  have hJ := F.older_pos
  let a : ℝ := (m.choose 2 : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.choose_pos hm)
  let E (b : Fin J → Bool) (j : ℕ) := Real.exp (-a * cumRate (F.history b).sizeFn (F.start j))
  let U := Real.exp (-a * F.duration / F.epsilon)
  let term (b : Fin J → Bool) (j : ℕ) :=
    ((F.history b).size j - (F.history b).size (j - 1)) * E b j
  have eb {j : ℕ} (hj : I ≤ j) (hk : j < I + J) (b : Fin J → Bool) : E b j ≤ U := by
    let p := F.history b
    have mono := p.cumRate_strictMonoOn (by omega : 0 < I + J)
    have h0 : 0 ≤ cumRate p.sizeFn (F.start (I - 1)) := by
      have h := mono.monotoneOn (a := 0) (b := F.start (I - 1)) (by simp)
        (p.start_nonneg (by omega : I - 1 < I + J)) (p.start_nonneg (by omega))
      simpa [cumRate] using h
    have hcomp : cumRate p.sizeFn (F.start I) ≤ cumRate p.sizeFn (F.start j) :=
      mono.monotoneOn (p.start_nonneg (by omega : I < I + J)) (p.start_nonneg hk)
        (p.start_mono hj hk)
    have hR : F.duration / F.epsilon ≤ cumRate p.sizeFn (F.start j) := by
      apply le_trans _ hcomp
      rw [show cumRate p.sizeFn (F.start I) = _ from F.cumRate_start_eq_add_duration_div b]
      exact le_add_of_nonneg_left h0
    apply Real.exp_le_exp.mpr
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonpos_left hR (neg_nonpos.mpr ha.le)
  have shared {j : ℕ} (hj : j < I) : term x j = term y j := by
    simp only [term, E, F.rate_at_shared_start x y hj.le]
    simp only [history, ite_eq_left hj, ite_eq_left (show j - 1 < I by omega)]
  have diff : a * (firstCoalMean (F.history x).sizeFn m - firstCoalMean (F.history y).sizeFn m) =
      ∑ j ∈ Ico I (I + J), (term x j - term y j) := by
    have closed (b : Fin J → Bool) : a * firstCoalMean (F.history b).sizeFn m =
        F.recentSize 0 + ∑ j ∈ Ico 1 (I + J), term b j := by
      simpa only [a, term, E, history, ite_eq_left hI] using
        (F.history b).choose_two_mul_firstCoalMean (by omega) hm
    rw [mul_sub, closed x, closed y, add_sub_add_left_eq_sub, ← sum_sub_distrib,
      ← sum_Ico_consecutive _ hI (by omega : I ≤ I + J)]
    rw [sum_eq_zero (fun j hj => sub_eq_zero.mpr (shared (mem_Ico.mp hj).2)), zero_add]
  have each (j : ℕ) (hmem : j ∈ Ico I (I + J)) : |term x j - term y j| ≤ F.delta * U := by
    obtain ⟨hij, hjk⟩ := mem_Ico.mp hmem
    have bound (b : Fin J → Bool) : 0 ≤ E b j ∧ E b j ≤ U :=
      ⟨(Real.exp_pos _).le, eb hij hjk b⟩
    have nonnegBound : 0 ≤ F.delta * U := mul_nonneg F.delta_pos.le (Real.exp_pos _).le
    by_cases he : j = I
    · subst j
      have eqE : E x I = E y I := by simp only [E, F.rate_at_shared_start x y le_rfl]
      have start (b : Fin J → Bool) : (F.history b).size I =
          F.height + (b ⟨0, hJ⟩).toNat * F.delta := by simp [history, jumpsThrough, hJ]
      have recent (b : Fin J → Bool) : (F.history b).size (I - 1) = F.epsilon := by
        simp [history, epsilon, show I - 1 < I by omega]
      simp only [term, start, recent, eqE, ← sub_mul, sub_sub_sub_cancel_right,
        add_sub_add_left_eq_sub, ← sub_mul]
      have hy := bound y
      have small := mul_le_mul_of_nonneg_left hy.2 F.delta_pos.le
      cases x ⟨0, hJ⟩ <;> cases y ⟨0, hJ⟩ <;>
        simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, sub_self,
          sub_zero, zero_sub, neg_mul, zero_mul, one_mul, abs_neg, abs_zero, abs_mul,
          abs_of_nonneg F.delta_pos.le, abs_of_nonneg hy.1] <;> assumption
    · obtain ⟨r, rfl⟩ : ∃ r, j = I + (r + 1) := ⟨j - I - 1, by omega⟩
      have hr : r + 1 < J := by omega
      have bounds (b : Fin J → Bool) : 0 ≤ term b (I + (r + 1)) ∧
          term b (I + (r + 1)) ≤ F.delta * U := by
        have he := bound b
        simp only [term, show I + (r + 1) - 1 = I + r by omega, F.jumps_step b hr]
        cases b ⟨r + 1, hr⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, le_refl,
          true_and] <;> first | exact nonnegBound |
          exact ⟨mul_nonneg F.delta_pos.le he.1, mul_le_mul_of_nonneg_left he.2 F.delta_pos.le⟩
      exact abs_le.mpr ⟨by linarith [(bounds x).1, (bounds y).2],
        by linarith [(bounds x).2, (bounds y).1]⟩
  have h := calc
    |∑ j ∈ Ico I (I + J), (term x j - term y j)| ≤
        ∑ j ∈ Ico I (I + J), |term x j - term y j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Ico I (I + J), F.delta * U := sum_le_sum each
    _ = J * (F.delta * U) := by simp
  rw [← diff, abs_mul, abs_of_pos ha] at h
  change _ ≤ J * (F.delta / a) * U
  rw [show (J : ℝ) * (F.delta / a) * U = J * (F.delta * U) / a by ring]
  exact (le_div_iff₀ ha).mpr (by rwa [mul_comm])

end BottleneckFamily

end Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence
