/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
import MathlibExt.Analysis.MonotonePowerSumInequalities

/-!
# Backing up the mean or the maximum at a node of a search tree

A node of a search tree has $K \ge 1$ moves; move $a$ was tried $n_a$ times, numbers fixed in
advance, and has the average result $X_a$, whose mean is the true value $\mu_a$ of the move. Should
the node report to its parent the mean backup $B = \sum_a (n_a/n) X_a$, the average over all tries
with $n = \sum_a n_a > 0$, or the maximum backup $M = \max_a X_a$? The target is the value
$v = \max_a \mu_a$ of the best move.

* `backup_errors`: for averages with means $\mu_a$ and visits fixed in advance,
  $E[B] = v - \sum_a (n_a/n)(v - \mu_a) \le v \le E[M]$, with $E[M] = v$ exactly when some best move
  has $X_a = M$ almost everywhere (almost surely for a probability measure).
* `two_moves_squared_errors`: for two moves with equal visits and errors of second moment $V$, the
  mean backup has squared error $\Delta^2/4 + V/2$ for errors of mean $0$ without correlation,
  $\Delta$ the gap of the moves; for equal moves and errors whose pair has the law of its negative
  the maximum backup has squared error $V$; it never exceeds $2V$, so for errors of mean $0$ without
  correlation the maximum backup has the smaller one when $\Delta^2 > 6V$.
* `power_mean_backup`: for nonnegative averages and $n_a \ge 1$, the power mean
  $(\sum_a (n_a/n) X_a^p)^{1/p}$, $p \ge 1$, lies between $B$ and $M$, does not decrease with $p$
  and tends to $M$ as $p \to \infty$.
* `meanBackup`: the mean backup of known leaf values in a complete tree.
* `maxBackup`: the maximum backup of known leaf values in a complete tree.
* `tree_backups`: in the complete tree with $b \ge 1$ moves per node and depth $D$, where every leaf
  is visited equally often, mean backups give the root the plain average of the $b^D$ leaves and
  maximum backups the best leaf; with one leaf of value $1$ and the others $0$, $b^{-D}$ against
  $1$.

**Reading.** Which squared error is smaller depends on the gap of the moves against the noise of
their averages. For errors of mean $0$ without correlation the maximum has the smaller squared error
when the squared gap is above six times the variance; for equal moves, when the pair of errors also
has the law of its negative, the mean has half the squared error of the maximum; in between either
can happen: with independent errors equal to $1$ or $-1$ with probability $1/2$ each, so $V = 1$,
and gap $2$, the maximum has squared error $1$ against $3/2$ for the mean (a test). Since the
threshold $6V$ comes from the bound $2V$, it is sufficient, not necessary. The mean backup is right
on average exactly when every move that was tried is a best one (by the formula for $E[B]$), so it
needs a search whose visits concentrate on good moves; maximum backups need enough visits of every
move (not formalized). For rewards that can be negative one shifts them first, and the power mean
then depends on the shift (not formalized). Nothing is claimed about which backup makes the search
choose better moves, visits that depend on the results (then $E[X_a] = \mu_a$ can fail), or a best
exponent $p$.

## References

* Sanja Kovač and Josip Pečarić, *Power Sum Inequalities for Monotone Sequences with Applications to
  Fibonacci Numbers*, INTEGERS 26 (2026), Article A101, Theorem 4(ii) (not read; unverified).
* P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search* (Section 1, PDF p. 4) (not read;
  unverified).
* R. Coulom, *Efficient selectivity and backup operators in Monte-Carlo tree search*, Computers and
  Games (2006), Lecture Notes in Computer Science 4630, 72–83 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision.MeanOrMaxBackup

/-! ### Errors of opposite sign -/

-- The largest of finitely many integrable functions is integrable.
private theorem integrable_sup' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]
    [Nonempty ι] {X : ι → Ω → ℝ} (hX : ∀ a, Integrable (X a) P) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun a ↦ X a ω) P := by
  refine Integrable.mono' (g := fun ω ↦ ∑ a, |X a ω|)
    (integrable_finsetSum Finset.univ fun a _ ↦ (hX a).abs) ?_ ?_
  · have : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun a ↦ X a ω) =
        Finset.univ.sup' Finset.univ_nonempty fun a ↦ X a := by
      ext ω; rw [Finset.sup'_apply]
    rw [this]
    exact Finset.sup'_induction (p := fun f : Ω → ℝ ↦ AEStronglyMeasurable f P)
      Finset.univ_nonempty _ (fun f hf g hg ↦ hf.sup hg) fun a _ ↦ (hX a).aestronglyMeasurable
  · filter_upwards with ω
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun a ↦ X a ω
    rw [Real.norm_eq_abs, hc]
    exact Finset.single_le_sum (f := fun a ↦ |X a ω|) (fun a _ ↦ abs_nonneg _)
      (Finset.mem_univ c)

/-- **For $K \ge 1$ moves with integrable average results $X_a$ of means $\mu_a$ and visits
$n_a \ge 0$ fixed in advance with $n = \sum_a n_a > 0$, the mean backup $B = \sum_a (n_a/n) X_a$ has
$E[B] = v - \sum_a (n_a/n)(v - \mu_a) \le v$, the maximum backup $M = \max_a X_a$ has $E[M] \ge v$,
where $v = \max_a \mu_a$, and $E[M] = v$ exactly when some move with $\mu_a = v$ has $X_a = M$
almost everywhere.** Let $P$ be a measure on a measurable space $\Omega$, usually a probability
measure, write $E[Y] = \int Y \, dP$, let $A$ be a finite nonempty set of moves, $n_a \ge 0$
integers with $n = \sum_a n_a > 0$, and $X_a$ integrable real functions with $\mu_a = E[X_a]$. Let
$v = \max_a \mu_a$, $B = \sum_a (n_a/n) X_a$ and $M = \max_a X_a$. Then:

1. $E[B] = v - \sum_a (n_a/n)(v - \mu_a)$;
2. $E[B] \le v$;
3. $v \le E[M]$;
4. $E[M] = v$ if and only if $X_a = M$ almost everywhere for some $a$ with $\mu_a = v$;
5. if $E[M] = v$, then $X_a = M$ almost everywhere for every $a$ with $\mu_a = v$.

Source: derived here. Background: R. Coulom, *Efficient selectivity and backup operators in
Monte-Carlo tree search*, Computers and Games (2006), Lecture Notes in Computer Science 4630, 72–83
(not read; unverified). -/
theorem backup_errors {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [Nonempty ι]
    (n : ι → ℕ) (hn : 0 < ∑ a, n a) (X : ι → Ω → ℝ) (hX : ∀ a, Integrable (X a) P) :
    let μ : ι → ℝ := fun a ↦ ∫ ω, X a ω ∂P
    let v : ℝ := Finset.univ.sup' Finset.univ_nonempty μ
    let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun a ↦ X a ω
    let B : Ω → ℝ := fun ω ↦ ∑ a, (n a / ∑ b, n b : ℝ) * X a ω
    ∫ ω, B ω ∂P = v - ∑ a, (n a / ∑ b, n b : ℝ) * (v - μ a) ∧ ∫ ω, B ω ∂P ≤ v ∧
    v ≤ ∫ ω, M ω ∂P ∧
    (∫ ω, M ω ∂P = v ↔ ∃ a, μ a = v ∧ X a =ᵐ[P] M) ∧
    (∫ ω, M ω ∂P = v → ∀ a, μ a = v → X a =ᵐ[P] M) := by
  intro μ v M B
  have hn' : (0 : ℝ) < ((∑ b, n b : ℕ) : ℝ) := by exact_mod_cast hn
  set w : ι → ℝ := fun a ↦ (n a / ∑ b, n b : ℝ) with hw
  have hw0 : ∀ a, 0 ≤ w a := fun a ↦ div_nonneg (Nat.cast_nonneg _) hn'.le
  have hw1 : ∑ a, w a = 1 := by
    simp only [hw, ← Finset.sum_div]
    rw [← Nat.cast_sum]
    exact div_self hn'.ne'
  have hμv : ∀ a, μ a ≤ v := fun a ↦ Finset.le_sup' μ (Finset.mem_univ a)
  have hMint : Integrable M P := integrable_sup' hX
  have hXM : ∀ a ω, X a ω ≤ M ω := fun a ω ↦
    Finset.le_sup' (fun a ↦ X a ω) (Finset.mem_univ a)
  have hB : ∫ ω, B ω ∂P = ∑ a, w a * μ a := by
    simp only [B]
    rw [integral_finsetSum _ fun a _ ↦ (hX a).const_mul _]
    exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _
  have hBv : ∫ ω, B ω ∂P = v - ∑ a, w a * (v - μ a) := by
    rw [hB]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    ring
  -- `E M ≥ E X a = μ a` for every move
  have hMa : ∀ a, μ a ≤ ∫ ω, M ω ∂P := fun a ↦ integral_mono (hX a) hMint (hXM a)
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty μ
  have hvM : v ≤ ∫ ω, M ω ∂P := by
    change Finset.univ.sup' Finset.univ_nonempty μ ≤ _
    rw [ha₀]
    exact hMa a₀
  -- when `E M = v`, every best move is the maximum almost surely
  have hall : ∫ ω, M ω ∂P = v → ∀ a, μ a = v → X a =ᵐ[P] M := by
    intro hMv a ha
    have hnn : 0 ≤ᵐ[P] fun ω ↦ M ω - X a ω :=
      Eventually.of_forall fun ω ↦ sub_nonneg.2 (hXM a ω)
    have h0 : ∫ ω, M ω - X a ω ∂P = 0 := by
      rw [integral_sub hMint (hX a)]
      change ∫ ω, M ω ∂P - μ a = 0
      rw [hMv, ha, sub_self]
    have := (integral_eq_zero_iff_of_nonneg_ae hnn (hMint.sub (hX a))).1 h0
    filter_upwards [this] with ω hω
    simp only [Pi.zero_apply, sub_eq_zero] at hω
    exact hω.symm
  refine ⟨hBv, ?_, hvM, ⟨fun h ↦ ⟨a₀, ha₀.symm, hall h a₀ ha₀.symm⟩, ?_⟩, hall⟩
  · rw [hBv]
    have : 0 ≤ ∑ a, w a * (v - μ a) :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw0 a) (sub_nonneg.2 (hμv a))
    linarith
  · rintro ⟨a, ha, hae⟩
    rw [← ha]
    exact (integral_congr_ae hae).symm

/-! ### Two moves with equal visits -/

-- A function whose square is dominated by `ε₁² + ε₂²` has an integrable square.
private theorem integrable_sq_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε₁ ε₂ g : Ω → ℝ} (h₁ : MemLp ε₁ 2 P) (h₂ : MemLp ε₂ 2 P) (hg : AEStronglyMeasurable g P)
    (hle : ∀ ω, g ω ^ 2 ≤ ε₁ ω ^ 2 + ε₂ ω ^ 2) : Integrable (fun ω ↦ g ω ^ 2) P :=
  Integrable.mono' (h₁.integrable_sq.add h₂.integrable_sq) (hg.pow 2)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle ω)

/-- **For two moves of values $\mu_1, \mu_2$ with equal visits and average results
$\mu_k + \varepsilon_k$, where the errors $\varepsilon_k$ are square-integrable with second moment
$E[\varepsilon_k^2] = V$, the mean backup has $E[(B - v)^2] = (\mu_1 - \mu_2)^2/4 + V/2$ when the
errors have mean $0$ and $E[\varepsilon_1 \varepsilon_2] = 0$; for $\mu_1 = \mu_2$ and errors whose
pair has the law of its negative the maximum backup has $E[(M - v)^2] = V$; always
$E[(M - v)^2] \le 2V$; and when the errors have mean $0$, $E[\varepsilon_1 \varepsilon_2] = 0$ and
$(\mu_1 - \mu_2)^2 > 6V$, the maximum backup has the smaller squared error.** Let $(\Omega, P)$ be a
probability space, $\varepsilon_1, \varepsilon_2$ square-integrable real random variables with
$E[\varepsilon_1^2] = E[\varepsilon_2^2] = V$ (the variance when their mean is $0$), $\mu_1, \mu_2$
real, $v = \max(\mu_1, \mu_2)$, $B = ((\mu_1 + \varepsilon_1) + (\mu_2 + \varepsilon_2))/2$ and
$M = \max(\mu_1 + \varepsilon_1, \mu_2 + \varepsilon_2)$. Then:

1. if $E[\varepsilon_1] = E[\varepsilon_2] = 0$ and $E[\varepsilon_1 \varepsilon_2] = 0$, then
   $E[(B - v)^2] = (\mu_1 - \mu_2)^2/4 + V/2$;
2. if $(\varepsilon_1, \varepsilon_2)$ has the same law as $(-\varepsilon_1, -\varepsilon_2)$ and
   $\mu_1 = \mu_2$, then $E[(M - v)^2] = V$;
3. $E[(M - v)^2] \le 2V$;
4. if $E[\varepsilon_1] = E[\varepsilon_2] = 0$, $E[\varepsilon_1 \varepsilon_2] = 0$ and
   $(\mu_1 - \mu_2)^2 > 6V$, then $E[(M - v)^2] < E[(B - v)^2]$.

The conditions of items 1 and 4 hold for independent errors of mean $0$, and the condition of item 2
for independent errors with laws symmetric about $0$.

Source: derived here. -/
theorem two_moves_squared_errors {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε₁ ε₂ : Ω → ℝ} (h₁ : MemLp ε₁ 2 P) (h₂ : MemLp ε₂ 2 P) {V : ℝ}
    (hV₁ : ∫ ω, ε₁ ω ^ 2 ∂P = V) (hV₂ : ∫ ω, ε₂ ω ^ 2 ∂P = V) (μ₁ μ₂ : ℝ) :
    let B : Ω → ℝ := fun ω ↦ ((μ₁ + ε₁ ω) + (μ₂ + ε₂ ω)) / 2
    let M : Ω → ℝ := fun ω ↦ max (μ₁ + ε₁ ω) (μ₂ + ε₂ ω)
    let v := max μ₁ μ₂
    ((∫ ω, ε₁ ω ∂P = 0) → (∫ ω, ε₂ ω ∂P = 0) → (∫ ω, ε₁ ω * ε₂ ω ∂P = 0) →
      ∫ ω, (B ω - v) ^ 2 ∂P = (μ₁ - μ₂) ^ 2 / 4 + V / 2) ∧
    (IdentDistrib (fun ω ↦ (ε₁ ω, ε₂ ω)) (fun ω ↦ (-ε₁ ω, -ε₂ ω)) P P → μ₁ = μ₂ →
      ∫ ω, (M ω - v) ^ 2 ∂P = V) ∧
    ∫ ω, (M ω - v) ^ 2 ∂P ≤ 2 * V ∧
    ((∫ ω, ε₁ ω ∂P = 0) → (∫ ω, ε₂ ω ∂P = 0) → (∫ ω, ε₁ ω * ε₂ ω ∂P = 0) →
      6 * V < (μ₁ - μ₂) ^ 2 → ∫ ω, (M ω - v) ^ 2 ∂P < ∫ ω, (B ω - v) ^ 2 ∂P) := by
  intro B M v
  have hi₁ : Integrable ε₁ P := h₁.integrable one_le_two
  have hi₂ : Integrable ε₂ P := h₂.integrable one_le_two
  have hs₁ := h₁.integrable_sq
  have hs₂ := h₂.integrable_sq
  have hm₁ := h₁.aestronglyMeasurable
  have hm₂ := h₂.aestronglyMeasurable
  have hprod : Integrable (fun ω ↦ ε₁ ω * ε₂ ω) P := by
    refine Integrable.mono' (g := fun ω ↦ (ε₁ ω ^ 2 + ε₂ ω ^ 2) / 2)
      ((hs₁.add hs₂).div_const 2) (hm₁.mul hm₂) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|ε₁ ω| - |ε₂ ω|), sq_abs (ε₁ ω), sq_abs (ε₂ ω)]
  -- the mean backup
  have hmean : (∫ ω, ε₁ ω ∂P = 0) → (∫ ω, ε₂ ω ∂P = 0) → (∫ ω, ε₁ ω * ε₂ ω ∂P = 0) →
      ∫ ω, (B ω - v) ^ 2 ∂P = (μ₁ - μ₂) ^ 2 / 4 + V / 2 := by
    intro e₁ e₂ e₁₂
    set c := (μ₁ + μ₂) / 2 - v with hc
    have hc2 : c ^ 2 = (μ₁ - μ₂) ^ 2 / 4 := by
      rcases le_total μ₁ μ₂ with h | h
      · rw [hc, show v = μ₂ from max_eq_right h]; ring
      · rw [hc, show v = μ₁ from max_eq_left h]; ring
    have hpt : ∀ ω, (B ω - v) ^ 2 = c ^ 2 + c * ε₁ ω + c * ε₂ ω + ε₁ ω ^ 2 / 4 + ε₂ ω ^ 2 / 4 +
        ε₁ ω * ε₂ ω / 2 := fun ω ↦ by simp only [B, hc]; ring
    simp_rw [hpt]
    rw [integral_add, integral_add, integral_add, integral_add, integral_add, integral_const,
      integral_const_mul, integral_const_mul, integral_div, integral_div, integral_div, e₁, e₂,
      e₁₂, hV₁, hV₂, hc2]
    · simp; ring
    all_goals first
      | exact integrable_const _
      | exact hi₁.const_mul _
      | exact hi₂.const_mul _
      | exact hs₁.div_const _
      | exact hs₂.div_const _
      | exact hprod.div_const _
      | exact (integrable_const _).add (hi₁.const_mul _)
      | exact ((integrable_const _).add (hi₁.const_mul _)).add (hi₂.const_mul _)
      | exact (((integrable_const _).add (hi₁.const_mul _)).add (hi₂.const_mul _)).add
          (hs₁.div_const _)
      | exact ((((integrable_const _).add (hi₁.const_mul _)).add (hi₂.const_mul _)).add
          (hs₁.div_const _)).add (hs₂.div_const _)
  -- the maximum backup moves at most by the larger error
  have hMle : ∀ ω, (M ω - v) ^ 2 ≤ ε₁ ω ^ 2 + ε₂ ω ^ 2 := by
    intro ω
    have h := abs_max_sub_max_le_max (μ₁ + ε₁ ω) (μ₂ + ε₂ ω) μ₁ μ₂
    simp only [add_sub_cancel_left] at h
    have h2 : |M ω - v| ^ 2 ≤ (max |ε₁ ω| |ε₂ ω|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h2
    rcases le_total |ε₁ ω| |ε₂ ω| with h' | h'
    · rw [max_eq_right h', sq_abs] at h2; nlinarith [sq_nonneg (ε₁ ω)]
    · rw [max_eq_left h', sq_abs] at h2; nlinarith [sq_nonneg (ε₂ ω)]
  have hMm : AEStronglyMeasurable (fun ω ↦ M ω - v) P :=
    (((aestronglyMeasurable_const.add hm₁).sup (aestronglyMeasurable_const.add hm₂)).sub
      aestronglyMeasurable_const)
  have hMi : Integrable (fun ω ↦ (M ω - v) ^ 2) P := integrable_sq_of_le h₁ h₂ hMm hMle
  have hbound : ∫ ω, (M ω - v) ^ 2 ∂P ≤ 2 * V := by
    calc ∫ ω, (M ω - v) ^ 2 ∂P ≤ ∫ ω, ε₁ ω ^ 2 + ε₂ ω ^ 2 ∂P :=
          integral_mono hMi (hs₁.add hs₂) hMle
      _ = 2 * V := by rw [integral_add hs₁ hs₂, hV₁, hV₂]; ring
  refine ⟨hmean, fun hsym hμ ↦ ?_, hbound, fun e₁ e₂ e₁₂ hgap ↦ ?_⟩
  · -- for equal moves, the maximum and the minimum of the errors have the same square mean
    have hMω : ∀ ω, M ω - v = max (ε₁ ω) (ε₂ ω) := fun ω ↦ by
      simp only [M, v, hμ, max_self]; rw [max_add_add_left]; ring
    simp_rw [hMω]
    have hmax : Integrable (fun ω ↦ max (ε₁ ω) (ε₂ ω) ^ 2) P :=
      integrable_sq_of_le h₁ h₂ (hm₁.sup hm₂) fun ω ↦ by
        rcases le_total (ε₁ ω) (ε₂ ω) with h | h
        · rw [max_eq_right h]; nlinarith [sq_nonneg (ε₁ ω)]
        · rw [max_eq_left h]; nlinarith [sq_nonneg (ε₂ ω)]
    have hmin : Integrable (fun ω ↦ min (ε₁ ω) (ε₂ ω) ^ 2) P :=
      integrable_sq_of_le h₁ h₂ (hm₁.inf hm₂) fun ω ↦ by
        rcases le_total (ε₁ ω) (ε₂ ω) with h | h
        · rw [min_eq_left h]; nlinarith [sq_nonneg (ε₂ ω)]
        · rw [min_eq_right h]; nlinarith [sq_nonneg (ε₁ ω)]
    have hsymm : ∫ ω, max (ε₁ ω) (ε₂ ω) ^ 2 ∂P = ∫ ω, min (ε₁ ω) (ε₂ ω) ^ 2 ∂P := by
      have h := (hsym.comp (u := fun z : ℝ × ℝ ↦ max z.1 z.2 ^ 2) (by fun_prop)).integral_eq
      simp only [Function.comp_def] at h
      rw [h]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only
      rw [max_neg_neg, neg_sq]
    have hsum : ∫ ω, max (ε₁ ω) (ε₂ ω) ^ 2 ∂P + ∫ ω, min (ε₁ ω) (ε₂ ω) ^ 2 ∂P = 2 * V := by
      have h2V : 2 * V = ∫ ω, ε₁ ω ^ 2 + ε₂ ω ^ 2 ∂P := by
        rw [integral_add hs₁ hs₂, hV₁, hV₂]; ring
      rw [← integral_add hmax hmin, h2V]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      rcases le_total (ε₁ ω) (ε₂ ω) with h | h
      · simp only; rw [max_eq_right h, min_eq_left h, add_comm]
      · simp only; rw [max_eq_left h, min_eq_right h]
    linarith
  · rw [hmean e₁ e₂ e₁₂]
    linarith

/-! ### Power means between the two -/

/-- **For finitely many nonnegative values $x_a$ with visits $n_a \ge 1$, $n = \sum_a n_a$ and
weights $w_a = n_a/n$, the power mean $M_p = (\sum_a w_a x_a^p)^{1/p}$ satisfies
$\sum_a w_a x_a \le M_p \le \max_a x_a$ and $w_c^{1/p} x_c \le M_p$ for every $c$ and every
$p \ge 1$, does not decrease in $p \ge 1$, and tends to $\max_a x_a$ as $p \to \infty$.** Let $A$ be
a finite nonempty set, $n_a \ge 1$ integers, $n = \sum_a n_a$, $w_a = n_a/n$, and $x_a \ge 0$ real
numbers. For real $p$ let $M_p = (\sum_a w_a x_a^p)^{1/p}$. Then:

1. for every $p \ge 1$, $\sum_a w_a x_a \le M_p \le \max_a x_a$;
2. for $1 \le p \le q$, $M_p \le M_q$;
3. for every $p \ge 1$ and every $c$, $w_c^{1/p} x_c \le M_p$;
4. $M_p \to \max_a x_a$ as $p \to \infty$.

Source: derived here, except that the first inequality of item 1 and item 2, for positive values,
are cases of the weighted power mean inequality for positive terms, positive weights and exponents
$0 < \alpha < \beta$: Sanja Kovač and Josip Pečarić, *Power Sum Inequalities for Monotone Sequences
with Applications to Fibonacci Numbers*, INTEGERS 26 (2026), Article A101, Theorem 4(ii) (in the
paper $\alpha = (r + s)/2$ and the sequence is monotone) (not read; unverified). -/
theorem power_mean_backup {ι : Type*} [Fintype ι] [Nonempty ι] (n : ι → ℕ) (hn : ∀ a, 1 ≤ n a)
    (x : ι → ℝ) (hx : ∀ a, 0 ≤ x a) :
    let w : ι → ℝ := fun a ↦ n a / ∑ b, n b
    let Mp : ℝ → ℝ := fun p ↦ (∑ a, w a * x a ^ p) ^ (1 / p)
    (∀ p, 1 ≤ p → ∑ a, w a * x a ≤ Mp p ∧ Mp p ≤ Finset.univ.sup' Finset.univ_nonempty x) ∧
    (∀ p q, 1 ≤ p → p ≤ q → Mp p ≤ Mp q) ∧
    (∀ p, 1 ≤ p → ∀ c, w c ^ (1 / p) * x c ≤ Mp p) ∧
    Tendsto Mp atTop (𝓝 (Finset.univ.sup' Finset.univ_nonempty x)) := by
  intro w Mp
  have hN : (0 : ℝ) < ((∑ b, n b : ℕ) : ℝ) := by
    have : 0 < ∑ b, n b := Finset.sum_pos (fun b _ ↦ hn b) Finset.univ_nonempty
    exact_mod_cast this
  have hw0 : ∀ a, 0 < w a := fun a ↦
    div_pos (by exact_mod_cast hn a) hN
  have hw1 : ∑ a, w a = 1 := by
    simp only [w, ← Finset.sum_div]
    rw [← Nat.cast_sum]
    exact div_self hN.ne'
  set xm := Finset.univ.sup' Finset.univ_nonempty x with hxm
  have hxle : ∀ a, x a ≤ xm := fun a ↦ Finset.le_sup' x (Finset.mem_univ a)
  have hxm0 : 0 ≤ xm := (hx (Classical.arbitrary ι)).trans (hxle _)
  have hS0 : ∀ p : ℝ, 0 ≤ ∑ a, w a * x a ^ p := fun p ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw0 a).le (Real.rpow_nonneg (hx a) p)
  -- the weighted power mean inequality, with total weight `1`
  have hpm : ∀ α β : ℝ, 0 < α → α ≤ β → ∑ a, w a * x a ^ α ≤ (∑ a, w a * x a ^ β) ^ (α / β) := by
    intro α β hα hαβ
    have h := MetaMathlibExt.Real.sum_mul_rpow_le_mul_rpow_div Finset.univ w x
      (fun a _ ↦ (hw0 a).le) (by rw [hw1]; exact one_pos) (fun a _ ↦ hx a) hα hαβ
    rwa [hw1, one_mul, div_one] at h
  -- the power mean is at most the largest value
  have hup : ∀ p, 1 ≤ p → Mp p ≤ xm := by
    intro p hp
    have hp0 : 0 < p := by linarith
    have hle : ∑ a, w a * x a ^ p ≤ xm ^ p := by
      calc ∑ a, w a * x a ^ p ≤ ∑ a, w a * xm ^ p := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx a) (hxle a) hp0.le) (hw0 a).le
        _ = xm ^ p := by rw [← Finset.sum_mul, hw1, one_mul]
    calc Mp p ≤ (xm ^ p) ^ (1 / p) := Real.rpow_le_rpow (hS0 p) hle (by positivity)
      _ = xm := by rw [← Real.rpow_mul hxm0, mul_one_div_cancel hp0.ne', Real.rpow_one]
  -- each value weighted by `w c ^ (1 / p)` is below the power mean
  have hlow : ∀ p, 1 ≤ p → ∀ c, w c ^ (1 / p) * x c ≤ Mp p := by
    intro p hp c
    have hp0 : 0 < p := by linarith
    have hle : w c * x c ^ p ≤ ∑ a, w a * x a ^ p :=
      Finset.single_le_sum (f := fun a ↦ w a * x a ^ p)
        (fun a _ ↦ mul_nonneg (hw0 a).le (Real.rpow_nonneg (hx a) p)) (Finset.mem_univ c)
    calc w c ^ (1 / p) * x c = (w c * x c ^ p) ^ (1 / p) := by
          rw [Real.mul_rpow (hw0 c).le (Real.rpow_nonneg (hx c) p), ← Real.rpow_mul (hx c),
            mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ Mp p := Real.rpow_le_rpow (mul_nonneg (hw0 c).le (Real.rpow_nonneg (hx c) p)) hle
          (by positivity)
  refine ⟨fun p hp ↦ ⟨?_, hup p hp⟩, fun p q hp hpq ↦ ?_, hlow, ?_⟩
  · -- the plain weighted mean is below the power mean
    have hp0 : 0 < p := by linarith
    have h := hpm 1 p one_pos hp
    simp only [Real.rpow_one] at h
    exact h
  · have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := by linarith
    have h := hpm p q hp0 hpq
    calc Mp p ≤ ((∑ a, w a * x a ^ q) ^ (p / q)) ^ (1 / p) :=
          Real.rpow_le_rpow (hS0 p) h (by positivity)
      _ = Mp q := by
          rw [← Real.rpow_mul (hS0 q)]
          congr 1
          field_simp
  · -- squeeze between `w c ^ (1 / p) x c` for a largest value and `max x`
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    have hlim : Tendsto (fun p : ℝ ↦ w c ^ (1 / p) * x c) atTop (𝓝 xm) := by
      have h1 : Tendsto (fun p : ℝ ↦ w c ^ (1 / p)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
        have := (tendsto_const_nhds (x := w c)).rpow h0 (Or.inl (hw0 c).ne')
        simpa using this
      have := h1.mul_const (x c)
      rw [one_mul] at this
      rw [hxm, hc]
      exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with p hp using hlow p hp c
    · filter_upwards [eventually_ge_atTop 1] with p hp using hup p hp

/-! ### Backups in a complete tree -/

/-- **Mean backup in a complete tree.** For integers $b$ and $D \ge 0$ and real values $f(p)$ of the
leaves $p = (p_1, \dots, p_D) \in \{1, \dots, b\}^D$ of the complete tree with $b$ moves per node
and depth $D$, the mean backup of a tree of depth $0$ is the value of its single leaf, and that of a
tree of depth $D + 1$ is $\frac{1}{b}$ times the sum over the first move $a$ of the mean backups of
the subtrees of depth $D$ with leaf values $f(a, p_1, \dots, p_D)$.

Source: introduced here. -/
noncomputable def meanBackup (b : ℕ) : (D : ℕ) → ((Fin D → Fin b) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | D + 1, f => (1 / b : ℝ) * ∑ a, meanBackup b D (fun p ↦ f (Fin.cons a p))

/-- **Maximum backup in a complete tree.** For integers $b \ge 1$ and $D \ge 0$ and real values
$f(p)$ of the leaves $p \in \{1, \dots, b\}^D$, the maximum backup of a tree of depth $0$ is the
value of its single leaf, and that of a tree of depth $D + 1$ is the largest, over the first move
$a$, of the maximum backups of the subtrees with leaf values $f(a, p_1, \dots, p_D)$.

Source: introduced here. -/
noncomputable def maxBackup (b : ℕ) [NeZero b] : (D : ℕ) → ((Fin D → Fin b) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | D + 1, f => Finset.univ.sup' Finset.univ_nonempty fun a ↦
      maxBackup b D (fun p ↦ f (Fin.cons a p))

-- A sum over the leaves of depth `D + 1` is a sum over the first move and the rest.
private theorem sum_leaves_succ {b D : ℕ} (f : (Fin (D + 1) → Fin b) → ℝ) :
    ∑ p, f p = ∑ a, ∑ q : Fin D → Fin b, f (Fin.cons a q) := by
  rw [← (Fin.consEquiv fun _ : Fin (D + 1) ↦ Fin b).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **In the complete tree with $b \ge 1$ moves per node and depth $D \ge 0$, where every leaf is
visited equally often, the mean backup of leaf values $f$ at the root is $\sum_p f(p)/b^D$ and the
maximum backup is $\max_p f(p)$; for the value $1$ at one leaf and $0$ elsewhere they are $b^{-D}$
and $1$.** Let $b \ge 1$ and $D \ge 0$ be integers and $f$ a real function on the leaves
$\{1, \dots, b\}^D$. The mean backup averages the backups of the $b$ children with equal weights
$1/b$, as when every move is visited equally often, and the maximum backup takes their largest
backup. Then:

1. the mean backup at the root is $\sum_p f(p)/b^D$;
2. the maximum backup at the root is $\max_p f(p)$;
3. for every leaf $q$, with $f(q) = 1$ and $f(p) = 0$ for $p \ne q$, the mean backup is $1/b^D$ and
   the maximum backup is $1$.

Source: derived here, except that item 1, read with equal visits and the leaf values as the means of
the leaves, is the identity for the mean of a node and the means of its leaves: P.-A. Coquelin and
R. Munos, *Bandit algorithms for tree search* (Section 1, PDF p. 4), which writes
$X_{i,n_i} = \frac{1}{n_i} \sum_{j \in L(i)} n_j X_{j,n_j}$ in a binary tree with rewards in
$[0, 1]$ (not read; unverified); the identification of the mean backup with that mean is not
formalized. -/
theorem tree_backups (b : ℕ) [NeZero b] (D : ℕ) (f : (Fin D → Fin b) → ℝ) :
    meanBackup b D f = (∑ p, f p) / b ^ D ∧
    maxBackup b D f = Finset.univ.sup' Finset.univ_nonempty f ∧
    ∀ q : Fin D → Fin b, meanBackup b D (fun p ↦ if p = q then 1 else 0) = 1 / b ^ D ∧
      maxBackup b D (fun p ↦ if p = q then 1 else 0) = 1 := by
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  have hmean : ∀ D (f : (Fin D → Fin b) → ℝ), meanBackup b D f = (∑ p, f p) / b ^ D := by
    intro D
    induction D with
    | zero =>
      intro f
      simp only [meanBackup, pow_zero, div_one, Finset.univ_unique, Finset.sum_singleton]
      congr 1
    | succ D ih =>
      intro f
      simp only [meanBackup, ih, sum_leaves_succ f, ← Finset.sum_div]
      rw [pow_succ]
      field_simp
  have hmax : ∀ D (f : (Fin D → Fin b) → ℝ),
      maxBackup b D f = Finset.univ.sup' Finset.univ_nonempty f := by
    intro D
    induction D with
    | zero =>
      intro f
      simp only [maxBackup]
      refine le_antisymm (Finset.le_sup' f (Finset.mem_univ _)) (Finset.sup'_le _ _ fun p _ ↦ ?_)
      rw [Subsingleton.elim p Fin.elim0]
    | succ D ih =>
      intro f
      simp only [maxBackup, ih]
      refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ Finset.sup'_le _ _ fun q _ ↦
        Finset.le_sup' f (Finset.mem_univ _)) (Finset.sup'_le _ _ fun p _ ↦ ?_)
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (p 0)))
      refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ (Fin.tail p)))
      simp only [Fin.cons_self_tail]
  refine ⟨hmean D f, hmax D f, fun q ↦ ⟨?_, ?_⟩⟩
  · rw [hmean]
    simp
  · rw [hmax]
    refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_) ?_
    · split_ifs <;> norm_num
    · exact le_trans (by simp) (Finset.le_sup' _ (Finset.mem_univ q))

end Cslib.Algorithms.Lean.MarkovDecision.MeanOrMaxBackup
