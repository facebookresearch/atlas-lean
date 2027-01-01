/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.AsyncIteration

public import CSLibExt.MachineLearning.StochasticApproximation.NoiseAveraging

/-!
# Scaled iterates

Tsitsiklis (1994), proof of Theorem 1 (pp. 190-192), with general positive weights `v`: the
running weighted maximum `M(t)` (eq. (12)), the box radius `G(t)` with eqs. (13) and (14), the
rescaled noise `w_i(t) / (v_i G(t))`, Lemma 2 with eq. (15) (`ae_uniform_tail_scaledNoise`) and
Lemma 3 (`box_invariant`). Lemma 3 is stated without the source's premise that `x` is unbounded,
which its proof does not use, and carries the running-maximum invariant. `ae_scaledIterate`
isolates the scaled-iterate argument of the proof of Theorem 1.

The noise hypotheses use `IsCenteredNoise` with the envelope `A + B * M₁(t) ^ 2`, where `M₁` is
the unit-weight running maximum (Assumption 2(e)); the iteration map is assumed Borel measurable,
which gives the measurability of `M` and `G` that the source calls easily seen.

`ae_uniform_tail_scaledNoise_of_stronglyAdapted` and `ae_scaledIterate_of_stronglyAdapted` assume
instead that the iterates are adapted, which is all that this measurability needs: they need no
Borel map, measurable initial state or measurable read times, and the first needs no update rule.
`ae_uniform_tail_scaledNoise` and `ae_scaledIterate` follow from them through
`IsAsyncIteration.stronglyAdapted`. `weightedMaxNorm_eq_norm_div` and `runMax_one_eq_norm` write
the weighted maximum norm and the unit-weight running maximum as maximum norms.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16
  (1994), 185-202.
-/

@[expose] public section

open MeasureTheory Filter Topology

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging

namespace Cslib.MachineLearning.StochasticApproximation.ScaledIterate

variable {Ω ι : Type*}

/-- Running weighted maximum `M(t) = max_{s ≤ t} ‖x(s)‖_v` of one path (eq. (12)). -/
noncomputable def runMax (v : ι → ℝ) (x : ℕ → ι → ℝ) : ℕ → ℝ
  | 0 => weightedMaxNorm v (x 0)
  | t + 1 => max (runMax v x t) (weightedMaxNorm v (x (t + 1)))

/-- Box radius (p. 191): `G(0) = max (M 0) G₀`; unchanged while `M(t+1) ≤ (1+ε) G(t)`,
otherwise reset by the `sInf` grid rule below. For `G₀ > 0` and `ε > 0`, that reset is the
least grid point `G₀ (1+ε)^k` at least `M(t+1)`. -/
noncomputable def boxRadius (G₀ ε : ℝ) (M : ℕ → ℝ) : ℕ → ℝ
  | 0 => max (M 0) G₀
  | t + 1 =>
    if M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t then boxRadius G₀ ε M t
    else G₀ * (1 + ε) ^ sInf {k : ℕ | M (t + 1) ≤ G₀ * (1 + ε) ^ k}

/-- The box radius along the path `ω`. -/
noncomputable def boxProcess (v : ι → ℝ) (G₀ ε : ℝ) (x : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  boxRadius G₀ ε (runMax v fun s => x s ω) t

/-- Rescaled noise `w_i(t) / (v_i G(t))` (p. 191, weighted). -/
noncomputable def scaledNoise (v : ι → ℝ) (G : ℕ → Ω → ℝ) (w : ι → ℕ → Ω → ℝ) (i : ι) (t : ℕ)
    (ω : Ω) : ℝ :=
  w i t ω / (v i * G t ω)

section Box

variable {G₀ ε : ℝ}

theorem boxRadius_zero (G₀ ε : ℝ) (M : ℕ → ℝ) : boxRadius G₀ ε M 0 = max (M 0) G₀ := by
  rfl

theorem boxRadius_succ (G₀ ε : ℝ) (M : ℕ → ℝ) (t : ℕ) :
    boxRadius G₀ ε M (t + 1) =
      if M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t then boxRadius G₀ ε M t
      else G₀ * (1 + ε) ^ sInf {k : ℕ | M (t + 1) ≤ G₀ * (1 + ε) ^ k} := by
  rfl

theorem exists_le_mul_pow (hG₀ : 0 < G₀) (hε : 0 < ε) (r : ℝ) :
    ∃ k : ℕ, r ≤ G₀ * (1 + ε) ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / G₀) (lt_add_of_pos_right 1 hε)
  exact ⟨k, (div_le_iff₀' hG₀).1 hk.le⟩

theorem le_mul_pow_sInf (hG₀ : 0 < G₀) (hε : 0 < ε) (r : ℝ) :
    r ≤ G₀ * (1 + ε) ^ sInf {k : ℕ | r ≤ G₀ * (1 + ε) ^ k} :=
  Nat.sInf_mem (s := {k : ℕ | r ≤ G₀ * (1 + ε) ^ k}) (exists_le_mul_pow hG₀ hε r)

theorem le_boxRadius (hG₀ : 0 < G₀) (hε : 0 < ε) (M : ℕ → ℝ) :
    ∀ t, G₀ ≤ boxRadius G₀ ε M t := by
  intro t
  induction t with
  | zero => exact le_max_right _ _
  | succ t ih =>
    rw [boxRadius_succ]
    split_ifs
    · exact ih
    · exact le_mul_of_one_le_right hG₀.le (one_le_pow₀ (by linarith))

theorem boxRadius_succ_of_le {M : ℕ → ℝ} {t : ℕ}
    (h : M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t) :
    boxRadius G₀ ε M (t + 1) = boxRadius G₀ ε M t := by
  rw [boxRadius_succ, ite_eq_left h]

theorem lt_boxRadius_succ_of_lt (hG₀ : 0 < G₀) (hε : 0 < ε) {M : ℕ → ℝ} {t : ℕ}
    (h : (1 + ε) * boxRadius G₀ ε M t < M (t + 1)) :
    M (t + 1) ≤ boxRadius G₀ ε M (t + 1) ∧ boxRadius G₀ ε M t < boxRadius G₀ ε M (t + 1) := by
  have hnot : ¬ M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t := not_le_of_gt h
  rw [boxRadius_succ, ite_eq_right hnot]
  refine ⟨le_mul_pow_sInf hG₀ hε _, ?_⟩
  have hpos := lt_of_lt_of_le hG₀ (le_boxRadius hG₀ hε M t)
  have hlt : boxRadius G₀ ε M t < (1 + ε) * boxRadius G₀ ε M t :=
    lt_mul_of_one_lt_left hpos (by linarith)
  exact lt_of_lt_of_le (lt_trans hlt h) (le_mul_pow_sInf hG₀ hε _)

theorem monotone_boxRadius (hG₀ : 0 < G₀) (hε : 0 < ε) (M : ℕ → ℝ) :
    Monotone (boxRadius G₀ ε M) := by
  apply monotone_nat_of_le_succ
  intro t
  by_cases h : M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t
  · rw [boxRadius_succ_of_le h]
  · exact le_of_lt (lt_boxRadius_succ_of_lt hG₀ hε (lt_of_not_ge h)).2

/-- Eq. (13). -/
theorem le_one_add_mul_boxRadius (hG₀ : 0 < G₀) (hε : 0 < ε) (M : ℕ → ℝ) :
    ∀ t, M t ≤ (1 + ε) * boxRadius G₀ ε M t := by
  intro t
  have hle : boxRadius G₀ ε M t ≤ (1 + ε) * boxRadius G₀ ε M t :=
    le_mul_of_one_le_left (hG₀.le.trans (le_boxRadius hG₀ hε M t)) (by linarith)
  cases t with
  | zero => exact (le_max_left _ _).trans hle
  | succ t =>
    by_cases h : M (t + 1) ≤ (1 + ε) * boxRadius G₀ ε M t
    · rwa [boxRadius_succ_of_le h]
    · exact (lt_boxRadius_succ_of_lt hG₀ hε (lt_of_not_ge h)).1.trans hle

/-- Eq. (14). -/
theorem le_boxRadius_of_lt (hG₀ : 0 < G₀) (hε : 0 < ε) {M : ℕ → ℝ} {t : ℕ}
    (h : boxRadius G₀ ε M t < boxRadius G₀ ε M (t + 1)) :
    M (t + 1) ≤ boxRadius G₀ ε M (t + 1) :=
  (lt_boxRadius_succ_of_lt hG₀ hε (lt_of_not_ge fun hle => h.ne (boxRadius_succ_of_le hle).symm)).1

theorem le_boxRadius_zero (G₀ ε : ℝ) (M : ℕ → ℝ) : M 0 ≤ boxRadius G₀ ε M 0 := le_max_left _ _

/-- For `G₀ > 0` and `ε > 0`, if `M` is unbounded above, the box radius grows infinitely
often. -/
theorem frequently_boxRadius_lt_succ (hG₀ : 0 < G₀) (hε : 0 < ε) {M : ℕ → ℝ}
    (hM : ¬ BddAbove (Set.range M)) :
    ∃ᶠ t in atTop, boxRadius G₀ ε M t < boxRadius G₀ ε M (t + 1) := by
  by_contra hcon
  rw [not_frequently, eventually_atTop] at hcon
  obtain ⟨T, hT⟩ := hcon
  refine hM ⟨(1 + ε) * boxRadius G₀ ε M T, Set.forall_mem_range.2 fun t =>
    (le_one_add_mul_boxRadius hG₀ hε M t).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))⟩
  rcases le_total t T with h | h
  · exact monotone_boxRadius hG₀ hε M h
  · exact Nat.le_induction le_rfl (fun n hn ih => (not_lt.1 (hT n hn)).trans ih) t h

end Box

section RunMax

theorem runMax_zero (v : ι → ℝ) (x : ℕ → ι → ℝ) : runMax v x 0 = weightedMaxNorm v (x 0) := by
  rfl

theorem runMax_succ (v : ι → ℝ) (x : ℕ → ι → ℝ) (t : ℕ) :
    runMax v x (t + 1) = max (runMax v x t) (weightedMaxNorm v (x (t + 1))) := by
  rfl

theorem weightedMaxNorm_le_runMax (v : ι → ℝ) (x : ℕ → ι → ℝ) {s t : ℕ} (hst : s ≤ t) :
    weightedMaxNorm v (x s) ≤ runMax v x t := by
  revert hst
  induction t with
  | zero =>
    intro hst
    have hs : s = 0 := by omega
    rw [hs, runMax_zero]
  | succ t ih =>
    intro hst
    rw [runMax_succ]
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_max_right _ _
    · exact le_trans (ih (Nat.le_of_lt_add_one hlt)) (le_max_left _ _)

theorem runMax_le (v : ι → ℝ) (x : ℕ → ι → ℝ) {t : ℕ} {r : ℝ}
    (h : ∀ s ≤ t, weightedMaxNorm v (x s) ≤ r) : runMax v x t ≤ r := by
  induction t with
  | zero => exact h 0 le_rfl
  | succ t ih => exact max_le (ih fun s hs => h s (hs.trans t.le_succ)) (h _ le_rfl)

/-- **The weighted maximum norm as a maximum norm.** For finitely many coordinates and positive
weights $v_i$, the weighted maximum norm $\max_i |y_i| / v_i$ of a real vector $y$ equals the
maximum norm $\max_i |y_i / v_i|$ of the rescaled vector $(y_i / v_i)_i$; with no coordinates both
are $0$. The source reduces positive weights to unit weights by rescaling the coordinates; this
identity is that reduction for the norm.

Source: [J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*
(eq. (6), p. 189, and Section 4, p. 190)][tsitsiklis1994asynchronous]. -/
theorem weightedMaxNorm_eq_norm_div [Fintype ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) (y : ι → ℝ) :
    weightedMaxNorm v y = ‖fun i => y i / v i‖ := by
  rw [← weightedMaxNorm_one_eq_norm]
  refine iSup_congr fun i => ?_
  rw [abs_div, abs_of_pos (hv i), div_one]

/-- **The unit-weight running maximum as a maximum norm.** For finitely many coordinates, real
vectors $y(0), y(1), \dots$ and a time $t$, the running maximum with unit weights,
$\max_{s \le t} \max_i |y_i(s)|$, equals the maximum norm of the family $(y(s))_{s \le t}$, the
largest $|y_i(s)|$ over all times $s \le t$ and all coordinates $i$; with no coordinates both are
$0$. -/
theorem runMax_one_eq_norm [Fintype ι] (y : ℕ → ι → ℝ) (t : ℕ) :
    runMax (fun _ => 1) y t = ‖fun s : Fin (t + 1) => y s‖ := by
  refine le_antisymm (runMax_le _ _ fun s hs => ?_) ?_
  · rw [weightedMaxNorm_one_eq_norm]
    exact norm_le_pi_norm (fun s : Fin (t + 1) => y s) ⟨s, Nat.lt_succ_of_le hs⟩
  · have h0 : 0 ≤ runMax (fun _ => 1) y t :=
      (weightedMaxNorm_nonneg (fun _ => one_pos) _).trans
        (weightedMaxNorm_le_runMax _ _ (Nat.zero_le t))
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun s => ?_
    rw [← weightedMaxNorm_one_eq_norm]
    exact weightedMaxNorm_le_runMax _ _ s.is_le

end RunMax

/-- For finitely many coordinates, positive weights `v`, `G₀ > 0` and `ε > 0`: eq. (11) from
Assumption 6 (eq. (9)): on the box of radius `(1 + ε) g` with `g ≥ G₀`, under
the admissibility condition `(1 + ε) (β G₀ + D) ≤ G₀`, each `|F_i|` is at most `v_i g`. `D ≥ 0`
follows from (9) at `0`. -/
theorem abs_apply_le_of_growth [Finite ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {F : (ι → ℝ) → ι → ℝ} {β D G₀ ε g : ℝ} (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + D)
    (hG₀ : 0 < G₀) (hε : 0 < ε) (hpar : (1 + ε) * (β * G₀ + D) ≤ G₀) (hg : G₀ ≤ g)
    {y : ι → ℝ} (hy : weightedMaxNorm v y ≤ (1 + ε) * g) (i : ι) : |F y i| ≤ v i * g := by
  have hD : 0 ≤ D := by
    have h0 : weightedMaxNorm v 0 = 0 :=
      (weightedMaxNorm_le hv le_rfl (by simp)).antisymm (weightedMaxNorm_nonneg hv 0)
    simpa [h0] using (weightedMaxNorm_nonneg hv (F 0)).trans (hF 0)
  have hεD := mul_nonneg hε.le hD
  have hc : β * (1 + ε) ≤ 1 := le_of_mul_le_mul_right (by linarith) hG₀
  have hkey : β * weightedMaxNorm v y + D ≤ g := by
    linarith [mul_le_mul_of_nonneg_left hy hβ, mul_le_mul_of_nonneg_left hg (sub_nonneg.2 hc)]
  exact (abs_le_mul_weightedMaxNorm hv (F y) i).trans
    (mul_le_mul_of_nonneg_left ((hF y).trans hkey) (hv i).le)

/-- Admissible box parameters exist when `0 ≤ β < 1` (p. 191: `γ = 1/(1+ε)`, `βG₀ + D ≤ γG₀`). -/
theorem exists_boxParams {β D : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ G₀ ε : ℝ, 0 < G₀ ∧ 0 < ε ∧ (1 + ε) * (β * G₀ + D) ≤ G₀ := by
  have hβ : 0 < 1 + β := by linarith
  refine ⟨max (2 * D / (1 - β)) 1, (1 - β) / (1 + β), by positivity,
    div_pos (sub_pos.2 hβ1) hβ, ?_⟩
  have h := (div_le_iff₀ (sub_pos.2 hβ1)).1 (le_max_left (2 * D / (1 - β)) 1)
  rw [show 1 + (1 - β) / (1 + β) = 2 / (1 + β) by field_simp; ring, div_mul_eq_mul_div,
    div_le_iff₀ hβ]
  linarith

private theorem sa_s3_abs_le {a v_ g R ε : ℝ} (hv_ : 0 < v_)
    (hg : 0 < g) (hR : |R| ≤ ε) (h : |a / v_ - g * R| ≤ g) :
    |a| ≤ v_ * ((1 + ε) * g) := by
  have h1 : |g * R| ≤ g * ε := by rw [abs_mul, abs_of_pos hg]; gcongr
  have h2 := (abs_sub_abs_le_abs_sub (a / v_) (g * R)).trans h
  rw [abs_div, abs_of_pos hv_, sub_le_iff_le_add, div_le_iff₀ hv_] at h2
  linarith [mul_le_mul_of_nonneg_right h1 hv_.le]

/-- **Lemma 3** (p. 192), pathwise and without the source's vacuous "x unbounded" premise: for
the stated asynchronous update with nonfuture reads, the growth bound, positive weights, steps
in `[0, 1]`, `G₀ > 0`, `ε > 0` and the admissibility condition `(1 + ε) (β G₀ + D) ≤ G₀`, from a
time `t₀` with
`M(t₀) ≤ G(t₀)` after which every rescaled restarted noise stays within `ε`, the rescaled
iterate stays within `1` of the rescaled noise and the box radius never changes. -/
theorem box_invariant [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ}
    {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} {v : ι → ℝ} {β D G₀ ε : ℝ}
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + D)
    (hG₀ : 0 < G₀) (hε : 0 < ε) (hpar : (1 + ε) * (β * G₀ + D) ≤ G₀)
    {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1) {t₀ : ℕ}
    (hM : runMax v (fun s => x s ω) t₀ ≤ boxProcess v G₀ ε x t₀ ω)
    (hW : ∀ i n, |restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω| ≤ ε)
    (n : ℕ) :
    boxProcess v G₀ ε x (t₀ + n) ω = boxProcess v G₀ ε x t₀ ω ∧
      ∀ i, |x (t₀ + n) ω i / v i - boxProcess v G₀ ε x t₀ ω *
          restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω|
        ≤ boxProcess v G₀ ε x t₀ ω := by
  have hGg : G₀ ≤ boxProcess v G₀ ε x t₀ ω := le_boxRadius hG₀ hε _ _
  have hg0 : 0 < boxProcess v G₀ ε x t₀ ω := hG₀.trans_le hGg
  induction n with
  | zero =>
    refine ⟨rfl, fun i => ?_⟩
    simpa [restart, abs_div, abs_of_pos (hv i)] using (div_le_weightedMaxNorm v (x t₀ ω) i).trans
      ((weightedMaxNorm_le_runMax v (fun s => x s ω) le_rfl).trans hM)
  | succ n ih =>
    obtain ⟨hBn, hcoord⟩ := ih
    have hRM : runMax v (fun s => x s ω) (t₀ + n) ≤ (1 + ε) * boxProcess v G₀ ε x t₀ ω :=
      hBn ▸ le_one_add_mul_boxRadius hG₀ hε (runMax v fun s => x s ω) (t₀ + n)
    have hstep i : |x (t₀ + (n + 1)) ω i / v i - boxProcess v G₀ ε x t₀ ω *
        restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ (n + 1) ω| ≤
          boxProcess v G₀ ε x t₀ ω := by
      obtain ⟨hα0, hα1⟩ := hα i (t₀ + n)
      have hF' : |F (delayedState x τ i (t₀ + n) ω) i / v i| ≤ boxProcess v G₀ ε x t₀ ω := by
        rw [abs_div, abs_of_pos (hv i), div_le_iff₀' (hv i)]
        refine abs_apply_le_of_growth hv hβ hF hG₀ hε hpar hGg
          (weightedMaxNorm_le hv (by positivity) fun j => ?_) i
        have hread := weightedMaxNorm_le_runMax v (fun s => x s ω) (hτ_le i j (t₀ + n) ω)
        exact (abs_le_mul_weightedMaxNorm hv (x (τ i j (t₀ + n) ω) ω) j).trans
          (mul_le_mul_of_nonneg_left (hread.trans hRM) (hv j).le)
      have he : x (t₀ + (n + 1)) ω i / v i - boxProcess v G₀ ε x t₀ ω *
          restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ (n + 1) ω =
          (1 - α i (t₀ + n) ω) * (x (t₀ + n) ω i / v i - boxProcess v G₀ ε x t₀ ω *
            restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω) +
          α i (t₀ + n) ω * (F (delayedState x τ i (t₀ + n) ω) i / v i) := by
        have hvi := (hv i).ne'
        rw [← add_assoc, hx]
        simp only [restart, scaledNoise, hBn]
        field_simp
        ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hα1), abs_of_nonneg hα0]
      linarith [mul_le_mul_of_nonneg_left (hcoord i) (sub_nonneg.2 hα1),
        mul_le_mul_of_nonneg_left hF' hα0]
    have hnext : runMax v (fun s => x s ω) (t₀ + n + 1) ≤ (1 + ε) * boxProcess v G₀ ε x t₀ ω :=
      max_le hRM (weightedMaxNorm_le hv (by positivity) fun j =>
        sa_s3_abs_le (hv j) hg0 (hW j (n + 1)) (hstep j))
    rw [← hBn] at hnext
    exact ⟨(boxRadius_succ_of_le hnext).trans hBn, hstep⟩

/-- The triangle-inequality step used with Lemma 3: at one coordinate and time, for a positive
weight `vᵢ`, if `|R| ≤ ε`
and `|xᵢ / vᵢ - g R| ≤ g`, then `|xᵢ| ≤ vᵢ (1 + ε) g`. The all-later-times application is in the
main theorem below. -/
theorem abs_le_of_box_invariant {x : ℕ → Ω → ι → ℝ} {v : ι → ℝ} {g R ε : ℝ}
    (hv : ∀ i, 0 < v i) (hg : 0 < g) {ω : Ω} {t i} (hR : |R| ≤ ε)
    (h : |x t ω i / v i - g * R| ≤ g) : |x t ω i| ≤ v i * ((1 + ε) * g) := by
  exact sa_s3_abs_le (hv i) hg hR h

section Measurability

variable {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}

theorem measurable_weightedMaxNorm [Finite ι] (v : ι → ℝ) :
    Measurable (weightedMaxNorm v : (ι → ℝ) → ℝ) := by
  unfold weightedMaxNorm
  fun_prop

theorem stronglyAdapted_runMax [Finite ι] {x : ℕ → Ω → ι → ℝ} (hx : StronglyAdapted ℱ x)
    (v : ι → ℝ) : StronglyAdapted ℱ fun t ω => runMax v (fun s => x s ω) t := by
  have hW t := (measurable_weightedMaxNorm v).comp (hx t).measurable
  intro t
  induction t with
  | zero => exact (hW 0).stronglyMeasurable
  | succ t ih =>
    exact ((ih.mono (ℱ.mono t.le_succ)).measurable.max (hW (t + 1))).stronglyMeasurable

theorem measurable_sInf_le_mul_pow {G₀ ε : ℝ} (hG₀ : 0 < G₀) (hε : 0 < ε) :
    Measurable fun r : ℝ => sInf {k : ℕ | r ≤ G₀ * (1 + ε) ^ k} := Monotone.measurable fun _ r₂ h =>
    Nat.sInf_le (h.trans (le_mul_pow_sInf hG₀ hε r₂))

theorem stronglyAdapted_boxProcess [Finite ι] {x : ℕ → Ω → ι → ℝ} (hx : StronglyAdapted ℱ x)
    (v : ι → ℝ) {G₀ ε : ℝ} (hG₀ : 0 < G₀) (hε : 0 < ε) :
    StronglyAdapted ℱ (boxProcess v G₀ ε x) := by
  have hR t := (stronglyAdapted_runMax hx v t).measurable
  intro t
  induction t with
  | zero => exact ((hR 0).max measurable_const).stronglyMeasurable
  | succ t ih =>
    have ih' := (ih.mono (ℱ.mono t.le_succ)).measurable
    exact (Measurable.ite (measurableSet_le (hR (t + 1)) (ih'.const_mul (1 + ε))) ih'
      ((Measurable.of_discrete (f := fun n : ℕ => G₀ * (1 + ε) ^ n)).comp
        ((measurable_sInf_le_mul_pow hG₀ hε).comp (hR (t + 1))))).stronglyMeasurable

end Measurability

/-- Rescaled noise bridge: `IsCenteredNoise.div` with the predictable scale `v_i G(t)`. -/
theorem isCenteredNoise_scaledNoise [Finite ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m0} {x : ℕ → Ω → ι → ℝ} {w : ι → ℕ → Ω → ℝ} {v : ι → ℝ}
    {A B G₀ ε : ℝ} (hx_adapted : StronglyAdapted ℱ x)
    (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hv : ∀ i, 0 < v i) (hG₀ : 0 < G₀) (hε : 0 < ε) (i : ι) (t : ℕ) :
    IsCenteredNoise (ℱ t) μ (scaledNoise v (boxProcess v G₀ ε x) w i t) fun ω =>
      (A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) /
        (v i * boxProcess v G₀ ε x t ω) ^ 2 :=
  IsCenteredNoise.div ((hw_meas i t).mono (ℱ.le _)).measurable
    ((stronglyAdapted_boxProcess hx_adapted v hG₀ hε t).const_mul (v i)) (mul_pos (hv i) hG₀)
    (.of_forall fun _ => mul_le_mul_of_nonneg_left (le_boxRadius hG₀ hε _ t) (hv i).le) (hw i t)

/-- For finitely many coordinates, positive weights, `G₀ > 0` and `ε > 0`, for each path and
coordinate the rescaled envelope is bounded above over time. -/
theorem bddAbove_scaledEnvelope [Finite ι] {x : ℕ → Ω → ι → ℝ} {v : ι → ℝ} {A B G₀ ε : ℝ}
    (hv : ∀ i, 0 < v i) (hG₀ : 0 < G₀) (hε : 0 < ε) (ω : Ω) (i : ι) :
    BddAbove (Set.range fun t => (A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) /
      (v i * boxProcess v G₀ ε x t ω) ^ 2) := by
  have hV j : v j ≤ ⨆ j, v j := le_ciSup (Finite.bddAbove_range v) j
  have hV0 : 0 ≤ ⨆ j, v j := (hv i).le.trans (hV i)
  have hvi := hv i
  refine ⟨|A| / (v i * G₀) ^ 2 + |B| * ((⨆ j, v j) * (1 + ε) / v i) ^ 2,
    Set.forall_mem_range.2 fun t => ?_⟩
  have hG : G₀ ≤ boxProcess v G₀ ε x t ω := le_boxRadius hG₀ hε _ t
  have hg0 := hG₀.trans_le hG
  have hR0 : 0 ≤ runMax (fun _ => 1) (fun s => x s ω) t :=
    (weightedMaxNorm_nonneg (fun _ => one_pos) _).trans
      (weightedMaxNorm_le_runMax _ _ (Nat.zero_le t))
  have hR : runMax (fun _ => 1) (fun s => x s ω) t ≤
      (⨆ j, v j) * ((1 + ε) * boxProcess v G₀ ε x t ω) :=
    runMax_le _ _ fun s hs => weightedMaxNorm_le (fun _ => one_pos) (by positivity) fun j => by
      rw [one_mul]
      exact (abs_le_mul_weightedMaxNorm hv _ j).trans (mul_le_mul (hV j)
        ((weightedMaxNorm_le_runMax v (fun s => x s ω) hs).trans
          (le_one_add_mul_boxRadius hG₀ hε _ t)) (weightedMaxNorm_nonneg hv _) hV0)
  have hq : runMax (fun _ => 1) (fun s => x s ω) t / (v i * boxProcess v G₀ ε x t ω) ≤
      (⨆ j, v j) * (1 + ε) / v i := by
    rw [div_le_div_iff₀ (by positivity) hvi]
    linarith [mul_le_mul_of_nonneg_right hR hvi.le]
  rw [add_div, mul_div_assoc, ← div_pow]
  exact add_le_add
    ((div_le_div_of_nonneg_right (le_abs_self A) (by positivity)).trans (by gcongr))
    ((mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)).trans (by gcongr))

section Main

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
  [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ} {τ : ι → ι → ℕ → Ω → ℕ}
  {x : ℕ → Ω → ι → ℝ} {v : ι → ℝ} {β D A B C G₀ ε : ℝ}

/-- **Uniform tail bound for the rescaled noise of adapted iterates.** Let
$(\mathcal F_t)_{t \in \mathbb N}$ be a filtration on a probability space and let finitely many
coordinates $i$ carry positive weights $v_i$. Let $x(t)$ be random real vectors, adapted (each
$x(t)$ is $\mathcal F_t$-measurable), let the random real steps $\alpha_i(t)$ be adapted, and let
the random real noise terms $w_i(t)$ be $\mathcal F_{t+1}$-measurable. For real constants $A$ and
$B$, suppose that, given $\mathcal F_t$, the positive and negative parts of $w_i(t)$ have equal
conditional expectations and $w_i(t)^2$ has conditional expectation at most
$\max(A + B M_1(t)^2, 0)$, where $M_1(t) = \max_{s \le t} \max_j |x_j(s)|$; these are conditional
expectations of $[0, \infty]$-valued functions, so no integrability is assumed. For a real
constant $C$, suppose that almost surely, for every $i$, $\alpha_i(t) \in [0, 1]$ for every $t$,
$\sum_t \alpha_i(t) = \infty$, and $\sum_{t < n} \alpha_i(t)^2 \le C$ for every $n$.

For $G_0 > 0$ and $\varepsilon > 0$, let $G(t)$ be the box radius of the running weighted maximum
$M(t) = \max_{s \le t} \max_j |x_j(s)| / v_j$: $G(0) = \max(M(0), G_0)$, and $G(t + 1)$ is
$G(t)$ if $M(t + 1) \le (1 + \varepsilon) G(t)$ and otherwise the least
$G_0 (1 + \varepsilon)^k$ with $k \in \mathbb N$ that is at least $M(t + 1)$. For each time
$t_0$, let $\tilde W_i(t; t_0)$, for $t \ge t_0$, be the average of the rescaled noise restarted
at $t_0$: $\tilde W_i(t_0; t_0) = 0$ and
$\tilde W_i(t + 1; t_0) = (1 - \alpha_i(t)) \tilde W_i(t; t_0) + \alpha_i(t) w_i(t) / (v_i G(t))$.
Then almost surely, for every $\delta > 0$, some time $T$ gives $|\tilde W_i(t; t_0)| \le \delta$
for every coordinate $i$ and all times $T \le t_0 \le t$.

This is the source's Lemma 2 in the form that its eq. (15) uses (both p. 192). The source proves
it for the iterates of its asynchronous algorithm under its Assumptions 2 and 3, with unit
weights, to which it reduces positive weights (Section 4, p. 190), with particular $G_0$ and
$\varepsilon$ and with the noise rescaled by $G(t)$ (p. 191), and it states without proof that
$M(t)$ and $G(t)$ are $\mathcal F_t$-measurable (p. 191). Here $x$ is any adapted process, with no
update rule, and the weights, $G_0$ and $\varepsilon$ are arbitrary; these extensions are derived
here.

Source: [J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*
(Section 4, pp. 190–192: eqs. (12)–(15) and Lemma 2)][tsitsiklis1994asynchronous]. -/
theorem ae_uniform_tail_scaledNoise_of_stronglyAdapted (hx_adapted : StronglyAdapted ℱ x)
    (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i))
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hv : ∀ i, 0 < v i) (hG₀ : 0 < G₀) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n,
      |restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω| ≤ δ := by
  have hG := stronglyAdapted_boxProcess hx_adapted v hG₀ hε
  have hR := stronglyAdapted_runMax hx_adapted fun _ => 1
  have hmain := ae_tendsto_zero_and_uniform_tail_fintype
    (w := scaledNoise v (boxProcess v G₀ ε x) w)
    (B := fun i t ω => (A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) /
      (v i * boxProcess v G₀ ε x t ω) ^ 2)
    (W := fun i => restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) 0) hα_adapted
    (fun i t => (((hR t).pow 2).const_mul B).const_add A |>.div (((hG t).const_mul (v i)).pow 2))
    (fun i t => (hw_meas i t).div (((hG t).mono (ℱ.mono t.le_succ)).const_mul (v i)))
    (isCenteredNoise_scaledNoise hx_adapted hw_meas hw hv hG₀ hε) hα01 hα_div hα_sq
    (.of_forall (bddAbove_scaledEnvelope hv hG₀ hε)) (.of_forall fun ω i t => by simp [restart])
  filter_upwards [hmain] with ω h using h.2

/-- **Uniform tail bound for restarted averages of the rescaled noise** (Lemma 2 with eq. (15)):
for positive weights, `G₀ > 0` and `ε > 0`, almost surely, for every `δ > 0`, every rescaled
restarted noise stays within `δ` after one common late time. -/
theorem ae_uniform_tail_scaledNoise
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hF_meas : Measurable F)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hv : ∀ i, 0 < v i) (hG₀ : 0 < G₀) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n,
      |restart (α i) (scaledNoise v (boxProcess v G₀ ε x) w i) t₀ n ω| ≤ δ :=
  ae_uniform_tail_scaledNoise_of_stronglyAdapted
    (hx.stronglyAdapted hF_meas hx0 hα_adapted hw_meas hτ_meas hτ_le) hw_meas hα_adapted hw hα01
    hα_div hα_sq hv hG₀ hε

/-- **Scaled-iterate lemma for adapted iterates.** Let $(\mathcal F_t)_{t \in \mathbb N}$ be a
filtration on a probability space, let finitely many coordinates $i$ carry positive weights
$v_i$, and write $\|y\|_v = \max_j |y_j| / v_j$. Let $F$ map real vectors to real vectors, and
let random real iterates $x(t)$, steps $\alpha_i(t)$ and noise terms $w_i(t)$, and read times
$\tau^i_j(t) \le t$ in $\mathbb N$, satisfy on every path
$x_i(t + 1) = x_i(t) + \alpha_i(t) (F_i(x^i(t)) - x_i(t) + w_i(t))$, where
$x^i(t) = (x_j(\tau^i_j(t)))_j$. Suppose that the iterates and the steps are adapted (each $x(t)$
and $\alpha_i(t)$ is $\mathcal F_t$-measurable) and each $w_i(t)$ is $\mathcal F_{t+1}$-measurable;
that, for real constants $A$ and $B$ and given $\mathcal F_t$, the positive and negative parts of
$w_i(t)$ have equal conditional expectations and $w_i(t)^2$ has conditional expectation at most
$\max(A + B M_1(t)^2, 0)$, where $M_1(t) = \max_{s \le t} \max_j |x_j(s)|$ (conditional
expectations of $[0, \infty]$-valued functions, so no integrability is assumed); that, for a real
constant $C$, almost surely, for every $i$, $\alpha_i(t) \in [0, 1]$ for every $t$,
$\sum_t \alpha_i(t) = \infty$, and $\sum_{t < n} \alpha_i(t)^2 \le C$ for every $n$; and that
$\|F(y)\|_v \le \beta \|y\|_v + D$ for every vector $y$, for real constants $\beta \ge 0$ and $D$.

Let $G_0 > 0$ and $\varepsilon > 0$ satisfy $(1 + \varepsilon)(\beta G_0 + D) \le G_0$, and let
$G(t)$ be the box radius of the running weighted maximum $M(t) = \max_{s \le t} \|x(s)\|_v$:
$G(0) = \max(M(0), G_0)$, and $G(t + 1)$ is $G(t)$ if $M(t + 1) \le (1 + \varepsilon) G(t)$ and
otherwise the least $G_0 (1 + \varepsilon)^k$ with $k \in \mathbb N$ that is at least
$M(t + 1)$. Then almost surely some time $T$ has this property: for every $t_0 \ge T$ with
$M(t_0) \le G(t_0)$ and every $t \ge t_0$, $G(t) = G(t_0)$ and
$|x_i(t)| \le v_i (1 + \varepsilon) G(t_0)$ for every coordinate $i$. The statement does not
assert that such a $t_0$ exists.

This is the core of the source's proof of Theorem 1: Lemma 2 with eq. (15) and Lemma 3
(p. 192). The source proves them with unit weights, to which it reduces positive weights
(Section 4, p. 190), for $G_0$ and $\varepsilon$ with $\beta G_0 + D \le \gamma G_0$ and
$\gamma (1 + \varepsilon) = 1$ for some $\gamma \in [0, 1)$, which imply the condition above
(p. 191), and it states Lemma 3 for unbounded iterates, which its proof does not use. It states
without proof that $M(t)$ and $G(t)$ are $\mathcal F_t$-measurable (p. 191); here that comes from
the adapted iterates, so neither $F$ nor the read times need be measurable. The general weights
and parameters and this form of the hypotheses are derived here.

Source: [J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*
(Section 4, pp. 190–192: eqs. (10)–(15) and Lemmas 2 and 3)][tsitsiklis1994asynchronous]. -/
theorem ae_scaledIterate_of_stronglyAdapted
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hx_adapted : StronglyAdapted ℱ x) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i))
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + D)
    (hG₀ : 0 < G₀) (hε : 0 < ε) (hpar : (1 + ε) * (β * G₀ + D) ≤ G₀) :
    ∀ᵐ ω ∂μ, ∃ T, ∀ t₀ ≥ T, runMax v (fun s => x s ω) t₀ ≤ boxProcess v G₀ ε x t₀ ω →
      ∀ n, boxProcess v G₀ ε x (t₀ + n) ω = boxProcess v G₀ ε x t₀ ω ∧
        ∀ i, |x (t₀ + n) ω i| ≤ v i * ((1 + ε) * boxProcess v G₀ ε x t₀ ω) := by
  have htail := ae_uniform_tail_scaledNoise_of_stronglyAdapted hx_adapted hw_meas hα_adapted hw
    hα01 hα_div hα_sq hv hG₀ hε
  filter_upwards [htail, hα01] with ω hω_tail hω_α
  obtain ⟨T, hT⟩ := hω_tail ε hε
  refine ⟨T, fun t₀ ht₀ hM n => ?_⟩
  have hW i := hT i t₀ ht₀
  obtain ⟨heq, hcoord⟩ := box_invariant hx hτ_le hv hβ hF hG₀ hε hpar hω_α hM hW n
  exact ⟨heq, fun i => abs_le_of_box_invariant hv
    (hG₀.trans_le (le_boxRadius hG₀ hε _ _)) (hW i n) (hcoord i)⟩

/-- **Scaled-iterate lemma** (proof of Theorem 1: Lemma 2, eq. (15) and Lemma 3).

The square-step hypothesis `hα_sq` is a uniform bound: one deterministic `C` bounds every
squared-step partial sum of every coordinate, on a probability-one event. That is stronger
than almost-sure square summability, where each path's sum is finite but no common bound
need exist. The conclusion applies to each qualifying late start `t₀` (one with `t₀ ≥ T`
and `runMax v (fun s => x s ω) t₀ ≤ boxProcess v G₀ ε x t₀ ω`); the theorem does not assert
that such a start exists. -/
theorem ae_scaledIterate
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hF_meas : Measurable F)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + D)
    (hG₀ : 0 < G₀) (hε : 0 < ε) (hpar : (1 + ε) * (β * G₀ + D) ≤ G₀) :
    ∀ᵐ ω ∂μ, ∃ T, ∀ t₀ ≥ T, runMax v (fun s => x s ω) t₀ ≤ boxProcess v G₀ ε x t₀ ω →
      ∀ n, boxProcess v G₀ ε x (t₀ + n) ω = boxProcess v G₀ ε x t₀ ω ∧
        ∀ i, |x (t₀ + n) ω i| ≤ v i * ((1 + ε) * boxProcess v G₀ ε x t₀ ω) :=
  ae_scaledIterate_of_stronglyAdapted hx hτ_le
    (hx.stronglyAdapted hF_meas hx0 hα_adapted hw_meas hτ_meas hτ_le) hw_meas hα_adapted hw hα01
    hα_div hα_sq hv hβ hF hG₀ hε hpar

end Main

end Cslib.MachineLearning.StochasticApproximation.ScaledIterate
