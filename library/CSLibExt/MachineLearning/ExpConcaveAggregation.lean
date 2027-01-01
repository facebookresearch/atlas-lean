/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# The aggregating algorithm with a prior, and averaged predictions for exp-concave losses

A forecaster combines the predictions of finitely many experts. If in each round its prediction
costs at most what the exponential weights of the experts' losses allow, how much more than an
expert does it pay over any number of rounds? At most $\log(1/\rho_i)/\eta$ more than expert $i$,
where $\rho_i$ is the prior weight of the expert; and for losses that are exp-concave on a convex
set where the experts predict, the weighted average of their predictions is such a prediction.

**Setting.** $\iota$ is a finite nonempty set of experts, $\rho$ a prior on $\iota$ with
$\rho_i > 0$ and $\sum_i \rho_i = 1$, and $\eta > 0$. In round $t = 0, 1, \dots$ expert $i$ predicts
$f_t(i)$ in a set $\Gamma$, and a prediction $z$ costs $\ell_t(z)$; for an outcome $\omega_t$ and a
loss $\lambda$, $\ell_t = \lambda(\cdot, \omega_t)$. With $L_t(i) = \sum_{s < t} \ell_s(f_s(i))$,
the weights are $w_t(i) = \rho_i e^{-\eta L_t(i)} / \sum_j \rho_j e^{-\eta L_t(j)}$. In the second
part the experts predict in a convex set $D$ of a real vector space, the losses are
$\eta$-exp-concave on $D$ ($z \mapsto e^{-\eta \ell_t(z)}$ is concave on $D$), the prior is uniform
on $N$ experts, and the forecaster predicts $\hat p_t = \sum_i w_t(i) f_t(i)$.

* `cumLoss`, `weight`: $L_t(i)$ and $w_t(i)$.
* `weight_zero`, `weight_succ`: $w_0(i) = \rho_i$ and
  $w_{t+1}(i) = w_t(i) e^{-\eta \ell_t(f_t(i))} / \sum_j w_t(j) e^{-\eta \ell_t(f_t(j))}$.
* `sum_loss_le_add_log`: if every prediction $g_t$ of the forecaster satisfies
  $\ell_t(g_t) \le -\frac1\eta \log \sum_i w_t(i) e^{-\eta \ell_t(f_t(i))}$, then for every $T$ and
  every expert $i$, $\sum_{t < T} \ell_t(g_t) \le L_T(i) + \frac1\eta \log\frac{1}{\rho_i}$.
* `sum_loss_le_neg_log`: under the same condition,
  $\sum_{t < T} \ell_t(g_t) \le -\frac1\eta \log \sum_i \rho_i e^{-\eta L_T(i)}$.
* `prediction`, `prediction_mem`: $\hat p_t$, which lies in $D$.
* `sum_loss_le`, `sum_loss_le_add`: for every $T$ and every expert $i$,
  $\sum_{t < T} \ell_t(\hat p_t) \le -\frac1\eta \log\bigl(\frac1N \sum_i e^{-\eta L_T(i)}\bigr)$
  and $\sum_{t < T} \ell_t(\hat p_t) \le L_T(i) + \log(N)/\eta$.
* `logLoss`, `sum_logLoss_le`: for the log loss of predictions in $(0, 1)$ of binary outcomes,
  $\eta = 1$, the regret is at most $\log N$.
* `sum_sq_le`: for predictions and outcomes in $[0, 1]$ and the square loss, $\eta = 1/2$, the
  regret is at most $2 \log N$.

**Reading.** With the prior $1/2, 1/4, 1/4$ on $3$ experts, the forecaster pays at most
$\log(2)/\eta$ more than the first expert. With $2$ experts and the square loss on $[0, 1]$, the
averaged prediction pays at most $2 \log 2 \approx 1.39$ more than the better expert after any
number of rounds; with the log loss at most $\log 2$ (tests).

## References

* V. Vovk, *A game of prediction with expert advice*, Journal of Computer and System Sciences 56
  (1998), 153–173.
* J. Kivinen and M. K. Warmuth, *Averaging expert predictions*, Computational Learning Theory
  (EuroCOLT 1999).
-/

@[expose] public section

namespace CSLibExt.MachineLearning.ExpConcaveAggregation

open Real Finset

variable {ι Γ : Type*} [Fintype ι]

/-! ### The aggregating algorithm with a prior -/

/-- **The cumulative loss of an expert.** The loss $L_t(i) = \sum_{s < t} \ell_s(f_s(i))$ of expert
$i$ in the rounds before $t$, where $f_s(i)$ is its prediction and $\ell_s$ the loss of round $s$.

Source: introduced here, as notation. -/
noncomputable def cumLoss (ℓ : ℕ → Γ → ℝ) (f : ℕ → ι → Γ) (t : ℕ) (i : ι) : ℝ :=
  ∑ s ∈ range t, ℓ s (f s i)

/-- **The weights of the aggregating algorithm with a prior.** For a prior $\rho$ and a rate $\eta$,
the weight of expert $i$ in round $t$ is
$w_t(i) = \rho_i e^{-\eta L_t(i)} / \sum_j \rho_j e^{-\eta L_t(j)}$; when the sum is $0$, Lean's
convention $x / 0 = 0$ gives $0$.

Source: in substance, V. Vovk, *A game of prediction with expert advice*, Journal of Computer and
System Sciences 56 (1998), 153–173; introduced here, as notation. -/
noncomputable def weight (ρ : ι → ℝ) (η : ℝ) (ℓ : ℕ → Γ → ℝ) (f : ℕ → ι → Γ) (t : ℕ)
    (i : ι) : ℝ :=
  ρ i * exp (-(η * cumLoss ℓ f t i)) / ∑ j, ρ j * exp (-(η * cumLoss ℓ f t j))

variable {ρ : ι → ℝ} {η : ℝ} {ℓ : ℕ → Γ → ℝ} {f : ℕ → ι → Γ}

-- The potential `W_t = ∑ i ρ_i exp (-η L_t(i))` is positive.
private lemma potential_pos [Nonempty ι] (hρ : ∀ i, 0 < ρ i) (t : ℕ) :
    0 < ∑ j, ρ j * exp (-(η * cumLoss ℓ f t j)) :=
  sum_pos (fun j _ => mul_pos (hρ j) (exp_pos _)) univ_nonempty

-- The weights are positive.
private lemma weight_pos [Nonempty ι] (hρ : ∀ i, 0 < ρ i) (t : ℕ) (i : ι) :
    0 < weight ρ η ℓ f t i :=
  div_pos (mul_pos (hρ i) (exp_pos _)) (potential_pos hρ t)

-- The weights sum to one.
private lemma sum_weight [Nonempty ι] (hρ : ∀ i, 0 < ρ i) (t : ℕ) :
    ∑ i, weight ρ η ℓ f t i = 1 := by
  simp only [weight, ← sum_div, div_self (potential_pos hρ t).ne']

/-- **For a prior of sum 1, the weights of the first round are the prior.**

Source: derived here. -/
theorem weight_zero (hρ1 : ∑ i, ρ i = 1) (i : ι) : weight ρ η ℓ f 0 i = ρ i := by
  simp [weight, cumLoss, hρ1]

/-- **For a finite nonempty set of experts and a positive prior, the weights follow the
multiplicative update.** For every round $t$ and expert $i$,
$w_{t+1}(i) = w_t(i) e^{-\eta \ell_t(f_t(i))} / \sum_j w_t(j) e^{-\eta \ell_t(f_t(j))}$.

Source: in substance, V. Vovk, *A game of prediction with expert advice*, Journal of Computer and
System Sciences 56 (1998), 153–173. -/
theorem weight_succ [Nonempty ι] (hρ : ∀ i, 0 < ρ i) (t : ℕ) (i : ι) :
    weight ρ η ℓ f (t + 1) i = weight ρ η ℓ f t i * exp (-(η * ℓ t (f t i))) /
      ∑ j, weight ρ η ℓ f t j * exp (-(η * ℓ t (f t j))) := by
  have hW := (potential_pos (η := η) (ℓ := ℓ) (f := f) hρ t).ne'
  have hW' := (potential_pos (η := η) (ℓ := ℓ) (f := f) hρ (t + 1)).ne'
  have hsucc : ∀ j, exp (-(η * cumLoss ℓ f (t + 1) j)) =
      exp (-(η * cumLoss ℓ f t j)) * exp (-(η * ℓ t (f t j))) := by
    intro j
    rw [← exp_add, cumLoss, sum_range_succ, ← cumLoss]
    ring_nf
  simp only [weight, hsucc, div_mul_eq_mul_div, ← sum_div]
  rw [div_div_div_cancel_right₀ hW]
  simp only [mul_assoc]

-- The potential decreases by the mixability inequality, round after round.
private lemma potential_le [Nonempty ι] (hρ : ∀ i, 0 < ρ i) (hρ1 : ∑ i, ρ i = 1)
    (hη : 0 < η) {g : ℕ → Γ}
    (hg : ∀ t, ℓ t (g t) ≤ -(log (∑ i, weight ρ η ℓ f t i * exp (-(η * ℓ t (f t i)))) / η))
    (T : ℕ) :
    ∑ j, ρ j * exp (-(η * cumLoss ℓ f T j)) ≤ exp (-(η * ∑ t ∈ range T, ℓ t (g t))) := by
  induction T with
  | zero => simp [cumLoss, hρ1]
  | succ T ih =>
    set S := ∑ i, weight ρ η ℓ f T i * exp (-(η * ℓ T (f T i))) with hS
    have hSpos : 0 < S := sum_pos (fun i _ => mul_pos (weight_pos hρ T i) (exp_pos _))
      univ_nonempty
    have hSle : S ≤ exp (-(η * ℓ T (g T))) := by
      have h := hg T
      rw [← hS, le_neg, div_le_iff₀ hη] at h
      rw [← exp_log hSpos, exp_le_exp]
      linarith
    have hsplit : ∑ j, ρ j * exp (-(η * cumLoss ℓ f (T + 1) j)) =
        (∑ j, ρ j * exp (-(η * cumLoss ℓ f T j))) * S := by
      rw [hS, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hW := (potential_pos (η := η) (ℓ := ℓ) (f := f) hρ T).ne'
      rw [show ρ j * exp (-(η * cumLoss ℓ f (T + 1) j)) =
          ρ j * exp (-(η * cumLoss ℓ f T j)) * exp (-(η * ℓ T (f T j))) by
        rw [mul_assoc, ← exp_add, cumLoss, sum_range_succ, ← cumLoss]
        ring_nf]
      simp only [weight]
      field_simp
    rw [hsplit, sum_range_succ, mul_add, neg_add, exp_add]
    exact mul_le_mul ih hSle hSpos.le (exp_pos _).le

/-- **For a finite nonempty set of experts, a prior ρ with ρ_i > 0 of sum 1, η > 0 and any loss,
predictions with λ(γ_t) ≤ −(1/η) log Σᵢ w_t(i) e^(−η λ(γ_{i,t})) pay at most L_T(i) + (1/η)
log(1/ρ_i) over T rounds.** Let $\iota$ be a finite nonempty set of experts with a prior
$\rho_i > 0$ of sum $1$, let $\eta > 0$, let $\Gamma$ be a set of predictions, and in round $t$ let
expert $i$ predict $f_t(i) \in \Gamma$ and a prediction $z$ cost $\ell_t(z)$, any real function. If
each prediction $g_t$ of the forecaster satisfies
$\ell_t(g_t) \le -\frac1\eta \log \sum_i w_t(i) e^{-\eta \ell_t(f_t(i))}$, then for every $T$ and
every expert $i$, $\sum_{t < T} \ell_t(g_t) \le L_T(i) + \frac1\eta \log\frac{1}{\rho_i}$. The
condition is needed only at the loss $\ell_t = \lambda(\cdot, \omega_t)$ of the outcome of round
$t$; mixability of $\lambda$ is the existence of such a $g_t$ for every outcome.

Source: in substance, V. Vovk, *A game of prediction with expert advice*, Journal of Computer and
System Sciences 56 (1998), 153–173. -/
theorem sum_loss_le_add_log [Nonempty ι] (hρ : ∀ i, 0 < ρ i) (hρ1 : ∑ i, ρ i = 1)
    (hη : 0 < η) {g : ℕ → Γ}
    (hg : ∀ t, ℓ t (g t) ≤ -(log (∑ i, weight ρ η ℓ f t i * exp (-(η * ℓ t (f t i)))) / η))
    (T : ℕ) (i : ι) :
    ∑ t ∈ range T, ℓ t (g t) ≤ cumLoss ℓ f T i + log (1 / ρ i) / η := by
  have hW := potential_le hρ hρ1 hη hg T
  have hi : ρ i * exp (-(η * cumLoss ℓ f T i)) ≤ ∑ j, ρ j * exp (-(η * cumLoss ℓ f T j)) :=
    single_le_sum (f := fun j => ρ j * exp (-(η * cumLoss ℓ f T j)))
      (fun j _ => (mul_pos (hρ j) (exp_pos _)).le) (mem_univ i)
  have h := hi.trans hW
  rw [← exp_log (hρ i), ← exp_add, exp_le_exp] at h
  rw [one_div, log_inv, neg_div, ← sub_eq_add_neg]
  have key : η * ∑ t ∈ range T, ℓ t (g t) ≤ η * (cumLoss ℓ f T i - log (ρ i) / η) := by
    rw [mul_sub, mul_div_cancel₀ _ hη.ne']
    linarith
  exact le_of_mul_le_mul_left key hη

/-- **For a finite nonempty set of experts, a prior ρ with ρᵢ > 0 of sum 1 and η > 0, predictions
meeting the condition of the aggregating algorithm pay at most −(1/η) log Σᵢ ρᵢ e^(−η L_T(i)) over T
rounds.** If $\ell_t(g_t) \le -\frac1\eta \log \sum_i w_t(i) e^{-\eta \ell_t(f_t(i))}$ in every
round $t$, then for every $T$,
$\sum_{t < T} \ell_t(g_t) \le -\frac1\eta \log \sum_i \rho_i e^{-\eta L_T(i)}$: the potential
$W_t = \sum_i \rho_i e^{-\eta L_t(i)}$ starts at $1$ and is multiplied in round $t$ by at most
$e^{-\eta \ell_t(g_t)}$.

Source: in substance, V. Vovk, *A game of prediction with expert advice*, Journal of Computer and
System Sciences 56 (1998), 153–173. -/
theorem sum_loss_le_neg_log [Nonempty ι] (hρ : ∀ i, 0 < ρ i) (hρ1 : ∑ i, ρ i = 1)
    (hη : 0 < η) {g : ℕ → Γ}
    (hg : ∀ t, ℓ t (g t) ≤ -(log (∑ i, weight ρ η ℓ f t i * exp (-(η * ℓ t (f t i)))) / η))
    (T : ℕ) :
    ∑ t ∈ range T, ℓ t (g t) ≤ -(log (∑ i, ρ i * exp (-(η * cumLoss ℓ f T i))) / η) := by
  have hW := potential_le hρ hρ1 hη hg T
  have hlog := log_le_log (potential_pos hρ T) hW
  rw [log_exp] at hlog
  rw [le_neg, div_le_iff₀ hη]
  linarith

/-! ### Exp-concave losses: averaging the experts' predictions -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {D : Set E}

/-- **The weighted average of the experts' predictions.** With the uniform prior on the experts, the
prediction of round $t$ is $\hat p_t = \sum_i w_t(i) f_t(i)$.

Source: in substance, J. Kivinen and M. K. Warmuth, *Averaging expert predictions*, Computational
Learning Theory (EuroCOLT 1999); introduced here, as notation. -/
noncomputable def prediction (η : ℝ) (ℓ : ℕ → E → ℝ) (f : ℕ → ι → E) (t : ℕ) : E :=
  ∑ i, weight (fun _ => (Fintype.card ι : ℝ)⁻¹) η ℓ f t i • f t i

-- The uniform prior.
omit [Fintype ι] in
private lemma uniform_pos [Fintype ι] [Nonempty ι] (i : ι) :
    0 < (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) i := by
  simp only [inv_pos, Nat.cast_pos]
  exact Fintype.card_pos

-- The uniform weights sum to one.
private lemma sum_uniform [Nonempty ι] : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀]
  exact_mod_cast Fintype.card_ne_zero

/-- **For N ≥ 1 experts predicting in a convex set D, the averaged prediction lies in D.** The
weights are nonnegative and sum to one, so $\hat p_t$ is a convex combination of points of $D$.

Source: derived here. -/
theorem prediction_mem [Nonempty ι] (hD : Convex ℝ D) {f : ℕ → ι → E} (hf : ∀ t i, f t i ∈ D)
    {ℓ : ℕ → E → ℝ} (t : ℕ) : prediction η ℓ f t ∈ D :=
  hD.sum_mem (fun i _ => (weight_pos uniform_pos t i).le) (sum_weight uniform_pos t)
    fun i _ => hf t i

-- Jensen's inequality gives the inequality of the aggregating algorithm.
private lemma loss_prediction_le [Nonempty ι] (hη : 0 < η) {f : ℕ → ι → E}
    (hf : ∀ t i, f t i ∈ D) {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ t, ConcaveOn ℝ D fun z => exp (-(η * ℓ t z))) (t : ℕ) :
    ℓ t (prediction η ℓ f t) ≤ -(log (∑ i, weight (fun _ => (Fintype.card ι : ℝ)⁻¹) η ℓ f t i *
      exp (-(η * ℓ t (f t i)))) / η) := by
  have hJ := (hℓ t).le_map_sum (t := univ)
    (w := weight (fun _ => (Fintype.card ι : ℝ)⁻¹) η ℓ f t) (p := f t)
    (fun i _ => (weight_pos uniform_pos t i).le) (sum_weight uniform_pos t) fun i _ => hf t i
  simp only [smul_eq_mul] at hJ
  have hpos : 0 < ∑ i, weight (fun _ => (Fintype.card ι : ℝ)⁻¹) η ℓ f t i *
      exp (-(η * ℓ t (f t i))) :=
    sum_pos (fun i _ => mul_pos (weight_pos uniform_pos t i) (exp_pos _)) univ_nonempty
  have hlog := log_le_log hpos hJ
  rw [log_exp] at hlog
  rw [le_neg, div_le_iff₀ hη]
  unfold prediction
  linarith

/-- **For N ≥ 1 experts predicting in a convex set D, losses η-exp-concave on D and η > 0, the
averaged prediction pays at most −(1/η) log((1/N) Σᵢ e^(−η L_T(i))) over any T rounds.** Jensen's
inequality for the concave $e^{-\eta \ell_t}$ gives the condition of the aggregating algorithm with
the uniform prior, and the bound of the potential applies: for every $T$,
$\sum_{t < T} \ell_t(\hat p_t) \le -\frac1\eta \log\bigl(\frac1N \sum_i e^{-\eta L_T(i)}\bigr)$.

Source: in substance, J. Kivinen and M. K. Warmuth, *Averaging expert predictions*, Computational
Learning Theory (EuroCOLT 1999). -/
theorem sum_loss_le [Nonempty ι] (hη : 0 < η) {f : ℕ → ι → E} (hf : ∀ t i, f t i ∈ D)
    {ℓ : ℕ → E → ℝ} (hℓ : ∀ t, ConcaveOn ℝ D fun z => exp (-(η * ℓ t z))) (T : ℕ) :
    ∑ t ∈ range T, ℓ t (prediction η ℓ f t) ≤
      -(log ((∑ i, exp (-(η * cumLoss ℓ f T i))) / Fintype.card ι) / η) := by
  have h := sum_loss_le_neg_log uniform_pos sum_uniform hη (loss_prediction_le hη hf hℓ) T
  have heq : ∑ i, (Fintype.card ι : ℝ)⁻¹ * exp (-(η * cumLoss ℓ f T i)) =
      (∑ i, exp (-(η * cumLoss ℓ f T i))) / Fintype.card ι := by
    rw [← mul_sum, inv_mul_eq_div]
  rw [heq] at h
  exact h

/-- **For N ≥ 1 experts predicting in a convex set D, losses η-exp-concave on D and η > 0, the
averaged prediction pays at most log(N)/η more than every expert over any T rounds.** For every $T$
and every expert $i$, $\sum_{t < T} \ell_t(\hat p_t) \le L_T(i) + \log(N)/\eta$: the bound of the
aggregating algorithm with $\rho_i = 1/N$.

Source: in substance, J. Kivinen and M. K. Warmuth, *Averaging expert predictions*, Computational
Learning Theory (EuroCOLT 1999). -/
theorem sum_loss_le_add [Nonempty ι] (hη : 0 < η) {f : ℕ → ι → E} (hf : ∀ t i, f t i ∈ D)
    {ℓ : ℕ → E → ℝ} (hℓ : ∀ t, ConcaveOn ℝ D fun z => exp (-(η * ℓ t z))) (T : ℕ) (i : ι) :
    ∑ t ∈ range T, ℓ t (prediction η ℓ f t) ≤ cumLoss ℓ f T i + log (Fintype.card ι) / η := by
  have h := sum_loss_le_add_log uniform_pos sum_uniform hη (loss_prediction_le hη hf hℓ) T i
  simpa only [one_div, inv_inv] using h

/-! ### Log loss and square loss -/

/-- **The log loss of a probability forecast.** For an outcome $b$ and a probability $z$ given to
the outcome $1$, the loss is $-\log z$ if the outcome is $1$ and $-\log(1 - z)$ if it is $0$.
Outside $(0, 1)$ Lean's logarithm, with $\log 0 = 0$ and $\log(-x) = \log x$, gives a finite value.

Source: introduced here, as notation. -/
noncomputable def logLoss (b : Bool) (z : ℝ) : ℝ := if b then -log z else -log (1 - z)

-- For the log loss, `exp (-ℓ)` is the probability given to the outcome, linear in `z`.
private lemma concaveOn_exp_logLoss (b : Bool) :
    ConcaveOn ℝ (Set.Ioo 0 1) fun z => exp (-(1 * logLoss b z)) := by
  cases b
  · refine ((concaveOn_const 1 (convex_Ioo 0 1)).sub (convexOn_id (convex_Ioo 0 1))).congr
      fun z hz => ?_
    simp [logLoss, exp_log (sub_pos.2 hz.2)]
  · refine (concaveOn_id (convex_Ioo 0 1)).congr fun z hz => ?_
    simp [logLoss, exp_log hz.1]

/-- **For N ≥ 1 experts and the log loss of predictions in (0, 1) of binary outcomes, the averaged
prediction at the rate 1 pays at most log N more than every expert.** For the log loss,
$e^{-\ell_t(z)}$ is $z$ or $1 - z$, linear in $z$, so the losses are $1$-exp-concave on $(0, 1)$,
and for every $T$ and every expert $i$ the total log loss of $\hat p_t$ is at most that of $i$ plus
$\log N$.

Source: in substance, J. Kivinen and M. K. Warmuth, *Averaging expert predictions*, Computational
Learning Theory (EuroCOLT 1999). -/
theorem sum_logLoss_le [Nonempty ι] {g : ℕ → ι → ℝ} {b : ℕ → Bool}
    (hg : ∀ t i, g t i ∈ Set.Ioo (0 : ℝ) 1) (T : ℕ) (i : ι) :
    ∑ t ∈ range T, logLoss (b t) (prediction 1 (fun t => logLoss (b t)) g t) ≤
      ∑ t ∈ range T, logLoss (b t) (g t i) + log (Fintype.card ι) := by
  have h := sum_loss_le_add (η := 1) (ℓ := fun t => logLoss (b t)) zero_lt_one hg
    (fun t => concaveOn_exp_logLoss (b t)) T i
  simpa [cumLoss] using h

-- On `[0, 1]`, `z ↦ exp (-(1/2) (z - y)²)` is concave for `y ∈ [0, 1]`.
private lemma concaveOn_exp_sq {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc 0 1) fun z => exp (-(1 / 2 * (z - y) ^ 2)) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (by fun_prop : Continuous fun z : ℝ => exp (-(1 / 2 * (z - y) ^ 2))).continuousOn
    (f' := fun z => -(z - y) * exp (-(1 / 2 * (z - y) ^ 2)))
    (f'' := fun z => ((z - y) ^ 2 - 1) * exp (-(1 / 2 * (z - y) ^ 2))) ?_ ?_ ?_
  · intro z _
    have hsq : HasDerivAt (fun z : ℝ => (z - y) ^ 2) (2 * (z - y)) z := by
      simpa using ((hasDerivAt_id z).sub_const y).fun_pow 2
    have := ((hsq.const_mul (1 / 2)).fun_neg).exp
    convert this.hasDerivWithinAt using 1
    ring
  · intro z _
    have hsq : HasDerivAt (fun z : ℝ => (z - y) ^ 2) (2 * (z - y)) z := by
      simpa using ((hasDerivAt_id z).sub_const y).fun_pow 2
    have h1 : HasDerivAt (fun z : ℝ => -(z - y)) (-1) z :=
      ((hasDerivAt_id z).sub_const y).fun_neg
    have h2 := ((hsq.const_mul (1 / 2)).fun_neg).exp
    convert (h1.mul h2).hasDerivWithinAt using 1
    ring
  · intro z hz
    rw [interior_Icc] at hz
    have : (z - y) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2, hy.1, hy.2]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le

/-- **For N ≥ 1 experts predicting in [0, 1] and outcomes in [0, 1], the averaged prediction at the
rate 1/2 pays at most 2 log N more square loss than every expert.** For $y \in [0, 1]$ the function
$z \mapsto e^{-(z - y)^2/2}$ has the second derivative $((z - y)^2 - 1) e^{-(z - y)^2/2}$, which is
nonpositive on $[0, 1]$, so the square losses are $1/2$-exp-concave on $[0, 1]$, and for every $T$
and every expert $i$,
$\sum_{t < T} (\hat p_t - y_t)^2 \le \sum_{t < T} (f_t(i) - y_t)^2 + 2 \log N$.

Source: in substance, J. Kivinen and M. K. Warmuth, *Averaging expert predictions*, Computational
Learning Theory (EuroCOLT 1999). -/
theorem sum_sq_le [Nonempty ι] {g : ℕ → ι → ℝ} {y : ℕ → ℝ}
    (hg : ∀ t i, g t i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ t, y t ∈ Set.Icc (0 : ℝ) 1) (T : ℕ)
    (i : ι) :
    ∑ t ∈ range T, (prediction (1 / 2) (fun t z => (z - y t) ^ 2) g t - y t) ^ 2 ≤
      ∑ t ∈ range T, (g t i - y t) ^ 2 + 2 * log (Fintype.card ι) := by
  have h := sum_loss_le_add (η := 1 / 2) (ℓ := fun t z => (z - y t) ^ 2) (by norm_num) hg
    (fun t => concaveOn_exp_sq (hy t)) T i
  have h2 : log (Fintype.card ι) / (1 / 2 : ℝ) = 2 * log (Fintype.card ι) := by ring
  simp only [cumLoss] at h
  linarith

end CSLibExt.MachineLearning.ExpConcaveAggregation
