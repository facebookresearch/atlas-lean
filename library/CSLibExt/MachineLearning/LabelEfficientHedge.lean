/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Hedge
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Label-efficient exponential weights

In label-efficient prediction with expert advice, the forecaster sees a round's losses only if it
queries them. Here each round is queried independently with probability `ε`, and Hedge runs on the
importance-weighted losses `(Z_t / ε) ℓ_t`, where `Z_t ∈ {0, 1}` records the query of round `t`.

* `labelEfficientLoss`: the forecaster's total loss for a given query vector.
* `integral_labelEfficientLoss_le`: for oblivious losses in `[0, 1]`, the expected loss is at most
  that of every expert plus `log N / η + η T / (2 ε)`, the expected number of queries is `ε T`,
  and the rate `η = √(2 ε log N / T)` gives the expected regret bound `√(2 T log N / ε)`.

## Proof outline

For each query vector, `Hedge.algLoss_le_half_sq` bounds the loss on the estimated losses. The
weights played in round `t` depend only on the earlier queries, so averaging over `Z_t` turns the
estimated round loss into the true one, the estimated second moment into at most `1 / ε`, and the
estimated expert loss into the true one.

## References

* N. Cesa-Bianchi, G. Lugosi and G. Stoltz, *Minimizing regret with label efficient prediction*,
  IEEE Transactions on Information Theory, 2005 (not read; unverified), as background.
-/

@[expose] public section

namespace Cslib.MachineLearning.Hedge

open Finset Real MeasureTheory ProbabilityTheory unitInterval

variable {n : ℕ}

/-- **Loss of label-efficient Hedge.** Let $\eta$ be a learning rate and $\varepsilon$ a query
probability, let $\ell_0, \dots, \ell_{T-1} \in \mathbb{R}^n$ be the loss vectors of $T$ rounds on
$n$ experts, and let $z \in \{0, 1\}^T$ record which rounds are queried. The estimated loss
vector of round $s$ is $\tilde\ell_s = (z_s / \varepsilon) \ell_s$, read as $0$ when
$\varepsilon = 0$. In round $t$ the forecaster
plays the Hedge distribution $p_t$ with learning rate $\eta$, from unit weights, on the estimated
losses $\tilde\ell_0, \dots, \tilde\ell_{t-1}$ of the earlier rounds, and pays the true loss
$p_t \cdot \ell_t$. Its total loss is $\sum_{t < T} p_t \cdot \ell_t$.

Source: introduced here. -/
noncomputable def labelEfficientLoss {T : ℕ} (η ε : ℝ) (ℓ : Fin T → Fin n → ℝ)
    (z : Fin T → Bool) : ℝ :=
  ∑ t : Fin T, roundLoss (weights η ((List.ofFn fun s => (if z s then ε⁻¹ else 0) • ℓ s).take t)
    fun _ => 1) (ℓ t)

-- The probability of a query outcome: `ε` for a query and `1 - ε` otherwise.
private def qw (ε : ℝ) (b : Bool) : ℝ := if b then ε else 1 - ε

-- An expectation over the query vectors is the finite sum weighted by the product of the
-- probabilities of the outcomes.
private theorem integral_query {T : ℕ} (ε : I) (f : (Fin T → Bool) → ℝ) :
    ∫ z, f z ∂(Measure.pi fun _ => bernoulliMeasure true false ε) =
      ∑ z, (∏ s, qw ε (z s)) * f z := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact congrArg (· * f z) (Finset.prod_congr rfl fun s _ => by
    rw [← measureReal_def]; cases z s <;> simp [qw])

-- Averaging over the query of round `p` alone: a factor `c (z p)` multiplying a function that
-- does not depend on that query comes out as its mean.
private theorem sum_mul_coord {T : ℕ} (ε : ℝ) (p : Fin T) (c : Bool → ℝ)
    (g : (Fin T → Bool) → ℝ) (hg : ∀ z b, g (Function.update z p b) = g z) :
    ∑ z, (∏ s, qw ε (z s)) * (c (z p) * g z) =
      (ε * c true + (1 - ε) * c false) * ∑ z, (∏ s, qw ε (z s)) * g z := by
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by have := p.2; omega⟩
  have key : ∀ (F : Bool → ℝ) (b : Bool) (y : Fin m → Bool),
      (∏ s, qw ε ((p.insertNth b y : Fin (m + 1) → Bool) s)) * (F b * g (p.insertNth b y)) =
        qw ε b * F b * ((∏ i, qw ε (y i)) * g (p.insertNth false y)) := fun F b y => by
    have hgb : g (p.insertNth b y) = g (p.insertNth false y) := by
      rw [← hg (p.insertNth false y) b, Fin.update_insertNth]
    rw [Fin.prod_univ_succAbove _ p, Fin.insertNth_apply_same, hgb]
    simp only [Fin.insertNth_apply_succAbove]
    ring
  have hsplit : ∀ F : Bool → ℝ, ∑ z, (∏ s, qw ε (z s)) * (F (z p) * g z) =
      (qw ε true * F true + qw ε false * F false) *
        ∑ y : Fin m → Bool, (∏ i, qw ε (y i)) * g (p.insertNth false y) := fun F => by
    rw [← (Fin.insertNthEquiv (fun _ => Bool) p).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, key, Fintype.sum_bool,
      ← Finset.mul_sum]
    ring
  rw [hsplit, show ∑ z, (∏ s, qw ε (z s)) * g z = ∑ y : Fin m → Bool,
    (∏ i, qw ε (y i)) * g (p.insertNth false y) by simpa [qw] using hsplit fun _ => 1]
  rfl

-- The Hedge loss and second moments over a run, as sums over the rounds.
private theorem algLoss_ofFn (η : ℝ) : ∀ {T : ℕ} (f : Fin T → Fin n → ℝ) (w : Fin n → ℝ),
    algLoss η (List.ofFn f) w = ∑ t : Fin T, roundLoss (weights η ((List.ofFn f).take t) w) (f t) ∧
      algSq η (List.ofFn f) w = ∑ t : Fin T, roundSq (weights η ((List.ofFn f).take t) w) (f t)
  | 0, _, _ => by simp [algLoss, algSq]
  | T + 1, f, w => by
      obtain ⟨h1, h2⟩ := algLoss_ofFn η (fun i => f i.succ) (update η w (f 0))
      constructor <;> simp [List.ofFn_succ, algLoss, algSq, Fin.sum_univ_succ, h1, h2, weights]

-- Scaling the losses of a round scales its loss and its second moment.
private theorem roundLoss_smul (w ℓ : Fin n → ℝ) (c : ℝ) :
    roundLoss w (c • ℓ) = c * roundLoss w ℓ ∧ roundSq w (c • ℓ) = c ^ 2 * roundSq w ℓ := by
  simp only [roundLoss, roundSq, Pi.smul_apply, smul_eq_mul]
  constructor <;> rw [mul_div_assoc', Finset.mul_sum] <;> congr 1 <;>
    exact Finset.sum_congr rfl fun j _ => by ring

-- The estimated losses of the rounds before `t` do not depend on the query of round `t`.
private theorem take_ofFn_update {α : Type*} {T : ℕ} (F : Bool → Fin T → α) (z : Fin T → Bool)
    (t : Fin T) (b : Bool) :
    (List.ofFn fun s => F (Function.update z t b s) s).take t =
      (List.ofFn fun s => F (z s) s).take t := by
  refine List.ext_getElem (by simp) fun j h1 _ => ?_
  simp only [List.length_take, List.length_ofFn, lt_min_iff] at h1
  simp only [List.getElem_take, List.getElem_ofFn]
  rw [Function.update_of_ne (fun h => by rw [← h] at h1; exact lt_irrefl _ h1.1)]

/-- **Label-efficient exponential weights.** Let $n \ge 1$ experts have losses
$\ell_t(i) \in [0, 1]$ in rounds $t = 0, \dots, T - 1$, fixed in advance. Let
$\varepsilon \in (0, 1]$, and let the queries $Z_0, \dots, Z_{T-1} \in \{0, 1\}$ be independent
with $\mathbb{P}(Z_t = 1) = \varepsilon$. In round $t$ the forecaster plays the Hedge
distribution $p_t$ with learning rate $\eta > 0$, from unit weights, on the losses
$(Z_s / \varepsilon) \ell_s$ of the rounds $s < t$, and pays $p_t \cdot \ell_t$. Then for every
expert $i$,
$$\mathbb{E}\Bigl[\sum_{t < T} p_t \cdot \ell_t\Bigr] \le \sum_{t < T} \ell_t(i) +
\frac{\log n}{\eta} + \frac{\eta T}{2 \varepsilon},$$
the expected number of queries is $\varepsilon T$, and if $n \ge 2$, $T \ge 1$ and
$\eta = \sqrt{2 \varepsilon \log n / T}$, the expected regret against expert $i$ is at most
$\sqrt{2 T \log n / \varepsilon}$.

Source: derived here. Background: N. Cesa-Bianchi, G. Lugosi and G. Stoltz, *Minimizing regret
with label efficient prediction*, IEEE Transactions on Information Theory, 2005 (not read;
unverified). -/
theorem integral_labelEfficientLoss_le {T : ℕ} {ε : I} (hε0 : 0 < (ε : ℝ))
    (ℓ : Fin T → Fin n → ℝ) (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (i : Fin n) :
    (∀ {η : ℝ}, 0 < η →
      ∫ z, labelEfficientLoss η ε ℓ z ∂(Measure.pi fun _ => bernoulliMeasure true false ε) ≤
        ∑ t, ℓ t i + log n / η + η * T / (2 * ε)) ∧
    ∫ z, (#{t : Fin T | z t = true} : ℝ) ∂(Measure.pi fun _ => bernoulliMeasure true false ε) =
      ε * T ∧
    (1 < n → 0 < T →
      ∫ z, labelEfficientLoss (√(2 * ε * log n / T)) ε ℓ z
          ∂(Measure.pi fun _ => bernoulliMeasure true false ε) - ∑ t, ℓ t i ≤
        √(2 * T * log n / ε)) := by
  have hε : (0 : ℝ) < ε := hε0
  have hε1 : (ε : ℝ) ≤ 1 := ε.2.2
  have hn : 0 < n := Fin.pos i
  set e : Bool → ℝ := fun b => if b then (ε : ℝ)⁻¹ else 0 with he
  set L : (Fin T → Bool) → List (Fin n → ℝ) := fun z => List.ofFn fun s => e (z s) • ℓ s with hL
  -- the played weights of round `t`, which do not depend on the query of round `t`
  set W : ℝ → (Fin T → Bool) → Fin T → Fin n → ℝ :=
    fun η z t => weights η ((L z).take t) fun _ => 1 with hW
  have hWupd : ∀ η z (t : Fin T) b, W η (Function.update z t b) t = W η z t := fun η z t b =>
    congrArg (weights η · _) (take_ofFn_update (fun b s => e b • ℓ s) z t b)
  have hWpos : ∀ η z t j, 0 < W η z t j := fun η z t j => by
    rw [hW]; dsimp only; rw [weights_apply]; exact mul_pos one_pos (exp_pos _)
  have hP : ∀ z : Fin T → Bool, 0 ≤ ∏ s, qw ε (z s) := fun z =>
    Finset.prod_nonneg fun s _ => by unfold qw; split_ifs <;> linarith
  have hsum1 : ∑ z : Fin T → Bool, ∏ s, qw ε (z s) = 1 := by
    have h := integral_query (T := T) ε fun _ => 1
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
    exact h.symm
  have hcard : ∑ z : Fin T → Bool, (∏ s, qw ε (z s)) * (#{t : Fin T | z t = true} : ℝ) =
      ε * T := by
    have h1 : ∀ t : Fin T, ∑ z : Fin T → Bool,
        (∏ s, qw ε (z s)) * ((if z t then 1 else 0 : ℝ) * 1) = ε := fun t => by
      rw [sum_mul_coord ε t (fun b => if b then 1 else 0) (fun _ => 1) fun _ _ => rfl]
      simp [hsum1]
    simp only [mul_one, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.mul_sum] at h1 ⊢
    rw [Finset.sum_comm, Finset.sum_congr rfl fun t _ => h1 t]
    simp [mul_comm]
  have hmain : ∀ {η : ℝ}, 0 < η →
      ∫ z, labelEfficientLoss η ε ℓ z ∂(Measure.pi fun _ => bernoulliMeasure true false ε) ≤
        ∑ t, ℓ t i + log n / η + η * T / (2 * ε) := by
    intro η hη
    rw [integral_query]
    -- for each query vector, the second-order Hedge bound on the estimated losses
    have hpath : ∀ z, ∑ t, e (z t) * roundLoss (W η z t) (ℓ t) ≤
        ∑ t, e (z t) * ℓ t i + η / 2 * ∑ t, e (z t) ^ 2 * roundSq (W η z t) (ℓ t) + log n / η := by
      intro z
      have hb : Nonneg (L z) := fun l hl j => by
        obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hl
        simp only [Pi.smul_apply, smul_eq_mul, he]
        split_ifs <;> simp [mul_nonneg (inv_nonneg.2 hε.le) (hℓ s j).1]
      have h := algLoss_le_half_sq hη (L z) hb i
      obtain ⟨h1, h2⟩ := algLoss_ofFn η (fun s => e (z s) • ℓ s) fun _ => 1
      rw [hL] at h; dsimp only at h
      rw [h1, h2] at h
      simpa only [expertLoss, List.map_ofFn, List.sum_ofFn, Function.comp_def, Pi.smul_apply,
        smul_eq_mul, (roundLoss_smul _ _ _).1, (roundLoss_smul _ _ _).2] using h
    -- average over the query vectors, one round at a time
    have hA : ∀ t, ∑ z, (∏ s, qw ε (z s)) * (e (z t) * roundLoss (W η z t) (ℓ t)) =
        ∑ z, (∏ s, qw ε (z s)) * roundLoss (W η z t) (ℓ t) := fun t => by
      rw [sum_mul_coord ε t e _ fun z b => by rw [hWupd]]
      simp [he, hε.ne']
    have hQ : ∀ t, ∑ z, (∏ s, qw ε (z s)) * (e (z t) ^ 2 * roundSq (W η z t) (ℓ t)) ≤
        (ε : ℝ)⁻¹ := fun t => by
      rw [sum_mul_coord ε t (fun b => e b ^ 2) _ fun z b => by rw [hWupd]]
      have hle : ∑ z, (∏ s, qw ε (z s)) * roundSq (W η z t) (ℓ t) ≤ 1 :=
        (Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (hP z)
          (roundSq_le_one (hWpos η z t) hn (hℓ t))).trans_eq hsum1
      have hval : ε * e true ^ 2 + (1 - ε) * e false ^ 2 = (ε : ℝ)⁻¹ := by
        simp [he, sq, hε.ne']
      rw [hval]
      exact mul_le_of_le_one_right (inv_nonneg.2 hε.le) hle
    have hE : ∀ t : Fin T, ∑ z : Fin T → Bool, (∏ s, qw ε (z s)) * (e (z t) * ℓ t i) = ℓ t i :=
      fun t => by
      rw [sum_mul_coord ε t e (fun _ => ℓ t i) fun _ _ => rfl, ← Finset.sum_mul, hsum1]
      simp [he, hε.ne']
    have hlin : ∀ f : Fin T → (Fin T → Bool) → ℝ,
        ∑ z, (∏ s, qw ε (z s)) * ∑ t, f t z = ∑ t, ∑ z, (∏ s, qw ε (z s)) * f t z := fun f => by
      simp only [Finset.mul_sum]; exact Finset.sum_comm
    have hl1 := hlin fun t z => e (z t) * roundLoss (W η z t) (ℓ t)
    have hl2 := hlin fun t z => e (z t) * ℓ t i
    have hl3 := hlin fun t z => e (z t) ^ 2 * roundSq (W η z t) (ℓ t)
    calc ∑ z, (∏ s, qw ε (z s)) * labelEfficientLoss η ε ℓ z
        = ∑ z, (∏ s, qw ε (z s)) * ∑ t, e (z t) * roundLoss (W η z t) (ℓ t) := by
          rw [hl1, Finset.sum_congr rfl fun t _ => hA t]
          simp only [labelEfficientLoss, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ z, (∏ s, qw ε (z s)) * (∑ t, e (z t) * ℓ t i +
            η / 2 * ∑ t, e (z t) ^ 2 * roundSq (W η z t) (ℓ t) + log n / η) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpath z) (hP z)
      _ = ∑ z : Fin T → Bool, (∏ s, qw ε (z s)) * ∑ t, e (z t) * ℓ t i + η / 2 *
            ∑ z, (∏ s, qw ε (z s)) * ∑ t, e (z t) ^ 2 * roundSq (W η z t) (ℓ t) +
            log n / η * ∑ z : Fin T → Bool, ∏ s, qw ε (z s) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ∑ t, ℓ t i + η / 2 * ∑ _t : Fin T, (ε : ℝ)⁻¹ + log n / η := by
          rw [hl2, hl3, hsum1, mul_one, Finset.sum_congr rfl fun t _ => hE t]
          gcongr with t
          exact hQ t
      _ = ∑ t, ℓ t i + log n / η + η * T / (2 * ε) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          ring
  refine ⟨hmain, by rw [integral_query]; exact hcard, fun hn1 hT => ?_⟩
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hlog : 0 < log n := log_pos (by exact_mod_cast hn1)
  set η := √(2 * ε * log n / T)
  have hη : 0 < η := sqrt_pos.2 (by positivity)
  have h := hmain hη
  have hsq : η ^ 2 = 2 * ε * log n / T := sq_sqrt (by positivity)
  have hS : √(2 * T * log n / ε) = η * T / ε := by
    rw [show 2 * T * log n / ε = (η * T / ε) ^ 2 by rw [div_pow, mul_pow, hsq]; field_simp,
      sqrt_sq (by positivity)]
  have hlogη : log n / η = η * T / (2 * ε) := by
    rw [div_eq_div_iff hη.ne' (by positivity), show η * T * η = η ^ 2 * T by ring, hsq]
    field_simp
  have h2 : η * T / ε = 2 * (η * T / (2 * ε)) := by field_simp
  rw [hS]
  linarith

end Cslib.MachineLearning.Hedge
