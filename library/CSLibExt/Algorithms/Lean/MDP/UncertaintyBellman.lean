/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The uncertainty Bellman equation

Take a horizon $H$, finite sets of states $S$ and actions $\mathcal{A}$ and a policy
$\pi_h(a \mid s)$. The model is random, for instance under a posterior law: at each layer $h < H$
the transition rows $P_h(\cdot \mid s, a)$ are probability vectors and the mean rewards
$r_h(s, a)$ are square integrable; the layers are independent, while the quantities inside a
layer may depend on each other. The values are random too: $V_H = 0$,
$Q_h(s, a) = r_h(s, a) + \sum_{s'} P_h(s' \mid s, a) V_{h+1}(s')$ and
$V_h(s) = \sum_a \pi_h(a \mid s) Q_h(s, a)$.

* The mean values solve the Bellman equations of the mean model.
* The variance of $Q_h(s, a)$ is the local uncertainty $\nu_h(s, a)$, the variance of
  $r_h(s, a) + \sum_{s'} P_h(s' \mid s, a) \bar V_{h+1}(s')$, plus the mean square of the
  propagated error $\sum_{s'} P_h(s' \mid s, a) (V_{h+1}(s') - \bar V_{h+1}(s'))$.
* Every solution of the uncertainty Bellman equation
  $u_H = 0$, $u_h(s, a) = \nu_h(s, a) + \sum_{s'} \bar P_h(s' \mid s, a) \sum_{a'}
  \pi_{h+1}(a' \mid s') u_{h+1}(s', a')$ bounds the variances of $Q_h$ and $V_h$.
* When the reward and the transition row of a pair are independent, the local uncertainty is at
  most a local term that needs only a bound on the spread of the mean values.

The Bellman equations of the mean model, the uncertainty Bellman inequality with a local
uncertainty, and the bound of the variances of $Q_h$ by the solution of the uncertainty Bellman
equation are on p. 3841 of the work cited below, with Lemma 1 and Theorem 1, the local term of the
last item for $m = 0$ and a bound $C$ on the mean values (not read; unverified). Derived here: the
exact variance step, the absence of any condition inside a layer, the bound by every solution of the
inequality, the first form of the local term and its shift $m$.

## References

* B. O'Donoghue, I. Osband, R. Munos and V. Mnih, *The Uncertainty Bellman Equation and
  Exploration*, Proceedings of the 35th International Conference on Machine Learning, PMLR 80,
  3839–3848, 2018, p. 3841, Lemma 1 and Theorem 1; arXiv:1709.05380v4, p. 3 and appendix, Lemma 1,
  for the local term (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.UncertaintyBellman

open MeasureTheory ProbabilityTheory Finset

variable {S A : Type*} [Fintype S] [Fintype A]

/-- **Layer of a finite model.** For finite sets $S$ of states and $\mathcal{A}$ of actions, a layer
is a pair $(P, r)$ of families of real numbers $P(s' \mid s, a)$ and $r(s, a)$, for $s, s' \in S$
and $a \in \mathcal{A}$: the transition rows and the mean rewards of one time step. No condition is
imposed on these numbers.

Source: introduced here. -/
abbrev Layer (S A : Type*) := (S → A → S → ℝ) × (S → A → ℝ)

/-- **Values of a sequence of layers under a policy.** Let $S$ and $\mathcal{A}$ be finite sets, let
$\pi_h(a \mid s)$ be real numbers for $h \in \mathbb{N}$, $s \in S$ and $a \in \mathcal{A}$, and let
$(P_k, r_k)$, for $k \in \mathbb{N}$, be layers: real numbers $P_k(s' \mid s, a)$ and $r_k(s, a)$.
The value with $n$ layers to go from the layer $h$ is the function $v_n^h$ on $S$ with $v_0^h = 0$
and $v_{n+1}^h(s) = \sum_a \pi_h(a \mid s)\, q_n^h(s, a)$, where
$q_n^h(s, a) = r_h(s, a) + \sum_{s'} P_h(s' \mid s, a)\, v_n^{h+1}(s')$.

Source: introduced here. -/
noncomputable def val (π : ℕ → S → A → ℝ) (m : ℕ → Layer S A) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | n + 1, h, s => ∑ a, π h s a * ((m h).2 s a + ∑ s', (m h).1 s a s' * val π m n (h + 1) s')

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Random value of a random finite model.** Let $S$ and $\mathcal{A}$ be finite sets, let
$\pi_h(a \mid s)$ be real numbers, let $H$ be a natural number, the horizon, and let
$L_k = (P_k, r_k)$, for $k \in \mathbb{N}$, be random layers on a measurable space $\Omega$: at each
outcome $\omega$, real numbers $P_k(s' \mid s, a)$ and $r_k(s, a)$. The random value is
$V_h(s)(\omega)$, the value of the layers $L_k(\omega)$ with $H - h$ layers to go from the layer
$h$: $V_h = 0$ for $h \ge H$ and, for $h < H$,
$V_h(s) = \sum_a \pi_h(a \mid s) \bigl(r_h(s, a) + \sum_{s'} P_h(s' \mid s, a)\, V_{h+1}(s')\bigr)$.

Source: the values of a random model in this finite-horizon layered form are those of B. O'Donoghue,
I. Osband, R. Munos and V. Mnih, *The Uncertainty Bellman Equation and Exploration*, Proceedings of
the 35th International Conference on Machine Learning, PMLR 80, 3839–3848, 2018 (not read;
unverified). -/
noncomputable def value (π : ℕ → S → A → ℝ) (L : ℕ → Ω → Layer S A) (H h : ℕ) (s : S)
    (ω : Ω) : ℝ :=
  val π (fun k => L k ω) (H - h) h s

/-- **Random action value of a random finite model.** Let $S$ and $\mathcal{A}$ be finite sets, let
$\pi_h(a \mid s)$ be real numbers, let $H$ be a natural number and let $L_k = (P_k, r_k)$, for
$k \in \mathbb{N}$, be random layers on a measurable space $\Omega$. With the random values $V_h(s)$
of these layers, equal to $0$ for $h \ge H$ and given by $V_h(s) = \sum_a \pi_h(a \mid s) Q_h(s, a)$
for $h < H$, the random action value is
$Q_h(s, a) = r_h(s, a) + \sum_{s'} P_h(s' \mid s, a)\, V_{h+1}(s')$.

Source: the action values of a random model in this finite-horizon layered form are those of B.
O'Donoghue, I. Osband, R. Munos and V. Mnih, *The Uncertainty Bellman Equation and Exploration*,
Proceedings of the 35th International Conference on Machine Learning, PMLR 80, 3839–3848, 2018 (not
read; unverified). -/
noncomputable def actionValue (π : ℕ → S → A → ℝ) (L : ℕ → Ω → Layer S A) (H h : ℕ) (s : S)
    (a : A) (ω : Ω) : ℝ :=
  (L h ω).2 s a + ∑ s', (L h ω).1 s a s' * value π L H (h + 1) s' ω

-- The values depend only on the layers they use.
private theorem val_congr (π : ℕ → S → A → ℝ) {m m' : ℕ → Layer S A} :
    ∀ n h, (∀ k, h ≤ k → k < h + n → m k = m' k) → ∀ s, val π m n h s = val π m' n h s
  | 0, _, _, _ => rfl
  | n + 1, h, hm, s => by
    have ih := val_congr π n (h + 1) fun k h1 h2 => hm k (by omega) (by omega)
    simp only [val, hm h le_rfl (by omega), ih]

-- The values are measurable functions of the layers.
private theorem measurable_val (π : ℕ → S → A → ℝ) :
    ∀ n h s, Measurable fun m : ℕ → Layer S A => val π m n h s
  | 0, _, _ => measurable_const
  | n + 1, h, s => by
    simp only [val]
    refine Finset.measurable_fun_sum _ fun a _ => measurable_const.mul ?_
    refine (by fun_prop : Measurable fun m : ℕ → Layer S A => (m h).2 s a).add ?_
    exact Finset.measurable_fun_sum _ fun s' _ =>
      (by fun_prop : Measurable fun m : ℕ → Layer S A => (m h).1 s a s').mul
        (measurable_val π n (h + 1) s')

variable {μ : Measure Ω} {π : ℕ → S → A → ℝ} {L : ℕ → Ω → Layer S A} {H : ℕ}

-- The layers from `h` on, set to `0` from the horizon on.
private noncomputable def tail (L : ℕ → Ω → Layer S A) (H h : ℕ) (ω : Ω) : ℕ → Layer S A :=
  fun k => if h ≤ k ∧ k < H then L k ω else 0

omit [MeasurableSpace Ω] in
private theorem value_eq_tail (h : ℕ) (s : S) (ω : Ω) :
    value π L H h s ω = val π (tail L H h ω) (H - h) h s :=
  val_congr π _ _ (fun k h1 h2 => (ite_eq_left ⟨h1, by omega⟩).symm) s

omit [MeasurableSpace Ω] in
private theorem value_eq_sum {h : ℕ} (hh : h < H) (s : S) (ω : Ω) :
    value π L H h s ω = ∑ a, π h s a * actionValue π L H h s a ω := by
  rw [value, show H - h = H - (h + 1) + 1 by omega]
  rfl

omit [Fintype S] [Fintype A] in
private theorem measurable_tail (hmeas : ∀ h < H, Measurable (L h)) (h : ℕ) :
    Measurable (tail L H h) := by
  refine Measurable.of_eval fun k => ?_
  by_cases hk : h ≤ k ∧ k < H
  · rw [show (fun ω => tail L H h ω k) = L k from funext fun ω => ite_eq_left hk]
    exact hmeas k hk.2
  · rw [show (fun ω => tail L H h ω k) = fun _ => 0 from funext fun ω => ite_eq_right hk]
    exact measurable_const

private theorem measurable_value (hmeas : ∀ h < H, Measurable (L h)) (h : ℕ) (s : S) :
    Measurable (value π L H h s) := by
  rw [show value π L H h s = (fun m => val π m (H - h) h s) ∘ tail L H h from
    funext fun ω => value_eq_tail h s ω]
  exact (measurable_val π _ h s).comp (measurable_tail hmeas h)

omit [Fintype S] [Fintype A] in
-- The layer `h` is independent of the layers after it.
private theorem indepFun_tail (hmeas : ∀ h < H, Measurable (L h))
    (hind : iIndepFun (fun h : Fin H => L h) μ) {h : ℕ} (hh : h < H) :
    IndepFun (L h) (tail L H (h + 1)) μ := by
  classical
  set T : Finset (Fin H) := univ.filter fun k => h < k.val
  have hd : Disjoint ({⟨h, hh⟩} : Finset (Fin H)) T := by simp [T]
  let ψ : (↥T → Layer S A) → ℕ → Layer S A := fun g k =>
    if hk : h + 1 ≤ k ∧ k < H then g ⟨⟨k, hk.2⟩, by simp [T]; omega⟩ else 0
  have hψ : Measurable ψ := Measurable.of_eval fun k => by
    by_cases hk : h + 1 ≤ k ∧ k < H
    · simp only [ψ, hk, and_self, dite_true]
      fun_prop
    · simp only [ψ, hk, dite_false]
      fun_prop
  have e : tail L H (h + 1) = ψ ∘ fun ω (i : ↥T) => L i ω := by
    funext ω k
    by_cases hk : h + 1 ≤ k ∧ k < H
    · simp only [tail, ψ, Function.comp_apply, ite_eq_left hk, dite_eq_left hk]
    · simp only [tail, ψ, Function.comp_apply, ite_eq_right hk, dite_eq_right hk]
  rw [e]
  exact (hind.indepFun_finset {⟨h, hh⟩} T hd fun k => hmeas k k.2).comp
    (φ := fun g => g ⟨⟨h, hh⟩, mem_singleton_self _⟩)
    (measurable_pi_apply _ : Measurable fun g : ↥({⟨h, hh⟩} : Finset (Fin H)) → Layer S A =>
      g ⟨⟨h, hh⟩, mem_singleton_self _⟩) hψ

-- A function of the layer `h` and a function of a value after it are uncorrelated.
private theorem integral_mul_value (hmeas : ∀ h < H, Measurable (L h))
    (hind : iIndepFun (fun h : Fin H => L h) μ) {h : ℕ} (hh : h < H) {f : Layer S A → ℝ}
    (hf : Measurable f) {g : ℝ → ℝ} (hg : Measurable g) (s' : S) :
    ∫ ω, f (L h ω) * g (value π L H (h + 1) s' ω) ∂μ =
      (∫ ω, f (L h ω) ∂μ) * ∫ ω, g (value π L H (h + 1) s' ω) ∂μ := by
  simp only [value_eq_tail]
  have hg' := hg.comp (measurable_val π (H - (h + 1)) (h + 1) s')
  exact ((indepFun_tail hmeas hind hh).comp hf hg').integral_mul_eq_mul_integral
    (hf.comp (hmeas h hh)).aestronglyMeasurable
    (hg'.comp (measurable_tail hmeas _)).aestronglyMeasurable

omit [Fintype S] [Fintype A] in
private theorem measurable_layerP (s : S) (a : A) (s' : S) :
    Measurable fun l : Layer S A => l.1 s a s' := by fun_prop

omit [Fintype S] [Fintype A] in
private theorem measurable_layerR (s : S) (a : A) : Measurable fun l : Layer S A => l.2 s a := by
  fun_prop

section Moments

variable [IsProbabilityMeasure μ] (hmeas : ∀ h < H, Measurable (L h))
  (hP0 : ∀ h < H, ∀ s a s' ω, 0 ≤ (L h ω).1 s a s')
  (hP1 : ∀ h < H, ∀ s a ω, ∑ s', (L h ω).1 s a s' = 1)
include hmeas hP0 hP1

omit [Fintype A] [IsProbabilityMeasure μ] in
-- A transition probability times a square-integrable variable is square integrable.
private theorem memLp_P_mul {h : ℕ} (hh : h < H) {f : Ω → ℝ} (hf : MemLp f 2 μ) (s : S) (a : A)
    (s' : S) : MemLp (fun ω => (L h ω).1 s a s' * f ω) 2 μ := by
  refine hf.of_le (((measurable_layerP s a s').comp
    (hmeas h hh)).aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  have h1 : (L h ω).1 s a s' ≤ 1 :=
    hP1 h hh s a ω ▸ single_le_sum (fun t _ => hP0 h hh s a t ω) (mem_univ s')
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP0 h hh s a s' ω)]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

variable (hr : ∀ h < H, ∀ s a, MemLp (fun ω => (L h ω).2 s a) 2 μ)
include hr

omit [IsProbabilityMeasure μ] in
private theorem memLp_actionValue {h : ℕ} (hh : h < H)
    (hV : ∀ s', MemLp (value π L H (h + 1) s') 2 μ) (s : S) (a : A) :
    MemLp (actionValue π L H h s a) 2 μ :=
  (hr h hh s a).add (memLp_finsetSum _ fun s' _ => memLp_P_mul hmeas hP0 hP1 hh (hV s') s a s')

private theorem memLp_value : ∀ n h, H - h = n → ∀ s, MemLp (value π L H h s) 2 μ
  | 0, h, hn, s => by
    rw [show value π L H h s = fun _ => 0 from funext fun ω => by simp [value, hn, val]]
    exact memLp_const 0
  | n + 1, h, hn, s => by
    have hh : h < H := by omega
    have hQ := memLp_actionValue hmeas hP0 hP1 hr hh
      (memLp_value n (h + 1) (by omega)) s
    rw [show value π L H h s = fun ω => ∑ a, π h s a * actionValue π L H h s a ω from
      funext (value_eq_sum hh s)]
    exact memLp_finsetSum _ fun a _ => (hQ a).const_mul _

private theorem memLp_value' (h : ℕ) (s : S) : MemLp (value π L H h s) 2 μ :=
  memLp_value hmeas hP0 hP1 hr _ h rfl s

-- The mean value is the policy average of the mean action values.
private theorem integral_value {h : ℕ} (hh : h < H) (s : S) :
    ∫ ω, value π L H h s ω ∂μ = ∑ a, π h s a * ∫ ω, actionValue π L H h s a ω ∂μ := by
  have hQ :=
    memLp_actionValue hmeas hP0 hP1 hr hh (memLp_value' (π := π) hmeas hP0 hP1 hr (h + 1)) s
  rw [show value π L H h s = fun ω => ∑ a, π h s a * actionValue π L H h s a ω from
    funext (value_eq_sum hh s), integral_finsetSum _ fun a _ =>
      ((hQ a).integrable one_le_two).const_mul _]
  simp only [integral_const_mul]

-- The variance of the value is at most the policy average of the variances of the action values.
private theorem variance_value_le {h : ℕ} (hh : h < H) (s : S) (hπ0 : ∀ a, 0 ≤ π h s a)
    (hπ1 : ∑ a, π h s a = 1) :
    Var[value π L H h s; μ] ≤ ∑ a, π h s a * Var[actionValue π L H h s a; μ] := by
  have hQ :=
    memLp_actionValue hmeas hP0 hP1 hr hh (memLp_value' (π := π) hmeas hP0 hP1 hr (h + 1)) s
  set q : A → ℝ := fun a => ∫ ω, actionValue π L H h s a ω ∂μ
  have hI : ∀ a, Integrable
      (fun ω => π h s a * (actionValue π L H h s a ω - q a) ^ 2) μ := fun a =>
    ((hQ a).sub (memLp_const (q a))).integrable_sq.const_mul _
  rw [variance_eq_integral (measurable_value hmeas h s).aemeasurable,
    integral_value hmeas hP0 hP1 hr hh s]
  simp only [fun a => variance_eq_integral (μ := μ) (hQ a).aestronglyMeasurable.aemeasurable]
  calc ∫ ω, (value π L H h s ω - ∑ a, π h s a * q a) ^ 2 ∂μ
      ≤ ∫ ω, ∑ a, π h s a * (actionValue π L H h s a ω - q a) ^ 2 ∂μ := by
        refine integral_mono (((memLp_value' (π := π) hmeas hP0 hP1 hr h s).sub
          (memLp_const _)).integrable_sq) (integrable_finsetSum _ fun a _ => hI a) fun ω => ?_
        have := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
          (r := fun a => π h s a * (actionValue π L H h s a ω - q a)) (f := fun a => π h s a)
          (g := fun a => π h s a * (actionValue π L H h s a ω - q a) ^ 2)
          (fun a _ => hπ0 a) (fun a _ => mul_nonneg (hπ0 a) (sq_nonneg _))
          (fun a _ => le_of_eq (by ring))
        rw [hπ1, one_mul] at this
        simpa only [value_eq_sum hh s ω, ← sum_sub_distrib, mul_sub] using this
    _ = ∑ a, π h s a * ∫ ω, (actionValue π L H h s a ω - q a) ^ 2 ∂μ := by
        rw [integral_finsetSum _ fun a _ => hI a]
        simp only [integral_const_mul]

variable (hind : iIndepFun (fun h : Fin H => L h) μ)
include hind

-- The mean action values solve the Bellman equation of the mean model.
private theorem integral_actionValue {h : ℕ} (hh : h < H) (s : S) (a : A) :
    ∫ ω, actionValue π L H h s a ω ∂μ = ∫ ω, (L h ω).2 s a ∂μ +
      ∑ s', (∫ ω, (L h ω).1 s a s' ∂μ) * ∫ ω, value π L H (h + 1) s' ω ∂μ := by
  have hPV := fun s' => (memLp_P_mul hmeas hP0 hP1 hh
    (memLp_value' (π := π) hmeas hP0 hP1 hr (h + 1) s') s a s').integrable one_le_two
  rw [show actionValue π L H h s a = fun ω => (L h ω).2 s a +
      ∑ s', (L h ω).1 s a s' * value π L H (h + 1) s' ω from rfl,
    integral_add ((hr h hh s a).integrable one_le_two) (integrable_finsetSum _ fun s' _ => hPV s'),
    integral_finsetSum _ fun s' _ => hPV s']
  congr 1
  exact sum_congr rfl fun s' _ =>
    integral_mul_value hmeas hind hh (measurable_layerP s a s') measurable_id s'

-- The variance of an action value: the local uncertainty plus the propagated error.
private theorem variance_actionValue {h : ℕ} (hh : h < H) {c : S → ℝ}
    (hc : ∀ s', ∫ ω, value π L H (h + 1) s' ω ∂μ = c s') (s : S) (a : A) :
    Var[actionValue π L H h s a; μ] =
      Var[fun ω => (L h ω).2 s a + ∑ s', (L h ω).1 s a s' * c s'; μ] +
        ∫ ω, (∑ s', (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s')) ^ 2 ∂μ := by
  have hD : ∀ s', MemLp (fun ω => value π L H (h + 1) s' ω - c s') 2 μ := fun s' =>
    (memLp_value' (π := π) hmeas hP0 hP1 hr (h + 1) s').sub (memLp_const (c s'))
  have hX : MemLp (fun ω => (L h ω).2 s a + ∑ s', (L h ω).1 s a s' * c s') 2 μ :=
    (hr h hh s a).add (memLp_finsetSum _ fun s' _ =>
      memLp_P_mul hmeas hP0 hP1 hh (memLp_const (c s')) s a s')
  have hY : MemLp (fun ω => ∑ s', (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s')) 2 μ :=
    memLp_finsetSum _ fun s' _ => memLp_P_mul hmeas hP0 hP1 hh (hD s') s a s'
  have hQ : actionValue π L H h s a =
      (fun ω => (L h ω).2 s a + ∑ s', (L h ω).1 s a s' * c s') +
        fun ω => ∑ s', (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s') := by
    funext ω
    simp only [actionValue, Pi.add_apply, add_assoc, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun s' _ => by ring
  have hzero : ∀ s', ∫ ω, (value π L H (h + 1) s' ω - c s') ∂μ = 0 := fun s' => by
    rw [integral_sub ((memLp_value' (π := π) hmeas hP0 hP1 hr (h + 1) s').integrable one_le_two)
      (integrable_const _), hc]
    simp
  have hEY : ∫ ω, ∑ s', (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s') ∂μ = 0 := by
    have hI : ∀ s', Integrable
        (fun ω => (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s')) μ := fun s' =>
      (memLp_P_mul hmeas hP0 hP1 hh (hD s') s a s').integrable one_le_two
    rw [integral_finsetSum _ fun s' _ => hI s']
    refine sum_eq_zero fun s' _ => ?_
    rw [show ∫ ω, (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s') ∂μ =
        (∫ ω, (L h ω).1 s a s' ∂μ) * ∫ ω, (value π L H (h + 1) s' ω - c s') ∂μ from
      integral_mul_value hmeas hind hh (measurable_layerP s a s')
        (measurable_id.sub_const (c s')) s', hzero, mul_zero]
  have hXY : ∫ ω, ((L h ω).2 s a + ∑ t, (L h ω).1 s a t * c t) *
      ∑ s', (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s') ∂μ = 0 := by
    have e : ∀ ω, ((L h ω).2 s a + ∑ t, (L h ω).1 s a t * c t) *
        ∑ s', (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s') =
        ∑ s', (L h ω).1 s a s' * ((L h ω).2 s a + ∑ t, (L h ω).1 s a t * c t) *
          (value π L H (h + 1) s' ω - c s') := fun ω => by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have hI : ∀ s', Integrable (fun ω => (L h ω).1 s a s' *
        ((L h ω).2 s a + ∑ t, (L h ω).1 s a t * c t) * (value π L H (h + 1) s' ω - c s')) μ :=
      fun s' => (memLp_P_mul hmeas hP0 hP1 hh hX s a s').integrable_mul (hD s')
    simp only [e]
    rw [integral_finsetSum _ fun s' _ => hI s']
    refine sum_eq_zero fun s' _ => ?_
    have hf : Measurable fun l : Layer S A => l.1 s a s' * (l.2 s a + ∑ t, l.1 s a t * c t) :=
      (measurable_layerP s a s').mul ((measurable_layerR s a).add
        (Finset.measurable_fun_sum _ fun t _ => (measurable_layerP s a t).mul_const (c t)))
    rw [show ∫ ω, (L h ω).1 s a s' * ((L h ω).2 s a + ∑ t, (L h ω).1 s a t * c t) *
          (value π L H (h + 1) s' ω - c s') ∂μ =
        (∫ ω, (L h ω).1 s a s' * ((L h ω).2 s a + ∑ t, (L h ω).1 s a t * c t) ∂μ) *
          ∫ ω, (value π L H (h + 1) s' ω - c s') ∂μ from
      integral_mul_value hmeas hind hh hf (measurable_id.sub_const (c s')) s', hzero, mul_zero]
  rw [hQ, variance_add hX hY, covariance_eq_sub hX hY,
    variance_eq_integral (μ := μ) hY.aestronglyMeasurable.aemeasurable]
  simp only [Pi.mul_apply, hXY, hEY, mul_zero, sub_zero, add_zero]

-- The propagated error has mean square at most the mean transition average of the variances.
private theorem integral_sq_propagated_le {h : ℕ} (hh : h < H) {c : S → ℝ}
    (hc : ∀ s', ∫ ω, value π L H (h + 1) s' ω ∂μ = c s') (s : S) (a : A) :
    ∫ ω, (∑ s', (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s')) ^ 2 ∂μ ≤
      ∑ s', (∫ ω, (L h ω).1 s a s' ∂μ) * Var[value π L H (h + 1) s'; μ] := by
  have hD : ∀ s', MemLp (fun ω => value π L H (h + 1) s' ω - c s') 2 μ := fun s' =>
    (memLp_value' (π := π) hmeas hP0 hP1 hr (h + 1) s').sub (memLp_const (c s'))
  have hY : MemLp (fun ω => ∑ s', (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s')) 2 μ :=
    memLp_finsetSum _ fun s' _ => memLp_P_mul hmeas hP0 hP1 hh (hD s') s a s'
  have hI : ∀ s', Integrable
      (fun ω => (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s') ^ 2) μ := fun s' =>
    ((memLp_P_mul hmeas hP0 hP1 hh (hD s') s a s').integrable_mul (hD s')).congr
      (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  calc ∫ ω, (∑ s', (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s')) ^ 2 ∂μ
      ≤ ∫ ω, ∑ s', (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s') ^ 2 ∂μ := by
        refine integral_mono hY.integrable_sq (integrable_finsetSum _ fun s' _ => hI s')
          fun ω => ?_
        have := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
          (r := fun s' => (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s'))
          (f := fun s' => (L h ω).1 s a s')
          (g := fun s' => (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s') ^ 2)
          (fun s' _ => hP0 h hh s a s' ω)
          (fun s' _ => mul_nonneg (hP0 h hh s a s' ω) (sq_nonneg _))
          (fun s' _ => le_of_eq (by ring))
        rwa [hP1 h hh s a ω, one_mul] at this
    _ = ∑ s', ∫ ω, (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s') ^ 2 ∂μ :=
        integral_finsetSum _ fun s' _ => hI s'
    _ = ∑ s', (∫ ω, (L h ω).1 s a s' ∂μ) * Var[value π L H (h + 1) s'; μ] :=
        sum_congr rfl fun s' _ => by
          rw [show ∫ ω, (L h ω).1 s a s' * (value π L H (h + 1) s' ω - c s') ^ 2 ∂μ =
              (∫ ω, (L h ω).1 s a s' ∂μ) * ∫ ω, (value π L H (h + 1) s' ω - c s') ^ 2 ∂μ from
            integral_mul_value hmeas hind hh (measurable_layerP s a s')
              ((measurable_id.sub_const (c s')).pow_const 2) s',
            variance_eq_integral (measurable_value hmeas (h + 1) s').aemeasurable, hc]

end Moments

/-- **For a random finite-horizon model with independent layers, probability rows and rewards of
finite second moment, and a randomized policy, every solution of the uncertainty Bellman inequality
that is $0$ at the horizon bounds the variances of the values.** Let $S$ and $\mathcal{A}$ be finite
sets, $H$ a natural number, $\pi_h(a \mid s)$ real numbers, and $(\Omega, P)$ a probability space.
For each $h < H$, let the layer $h$ consist of random real numbers $P_h(s' \mid s, a)$ and $r_h(s,
a)$, for $s, s' \in S$ and $a \in \mathcal{A}$, measurable as a family, such that $P_h(\cdot \mid s,
a)$ is a probability vector at every outcome and every $r_h(s, a)$ has a finite second moment, and
suppose that the layers $h < H$ are independent; inside a layer there is no condition. Let $V_H = 0$
and, for $h < H$, $$Q_h(s, a) = r_h(s, a) + \sum_{s' \in S} P_h(s' \mid s, a)\, V_{h+1}(s'), \qquad
V_h(s) = \sum_{a \in \mathcal{A}} \pi_h(a \mid s)\, Q_h(s, a),$$ write $\bar X$ for the mean and
$\operatorname{Var} X$ for the variance of a random variable $X$, and let $$\nu_h(s, a) =
\operatorname{Var}\Bigl(r_h(s, a) + \sum_{s'} P_h(s' \mid s, a)\, \bar V_{h+1}(s')\Bigr).$$ For real
numbers $u_h(s, a)$, consider the uncertainty Bellman inequality $$u_h(s, a) \ge \nu_h(s, a) +
\sum_{s'} \bar P_h(s' \mid s, a) \sum_{a'} \pi_{h+1}(a' \mid s')\, u_{h+1}(s', a') \qquad (\ast)$$
for $h < H$, whose case of equality with $u_H = 0$ is the uncertainty Bellman equation. Then:

1. $\bar Q_h(s, a) = \bar r_h(s, a) + \sum_{s'} \bar P_h(s' \mid s, a)\, \bar V_{h+1}(s')$ and
   $\bar V_h(s) = \sum_a \pi_h(a \mid s)\, \bar Q_h(s, a)$ for all $h < H$, $s$ and $a$;
2. for all $h < H$, $s$ and $a$, the variance of $Q_h(s, a)$ is $\nu_h(s, a)$ plus the mean of
   $\bigl(\sum_{s'} P_h(s' \mid s, a) (V_{h+1}(s') - \bar V_{h+1}(s'))\bigr)^2$;
3. suppose moreover that $\pi_h(\cdot \mid s)$ is a probability vector for all $h < H$ and $s$,
   and that $u_H = 0$ and $(\ast)$ holds for all $h < H$, $s$ and $a$. Then
   $\operatorname{Var} Q_h(s, a) \le u_h(s, a)$ for all $h < H$, and
   $\operatorname{Var} V_h(s) \le \sum_a \pi_h(a \mid s)\, u_h(s, a)$ for all $h \le H$.

Source: the bound of item 3 on the variance of $Q_h(s, a)$ for the solution of the uncertainty
Bellman equation is B. O'Donoghue, I. Osband, R. Munos and V. Mnih, *The Uncertainty Bellman
Equation and Exploration*, Proceedings of the 35th International Conference on Machine Learning,
PMLR 80, 3839–3848, 2018, p. 3841, Theorem 1, there for the posterior law of a model, and item 1 is
the Bellman equation of the mean model stated on the same page (not read; unverified); item 2
refines Lemma 1 of the same work, p. 3841 (not read; unverified), by which the variance of $Q_h(s,
a)$ satisfies the uncertainty Bellman inequality with a local uncertainty. Derived here: the
equality in item 2, the absence of any condition inside a layer, and the bound by every solution of
$(\ast)$ in item 3. -/
theorem uncertaintyBellman [IsProbabilityMeasure μ] (hmeas : ∀ h < H, Measurable (L h))
    (hind : iIndepFun (fun h : Fin H => L h) μ)
    (hP0 : ∀ h < H, ∀ s a s' ω, 0 ≤ (L h ω).1 s a s')
    (hP1 : ∀ h < H, ∀ s a ω, ∑ s', (L h ω).1 s a s' = 1)
    (hr : ∀ h < H, ∀ s a, MemLp (fun ω => (L h ω).2 s a) 2 μ) :
    (∀ h < H, ∀ s a, ∫ ω, actionValue π L H h s a ω ∂μ = ∫ ω, (L h ω).2 s a ∂μ +
        ∑ s', (∫ ω, (L h ω).1 s a s' ∂μ) * ∫ ω, value π L H (h + 1) s' ω ∂μ) ∧
    (∀ h < H, ∀ s,
      ∫ ω, value π L H h s ω ∂μ = ∑ a, π h s a * ∫ ω, actionValue π L H h s a ω ∂μ) ∧
    (∀ h < H, ∀ s a, Var[actionValue π L H h s a; μ] =
      Var[fun ω => (L h ω).2 s a +
        ∑ s', (L h ω).1 s a s' * ∫ ω', value π L H (h + 1) s' ω' ∂μ; μ] +
      ∫ ω, (∑ s', (L h ω).1 s a s' *
        (value π L H (h + 1) s' ω - ∫ ω', value π L H (h + 1) s' ω' ∂μ)) ^ 2 ∂μ) ∧
    ((∀ h < H, ∀ s a, 0 ≤ π h s a) → (∀ h < H, ∀ s, ∑ a, π h s a = 1) →
      ∀ u : ℕ → S → A → ℝ, (∀ s a, u H s a = 0) →
      (∀ h < H, ∀ s a, Var[fun ω => (L h ω).2 s a +
          ∑ s', (L h ω).1 s a s' * ∫ ω', value π L H (h + 1) s' ω' ∂μ; μ] +
        ∑ s', (∫ ω, (L h ω).1 s a s' ∂μ) * ∑ a', π (h + 1) s' a' * u (h + 1) s' a' ≤
          u h s a) →
      (∀ h < H, ∀ s a, Var[actionValue π L H h s a; μ] ≤ u h s a) ∧
        ∀ h ≤ H, ∀ s, Var[value π L H h s; μ] ≤ ∑ a, π h s a * u h s a) := by
  have hvar := fun h (hh : h < H) s a => variance_actionValue hmeas hP0 hP1 hr hind hh
    (c := fun s' => ∫ ω', value π L H (h + 1) s' ω' ∂μ) (fun _ => rfl) s a
  refine ⟨fun h hh s a => integral_actionValue hmeas hP0 hP1 hr hind hh s a,
    fun h hh s => integral_value hmeas hP0 hP1 hr hh s, hvar, fun hπ0 hπ1 u hH hu => ?_⟩
  -- The bound on the action values at layer `h`, from the bound on the values at `h + 1`.
  have hq : ∀ h < H, (∀ s', Var[value π L H (h + 1) s'; μ] ≤
      ∑ a', π (h + 1) s' a' * u (h + 1) s' a') →
      ∀ s a, Var[actionValue π L H h s a; μ] ≤ u h s a := fun h hh hV s a => by
    refine ((hvar h hh s a).trans_le (add_le_add le_rfl ?_)).trans (hu h hh s a)
    exact (integral_sq_propagated_le hmeas hP0 hP1 hr hind hh (fun _ => rfl) s a).trans
      (sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hV s')
        (integral_nonneg fun ω => hP0 h hh s a s' ω))
  have hv : ∀ n h, H - h = n → h ≤ H → ∀ s,
      Var[value π L H h s; μ] ≤ ∑ a, π h s a * u h s a := by
    intro n
    induction n with
    | zero =>
      intro h hn hle s
      rw [show h = H by omega,
        show value π L H H s = 0 from funext fun ω => by simp [value, val], variance_zero]
      simp [hH]
    | succ n ih =>
      intro h hn hle s
      have hh : h < H := by omega
      exact (variance_value_le hmeas hP0 hP1 hr hh s (hπ0 h hh s) (hπ1 h hh s)).trans
        (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (hq h hh (ih (h + 1) (by omega) (by omega)) s a) (hπ0 h hh s a))
  exact ⟨fun h hh => hq h hh (hv _ (h + 1) rfl (by omega)), fun h hle => hv _ h rfl hle⟩

/-- **Local uncertainty for independent rewards and transitions.** Let $(\Omega, P)$ be a
probability space, $S$ a finite set, $p$ a random probability vector on $S$, measurable, and $r$
a real random variable with a finite second moment, independent of $p$. Let
$w : S \to \mathbb{R}$, and write $\bar X$ and $\operatorname{Var} X$ for the mean and the
variance of a random variable $X$. In the sums below, a term with $\bar p(s) = 0$ is $0$. Then, for
every real $m$,
$$\operatorname{Var}\Bigl(r + \sum_{s \in S} p(s)\, w(s)\Bigr) \le \operatorname{Var} r +
\Bigl(\sum_{s \in S} \bar p(s)\, (w(s) - m)^2\Bigr)
\sum_{s \in S} \frac{\operatorname{Var} p(s)}{\bar p(s)},$$
and if $|w(s) - m| \le C$ for every $s$, then
$$\operatorname{Var}\Bigl(r + \sum_{s \in S} p(s)\, w(s)\Bigr) \le \operatorname{Var} r +
C^2 \sum_{s \in S} \frac{\operatorname{Var} p(s)}{\bar p(s)}.$$

Source: for $m = 0$ and $C$ a bound on $|w|$, the second bound is the local uncertainty of B.
O'Donoghue, I. Osband, R. Munos and V. Mnih, *The Uncertainty Bellman Equation and Exploration*,
Proceedings of the 35th International Conference on Machine Learning, PMLR 80, 3839–3848, 2018,
Lemma 1, p. 3841; arXiv:1709.05380v4, p. 3 and appendix, Lemma 1, where the terms of mean $0$ are
dropped (not read; unverified). Derived here: the first bound and the shift $m$. -/
theorem variance_add_transition_le [IsProbabilityMeasure μ] {r : Ω → ℝ} {p : Ω → S → ℝ}
    (hr : MemLp r 2 μ) (hp : Measurable p) (hp0 : ∀ ω s, 0 ≤ p ω s)
    (hp1 : ∀ ω, ∑ s, p ω s = 1) (hind : IndepFun r p μ) (w : S → ℝ) (m : ℝ) :
    Var[fun ω => r ω + ∑ s, p ω s * w s; μ] ≤
        Var[r; μ] + (∑ s, (∫ ω, p ω s ∂μ) * (w s - m) ^ 2) *
          ∑ s, Var[fun ω => p ω s; μ] / ∫ ω, p ω s ∂μ ∧
      ∀ C : ℝ, (∀ s, |w s - m| ≤ C) →
        Var[fun ω => r ω + ∑ s, p ω s * w s; μ] ≤
          Var[r; μ] + C ^ 2 * ∑ s, Var[fun ω => p ω s; μ] / ∫ ω, p ω s ∂μ := by
  have hps : ∀ s, Measurable fun ω => p ω s := fun s => (measurable_pi_apply s).comp hp
  have hpL : ∀ s, MemLp (fun ω => p ω s) 2 μ := fun s =>
    MemLp.of_bound (hps s).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp0 ω s)]
      exact hp1 ω ▸ single_le_sum (fun t _ => hp0 ω t) (mem_univ s))
  have hZ : MemLp (fun ω => ∑ s, p ω s * w s) 2 μ :=
    memLp_finsetSum _ fun s _ => (hpL s).mul_const _
  have hZm : Measurable fun g : S → ℝ => ∑ s, g s * w s :=
    Finset.measurable_fun_sum _ fun s _ => (measurable_pi_apply s).mul_const _
  obtain ⟨q, hq⟩ : ∃ q : S → ℝ, ∀ s, ∫ ω, p ω s ∂μ = q s := ⟨_, fun _ => rfl⟩
  have hq0 : ∀ s, 0 ≤ q s := fun s => hq s ▸ integral_nonneg fun ω => hp0 ω s
  have hq1 : ∑ s, q s = 1 := by
    simp only [← hq]
    rw [← integral_finsetSum _ fun s _ => (hpL s).integrable one_le_two]
    simp [hp1]
  -- A coordinate of mean `0` vanishes almost surely.
  have hae : ∀ᵐ ω ∂μ, ∀ s, q s = 0 → p ω s = 0 := by
    rw [ae_all_iff]
    intro s
    by_cases hs : q s = 0
    · have := (integral_eq_zero_iff_of_nonneg (fun ω => hp0 ω s)
        ((hpL s).integrable one_le_two)).1 ((hq s).trans hs)
      filter_upwards [this] with ω hω using fun _ => hω
    · exact ae_of_all _ fun ω h => absurd h hs
  have hint : ∀ s, Integrable (fun ω => (p ω s - q s) ^ 2 / q s) μ := fun s =>
    ((hpL s).sub (memLp_const (q s))).integrable_sq.div_const _
  have key : Var[fun ω => r ω + ∑ s, p ω s * w s; μ] ≤ Var[r; μ] +
      (∑ s, (∫ ω, p ω s ∂μ) * (w s - m) ^ 2) *
        ∑ s, Var[fun ω => p ω s; μ] / ∫ ω, p ω s ∂μ := by
    rw [show (fun ω => r ω + ∑ s, p ω s * w s) = r + fun ω => ∑ s, p ω s * w s from rfl,
      (hind.comp measurable_id hZm).variance_add hr hZ]
    refine add_le_add le_rfl ?_
    rw [variance_eq_integral hZ.aestronglyMeasurable.aemeasurable,
      integral_finsetSum _ fun s _ => ((hpL s).integrable one_le_two).mul_const _]
    simp only [integral_mul_const, hq, fun s => variance_eq_integral (μ := μ) (hps s).aemeasurable]
    calc ∫ ω, (∑ s, p ω s * w s - ∑ s, q s * w s) ^ 2 ∂μ
        ≤ ∫ ω, (∑ s, q s * (w s - m) ^ 2) * ∑ s, (p ω s - q s) ^ 2 / q s ∂μ := by
          refine integral_mono_ae (hZ.sub (memLp_const _)).integrable_sq
            ((integrable_finsetSum _ fun s _ => hint s).const_mul _) ?_
          filter_upwards [hae] with ω hω
          -- Subtracting `m` from `w` changes nothing, as `p` and its mean both sum to `1`.
          have e : ∑ s, p ω s * w s - ∑ s, q s * w s = ∑ s, (p ω s - q s) * (w s - m) := by
            have h : ∑ s, (p ω s - q s) * m = 0 := by
              rw [← sum_mul, sum_sub_distrib, hp1, hq1, sub_self, zero_mul]
            rw [← sub_zero (∑ s, p ω s * w s - ∑ s, q s * w s), ← h, ← sum_sub_distrib,
              ← sum_sub_distrib]
            exact sum_congr rfl fun s _ => by ring
          rw [e]
          exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ
            (fun s _ => mul_nonneg (hq0 s) (sq_nonneg _))
            (fun s _ => div_nonneg (sq_nonneg _) (hq0 s)) fun s _ => by
              rcases (hq0 s).eq_or_lt with h | h
              · rw [hω s h.symm, ← h]
                simp
              · rw [show q s * (w s - m) ^ 2 * ((p ω s - q s) ^ 2 / q s) =
                  ((p ω s - q s) * (w s - m)) ^ 2 by field_simp]
      _ = (∑ s, q s * (w s - m) ^ 2) * ∑ s, (∫ ω, (p ω s - q s) ^ 2 ∂μ) / q s := by
          rw [integral_const_mul, integral_finsetSum _ fun s _ => hint s]
          simp only [integral_div]
  refine ⟨key, fun C hC => key.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun s _ => div_nonneg (variance_nonneg _ _) (hq s ▸ hq0 s))))⟩
  calc ∑ s, (∫ ω, p ω s ∂μ) * (w s - m) ^ 2 ≤ ∑ s, q s * C ^ 2 := sum_le_sum fun s _ => by
        rw [hq]
        refine mul_le_mul_of_nonneg_left ?_ (hq0 s)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC s) 2
    _ = C ^ 2 := by rw [← sum_mul, hq1, one_mul]

end Cslib.Algorithms.Lean.MarkovDecision.UncertaintyBellman
