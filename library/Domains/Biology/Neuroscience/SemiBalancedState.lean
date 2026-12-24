/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Semi-balance in a population rate model

Semi-balance is equivalent both to linear complementarity and to a rectified fixed point.
It holds for limits of equilibrium rates strictly below saturation at large coupling.

The statements follow the ATLAS page *Semi-balanced state as a rectified fixed-point problem*,
definition and Theorems 1–2. The page credits C. Baker, V. Zhu and R. Rosenbaum, *Nonlinear
stimulus representations in neural circuits with approximate excitatory-inhibitory balance*,
PLoS Computational Biology 16 (2020), e1008192, Results (Eq. 4) and Methods (Theorems 2–4,
Eqs. 6–8) (not read; unverified).
-/

open Filter Matrix Topology

namespace Domains.Biology.Neuroscience

variable {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (X r : ι → ℝ)

/-- With real connectivity $W$ and external drive $X$ on finitely many populations, a rate
vector $r$ is semi-balanced when $Wr+X$ is nonpositive, every strictly negative component
forces the corresponding rate to vanish, and all rates are nonnegative. -/
@[expose] public def IsSemiBalanced : Prop :=
  ∀ a, (W *ᵥ r + X) a ≤ 0 ∧ ((W *ᵥ r + X) a < 0 → r a = 0) ∧ 0 ≤ r a

private theorem iff_scaled_fixedPoint {c : ℝ} (hc : 0 < c) :
    IsSemiBalanced W X r ↔ (W *ᵥ r + X + c • r)⁺ = c • r := by
  rw [funext_iff]
  refine forall_congr' fun a => ?_
  change _ ↔ max ((W *ᵥ r + X) a + c * r a) 0 = c * r a
  constructor
  · rintro ⟨hle, hsilence, hr⟩
    rcases hle.eq_or_lt with h | h
    · rw [h, zero_add, max_eq_left (mul_nonneg hc.le hr)]
    · rw [hsilence h, mul_zero, add_zero, max_eq_right h.le]
  · intro h
    have hle := (le_max_left _ _).trans_eq h
    have hnn := (le_max_right _ _).trans_eq h
    refine ⟨add_le_iff_nonpos_left.mp hle, fun hneg => ?_, (mul_nonneg_iff_of_pos_left hc).mp hnn⟩
    rcases max_eq_iff.mp h with ⟨he, _⟩ | ⟨he, _⟩
    · exact (hneg.ne (add_eq_right.mp he)).elim
    · exact (mul_eq_zero.mp he.symm).resolve_left hc.ne'

private theorem iff_complementarity :
    IsSemiBalanced W X r ↔ 0 ≤ r ∧ 0 ≤ -(W *ᵥ r + X) ∧ r ⬝ᵥ (W *ᵥ r + X) = 0 := by
  rw [neg_nonneg]
  constructor
  · intro h
    refine ⟨fun a => (h a).2.2, fun a => (h a).1, Finset.sum_eq_zero fun a _ => ?_⟩
    rcases (h a).1.eq_or_lt with he | hl
    · exact mul_eq_zero_of_right _ he
    · exact mul_eq_zero_of_left ((h a).2.1 hl) _
  · rintro ⟨hr, hw, hdot⟩ a
    have hz := (Finset.sum_eq_zero_iff_of_nonpos
      (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hr i) (hw i))).mp hdot
    exact ⟨hw a, fun h => (mul_eq_zero.mp (hz a (Finset.mem_univ a))).resolve_right h.ne, hr a⟩

private theorem semiBalanced_of_tendsto {f : ℝ → ℝ} {M : EReal} {rates : ℝ → ι → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hbot : Tendsto f atBot (𝓝 0))
    (htop : Tendsto (fun x => (f x : EReal)) atTop (𝓝 M))
    (heq : ∀ᶠ k in atTop, ∀ a, rates k a = f (k * (W *ᵥ rates k + X) a))
    (hr : Tendsto rates atTop (𝓝 r)) (hbelow : ∀ a, (r a : EReal) < M) :
    IsSemiBalanced W X r := by
  have hinput : Continuous (fun s => W *ᵥ s + X) :=
    (continuous_const.matrix_mulVec continuous_id).add continuous_const
  intro a
  have hdrive : Tendsto (fun k => (W *ᵥ rates k + X) a) atTop (𝓝 ((W *ᵥ r + X) a)) :=
    tendsto_pi_nhds.mp ((hinput.tendsto r).comp hr) a
  have hrate : Tendsto (fun k => f (k * (W *ᵥ rates k + X) a)) atTop (𝓝 (r a)) :=
    (tendsto_pi_nhds.mp hr a).congr' (heq.mono fun _ h => h a)
  refine ⟨le_of_not_gt fun h => ?_, fun h => ?_, ge_of_tendsto hrate (.of_forall fun _ => hf _)⟩
  · -- Positive limiting drive would force saturation, including when the ceiling is infinite.
    exact (hbelow a).ne (tendsto_nhds_unique (EReal.tendsto_coe.mpr hrate)
      (htop.comp (tendsto_id.atTop_mul_pos h hdrive)))
  · exact tendsto_nhds_unique hrate (hbot.comp (tendsto_id.atTop_mul_neg h hdrive))

/-- **Semi-balanced rates and the large-coupling limit.** For any finite real network with
connectivity $W$ and drive $X$, semi-balance of $r$ is equivalent to the three conditions
$r\ge 0$, $-(Wr+X)\ge 0$ and $r^\top(Wr+X)=0$ together. It is also equivalent to
$[Wr+X+r]_+=r$, where the positive part acts entrywise. For each $c>0$ this equation
holds if and only if $[Wr+X+cr]_+=cr$.

Let $f$ be nonnegative and nondecreasing with limits $0$ at negative infinity and
$M\in(0,\infty]$ at positive infinity. Suppose the rates $s(k)$ satisfy
$s_a(k)=f(k(Ws(k)+X)_a)$ for all sufficiently large real $k$ and converge to $r$ with each
$r_a<M$. Then $r$ is semi-balanced and satisfies the fixed-point equation. Monotonicity and
positivity of $M$ are part of the model but are not needed beyond the stated limits and
strict bound. -/
public theorem semiBalancedState :
    (IsSemiBalanced W X r ↔ 0 ≤ r ∧ 0 ≤ -(W *ᵥ r + X) ∧ r ⬝ᵥ (W *ᵥ r + X) = 0) ∧
    (IsSemiBalanced W X r ↔ (W *ᵥ r + X + r)⁺ = r) ∧
    (∀ c : ℝ, 0 < c → ((W *ᵥ r + X + r)⁺ = r ↔ (W *ᵥ r + X + c • r)⁺ = c • r)) ∧
    (∀ (f : ℝ → ℝ) (M : EReal) (rates : ℝ → ι → ℝ),
      (∀ x, 0 ≤ f x) → Monotone f → Tendsto f atBot (𝓝 0) → 0 < M →
      Tendsto (fun x => (f x : EReal)) atTop (𝓝 M) →
      (∀ᶠ k in atTop, ∀ a, rates k a = f (k * (W *ᵥ rates k + X) a)) →
      Tendsto rates atTop (𝓝 r) → (∀ a, (r a : EReal) < M) →
      IsSemiBalanced W X r ∧ (W *ᵥ r + X + r)⁺ = r) := by
  have hfix := iff_scaled_fixedPoint W X r zero_lt_one
  rw [one_smul] at hfix
  refine ⟨iff_complementarity W X r, hfix,
    fun _ hc => hfix.symm.trans (iff_scaled_fixedPoint W X r hc), ?_⟩
  intro f M rates hf _hmono hbot _hM htop heq hr hbelow
  have h := semiBalanced_of_tendsto W X r hf hbot htop heq hr hbelow
  exact ⟨h, hfix.mp h⟩

end Domains.Biology.Neuroscience
