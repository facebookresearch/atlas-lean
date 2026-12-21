/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Definitions
public import CSLibExt.Computability.Complexity.QMA.KFoldThreshold
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Error reduction by the $k$-fold threshold verifier

Running $k$ copies of a verifier on separate witness registers and accepting when strictly more
than $k (c + s)/2$ copies accept makes the completeness error and the soundness error each at most
$2^{-p}$ once $2 \ln 2 \, (p + 1) \le k (c - s)^2$. For completeness, if one copy accepts a
normalized witness with probability at least $c$, the product of $k$ copies of that witness is
accepted with probability at least $1 - 2^{-p}$. For soundness, if one copy accepts every
normalized witness with probability at most $s$, every normalized joint witness on the $k$
registers, entangled ones included, is accepted with probability at most $2^{-p}$. The threshold
is an integer $T$ with $T \le j$ exactly when
$k (c + s)/2 < j$, so that the count of accepting copies is compared with a natural number.

## Main results

* `Cslib.Complexity.Classes.QMA.kfold_amplify`: the completeness and soundness bounds of the
  $k$-fold threshold verifier.

Source: derived here, for the parallel repetition of C. Marriott and J. Watrous, "Quantum
Arthur–Merlin games", arXiv:cs/0506068, Section 3.

Source: the tail bounds are Hoeffding's inequality for sums of independent variables with values
in $[0, 1]$, W. Hoeffding, "Probability inequalities for sums of bounded random variables",
Journal of the American Statistical Association 58 (1963), 13-30, Theorem 2.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Cslib.Complexity.Classes
namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

/-! ### Hoeffding bounds at a strict integer threshold -/

-- `exp (-k d² / 2) ≤ 2⁻ᵖ` once `2 ln 2 (p + 1) ≤ k d²`.
private theorem exp_le_inv_two_pow {k p : ℕ} {d : ℝ}
    (hk : 2 * Real.log 2 * ((p : ℝ) + 1) ≤ (k : ℝ) * d ^ 2) :
    Real.exp (-2 * ((k : ℝ) * d / 2) ^ 2 / (k : ℝ)) ≤ ((2 : ℝ) ^ p)⁻¹ := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Nat.cast_zero, zero_mul] at hk
    have : (0 : ℝ) < 2 * Real.log 2 * ((p : ℝ) + 1) := by positivity
    linarith
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  have hexp : -2 * ((k : ℝ) * d / 2) ^ 2 / (k : ℝ) = -((k : ℝ) * d ^ 2 / 2) := by
    field_simp
  rw [hexp]
  have h2p : ((2 : ℝ) ^ p)⁻¹ = Real.exp (-((p : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]
  rw [h2p, Real.exp_le_exp]
  nlinarith

-- Soundness at an integer threshold strictly above the midpoint `k (c + s) / 2`.
private theorem thresholdOp_sound_nat {k m p : ℕ} {Q : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hQ0 : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef) {c s : ℝ} (hsc : s ≤ c)
    (hk : 2 * Real.log 2 * ((p : ℝ) + 1) ≤ (k : ℝ) * (c - s) ^ 2)
    (hs : ∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 → (star ψ ⬝ᵥ (Q *ᵥ ψ)).re ≤ s)
    {T : ℕ} (hT : (k : ℝ) * (c + s) / 2 < (T : ℝ))
    (Ψ : Fin (2 ^ (k * m)) → ℂ) (hΨ : sqNorm Ψ = 1) :
    (star Ψ ⬝ᵥ (thresholdOp k Q (T : ℝ) *ᵥ Ψ)).re ≤ ((2 : ℝ) ^ p)⁻¹ := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmid : (k : ℝ) * s ≤ (k : ℝ) * (c + s) / 2 := by nlinarith
  have hks : (k : ℝ) * s ≤ (T : ℝ) := by linarith
  refine (re_star_dotProduct_thresholdOp_mulVec_le_exp hQ0 hQ1 hs hks Ψ hΨ).trans
    (le_trans ?_ (exp_le_inv_two_pow hk))
  rw [Real.exp_le_exp]
  have hd0 : 0 ≤ (k : ℝ) * (c - s) / 2 := by
    have : 0 ≤ (k : ℝ) * (c - s) := mul_nonneg hk0 (by linarith)
    linarith
  have hdT : (k : ℝ) * (c - s) / 2 ≤ (T : ℝ) - (k : ℝ) * s := by linarith
  have hsq : ((k : ℝ) * (c - s) / 2) ^ 2 ≤ ((T : ℝ) - (k : ℝ) * s) ^ 2 :=
    pow_le_pow_left₀ hd0 hdT 2
  exact div_le_div_of_nonneg_right (by linarith) hk0

-- Completeness of the product witness at the strict integer threshold above the midpoint.
private theorem thresholdOp_complete_nat {k m p : ℕ}
    {Q : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hQ0 : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef) {c s : ℝ} (hsc : s ≤ c)
    (hk : 2 * Real.log 2 * ((p : ℝ) + 1) ≤ (k : ℝ) * (c - s) ^ 2)
    {T : ℕ} (hT : ∀ j : ℕ, T ≤ j ↔ (k : ℝ) * (c + s) / 2 < (j : ℝ))
    (ψ : Fin (2 ^ m) → ℂ) (hψ : sqNorm ψ = 1) (hc : c ≤ (star ψ ⬝ᵥ (Q *ᵥ ψ)).re) :
    1 - ((2 : ℝ) ^ p)⁻¹ ≤
      (star (blockProd (fun _ : Fin k => ψ)) ⬝ᵥ
        (thresholdOp k Q (T : ℝ) *ᵥ blockProd (fun _ : Fin k => ψ))).re := by
  rw [star_dotProduct_thresholdOp_mulVec_blockProd_const hQ0.isHermitian _ ψ hψ,
    Complex.ofReal_re]
  have hμ : ∀ _ : Fin k, (star ψ ⬝ᵥ (Q *ᵥ ψ)).re ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ => quad_mem_Icc hQ0 hQ1 ψ hψ
  rw [tailWeight_eq_measureReal hμ]
  set law := MathlibExt.Probability.Combinatorics.RandomSubset.randomSubsetLaw
    (fun i : Fin k => (⟨(star ψ ⬝ᵥ (Q *ᵥ ψ)).re, hμ i⟩ : unitInterval))
  have hmeas : MeasurableSet {ω : Fin k → Bool | (T : ℝ) ≤ ∑ i,
      MathlibExt.Probability.BernoulliProductTail.coordVar i ω} :=
    (Set.toFinite _).measurableSet
  have hcompl := MeasureTheory.probReal_compl_eq_one_sub (μ := law) hmeas
  have hcount : ∀ ω : Fin k → Bool,
      ∑ i, MathlibExt.Probability.BernoulliProductTail.coordVar i ω =
        ((Finset.univ.filter fun i => ω i = true).card : ℝ) := by
    intro ω
    simp only [MathlibExt.Probability.BernoulliProductTail.coordVar]
    rw [Finset.sum_boole]
  have hsub : {ω : Fin k → Bool | (T : ℝ) ≤ ∑ i,
      MathlibExt.Probability.BernoulliProductTail.coordVar i ω}ᶜ ⊆
      {ω : Fin k → Bool | ∑ i,
        MathlibExt.Probability.BernoulliProductTail.coordVar i ω ≤
          (k : ℝ) * (c + s) / 2} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hcount, Nat.cast_le] at hω ⊢
    exact le_of_not_gt fun h => hω ((hT _).mpr h)
  have hmono := MeasureTheory.measureReal_mono (μ := law) hsub
  have hmidc : (k : ℝ) * (c + s) / 2 ≤ (k : ℝ) * c := by
    have : (0 : ℝ) ≤ (k : ℝ) * (c - s) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
    linarith
  have hle := MathlibExt.Probability.BernoulliProductTail.measureReal_sum_le_le_exp
    (fun i : Fin k => (⟨(star ψ ⬝ᵥ (Q *ᵥ ψ)).re, hμ i⟩ : unitInterval)) c _
    (fun _ => hc) hmidc
  have hexp := exp_le_inv_two_pow hk
  have hhigh : (k : ℝ) * c - (k : ℝ) * (c + s) / 2 = (k : ℝ) * (c - s) / 2 := by ring
  rw [hhigh] at hle
  linarith

/-! ### The $k$-fold verifier at a strict integer threshold -/

/-- **Amplification by the $k$-fold verifier.** Consider a verifier on input $x$ whose gates are
well formed on its $|x| + m + a > 0$ wires, real numbers $s \le c$, and natural numbers $k$, $T$
and $p$ with $2 \ln 2 \, (p + 1) \le k (c - s)^2$ and, for every natural number $j$,
$T \le j \iff k (c + s)/2 < j$. If a unit witness $\psi$ on $m$ qubits is accepted by one copy
with probability at least $c$, then its $k$-fold product $\psi^{\otimes k}$ is a unit vector
accepted by the $k$-fold threshold-$T$ verifier with probability at least $1 - 2^{-p}$. If every
unit witness is accepted by one copy with probability at most $s$, then every unit joint witness
on $k m$ qubits, entangled or not, is accepted by the $k$-fold verifier with probability at most
$2^{-p}$.

Source: derived here, for the parallel repetition of C. Marriott and J. Watrous, "Quantum
Arthur–Merlin games", arXiv:cs/0506068, Section 3 (the discussion after Theorem 3.2). -/
theorem kfold_amplify {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hN : 0 < x.length + m + a)
    {c s : ℝ} (hsc : s ≤ c) {k T p : ℕ}
    (hk : 2 * Real.log 2 * ((p : ℝ) + 1) ≤ (k : ℝ) * (c - s) ^ 2)
    (hT : ∀ j : ℕ, T ≤ j ↔ (k : ℝ) * (c + s) / 2 < (j : ℝ)) :
    (∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 →
      c ≤ acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) →
      sqNorm (blockProd (fun _ : Fin k => ψ)) = 1 ∧
      1 - ((2 : ℝ) ^ p)⁻¹ ≤ acceptProb (applyCircuit (x.length + k * m + kfoldAncilla k x.length a)
        (kfoldGates k T x.length m a gs)
        (initState x (k * m) (kfoldAncilla k x.length a) (blockProd (fun _ : Fin k => ψ))))) ∧
    ((∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 →
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) ≤ s) →
      ∀ Ψ : Fin (2 ^ (k * m)) → ℂ, sqNorm Ψ = 1 →
        acceptProb (applyCircuit (x.length + k * m + kfoldAncilla k x.length a)
          (kfoldGates k T x.length m a gs)
          (initState x (k * m) (kfoldAncilla k x.length a) Ψ)) ≤ ((2 : ℝ) ^ p)⁻¹) := by
  have hQ0 := acceptOp_posSemidef x m a gs
  have hQ1 := one_sub_acceptOp_posSemidef hgs
  have hsingle : ∀ ψ : Fin (2 ^ m) → ℂ,
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) =
        (star ψ ⬝ᵥ (acceptOp x m a gs *ᵥ ψ)).re :=
    fun ψ => acceptProb_applyCircuit_eq_re_star_dotProduct_acceptOp_mulVec hgs ψ
  have hrep : ∀ Ψ : Fin (2 ^ (k * m)) → ℂ,
      acceptProb (applyCircuit (x.length + k * m + kfoldAncilla k x.length a)
          (kfoldGates k T x.length m a gs)
          (initState x (k * m) (kfoldAncilla k x.length a) Ψ)) =
        (star Ψ ⬝ᵥ (thresholdOp k (acceptOp x m a gs) (T : ℝ) *ᵥ Ψ)).re :=
    fun Ψ => acceptProb_applyCircuit_kfoldGates hgs hN Ψ
  refine ⟨fun ψ hψ hc => ⟨sqNorm_blockProd_eq_one _ (fun _ => hψ), ?_⟩, fun hs Ψ hΨ => ?_⟩
  · rw [hrep]
    rw [hsingle] at hc
    exact thresholdOp_complete_nat hQ0 hQ1 hsc hk hT ψ hψ hc
  · rw [hrep]
    have hT' : (k : ℝ) * (c + s) / 2 < (T : ℝ) := (hT T).mp le_rfl
    exact thresholdOp_sound_nat hQ0 hQ1 hsc hk (fun ψ hψ => (hsingle ψ) ▸ hs ψ hψ) hT' Ψ hΨ

end Cslib.Complexity.Classes.QMA
