/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.MultiplicativeWeightsZeroSum
public import MathlibExt.GameTheory.OptimisticHedgeConvergence
import MathlibExt.GameTheory.ZeroSumMinimax
import MathlibExt.InformationTheory.Pinsker
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Last iterates and averages of Hedge in constant-sum games

Even when the game has a fully mixed equilibrium, it can also have equilibria on
proper faces. Against any of these equilibria the sum of the two KL divergences
has the same increments. Only coordinates in the reference support contribute
to the limit, so no logarithm needs to be continuous at zero.
-/

namespace Cslib.GameTheory.MultiplicativeWeightsZeroSum

open Convexity Filter Finset
open scoped Topology
open MathlibExt.GameTheory LemkeHowsonWanted OptimisticHedge
open MathlibExt.InformationTheory.Pinsker (csiszar_kullback_pinsker_of_support)

variable {m n d : ℕ} {A B : Fin m → Fin n → ℝ} {c η : ℝ}
  {xs : StdSimplex ℝ (Fin m)} {ys : StdSimplex ℝ (Fin n)}
  {x : ℕ → StdSimplex ℝ (Fin m)} {y : ℕ → StdSimplex ℝ (Fin n)}

/-- At each round the players simultaneously reweight their strategies by the
exponentials of their expected pure-action payoffs times the constant rate `η`.
The initial strategies are `x 0` and `y 0`. -/
@[expose] public def IsHedgeTrajectory (A B : Fin m → Fin n → ℝ) (η : ℝ)
    (x : ℕ → StdSimplex ℝ (Fin m)) (y : ℕ → StdSimplex ℝ (Fin n)) : Prop :=
  ∀ t, ⇑(x (t + 1)).weights =
      expWeight (x t).weights (fun i => η * ∑ j, A i j * (y t).weights j) ∧
    ⇑(y (t + 1)).weights =
      expWeight (y t).weights (fun j => η * ∑ i, (x t).weights i * B i j)

-- Crossing two equilibria gives two more equilibria. The full support of the
-- original strategies then makes every pure deviation against p or q indifferent.
private theorem reference_payoffs (hAB : ∀ i j, A i j + B i j = c)
    (hs : IsBimatrixNash A B xs ys) (hx : ∀ i, 0 < xs.weights i) (hy : ∀ j, 0 < ys.weights j)
    {p : StdSimplex ℝ (Fin m)} {q : StdSimplex ℝ (Fin n)} (hpq : IsBimatrixNash A B p q)
    (u : StdSimplex ℝ (Fin m)) (v : StdSimplex ℝ (Fin n)) :
    bilinPayoff A p v + bilinPayoff B u q = c := by
  have hxq : IsBimatrixNash A B xs q ∧ IsBimatrixNash A B p ys := by
    have h₁ := hs.1 p
    have h₂ := hs.2 q
    have h₃ := hpq.1 xs
    have h₄ := hpq.2 ys
    simp only [bilinPayoff_eq_sub_of_add_eq hAB] at h₂ h₄
    refine ⟨⟨fun r => ?_, fun s => ?_⟩, ⟨fun r => ?_, fun s => ?_⟩⟩
    · linarith [hpq.1 r]
    · exact (hs.2 s).trans (by simp only [bilinPayoff_eq_sub_of_add_eq hAB]; linarith)
    · linarith [hs.1 r]
    · exact (hpq.2 s).trans (by simp only [bilinPayoff_eq_sub_of_add_eq hAB]; linarith)
  have hu : bilinPayoff A u q = bilinPayoff A p q := by
    rw [bilinPayoff_eq_left]
    simp_rw [fun i => hxq.1.row_payoff_eq_bilinPayoff (hx i).ne']
    rw [← sum_mul, u.total_of_fintype, one_mul]
    exact le_antisymm (hpq.1 xs) (hxq.1.1 p)
  have hv : bilinPayoff B p v = bilinPayoff B p q := by
    rw [bilinPayoff_eq_right]
    simp_rw [fun j => hxq.2.col_payoff_eq_bilinPayoff (hy j).ne']
    rw [← sum_mul, v.total_of_fintype, one_mul]
    exact le_antisymm (hpq.2 ys) (hxq.2.2 q)
  simp only [bilinPayoff_eq_sub_of_add_eq hAB] at hv ⊢
  linarith

private noncomputable def divergence (p : StdSimplex ℝ (Fin d)) (w : Fin d → ℝ) : ℝ :=
  ∑ i, p.weights i * Real.log (p.weights i / w i)

private theorem divergence_step (p : StdSimplex ℝ (Fin d)) {w : Fin d → ℝ}
    (hw : ∀ i, 0 < w i) (g : Fin d → ℝ) (η : ℝ) :
    divergence p (expWeight w (fun i => η * g i)) = divergence p w +
      Real.log (∑ i, w i * Real.exp (η * g i)) - η * ∑ i, p.weights i * g i := by
  let Z := ∑ i, w i * Real.exp (η * g i)
  have hZ : 0 < Z := sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _))
    (by have := p.nonempty; exact univ_nonempty)
  have term (i : Fin d) :
      p.weights i * Real.log (p.weights i / expWeight w (fun k => η * g k) i) =
        p.weights i * Real.log (p.weights i / w i) + p.weights i * Real.log Z -
          η * (p.weights i * g i) := by
    by_cases h : p.weights i = 0
    · simp [h]
    rw [Real.log_div h (expWeight_pos hw _ i).ne', Real.log_div h (hw i).ne',
      expWeight, Real.log_div (mul_pos (hw i) (Real.exp_pos _)).ne' hZ.ne',
      Real.log_mul (hw i).ne' (Real.exp_pos _).ne', Real.log_exp]
    unfold Z
    ring
  simp only [divergence, term, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    p.total_of_fintype, one_mul, ← mul_sum, Z]

private theorem divergence_limit (p : StdSimplex ℝ (Fin d)) {w : ℕ → Fin d → ℝ}
    (h : Tendsto w atTop (𝓝 (fun i => p.weights i))) :
    Tendsto (fun t => divergence p (w t)) atTop (𝓝 0) := by
  have term (i : Fin d) (_ : i ∈ univ) :
      Tendsto (fun t => p.weights i * Real.log (p.weights i / w t i)) atTop (𝓝 0) := by
    by_cases hi : p.weights i = 0
    · simp [hi]
    have r := (tendsto_const_nhds (x := p.weights i)).div (tendsto_pi_nhds.mp h i) hi
    simpa [hi] using (r.log (div_ne_zero hi hi)).const_mul (p.weights i)
  simpa [divergence] using tendsto_finsetSum univ term

/-- `csiszar_kullback_pinsker_of_support` gives nonnegativity and separation when
only the second strategy is required to have full support. -/
private theorem divergence_eq (p u : StdSimplex ℝ (Fin d)) (hu : ∀ i, 0 < u.weights i) :
    0 ≤ divergence p u.weights ∧ (divergence p u.weights ≤ 0 → p = u) := by
  have h : (∑ i, |p.weights i - u.weights i|) ^ 2 ≤ 2 * divergence p u.weights :=
    csiszar_kullback_pinsker_of_support _ _ p.nonneg u.nonneg p.total_of_fintype
      u.total_of_fintype (fun i h => absurd h (hu i).ne')
  constructor
  · exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) (by norm_num)
  intro hz
  have eq : ∑ i, |p.weights i - u.weights i| = 0 := by nlinarith
  apply StdSimplex.ext
  ext i
  exact sub_eq_zero.mp (abs_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp eq i (mem_univ _)))

private theorem excludes_nash (hAB : ∀ i j, A i j + B i j = c)
    (hs : IsBimatrixNash A B xs ys) (hxs : ∀ i, 0 < xs.weights i)
    (hys : ∀ j, 0 < ys.weights j) (hx : ∀ i, 0 < (x 0).weights i)
    (hy : ∀ j, 0 < (y 0).weights j) (run : IsHedgeTrajectory A B η x y)
    (mono : Monotone fun t => divergence xs (x t).weights + divergence ys (y t).weights)
    (hne : ¬ IsBimatrixNash A B (x 0) (y 0))
    (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) (hpq : IsBimatrixNash A B p q) :
    ¬ Tendsto (fun t => ((fun i => (x t).weights i), fun j => (y t).weights j)) atTop
        (𝓝 ((fun i => p.weights i), fun j => q.weights j)) := by
  intro h
  have pos (t : ℕ) : (∀ i, 0 < (x t).weights i) ∧ ∀ j, 0 < (y t).weights j := by
    induction t with
    | zero => exact ⟨hx, hy⟩
    | succ t ih =>
      exact ⟨fun i => (congrFun (run t).1 i).symm ▸ expWeight_pos ih.1 _ i,
        fun j => (congrFun (run t).2 j).symm ▸ expWeight_pos ih.2 _ j⟩
  let D (u : StdSimplex ℝ (Fin m)) (v : StdSimplex ℝ (Fin n)) (t : ℕ) :=
    divergence u (x t).weights + divergence v (y t).weights
  have inc (u : StdSimplex ℝ (Fin m)) (v : StdSimplex ℝ (Fin n))
      (huv : IsBimatrixNash A B u v) (t : ℕ) :
      D u v (t + 1) - D u v t =
        Real.log (∑ i, (x t).weights i * Real.exp (η * ∑ j, A i j * (y t).weights j)) +
        Real.log (∑ j, (y t).weights j * Real.exp (η * ∑ i, (x t).weights i * B i j)) - η * c := by
    have e := reference_payoffs hAB hs hxs hys huv (x t) (y t)
    rw [bilinPayoff_eq_left, bilinPayoff_eq_right B] at e
    unfold D
    rw [(run t).1, (run t).2, divergence_step u (pos t).1, divergence_step v (pos t).2, ← e]
    ring
  have mp : Monotone (D p q) := by
    refine monotone_nat_of_le_succ fun t => sub_nonneg.mp ?_
    rw [inc p q hpq, ← inc xs ys hs]
    exact sub_nonneg.mpr (mono (Nat.le_succ t))
  have lim : Tendsto (D p q) atTop (𝓝 0) := by
    simpa only [zero_add] using
      (divergence_limit p h.fst_nhds).add (divergence_limit q h.snd_nhds)
  have le : D p q 0 ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds lim
    (fun t => mp (Nat.zero_le t))
  obtain ⟨hp, ep⟩ := divergence_eq p _ hx
  obtain ⟨hq, eq⟩ := divergence_eq q _ hy
  unfold D at le
  exact hne (ep (by linarith) ▸ eq (by linarith) ▸ hpq)

-- Project the closed set of bad profiles along the compact product of simplices.
private theorem near_approx {ε : ℝ}
    {U : Set (StdSimplex ℝ (Fin m) × StdSimplex ℝ (Fin n))} (ho : IsOpen U)
    (hu : ∀ p q, IsAdditiveApproxBimatrixNash ε A B p q → (p, q) ∈ U) :
    ∀ᶠ δ in 𝓝 ε, ∀ p q, IsAdditiveApproxBimatrixNash δ A B p q → (p, q) ∈ U := by
  let S := StdSimplex ℝ (Fin m) × StdSimplex ℝ (Fin n)
  have pay (C : Fin m → Fin n → ℝ) (p : ℝ × S → StdSimplex ℝ (Fin m))
      (q : ℝ × S → StdSimplex ℝ (Fin n)) (hp : Continuous p) (hq : Continuous q) :
      Continuous fun z => bilinPayoff C (p z) (q z) := by
    have h₁ (i : Fin m) : Continuous fun z => (p z).weights i :=
      (continuous_apply i).comp
        ((StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous.comp hp)
    have h₂ (j : Fin n) : Continuous fun z => (q z).weights j :=
      (continuous_apply j).comp
        ((StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous.comp hq)
    unfold bilinPayoff
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((h₁ i).mul continuous_const).mul (h₂ j)
  let bad := {z : ℝ × S | IsAdditiveApproxBimatrixNash z.1 A B z.2.1 z.2.2 ∧ z.2 ∉ U}
  have closed : IsClosed bad := by
    refine IsClosed.and ?_ (ho.isClosed_compl.preimage continuous_snd)
    refine IsClosed.and (isClosed_le continuous_const continuous_fst) (IsClosed.and ?_ ?_)
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le
        (pay A _ _ continuous_const (continuous_snd.snd))
        ((pay A _ _ continuous_snd.fst continuous_snd.snd).add continuous_fst)
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le
        (pay B _ _ continuous_snd.fst continuous_const)
        ((pay B _ _ continuous_snd.fst continuous_snd.snd).add continuous_fst)
  have ok : ε ∉ Prod.fst '' bad := by
    rintro ⟨⟨δ, p, q⟩, ⟨he, hn⟩, rfl⟩
    exact hn (hu p q he)
  filter_upwards [(isClosedMap_fst_of_compactSpace bad closed).isOpen_compl.mem_nhds ok]
    with δ h p q hδ
  exact by_contra fun hn => h ⟨(δ, p, q), ⟨hδ, hn⟩, rfl⟩

/-- `matrixGame_minimax` expressed with the two finite sums in `bilinPayoff`. -/
private theorem value_eq (A : Fin m → Fin n → ℝ) (hm : 0 < m) (hn : 0 < n) :
    (⨆ p : StdSimplex ℝ (Fin m), ⨅ q : StdSimplex ℝ (Fin n), bilinPayoff A p q) =
      ⨅ q : StdSimplex ℝ (Fin n), ⨆ p : StdSimplex ℝ (Fin m), bilinPayoff A p q := by
  simpa only [bilinPayoff_eq_left, Matrix.mulVec, Matrix.of_apply, dotProduct] using
    matrixGame_minimax hm hn (Matrix.of A)

private theorem shrinking_error (R d : ℝ) :
    Tendsto (fun T : ℕ => R / ((1 / Real.sqrt T) * T) + (1 / Real.sqrt T) * d ^ 2 / 4)
      atTop (𝓝 0) := by
  have inf := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun T : ℕ => R / Real.sqrt T + (1 / Real.sqrt T) * d ^ 2 / 4)
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := R)).div_atTop inf).add
      ((((tendsto_const_nhds (x := (1 : ℝ))).div_atTop inf).mul_const (d ^ 2)).div_const 4)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have e : 1 / Real.sqrt T * (T : ℝ) = Real.sqrt T := by
    rw [one_div, ← Real.sq_sqrt (Nat.cast_nonneg T), Real.sqrt_sq (Real.sqrt_nonneg _),
      sq, inv_mul_cancel_left₀ (by positivity)]
  simp only [e]

-- The normalized game has the same best responses. Use the constant-sum identity
-- for the second player and distribute the positive scale through both sums.
private theorem normalize_nash (hAB : ∀ i j, A i j + B i j = c)
    {a b : ℝ} (hab : a < b) (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) :
    IsBimatrixNash (fun i j => (A i j - a) / (b - a))
      (fun i j => 1 - (A i j - a) / (b - a)) p q ↔ IsBimatrixNash A B p q := by
  let C := fun i j => (A i j - a) / (b - a)
  have pay (u : StdSimplex ℝ (Fin m)) (v : StdSimplex ℝ (Fin n)) :
      bilinPayoff C u v = (bilinPayoff A u v - a) / (b - a) := by
    rw [sub_eq_add_neg, ← bilinPayoff_add_const]
    simp only [C, bilinPayoff, sub_eq_add_neg, ← mul_div_assoc, div_mul_eq_mul_div,
      ← sum_div]
  have sum : ∀ i j, C i j + (1 - C i j) = 1 := fun _ _ => by ring
  change IsBimatrixNash C (fun i j => 1 - C i j) p q ↔ _
  simp only [IsBimatrixNash, bilinPayoff_eq_sub_of_add_eq hAB,
    bilinPayoff_eq_sub_of_add_eq sum, pay, sub_le_sub_iff_left,
    div_le_div_iff_of_pos_right (sub_pos.mpr hab), sub_le_sub_iff_right]

open Cslib.MachineLearning.Hedge (algLoss expertLoss)
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost)
open MathlibExt.Probability.LearningTheory.NoRegretEquilibrium (avgStrategy)

/-- **Last iterates and time averages of multiplicative weights.**

In a finite two-player constant-sum matrix game with a fully mixed Nash equilibrium,
start both players at interior strategies and play Hedge with the same fixed rate
`η > 0`. The sum of the KL divergences from the given equilibrium to the two
strategies never decreases. Unless the start is Nash, the minimum coordinate tends
to zero and the last iterate cannot tend to any Nash equilibrium, even on a face.

For row payoffs in `[a, b]` with `a < b`, put `d = b - a`. Each player's normalized
loss through `T` rounds exceeds that of any pure action by at most
`log (1 / w) / (η * d) + η * d * T / 8`, where `w` is that action's initial weight.
For `T > 0`, let `u` and `v` be the minimum initial weights of the two players.
The averages form an additive approximate equilibrium with tolerance
`(log (1/u) + log (1/v)) / (η * T) + η * d² / 4`. Their row payoff differs from
the minimax value by at most this tolerance. They approach the set of additive
`η * d² / 4` equilibria. With the same interior start and a fresh constant rate
`1 / √T` for each positive horizon, the averages approach the exact Nash set.
Approach means eventual membership in every open neighborhood of the indicated set.

Independently, in any finite constant-sum game with nonempty action sets and a
unique Nash equilibrium, normalize the row payoffs from `[a, b]` to `[0, 1]` for
any `a < b` enclosing them. Start optimistic Hedge uniformly with zero previous
loss. For each sufficiently small positive initial rate in these units there
exist a switch time and a positive second rate for which every such run
converges in its last iterate to the equilibrium, which may lie on the boundary.

The fixed-rate bounds use `multiplicativeWeights_diverge_zeroSum` and
`matrixGame_minimax`. The optimistic conclusion uses
`optimisticHedge_tendsto_of_unique` after a positive affine payoff transformation.
The exclusion of all Nash limits and the neighborhood statements are derived here.

References for comparison

* J. P. Bailey and G. Piliouras, *Multiplicative Weights Update in Zero-Sum Games*,
  EC 2018, Theorems 3.1 and 3.3 (not read; unverified)
* C. Daskalakis and I. Panageas, *Last-Iterate Convergence: Zero-Sum Games and
  Constrained Min-Max Optimization*, ITCS 2019, arXiv:1807.04252, Theorem 2.7 (not read; unverified)
-/
public theorem hedge_last_iterate_excludes_all_nash :
    (∀ {m n : ℕ} (A B : Fin m → Fin n → ℝ) (c : ℝ), (∀ i j, A i j + B i j = c) →
      ∀ (xs : StdSimplex ℝ (Fin m)) (ys : StdSimplex ℝ (Fin n)),
      IsBimatrixNash A B xs ys → (∀ i, 0 < xs.weights i) → (∀ j, 0 < ys.weights j) →
      (∀ (η : ℝ), 0 < η → ∀ (x : ℕ → StdSimplex ℝ (Fin m)) (y : ℕ → StdSimplex ℝ (Fin n)),
        (∀ i, 0 < (x 0).weights i) → (∀ j, 0 < (y 0).weights j) → IsHedgeTrajectory A B η x y →
        Monotone (fun t => ∑ i, xs.weights i * Real.log (xs.weights i / (x t).weights i) +
          ∑ j, ys.weights j * Real.log (ys.weights j / (y t).weights j)) ∧
        (¬ IsBimatrixNash A B (x 0) (y 0) →
          Tendsto (fun t => min (⨅ i, (x t).weights i) (⨅ j, (y t).weights j)) atTop (𝓝 0) ∧
          ∀ p q, IsBimatrixNash A B p q →
            ¬ Tendsto (fun t => ((fun i => (x t).weights i), fun j => (y t).weights j)) atTop
              (𝓝 ((fun i => p.weights i), fun j => q.weights j))) ∧
        ∀ a b : ℝ, a < b → (∀ i j, a ≤ A i j ∧ A i j ≤ b) →
          let γ := η * (b - a)
          (∀ T : ℕ,
            let r := List.ofFn fun t : Fin T => fun i =>
              (b - ∑ j, A i j * (y t).weights j) / (b - a)
            let s := List.ofFn fun t : Fin T => fun j =>
              ((∑ i, (x t).weights i * A i j) - a) / (b - a)
            (∀ i, algLoss γ r (x 0).weights ≤ expertLoss i r +
              Real.log (1 / (x 0).weights i) / γ + γ * T / 8) ∧
            ∀ j, algLoss γ s (y 0).weights ≤ expertLoss j s +
              Real.log (1 / (y 0).weights j) / γ + γ * T / 8) ∧
          (∀ (T : ℕ) (hT : 0 < T),
            let ε := (Real.log (1 / ⨅ i, (x 0).weights i) +
              Real.log (1 / ⨅ j, (y 0).weights j)) / (η * T) + η * (b - a) ^ 2 / 4
            IsAdditiveApproxBimatrixNash ε A B (avgStrategy hT (fun t => x t))
              (avgStrategy hT (fun t => y t)) ∧
            |bilinPayoff A (avgStrategy hT (fun t => x t)) (avgStrategy hT (fun t => y t)) -
              ⨅ q : StdSimplex ℝ (Fin n), ⨆ p : StdSimplex ℝ (Fin m), bilinPayoff A p q| ≤ ε) ∧
          ∀ U : Set (StdSimplex ℝ (Fin m) × StdSimplex ℝ (Fin n)), IsOpen U →
            (∀ p q, IsAdditiveApproxBimatrixNash (η * (b - a) ^ 2 / 4) A B p q → (p, q) ∈ U) →
            ∀ᶠ T : ℕ in atTop, ∀ hT : 0 < T,
              (avgStrategy hT (fun t => x t), avgStrategy hT (fun t => y t)) ∈ U) ∧
      ∀ (x₀ : StdSimplex ℝ (Fin m)) (y₀ : StdSimplex ℝ (Fin n)),
        (∀ i, 0 < x₀.weights i) → (∀ j, 0 < y₀.weights j) →
        ∀ U : Set (StdSimplex ℝ (Fin m) × StdSimplex ℝ (Fin n)), IsOpen U →
          (∀ p q, IsBimatrixNash A B p q → (p, q) ∈ U) →
          ∀ᶠ T : ℕ in atTop, ∀ (hT : 0 < T) (x : ℕ → StdSimplex ℝ (Fin m))
            (y : ℕ → StdSimplex ℝ (Fin n)), x 0 = x₀ → y 0 = y₀ →
            IsHedgeTrajectory A B (1 / Real.sqrt T) x y →
            (avgStrategy hT (fun t => x t), avgStrategy hT (fun t => y t)) ∈ U) ∧
    (∀ (n : Fin 2 → ℕ) [∀ i, NeZero (n i)] (A B : Fin (n 0) → Fin (n 1) → ℝ) (c : ℝ),
      (∀ i j, A i j + B i j = c) → ∀ (a b : ℝ), a < b → (∀ i j, a ≤ A i j ∧ A i j ≤ b) →
      ∀ (p : StdSimplex ℝ (Fin (n 0))) (q : StdSimplex ℝ (Fin (n 1))),
        (∀ x y, IsBimatrixNash A B x y ↔ x = p ∧ y = q) →
        ∃ (cost : Fin 2 → (∀ i, Fin (n i)) → ℝ) (hc : ∀ i s, 0 ≤ cost i s ∧ cost i s ≤ 1),
          (∀ s, cost 0 s = 1 - (A (s 0) (s 1) - a) / (b - a)) ∧
          (∀ s, cost 1 s = (A (s 0) (s 1) - a) / (b - a)) ∧
          ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (η : ℝ) (hη : 0 < η), η < η₀ →
            ∃ (T : ℕ) (η' : ℝ), 0 < η' ∧
              ∀ (z ℓ : ℕ → ∀ i, Fin (n i) → ℝ),
                (∀ t, t ≤ T → z t = (optimisticHedge 2 n cost hc η hη).1.1 t ∧
                  ℓ t = (optimisticHedge 2 n cost hc η hη).1.2 t) →
                (∀ t, T ≤ t → ∀ i, ℓ (t + 1) i = pureCost cost (z t) i ∧
                  z (t + 1) i = expWeight (z t i) fun k =>
                    -η' * (2 * ℓ (t + 1) i k - ℓ t i k)) →
                Tendsto (fun t => (z t 0, z t 1)) atTop (𝓝 (⇑p.weights, ⇑q.weights))) := by
  constructor
  · intro m n A B c hAB xs ys hs hxs hys
    constructor
    · intro η hη x y hx hy run
      obtain ⟨hm, hb, ha, -⟩ := multiplicativeWeights_diverge_zeroSum A B c hAB xs ys hs hxs hys
        hη x y hx hy (fun t => congrFun (run t).1) (fun t => congrFun (run t).2)
      refine ⟨hm, fun hn => ⟨(hb hn).1, excludes_nash hAB hs hxs hys hx hy run hm hn⟩, ?_⟩
      intro a b hab hA
      obtain ⟨reg, avg, lim⟩ := ha a b hab hA
      refine ⟨fun T => ⟨(reg T).2.1, (reg T).2.2.2⟩, ?_, ?_⟩
      · intro T hT
        rw [← value_eq A xs.nonempty.some.pos ys.nonempty.some.pos]
        exact avg T hT
      · intro U ho hu
        filter_upwards [lim.eventually (near_approx ho hu)] with T ht hT
        exact ht _ _ (avg T hT).1
    · intro x₀ y₀ hx hy U ho hu
      let S := Set.range (fun k : Fin m × Fin n => A k.1 k.2)
      have fin : S.Finite := Set.finite_range _
      obtain ⟨a, ha⟩ := fin.bddBelow
      obtain ⟨b, hb⟩ := fin.bddAbove
      have hA (i j) : a ≤ A i j ∧ A i j ≤ b + 1 :=
        ⟨ha ⟨(i, j), rfl⟩, (hb ⟨(i, j), rfl⟩).trans (by linarith)⟩
      have hab : a < b + 1 := by
        have mem : A xs.nonempty.some ys.nonempty.some ∈ S := ⟨(_, _), rfl⟩
        linarith [ha mem, hb mem]
      have hU := near_approx (A := A) (B := B) (ε := 0) ho
        (fun p q h => hu p q ((isAdditiveApproxBimatrixNash_zero_iff_isBimatrixNash _ _ _ _).mp h))
      let R := Real.log (1 / ⨅ i, x₀.weights i) + Real.log (1 / ⨅ j, y₀.weights j)
      filter_upwards [(shrinking_error R (b + 1 - a)).eventually hU] with T ht hT x y ex ey run
      subst x₀ y₀
      have g := multiplicativeWeights_diverge_zeroSum A B c hAB xs ys hs hxs hys
        (η := 1 / Real.sqrt T) (by positivity) x y hx hy
        (fun t => congrFun (run t).1) (fun t => congrFun (run t).2)
      exact ht _ _ ((g.2.2.1 a (b + 1) hab hA).2.1 T hT).1
  · intro n inst A B c hAB a b hab hA p q hu
    let C := fun i j => (A i j - a) / (b - a)
    let cost := fun (i : Fin 2) (s : ∀ i, Fin (n i)) =>
      if i = 0 then 1 - C (s 0) (s 1) else C (s 0) (s 1)
    have hc (i s) : 0 ≤ cost i s ∧ cost i s ≤ 1 := by
      have h := hA (s 0) (s 1)
      have hp : 0 ≤ C (s 0) (s 1) :=
        div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr hab.le)
      have hl : C (s 0) (s 1) ≤ 1 :=
        (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right h.2 _)
      unfold cost
      split <;> constructor <;> linarith
    refine ⟨cost, hc, fun _ => rfl, fun _ => rfl, ?_⟩
    exact WantedExt.GameTheory.OptimisticHedgeLastIterate.optimisticHedge_tendsto_of_unique
      n C cost hc (fun _ => rfl) (fun _ => rfl) p q
        (fun x y => (normalize_nash hAB hab x y).trans (hu x y))

end Cslib.GameTheory.MultiplicativeWeightsZeroSum
