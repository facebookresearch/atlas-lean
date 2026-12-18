/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Logic.Relation
public import Domains.Biology.Biophysics.StochasticAbsoluteConcentrationRobustness

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Extinction of stochastic absolute-concentration-robust networks

`WantedExt.Biology.Biophysics.AbsoluteConcentrationRobustnessExtinctionWanted.DifferOnlyIn`
describes two complexes differing by a positive amount in one species.
`finite_weight_sublevel`, in the same namespace,
bounds populations with a bounded positive weighted sum.

## Main results

`exists_reachable_forall_isTurnedOff`, in the same namespace,
proves combinatorial extinction for conservative networks with deficiency one, a positive
mass-action equilibrium for positive rate constants, and two non-terminal complexes
differing positively in one species. Conservation bounds the reachable populations; a maximal state
under reachability generates a closed recurrent class, where the provider theorem applies.

Sources: D. F. Anderson, G. A. Enciso, M. D. Johnston, "Stochastic analysis of biochemical
reaction networks with absolute concentration robustness", J. R. Soc. Interface 11 (2014)
20130943, Section 3.1, the extinction corollary to Theorem 3.2 (Theorem 2 in arXiv:1310.3761v2).
https://doi.org/10.1098/rsif.2013.0943, https://doi.org/10.48550/arXiv.1310.3761.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.AbsoluteConcentrationRobustnessExtinctionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.StochasticAbsoluteConcentrationRobustnessWanted

/-- Two complexes differ only in species `i`: `y₁` exceeds `y₂` by a positive amount `k` at `i`
and agrees with `y₂` at every other species, that is `y₁ - y₂ = k eᵢ` with `k > 0`. -/
def DifferOnlyIn {S : Type*} (y₁ y₂ : S → ℕ) (i : S) : Prop :=
  ∃ k : ℕ, 0 < k ∧ y₁ i = y₂ i + k ∧ ∀ s, s ≠ i → y₁ s = y₂ s

private theorem finite_weight_sublevel {S : Type*} [Fintype S]
    (w : S → ℝ) (hw : ∀ s, 0 < w s) (b : ℝ) :
    {x : S → ℕ | ∑ s, w s * (x s : ℝ) ≤ b}.Finite := by
  classical
  choose bound hbound using fun s => exists_nat_gt (b / w s)
  apply (Set.Finite.pi' fun s => Set.finite_Iic (bound s)).subset
  intro x hx s
  have hterm : w s * (x s : ℝ) ≤ b :=
    (Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (Nat.cast_nonneg _))
      (Finset.mem_univ s)).trans hx
  have hle : (x s : ℝ) ≤ b / w s :=
    (le_div_iff₀ (hw s)).mpr (by simpa [mul_comm] using hterm)
  exact (Nat.cast_le (α := ℝ)).mp (hle.trans (hbound s).le)

/-- **Extinction of ACR networks** (Anderson–Enciso–Johnston 2014, extinction corollary to
Theorem 3.2). Let `N` have finitely many species and reactions, be conservative, have deficiency
one, and have a positive equilibrium of the deterministic mass-action system for some positive
rate constants `k`. Suppose two non-terminal complexes `y₁` and `y₂` differ only in species
`i`, with `y₁ - y₂ = k eᵢ` for some `k > 0`. Then, for the stochastic model with
stoichiometrically admissible kinetics, from every state `x` the chain reaches a state `x'`
from which every reachable state has every non-terminal complex turned off.

Source: D. F. Anderson, G. A. Enciso, M. D. Johnston, J. R. Soc. Interface 11 (2014) 20130943,
Section 3.1, extinction corollary to Theorem 3.2 (Theorem 2 in arXiv:1310.3761v2). -/
public theorem exists_reachable_forall_isTurnedOff {S ρ : Type*} (N : ReactionNetwork S ρ)
    [Fintype S] [Fintype ρ] (hcons : IsConservative N)
    (hδ : N.deficiency = 1)
    (heq : ∃ k : ρ → ℝ, (∀ r, 0 < k r) ∧ ∃ c : S → ℝ, (∀ s, 0 < c s) ∧ N.massActionField k c = 0)
    {y₁ y₂ : S → ℕ} (hy₁ : IsNonTerminal N y₁) (hy₂ : IsNonTerminal N y₂)
    {i : S} (hdiff : DifferOnlyIn y₁ y₂ i) (x : S → ℕ) :
    ∃ x' : S → ℕ, Relation.ReflTransGen (Step N) x x' ∧
      ∀ x'' : S → ℕ, Relation.ReflTransGen (Step N) x' x'' →
        ∀ y : S → ℕ, IsNonTerminal N y → IsTurnedOff y x''
    := by
  classical
  obtain ⟨k, hk, hi, hs⟩ := hdiff
  have hne : y₁ ≠ y₂ := by
    intro h
    have he := congrFun h i
    rw [he] at hi
    exact (Nat.ne_of_gt hk) (Nat.add_left_cancel (hi.symm.trans (Nat.add_zero _).symm))
  have hdom : y₂ ≤ y₁ := by
    intro s
    by_cases h : s = i
    · subst s
      rw [hi]
      exact Nat.le_add_right _ _
    · exact (hs s h).ge
  obtain ⟨w, hw, hwr⟩ := hcons
  have hinvariant {z : S → ℕ} (hz : Relation.ReflTransGen (Step N) x z) :
      (∑ s, w s * (z s : ℝ)) = ∑ s, w s * (x s : ℝ) := by
    induction hz with
    | refl => rfl
    | @tail u _ _ hedge ih =>
      obtain ⟨r, hr, rfl⟩ := hedge
      have hzero := hwr r
      simp only [mul_sub, Finset.sum_sub_distrib] at hzero
      calc
        (∑ s, w s * ((u - N.src r + N.prod r) s : ℝ)) =
            (∑ s, w s * (u s : ℝ)) - (∑ s, w s * (N.src r s : ℝ)) +
              ∑ s, w s * (N.prod r s : ℝ) := by
          simp only [Pi.add_apply, Pi.sub_apply, Nat.cast_add, Nat.cast_sub (hr _),
            mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = ∑ s, w s * (x s : ℝ) := by
          rw [sub_add_eq_add_sub, sub_eq_zero.mp hzero, add_sub_cancel_right, ih]
  have hf : {z | Relation.ReflTransGen (Step N) x z}.Finite :=
    (finite_weight_sublevel w hw (∑ s, w s * (x s : ℝ))).subset
      fun z hz => (hinvariant hz).le
  let : LE (S → ℕ) := ⟨Relation.ReflTransGen (Step N)⟩
  let : IsTrans (S → ℕ) (· ≤ ·) := ⟨fun _ _ _ => Relation.ReflTransGen.trans⟩
  obtain ⟨x', hx', hmax⟩ := hf.exists_maximal ⟨x, Relation.ReflTransGen.refl⟩
  refine ⟨x', hx', ?_⟩
  intro x'' hx'' y hy
  have hrec : IsRecurrent N x'' := by
    intro z hz
    exact Relation.ReflTransGen.trans
      (hmax (hx'.trans (hx''.trans hz)) (hx''.trans hz)) hx''
  exact isTurnedOff_of_isRecurrent N ⟨w, hw, hwr⟩ hδ heq hy₁ hy₂ hne hdom hrec hy

end WantedExt.Biology.Biophysics.AbsoluteConcentrationRobustnessExtinctionWanted
