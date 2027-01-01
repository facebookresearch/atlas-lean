/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The heterogeneous mean-field SIS model

`M` agents have susceptibilities `θ_m ∈ [0, 1]`. Each agent is susceptible or infected. An infected
agent recovers at rate `1` and contacts a uniformly chosen agent at rate `1`; a contacted
susceptible agent `m` becomes infected with probability `θ_m`, and a susceptible agent is also
infected from an external source at rate `α > 0`. The fraction of infected agents is
`X(t) = #{infected} / M` for `M ≥ 1`, with the value `0` by convention at `M = 0`. The definitions
below take arbitrary real `α` and `θ`. Their readings as rates, probabilities, stationary laws and
occupancies are meant for `α > 0` and `θ_m ∈ [0, 1]`; for other values they are only matrix entries
and equations. For example, at `α = -2`, `M = 1` and `θ = 0` the generator has a negative
off-diagonal entry, and `α / (1 + α) = 2` is not an occupancy.

Use independent Poisson clocks for each agent's recovery, contacts and external infections, with
fresh independent uniform targets and independent transmission coins, conditional on the fixed
susceptibilities.

Writing `k` for the number of infected agents, a susceptible agent `m` is therefore infected at
rate `α + θ_m k / M` (each of the `k` infected agents contacts `m` at rate `1 / M`, and infects it
with probability `θ_m`); an infected agent recovers at rate `1`. This is the continuous-time
Markov chain on the `2 ^ M` configurations `Config M = Fin M → Bool` with the generator
`generator α θ`.

## Main definitions

* `Config M`, `infectedFraction`: configurations (`true` is infected) and the infected fraction;
* `flipRate α θ s m`, `generator α θ`: the rate at which agent `m` changes state in `s`, and the
  generator (rate matrix) of the `M`-agent chain, whose stationary distributions are the
  probability vectors `π` (`0 ≤ π`, `∑ π = 1`) with `π ᵥ* generator α θ = 0`;
* `quenchedField α θ w`, `IsQuenchedEquilibrium α θ x`: the quenched mean-field system
  `ẇ_m = (1 - w_m)(α + θ_m z) - w_m`, `z = (1/M) ∑ w_m`, and the fixed-point equation
  `x = (1/M) ∑ (α + θ_m x) / (1 + α + θ_m x)` for its occupancy `x = z`;
* `IsAnnealedEquilibrium α x`: the fixed-point equation
  `x = ∫₀¹ (α + θ x) / (1 + α + θ x) dθ` of the annealed model `∂ₜ w(t, θ) = (1 - w)(α + θ z) - w`,
  `z = ∫₀¹ w(t, θ) dθ`.

## Main results

* `isRateMatrix_generator`: for `α ≥ 0` and `θ ≥ 0`, `generator α θ` is a rate matrix;
* `forall_quenchedField_eq_zero_iff`: the equilibria of the quenched system are the vectors
  `w_m = (α + θ_m x) / (1 + α + θ_m x)` for an equilibrium occupancy `x`.

## References

* L. Ying, *Poster: Steady-state approximation error of heterogeneous mean-field models*,
  Proceedings of the Twenty-seventh International Symposium on Theory, Algorithmic Foundations,
  and Protocol Design for Mobile Networks and Mobile Computing, ACM, 2026, 629–630,
  doi:10.1145/3842721.3850104; arXiv preprint arXiv:2606.09022v2: Theorem 1 and Section 4.
-/

@[expose] public section

open Finset Matrix

namespace Domains.Biology.Epidemiology.HeterogeneousMeanFieldSIS

/-- **Configurations of `M` agents:** `true` marks an infected agent. -/
abbrev Config (M : ℕ) := Fin M → Bool

variable {M : ℕ}

/-- The number of infected agents of a configuration. -/
def infectedCount (s : Config M) : ℕ := (univ.filter fun m => s m = true).card

/-- **The fraction of infected agents** `X = #{infected} / M` of a configuration. -/
noncomputable def infectedFraction (s : Config M) : ℝ := (infectedCount s : ℝ) / M

theorem infectedFraction_nonneg (s : Config M) : 0 ≤ infectedFraction s := by
  unfold infectedFraction
  positivity

/-- **The rate at which agent `m` changes state** in the configuration `s`, for `α > 0`,
`θ_m ∈ [0, 1]` and the independent clocks, targets and coins of the module docstring: an infected
agent recovers at rate `1`; a susceptible agent is infected at rate `α` from the external source
plus `θ_m X(s)` from contacts, since each of the `k = M X(s)` infected agents contacts `m` at rate
`1 / M` (it chooses a contact uniformly among all `M` agents, and a self-contact has no effect)
and infects it with probability `θ_m`. For arbitrary real `α` and `θ` it is only the number `1` or
`α + θ_m X(s)` that enters `generator`.

Source: L. Ying, "Poster: Steady-state approximation error of heterogeneous mean-field models",
ACM, 2026, 629–630 (doi:10.1145/3842721.3850104); arXiv preprint arXiv:2606.09022v2, Section 4. -/
noncomputable def flipRate (α : ℝ) (θ : Fin M → ℝ) (s : Config M) (m : Fin M) : ℝ :=
  if s m = true then 1 else α + θ m * infectedFraction s

/-- **The generator of the `M`-agent chain** on `Config M`, for `α > 0` and `θ_m ∈ [0, 1]`: the
rate of the transition from `s` to the configuration with the state of agent `m` flipped is
`flipRate α θ s m`, and the diagonal entry is minus the total rate out of `s`. For arbitrary real
`α` and `θ` it is the matrix with these entries, whose off-diagonal entries can be negative. -/
noncomputable def generator (α : ℝ) (θ : Fin M → ℝ) : Matrix (Config M) (Config M) ℝ :=
  Matrix.of fun s s' =>
    (∑ m, if s' = Function.update s m (!s m) then flipRate α θ s m else 0) -
      if s = s' then ∑ m, flipRate α θ s m else 0

theorem flipRate_nonneg {α : ℝ} (hα : 0 ≤ α) {θ : Fin M → ℝ} (hθ : ∀ m, 0 ≤ θ m)
    (s : Config M) (m : Fin M) : 0 ≤ flipRate α θ s m := by
  unfold flipRate
  split_ifs
  · exact zero_le_one
  · exact add_nonneg hα (mul_nonneg (hθ m) (infectedFraction_nonneg s))

/-- **The generator is a rate matrix** for `α ≥ 0` and `θ_m ≥ 0`. -/
theorem isRateMatrix_generator {α : ℝ} (hα : 0 ≤ α) {θ : Fin M → ℝ} (hθ : ∀ m, 0 ≤ θ m) :
    ProbabilityTheory.IsRateMatrix (generator α θ) where
  nonneg_of_ne := by
    intro s s' hne
    simp only [generator, Matrix.of_apply, hne, ite_false, sub_zero]
    exact Finset.sum_nonneg fun m _ => by
      split_ifs
      · exact flipRate_nonneg hα hθ s m
      · exact le_rfl
  sum_row := by
    intro s
    simp only [generator, Matrix.of_apply, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp

/-- **The quenched mean-field system:** `(1 - w_m)(α + θ_m z) - w_m` with `z = (1/M) ∑ w_m`, the
right-hand side of `ẇ_m` for the realised susceptibilities `θ_m ∈ [0, 1]` and `α > 0`.

Source: L. Ying, "Poster: Steady-state approximation error of heterogeneous mean-field models",
ACM, 2026, 629–630 (doi:10.1145/3842721.3850104); arXiv preprint arXiv:2606.09022v2, Section 4,
Lemma 1. -/
noncomputable def quenchedField (α : ℝ) (θ w : Fin M → ℝ) (m : Fin M) : ℝ :=
  (1 - w m) * (α + θ m * ((∑ k, w k) / M)) - w m

/-- **`x` is an equilibrium occupancy of the quenched model** (for `α > 0` and `θ_m ∈ [0, 1]`): a
fixed point `x ∈ [0, 1]` of `x ↦ (1/M) ∑ (α + θ_m x) / (1 + α + θ_m x)`.

Source: L. Ying, "Poster: Steady-state approximation error of heterogeneous mean-field models",
ACM, 2026, 629–630 (doi:10.1145/3842721.3850104); arXiv preprint arXiv:2606.09022v2, Section 4,
Lemma 1. -/
def IsQuenchedEquilibrium (α : ℝ) (θ : Fin M → ℝ) (x : ℝ) : Prop :=
  x ∈ Set.Icc (0 : ℝ) 1 ∧ x = (∑ m, (α + θ m * x) / (1 + α + θ m * x)) / M

/-- **The equilibria of the quenched system.** For `α > 0` and `θ_m ∈ [0, 1]`, a state
`w ∈ [0, 1]^M` is an equilibrium of `ẇ_m = (1 - w_m)(α + θ_m z) - w_m`, `z = (1/M) ∑ w_m`, if and
only if `w_m = (α + θ_m x) / (1 + α + θ_m x)` for an equilibrium occupancy `x` of the quenched
model.

Source: L. Ying, "Poster: Steady-state approximation error of heterogeneous mean-field models",
ACM, 2026, 629–630 (doi:10.1145/3842721.3850104); arXiv preprint arXiv:2606.09022v2, Section 4,
Lemma 1 and its proof. -/
theorem forall_quenchedField_eq_zero_iff {α : ℝ} (hα : 0 < α) {θ : Fin M → ℝ}
    (hθ : ∀ m, θ m ∈ Set.Icc (0 : ℝ) 1) {w : Fin M → ℝ} (hw : ∀ m, w m ∈ Set.Icc (0 : ℝ) 1) :
    (∀ m, quenchedField α θ w m = 0) ↔
      ∃ x, IsQuenchedEquilibrium α θ x ∧ ∀ m, w m = (α + θ m * x) / (1 + α + θ m * x) := by
  have hpos : ∀ (x : ℝ), 0 ≤ x → ∀ m, 0 < 1 + α + θ m * x := fun x hx m => by
    have := mul_nonneg (hθ m).1 hx
    linarith
  constructor
  · intro h
    set x := (∑ k, w k) / M with hxdef
    have hx0 : 0 ≤ x := div_nonneg (Finset.sum_nonneg fun k _ => (hw k).1) (Nat.cast_nonneg M)
    have hwm : ∀ m, w m = (α + θ m * x) / (1 + α + θ m * x) := fun m => by
      have h1 := h m
      unfold quenchedField at h1
      rw [← hxdef] at h1
      rw [eq_div_iff (hpos x hx0 m).ne']
      linarith
    refine ⟨x, ⟨⟨hx0, ?_⟩, ?_⟩, hwm⟩
    · rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM
        simp [hxdef]
      · rw [hxdef, div_le_one (by exact_mod_cast hM)]
        calc ∑ k, w k ≤ ∑ _k : Fin M, (1 : ℝ) := Finset.sum_le_sum fun k _ => (hw k).2
          _ = M := by simp
    · rw [hxdef]
      congr 1
      exact Finset.sum_congr rfl fun m _ => hwm m
  · rintro ⟨x, ⟨⟨hx0, -⟩, hx⟩, hwm⟩ m
    have hmean : (∑ k, w k) / M = x := by
      rw [hx]
      congr 1
      exact Finset.sum_congr rfl fun k _ => hwm k
    unfold quenchedField
    rw [hmean, hwm m]
    have := hpos x hx0 m
    field_simp
    ring

/-- **`x` is an equilibrium occupancy of the annealed model** (for `α > 0`): a fixed point
`x ∈ [0, 1]` of `x ↦ ∫₀¹ (α + θ x) / (1 + α + θ x) dθ`.

Source: L. Ying, "Poster: Steady-state approximation error of heterogeneous mean-field models",
ACM, 2026, 629–630 (doi:10.1145/3842721.3850104); arXiv preprint arXiv:2606.09022v2, Section 4,
Lemma 1. -/
def IsAnnealedEquilibrium (α x : ℝ) : Prop :=
  x ∈ Set.Icc (0 : ℝ) 1 ∧ x = ∫ θ in (0 : ℝ)..1, (α + θ * x) / (1 + α + θ * x)

end Domains.Biology.Epidemiology.HeterogeneousMeanFieldSIS
