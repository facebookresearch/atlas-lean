/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Finite-horizon constrained optimization: attainment

For discrete dynamics `x (k+1) = f (x k) (u k)` with `f` continuous, a
compact input set `Us` (in a Hausdorff input space), closed state and
terminal constraint sets `Xs`, `Xf`, and continuous stage and terminal
costs, the `N`-step cost attains its minimum on the feasible input
sequences whenever one exists (`MPC.exists_optimal`). This is the
standard finite-horizon problem: controls are finite sequences
`u : Fin N → U` in the product topology, the trajectory is
`x 0 = x₀`, `x (k+1) = f (x k) (u k)`, feasibility constrains every
input to `Us`, every state `x k` with `k < N` (including `x₀`) to
`Xs`, and the terminal state `x N` to `Xf`; the cost is
`∑ k : Fin N, ℓ (x k) (u k) + V (x N)`. The proof is the extreme value
theorem: each trajectory point depends continuously on `u`, so the
feasible set is a closed, hence compact, subset of the compact
product `Us ^ (Fin N)` and the cost is continuous on it. At `N = 0`
feasibility is exactly `x₀ ∈ Xf` (the empty control sequence exists
even when `Us` is empty) and the cost is `V x₀`.
The shifted-and-appended input sequence gives recursive feasibility:
feasibility at a state implies feasibility at its successor when the
terminal set is contained in the state constraint set and the terminal
feedback keeps terminal states admissible and inside the terminal set.

Provenance: the finite-horizon model-predictive-control attainment
fact.
-/

open Set

@[expose] public section

namespace ControlTheory

namespace MPC

/-- State trajectory of the discrete dynamics `x (k+1) = f (x k) (u k)`
from initial state `x₀` under the finite input sequence
`u : Fin N → U`, evaluated at time `k ≤ N`. -/
def traj {X U : Type*} (f : X → U → X) (x₀ : X) {N : ℕ} (u : Fin N → U) :
    (k : ℕ) → k ≤ N → X
  | 0, _ => x₀
  | k + 1, h => f (traj f x₀ u k (Nat.le_of_succ_le h)) (u ⟨k, h⟩)

/-- Feasibility over horizon `N` in the standard finite-horizon form:
every input `u k` lies in `Us`, every state `x k` for `k < N` lies in
the state constraint set `Xs`, and the terminal state `x N` lies in
`Xf`. -/
def Feasible {X U : Type*} (f : X → U → X) (x₀ : X) (Us : Set U)
    (Xs Xf : Set X) (N : ℕ) (u : Fin N → U) : Prop :=
  (∀ k, u k ∈ Us) ∧
    (∀ k (hk : k < N), traj f x₀ u k (Nat.le_of_lt hk) ∈ Xs) ∧
    traj f x₀ u N le_rfl ∈ Xf

/-- Finite-horizon cost: sum of stage costs `ℓ (x k) (u k)` over
`k : Fin N` plus terminal cost `V (x N)`. -/
def Cost {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (V : X → ℝ)
    (x₀ : X) (N : ℕ) (u : Fin N → U) : ℝ :=
  (∑ k : Fin N, ℓ (traj f x₀ u k (Nat.le_of_lt k.2)) (u k)) +
    V (traj f x₀ u N le_rfl)

private theorem traj_continuous {X U : Type*} [TopologicalSpace X]
    [TopologicalSpace U]
    {f : X → U → X} (hf : Continuous fun p : X × U => f p.1 p.2)
    (x₀ : X) {N : ℕ} :
    ∀ (k : ℕ) (h : k ≤ N),
    Continuous fun u : Fin N → U => traj f x₀ u k h := by
  intro k
  induction k with
  | zero =>
    intro h
    simpa [traj] using continuous_const
  | succ k ih =>
    intro h
    have hcont : Continuous ((fun p : X × U => f p.1 p.2) ∘
      (fun u : Fin N → U => (traj f x₀ u k (Nat.le_of_succ_le h), u (⟨k, h⟩ : Fin N)))) :=
      hf.comp ((ih (Nat.le_of_succ_le h)).prodMk (continuous_apply (⟨k, h⟩ : Fin N)))
    have heq : ((fun p : X × U => f p.1 p.2) ∘
        (fun u : Fin N → U => (traj f x₀ u k (Nat.le_of_succ_le h), u (⟨k, h⟩ : Fin N)))) =
        (fun u : Fin N → U => traj f x₀ u (k + 1) h) := by
      funext u
      simp [traj]
    rw [heq] at hcont
    exact hcont

private theorem cost_continuous {X U : Type*} [TopologicalSpace X]
    [TopologicalSpace U]
    {f : X → U → X} (hf : Continuous fun p : X × U => f p.1 p.2)
    {ℓ : X → U → ℝ} (hℓ : Continuous fun p : X × U => ℓ p.1 p.2)
    {V : X → ℝ} (hV : Continuous V) (x₀ : X) (N : ℕ) :
    Continuous fun u : Fin N → U => Cost f ℓ V x₀ N u := by
  unfold Cost
  apply Continuous.add
  · apply continuous_finsetSum _ (fun k _ => ?_)
    exact hℓ.comp ((traj_continuous hf x₀ k.val (Nat.le_of_lt k.2)).prodMk (continuous_apply k))
  · exact hV.comp (traj_continuous hf x₀ N le_rfl)

/-- Finite-horizon constrained optimizer attainment: with continuous
dynamics `f`,
compact input set `Us` (in a Hausdorff input space), closed state and
terminal constraint sets, continuous stage and terminal costs, and at
least one feasible finite input sequence, the `N`-step problem attains
its minimum. The feasible set is a closed, hence compact, subset of
the compact product `Us ^ (Fin N)`, and the cost is continuous on it;
this is the extreme value theorem. -/
theorem exists_optimal {X U : Type*} [TopologicalSpace X]
    [TopologicalSpace U] [T2Space U]
    {f : X → U → X} (hf : Continuous fun p : X × U => f p.1 p.2)
    {Us : Set U} (hU : IsCompact Us)
    {Xs Xf : Set X} (hXs : IsClosed Xs) (hXf : IsClosed Xf)
    {ℓ : X → U → ℝ} (hℓ : Continuous fun p : X × U => ℓ p.1 p.2)
    {V : X → ℝ} (hV : Continuous V) (x₀ : X) (N : ℕ)
    (hfeas : ∃ u, Feasible f x₀ Us Xs Xf N u) :
    ∃ u, Feasible f x₀ Us Xs Xf N u ∧
      ∀ v, Feasible f x₀ Us Xs Xf N v →
        Cost f ℓ V x₀ N u ≤ Cost f ℓ V x₀ N v := by
  have hInputs : IsCompact {u : Fin N → U | ∀ k, u k ∈ Us} :=
    isCompact_pi_infinite fun _ => hU
  have hCompact : IsCompact {u : Fin N → U | Feasible f x₀ Us Xs Xf N u} := by
    refine hInputs.of_isClosed_subset ?_ fun _ hu => hu.1
    simp only [Feasible, ofPred_and]
    refine hInputs.isClosed.inter (IsClosed.inter ?_ ?_)
    · simp only [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun hk =>
        hXs.preimage (traj_continuous hf x₀ k (Nat.le_of_lt hk))
    · exact hXf.preimage (traj_continuous hf x₀ N le_rfl)
  exact hCompact.exists_isMinOn hfeas (cost_continuous hf hℓ hV x₀ N).continuousOn

/-- The shifted input sequence used for recursive feasibility: it drops
the first input, shifts the remaining ones, and appends the terminal
feedback `κ` applied to the terminal state. -/
def shiftAppend {X U : Type*} (f : X → U → X) (x₀ : X) {N : ℕ}
    (u : Fin N → U) (κ : X → U) : Fin N → U :=
  fun k => if h : k.val + 1 < N then u ⟨k.val + 1, h⟩
    else κ (traj f x₀ u N le_rfl)

private theorem traj_zero {X U : Type*} (f : X → U → X) (x₀ : X) {N : ℕ}
    (u : Fin N → U) (h : 0 ≤ N) :
    traj f x₀ u 0 h = x₀ :=
  rfl

private theorem traj_succ {X U : Type*} (f : X → U → X) (x₀ : X) {N : ℕ}
    (u : Fin N → U) (k : ℕ) (h : k + 1 ≤ N) :
    traj f x₀ u (k + 1) h =
      f (traj f x₀ u k (Nat.le_of_succ_le h)) (u ⟨k, h⟩) :=
  rfl

/-- The trajectory under the shifted sequence, started from the first
successor state, agrees with the original trajectory shifted by one. -/
theorem traj_shiftAppend {X U : Type*} (f : X → U → X) (x₀ : X) {N : ℕ}
    (hN : 1 ≤ N) (u : Fin N → U) (κ : X → U) (k : ℕ) (hk : k + 1 ≤ N) :
    traj f (f x₀ (u ⟨0, hN⟩)) (shiftAppend f x₀ u κ) k (Nat.le_of_succ_le hk) =
      traj f x₀ u (k + 1) hk := by
  have aux : ∀ (k : ℕ) (hk : k + 1 ≤ N),
      traj f (f x₀ (u ⟨0, hN⟩)) (shiftAppend f x₀ u κ) k (Nat.le_of_succ_le hk) =
        traj f x₀ u (k + 1) hk := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [traj_zero, traj_succ, traj_zero]
    | succ k ih =>
      intro hk
      rw [traj_succ, traj_succ]
      have hlt : k + 1 < N := by omega
      have hsh : ∀ (h : k < N), shiftAppend f x₀ u κ ⟨k, h⟩ = u ⟨k + 1, hk⟩ := by
        intro h
        simp only [shiftAppend]
        rw [dite_eq_left hlt]
      rw [hsh _, ih (Nat.le_of_succ_le hk)]
  exact aux k hk

/-- Recursive feasibility by shift and append: if the terminal set
`Xf` is contained in the state constraint set, and the terminal feedback
`κ` keeps terminal states admissible and inside `Xf`, then feasibility
at `x₀` over horizon `N ≥ 1` implies feasibility at the successor state
`f x₀ (u 0)` under the shifted-and-appended sequence. -/
theorem feasible_shift {X U : Type*} (f : X → U → X) (x₀ : X)
    (Us : Set U) (Xs Xf : Set X) {N : ℕ} (hN : 1 ≤ N)
    (hsub : Xf ⊆ Xs) (κ : X → U)
    (hκU : ∀ x ∈ Xf, κ x ∈ Us)
    (hκf : ∀ x ∈ Xf, f x (κ x) ∈ Xf)
    (u : Fin N → U) (hu : Feasible f x₀ Us Xs Xf N u) :
    Feasible f (f x₀ (u ⟨0, hN⟩)) Us Xs Xf N (shiftAppend f x₀ u κ) := by
  obtain ⟨hU, hX, hXf⟩ := hu
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simp only [shiftAppend]
    split
    · exact hU _
    · exact hκU _ hXf
  · intro k hk
    rw [traj_shiftAppend f x₀ hN u κ k hk]
    rcases (Nat.succ_le_of_lt hk).lt_or_eq with h | rfl
    · exact hX _ h
    · exact hsub hXf
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [traj_succ, traj_shiftAppend f x₀ hN u κ n le_rfl]
    simpa [shiftAppend] using hκf _ hXf

end MPC

end ControlTheory
