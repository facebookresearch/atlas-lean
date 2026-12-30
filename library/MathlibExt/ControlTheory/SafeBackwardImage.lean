/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic

/-!
# The safe backward image of a backup-invariant set

Take a deterministic discrete-time system $x(k+1) = F(x(k), u(k))$ and a backup control law
$u_b$. Let $C_b$ be a backup set inside a constraint set $C_A$, invariant under $u_b$. Its safe
backward image $C_S$ over a horizon $N$ is the set of states from which $N$ steps of $u_b$ stay in
$C_A$ and end in $C_b$. It contains $C_b$, lies in $C_A$ and is invariant under $u_b$. The
simulation-based simplex filter keeps every closed-loop trajectory that starts in $C_S$ inside
$C_S$ (`ControlTheory.safeBackwardImage_backupInvariant`).

## Main results

* `ControlTheory.safeBackwardImage_backupInvariant`: the inclusions $C_b \subseteq C_S \subseteq
  C_A$, the invariance of $C_S$ under the backup law, and the invariance of $C_S$ under the
  simulation-based simplex filter.

## Implementation notes

* The state reached after `i` steps of the backup law from `x` is `(fun y => F y (ub y))^[i] x`,
  an iterate of the step map of the system under the backup law.
* The filter is stated as a relation between consecutive states, so its choice of input needs no
  decidable membership in $C_S$.
* The proof does not use $N \ge 1$: for $N = 0$ the safe backward image is $C_b$ itself.

## References

* K. L. Hobbs, M. L. Mote, M. C. L. Abate, S. D. Coogan and E. M. Feron, *Run Time Assurance
  for Safety-Critical Systems: An Introduction to Safety Filtering Approaches for Complex
  Control Systems*, arXiv:2110.03506v2 (2022), section "Canonical Algorithms", the system (25),
  the safe backward image (26) and Algorithm 2, pp. 32–35, https://arxiv.org/abs/2110.03506v2.
-/

@[expose] public section

namespace ControlTheory

/-- **The safe backward image of a backup-invariant set is invariant under the backup law.** Let
$X$ be a set of states and $U$ a set of inputs, let $F : X \times U \to X$ be the step map of the
discrete-time system $x(k+1) = F(x(k), u(k))$, and let $u_b : X \to U$ be a backup control law.
Write $\phi(i; x)$ for the state reached after $i$ steps under $u_b$ from $x$: $\phi(0; x) = x$
and $\phi(i + 1; x) = F(\phi(i; x), u_b(\phi(i; x)))$. Let $C_A \subseteq X$ be a constraint set
and $C_b \subseteq C_A$ a backup set invariant under the backup law: $\phi(1; x) \in C_b$ for
every $x \in C_b$. For any horizon $N \in \mathbb{N}$ let

$$C_S = \{x \in X : \phi(i; x) \in C_A \text{ for } i = 0, \dots, N - 1, \text{ and }
\phi(N; x) \in C_b\}.$$

Then:

1. $C_b \subseteq C_S \subseteq C_A$;
2. $C_S$ is invariant under the backup law: $\phi(1; x) \in C_S$ for every $x \in C_S$;
3. the simulation-based simplex filter keeps every closed-loop trajectory that starts in $C_S$
   inside $C_S$ and inside $C_A$. At each time $k$ the filter applies the desired input $u(k)$
   when $F(x(k), u(k)) \in C_S$, and applies $u_b(x(k))$ otherwise. The desired inputs
   $u(0), u(1), \dots$ are arbitrary.


Source: derived here, for the safe backward image (26) and the simulation-based simplex filter,
Algorithm 2, of K. L. Hobbs, M. L. Mote, M. C. L. Abate, S. D. Coogan and E. M. Feron,
"Run Time Assurance for Safety-Critical Systems: An Introduction to Safety Filtering Approaches
for Complex Control Systems", arXiv:2110.03506v2, https://arxiv.org/abs/2110.03506v2, section
"Canonical Algorithms", pp. 32–35, which are stated there for the deterministic discrete-time
system (25) with states in a set $X \subseteq \mathbb R^n$ and inputs in a set
$U \subset \mathbb R^m$. That section states that $C_S$ is forward invariant under $u_b$, and
that the filter keeps the closed loop in $C_S$. As its reasons, it notes that one backup step
from any state of $C_S$ stays in $C_S$, and that the trial step under the desired input reveals
the inputs that would leave $C_S$. Hobbs et al. assume $N \ge 1$; the inclusions of part 1, the
proofs, and the extension to
arbitrary sets of states and inputs and all $N \in \mathbb{N}$ (including $N = 0$) are derived here.
-/
theorem safeBackwardImage_backupInvariant {X U : Type*} (F : X → U → X) (ub : X → U)
    (CA Cb : Set X) (N : ℕ) (hb : Cb ⊆ CA) (hinv : ∀ x ∈ Cb, F x (ub x) ∈ Cb) :
    let φ : ℕ → X → X := fun i => (fun y => F y (ub y))^[i]
    let CS : Set X := {x | (∀ i < N, φ i x ∈ CA) ∧ φ N x ∈ Cb}
    (Cb ⊆ CS ∧ CS ⊆ CA) ∧ (∀ x ∈ CS, φ 1 x ∈ CS) ∧
      ∀ (u : ℕ → U) (x : ℕ → X), x 0 ∈ CS →
        (∀ k, (F (x k) (u k) ∈ CS ∧ x (k + 1) = F (x k) (u k)) ∨
          (F (x k) (u k) ∉ CS ∧ x (k + 1) = F (x k) (ub (x k)))) →
        ∀ k, x k ∈ CS ∧ x k ∈ CA := by
  intro φ CS
  -- Every iterate of the backup step keeps `Cb`.
  have hCb : ∀ i, ∀ x ∈ Cb, φ i x ∈ Cb := by
    intro i
    induction i with
    | zero => exact fun x hx => hx
    | succ i ih =>
      intro x hx
      change (fun y => F y (ub y))^[i + 1] x ∈ Cb
      rw [Function.iterate_succ_apply']
      exact hinv _ (ih x hx)
  -- `C_S ⊆ C_A`: the state itself is the first point of the simulated trajectory.
  have hsub : CS ⊆ CA := by
    intro x hx
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · have h := hx.2
      rw [h0] at h
      exact hb h
    · exact hx.1 0 hpos
  -- `C_S` is invariant under the backup step.
  have hstep : ∀ x ∈ CS, φ 1 x ∈ CS := by
    intro x hx
    have hshift : ∀ i, φ i (φ 1 x) = φ (i + 1) x := fun i =>
      (Function.iterate_add_apply _ i 1 x).symm
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hshift]
      rcases Nat.lt_or_ge (i + 1) N with h | h
      · exact hx.1 (i + 1) h
      · have hN : i + 1 = N := le_antisymm (Nat.succ_le_of_lt hi) h
        rw [hN]
        exact hb hx.2
    · rw [hshift]
      change (fun y => F y (ub y))^[N + 1] x ∈ Cb
      rw [Function.iterate_succ_apply']
      exact hinv _ hx.2
  refine ⟨⟨fun x hx => ⟨fun i _ => hb (hCb i x hx), hCb N x hx⟩, hsub⟩, hstep, ?_⟩
  intro u x hx0 hfilter k
  -- Each step of the filter keeps the state in `C_S`.
  have hk : ∀ k, x k ∈ CS := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k ih =>
      rcases hfilter k with ⟨hin, heq⟩ | ⟨-, heq⟩
      · rw [heq]
        exact hin
      · rw [heq]
        exact hstep (x k) ih
  exact ⟨hk k, hsub (hk k)⟩

end ControlTheory
