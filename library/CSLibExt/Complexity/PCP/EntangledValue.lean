/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.TwoProverGame
public import QuantumInfo.Measurements.POVM

/-!
# Entangled strategies and the entangled value of a two-prover game

For a two-prover one-round game `G`, an `EntangledStrategy` is a finite-dimensional entangled
(tensor) strategy, `EntangledStrategy.answerProb` its answer probabilities,
`TwoProverGame.entangledWinProb` its winning probability in `G`, and `TwoProverGame.entangledValue`
the entangled value of `G`, the supremum of the winning probabilities. The classical value is at
most the entangled value (`TwoProverGame.value_le_entangledValue`).

Conventions: the provers' spaces are the coordinate spaces `Fin dimA → ℂ` and `Fin dimB → ℂ`; the
shared unit vector is a `Ket` on `Fin dimA × Fin dimB`; the measurements are `POVM`s, families of
positive semidefinite Hermitian matrices summing to the identity; $\langle \psi, T \psi \rangle$ is
`MState.exp_val` of `T` in the pure state of `ψ`; the question law is read through `ENNReal.toReal`.
-/

public section

namespace Cslib.Complexity.PCP

open Cslib.Crypto.Framework (winProb)

variable {X Y A B : Type*}

/-- **Entangled strategy.** For question sets $X$, $Y$ and finite answer sets $A$, $B$, a
finite-dimensional entangled (tensor) strategy consists of the Hilbert spaces
$H_A = \mathbb{C}^{d_A}$ and $H_B = \mathbb{C}^{d_B}$, a unit vector
$\psi \in H_A \otimes H_B = \mathbb{C}^{d_A \times d_B}$, for every $x \in X$ a positive
operator-valued measure $\{P^x_a\}_{a \in A}$ on $H_A$ (positive semidefinite Hermitian matrices
$P^x_a$ with $\sum_{a \in A} P^x_a = 1$), and for every $y \in Y$ a positive operator-valued measure
$\{Q^y_b\}_{b \in B}$ on $H_B$. A unit vector exists only when $d_A$ and $d_B$ are positive.

The coordinate encoding of the two Hilbert spaces is introduced here.

Source: as defined on the repository page
[Entangled strategies and the entangled value of a game](https://github.com/facebookresearch/atlas-lean/blob/a5b0dde40da5397fa144b06f02b113d87a9e204d/graph/roadmap/TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md),
which gives no full reference for its first source and credits R. Cleve, P. Høyer, B. Toner and
J. Watrous, *Consequences and Limits of Nonlocal Strategies*, IEEE Conference on Computational
Complexity, 2004 (not read; unverified), and [Z. Ji, A. Natarajan, T. Vidick, J. Wright and
H. Yuen, *MIP\* = RE*][ji2020mip] (not read; unverified). -/
structure EntangledStrategy (X Y A B : Type*) [Fintype A] [Fintype B] where
  /-- The dimension $d_A$ of the first prover's space. -/
  dimA : ℕ
  /-- The dimension $d_B$ of the second prover's space. -/
  dimB : ℕ
  /-- The shared unit vector $\psi$. -/
  state : Ket (Fin dimA × Fin dimB)
  /-- The first prover's measurement $\{P^x_a\}_{a \in A}$ for the question $x$. -/
  alice : X → POVM A (Fin dimA)
  /-- The second prover's measurement $\{Q^y_b\}_{b \in B}$ for the question $y$. -/
  bob : Y → POVM B (Fin dimB)

namespace EntangledStrategy

variable [Fintype A] [Fintype B]

/-- **Answer probability of an entangled strategy.** For an entangled strategy with unit vector
$\psi$ and measurements $\{P^x_a\}_{a \in A}$ and $\{Q^y_b\}_{b \in B}$, the probability of the
answers $a$ and $b$ to the questions $x$ and $y$ is
$p(a, b \mid x, y) = \langle \psi, (P^x_a \otimes Q^y_b) \psi \rangle$, the expectation value of the
Kronecker product $P^x_a \otimes Q^y_b$ in the pure state of $\psi$.

Source: as defined on the repository page
[Entangled strategies and the entangled value of a game](https://github.com/facebookresearch/atlas-lean/blob/a5b0dde40da5397fa144b06f02b113d87a9e204d/graph/roadmap/TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md),
which gives no full reference for its first source and credits R. Cleve, P. Høyer, B. Toner and
J. Watrous, *Consequences and Limits of Nonlocal Strategies*, IEEE Conference on Computational
Complexity, 2004 (not read; unverified), and [Z. Ji, A. Natarajan, T. Vidick, J. Wright and
H. Yuen, *MIP\* = RE*][ji2020mip] (not read; unverified). -/
noncomputable def answerProb (σ : EntangledStrategy X Y A B) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  (MState.pure σ.state).exp_val (HermitianMat.kronecker ((σ.alice x).mats a) ((σ.bob y).mats b))

theorem answerProb_nonneg (σ : EntangledStrategy X Y A B) (x : X) (y : Y) (a : A) (b : B) :
    0 ≤ σ.answerProb x y a b :=
  MState.exp_val_nonneg _
    (HermitianMat.kronecker_nonneg ((σ.alice x).nonneg a) ((σ.bob y).nonneg b))

theorem sum_answerProb (σ : EntangledStrategy X Y A B) (x : X) (y : Y) :
    ∑ a, ∑ b, σ.answerProb x y a b = 1 := by
  let e : HermitianMat (Fin σ.dimA × Fin σ.dimB) ℂ →+ ℝ :=
    AddMonoidHom.mk' (MState.pure σ.state).exp_val (MState.exp_val_add _)
  have hsum : ∑ a, ∑ b, HermitianMat.kronecker ((σ.alice x).mats a) ((σ.bob y).mats b) = 1 := by
    have hr : ∀ P : HermitianMat (Fin σ.dimA) ℂ,
        ∑ b, HermitianMat.kronecker P ((σ.bob y).mats b) = HermitianMat.kronecker P 1 := fun P => by
      rw [← (σ.bob y).normalized]
      exact (map_sum (AddMonoidHom.mk'
        (fun Q : HermitianMat (Fin σ.dimB) ℂ => HermitianMat.kronecker P Q)
        (fun Q R => HermitianMat.kronecker_add P Q R)) _ _).symm
    have hl : ∑ a, HermitianMat.kronecker ((σ.alice x).mats a) (1 : HermitianMat (Fin σ.dimB) ℂ) =
        HermitianMat.kronecker (∑ a, (σ.alice x).mats a) 1 := by
      have h := map_sum (AddMonoidHom.mk' (fun P : HermitianMat (Fin σ.dimA) ℂ =>
        HermitianMat.kronecker P (1 : HermitianMat (Fin σ.dimB) ℂ))
          (fun P Q => HermitianMat.add_kronecker P Q 1)) (fun a => (σ.alice x).mats a) Finset.univ
      simp only [AddMonoidHom.mk'_apply] at h
      exact h.symm
    simp only [hr]
    rw [hl, (σ.alice x).normalized]
    exact HermitianMat.kronecker_one_one
  have := congrArg e hsum
  simp only [map_sum] at this
  simpa [e, answerProb, MState.exp_val_one] using this

end EntangledStrategy

namespace TwoProverGame

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **Winning probability of an entangled strategy.** For a two-prover one-round game with
question law $\mu$ on $X \times Y$ and referee predicate $V$, and an entangled strategy with answer
probabilities $p(a, b \mid x, y)$, the strategy wins with probability
$\sum_{x, y} \mu(x, y) \sum_{a, b} V(x, y, a, b) \, p(a, b \mid x, y)$, where $V(x, y, a, b)$ is $1$
when the referee accepts and $0$ otherwise.

Source: as defined on the repository page
[Entangled strategies and the entangled value of a game](https://github.com/facebookresearch/atlas-lean/blob/a5b0dde40da5397fa144b06f02b113d87a9e204d/graph/roadmap/TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md),
which gives no full reference for its first source and credits R. Cleve, P. Høyer, B. Toner and
J. Watrous, *Consequences and Limits of Nonlocal Strategies*, IEEE Conference on Computational
Complexity, 2004 (not read; unverified), and [Z. Ji, A. Natarajan, T. Vidick, J. Wright and
H. Yuen, *MIP\* = RE*][ji2020mip] (not read; unverified). -/
noncomputable def entangledWinProb (G : TwoProverGame X Y A B) (σ : EntangledStrategy X Y A B) :
    ℝ :=
  ∑ x, ∑ y, (G.questionLaw (x, y)).toReal *
    ∑ a, ∑ b, if G.accept x y a b then σ.answerProb x y a b else 0

/-- **Entangled value of a two-prover game.** For a two-prover one-round game $G$ with finite
question sets and finite nonempty answer sets, the entangled value $\mathrm{val}^*(G)$ is the
supremum of the winning probability over all finite-dimensional entangled strategies. The answer
sets are nonempty, as for the classical value, so that strategies exist.

Source: as defined on the repository page
[Entangled strategies and the entangled value of a game](https://github.com/facebookresearch/atlas-lean/blob/a5b0dde40da5397fa144b06f02b113d87a9e204d/graph/roadmap/TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md),
which gives no full reference for its first source and credits R. Cleve, P. Høyer, B. Toner and
J. Watrous, *Consequences and Limits of Nonlocal Strategies*, IEEE Conference on Computational
Complexity, 2004 (not read; unverified), and [Z. Ji, A. Natarajan, T. Vidick, J. Wright and
H. Yuen, *MIP\* = RE*][ji2020mip] (not read; unverified). -/
@[nolint unusedArguments]
noncomputable def entangledValue [Nonempty A] [Nonempty B] (G : TwoProverGame X Y A B) : ℝ :=
  sSup (Set.range G.entangledWinProb)

theorem entangledWinProb_le_one (G : TwoProverGame X Y A B) (σ : EntangledStrategy X Y A B) :
    G.entangledWinProb σ ≤ 1 := by
  have hμ : ∑ x, ∑ y, (G.questionLaw (x, y)).toReal = 1 := by
    have h1 := PMF.tsum_coe G.questionLaw
    rw [tsum_fintype] at h1
    rw [← Fintype.sum_prod_type', ← ENNReal.toReal_sum (fun q _ => PMF.apply_ne_top _ q), h1,
      ENNReal.toReal_one]
  calc G.entangledWinProb σ
      ≤ ∑ x, ∑ y, (G.questionLaw (x, y)).toReal * ∑ a, ∑ b, σ.answerProb x y a b := by
        unfold entangledWinProb
        gcongr with x _ y _ a _ b _
        split_ifs
        · exact le_rfl
        · exact σ.answerProb_nonneg x y a b
    _ = 1 := by simp only [EntangledStrategy.sum_answerProb, mul_one, hμ]

theorem entangledWinProb_le_entangledValue [Nonempty A] [Nonempty B] (G : TwoProverGame X Y A B)
    (σ : EntangledStrategy X Y A B) : G.entangledWinProb σ ≤ G.entangledValue :=
  le_csSup ⟨1, by rintro _ ⟨τ, rfl⟩; exact G.entangledWinProb_le_one τ⟩ ⟨σ, rfl⟩

-- The measurement on a one-dimensional space that always gives the answer `g`.
private noncomputable def detPOVM {C : Type*} [Fintype C] [DecidableEq C] (g : C) :
    POVM C (Fin 1) where
  mats c := if c = g then 1 else 0
  nonneg c := by
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  normalized := by simp

-- The one-dimensional entangled strategy that answers as the pair of answer functions `f`.
private noncomputable def detStrategy [DecidableEq A] [DecidableEq B] (f : (X → A) × (Y → B)) :
    EntangledStrategy X Y A B where
  dimA := 1
  dimB := 1
  state := Ket.basis (0, 0)
  alice x := detPOVM (f.1 x)
  bob y := detPOVM (f.2 y)

omit [Fintype X] [Fintype Y] in
private theorem answerProb_detStrategy [DecidableEq A] [DecidableEq B] (f : (X → A) × (Y → B))
    (x : X) (y : Y) (a : A) (b : B) :
    (detStrategy f).answerProb x y a b = if a = f.1 x ∧ b = f.2 y then 1 else 0 := by
  change (MState.pure (Ket.basis ((0, 0) : Fin 1 × Fin 1))).exp_val
      (HermitianMat.kronecker (if a = f.1 x then 1 else 0) (if b = f.2 y then 1 else 0)) = _
  by_cases ha : a = f.1 x <;> by_cases hb : b = f.2 y <;>
    simp [ha, hb, HermitianMat.kronecker_one_one, HermitianMat.zero_kronecker,
      HermitianMat.kronecker_zero]

private theorem entangledWinProb_detStrategy [DecidableEq A] [DecidableEq B]
    (G : TwoProverGame X Y A B) (f : (X → A) × (Y → B)) :
    G.entangledWinProb (detStrategy f) = G.successProb f := by
  have hin : ∀ x y, (∑ a, ∑ b, if G.accept x y a b then (detStrategy f).answerProb x y a b else 0) =
      if G.accept x y (f.1 x) (f.2 y) then 1 else 0 := by
    intro x y
    simp only [answerProb_detStrategy]
    rw [Fintype.sum_eq_single (f.1 x) (fun a ha => Finset.sum_eq_zero fun b _ => by simp [ha]),
      Fintype.sum_eq_single (f.2 y) (fun b hb => by simp [hb])]
    simp
  have hsucc : G.successProb f = ∑ x, ∑ y, (G.questionLaw (x, y)).toReal *
      (if G.accept x y (f.1 x) (f.2 y) then 1 else 0) := by
    rw [successProb, winProb, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun q _ => by split_ifs <;> simp [PMF.apply_ne_top]),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : G.accept x y (f.1 x) (f.2 y) <;> simp [h]
  rw [entangledWinProb, hsucc]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hin]

theorem entangledValue_le_one [Nonempty A] [Nonempty B] (G : TwoProverGame X Y A B) :
    G.entangledValue ≤ 1 := by
  classical
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  exact csSup_le ⟨_, detStrategy (fun _ => a, fun _ => b), rfl⟩ fun _ ⟨σ, hσ⟩ =>
    hσ ▸ G.entangledWinProb_le_one σ

/-- **The classical value is at most the entangled value.** For a two-prover one-round game $G$
with finite question sets and finite nonempty answer sets, let $\mathrm{val}(G)$ be its classical
value, the largest winning probability of a pair of deterministic answer functions, and
$\mathrm{val}^*(G)$ its entangled value, the supremum of the winning probability over all
finite-dimensional entangled strategies. Deterministic strategies are the one-dimensional case, so
$\mathrm{val}(G) \le \mathrm{val}^*(G)$.

Source: Derived here from the repository page
[Entangled strategies and the entangled value of a game](https://github.com/facebookresearch/atlas-lean/blob/a5b0dde40da5397fa144b06f02b113d87a9e204d/graph/roadmap/TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md). -/
theorem value_le_entangledValue [Nonempty A] [Nonempty B] (G : TwoProverGame X Y A B) :
    G.value ≤ G.entangledValue := by
  classical
  obtain ⟨f, hf⟩ := G.isGreatest_successProb_and_shared_randomness.1.1
  rw [← hf, ← entangledWinProb_detStrategy]
  exact G.entangledWinProb_le_entangledValue _

end TwoProverGame

end Cslib.Complexity.PCP
