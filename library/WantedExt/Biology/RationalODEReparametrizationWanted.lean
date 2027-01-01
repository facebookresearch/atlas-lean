/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.RationalODE
public import Mathlib.Computability.Partrec
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.LinearAlgebra.LinearRecurrence.CompanionDynamics

/-! # Identifiable reparametrization of rational ODE models -/

@[expose] public section

namespace RationalODE

open Set IntermediateField Matrix MetaMathlibExt.LinearRecurrence

/-- **Identifiable reparametrization algorithm.** One computable function takes the parameter
and input counts and the rational state and output laws of any model over `ℚ(a)` to a new
parameter count, rational laws `F,G` and polynomial equations for the change `b,w`. At every
generic point in an algebraically closed field of characteristic zero, these equations specify
a nonempty finite set of changes. Each gives a state tuple algebraic over the old parameters,
states and input jets, satisfies `w' = F, y = G`, preserves the IO ideal on free states and has
all parameters algebraic over the IO field. There may be fewer states; `F,G` may use input jets.

At full output order the change is algebraic over just the parameters and states. If a global
change fits the original Lie-derivative supports through the IO leaders, the algorithm finds
one with that property. For linear laws it gives a global linear model whose new states are
linearly independent combinations of the old states over `ℚ(a)`. Global here means that the
new parameters belong to the original IO field.

Source: [N. Meshkat, A. Ovchinnikov and T. Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§II (2)–(3), §IV, Theorem 1 and §VI.A, Theorem 2)][meshkat2025reparametrizations]. -/
public theorem_wanted identifiable_reparametrization :
    ∃ solve : (ℕ × ℕ × Laws × Laws) → ℕ × Laws × Laws × List (Terms (Slot ⊕ Slot)),
      Computable solve ∧
      ∀ (p d : ℕ) (f g : Laws) (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
        (M : Point K p f.length d g.length), M.HasLaws f g →
        let (r, F, G, eqs) := solve (p, d, f, g)
        let C := M.changes r F.length eqs
        C.Nonempty ∧ C.Finite ∧ ∀ bw ∈ C,
          let b := bw.1
          let w := bw.2
          ∃ (e : Fin F.length ↪ Fin f.length) (δ : Derivation ℚ K K) (Y : Fin g.length → K),
            M.Reparametrizes F G b w e δ Y ∧
            (M.FullOrder → ∀ j, IsAlgebraic (adjoin ℚ (range M.a ∪ range M.x)) (w j)) ∧
            (M.HasGlobalFit → range b ⊆ M.identifiable ∧ M.SupportFits δ Y) ∧
            (M.IsLinear → range b ⊆ M.identifiable ∧ M.IsLinearStateChange w ∧
              range (δ ∘ M.x ∘ e) ∪ range Y ⊆ Submodule.span (adjoin ℚ (range b))
                (range (M.x ∘ e) ∪ range fun i => M.u (i, 0)))

/-- **Observable companion form, without input or with input in the observed compartment.**
Let `A` be a constant, strongly connected compartmental matrix with independent edge and leak
rates and at least one leak. The output is the first state. Use no input (`d = 0`) or one
input there (`d = 1`), in the latter case with unique distinct incoming and outgoing neighbours
and no return cycle through that compartment of length two through `n - 1`. The states and
input jets are generic over the field of the matrix entries.

The observability rows `C A^i` for `0 ≤ i < n` yield linearly independent coordinates `X`
over that field and preserve the output. Their dynamics shift to the next coordinate, with
last row the negatives of the characteristic coefficients in ascending order, plus the input
multiplied in row `i` by `A₀₀^i` (indices start at zero). Without input the characteristic
polynomial annihilates the output under differentiation. The characteristic coefficients and,
when used, `A₀₀` belong both to the IO field and to the field of the observed input and output
jets of a single generic experiment.

Source: [N. Meshkat, A. Ovchinnikov and T. Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models* (§VI.B–D, Theorems 3 and 5,
Corollary 1, (39)–(40), (44))][meshkat2025reparametrizations]. -/
public theorem_wanted identifiable_companion_form {K : Type*} [Field K] [CharZero K]
    {n d : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) K) (D : Derivation ℚ K K)
    (x : Fin n → K) (u : Fin d × ℕ → K) (hA : LeakyConnected A)
    (hinput : d = 0 ∨ d = 1 ∧ SingleInOut A) (hconst : ∀ i j, D (A i j) = 0)
    (hshift : ∀ i k, D (u (i, k)) = u (i, k + 1))
    (hgeneric : AlgebraicIndependent (adjoin ℚ (range fun ij : Fin n × Fin n => A ij.1 ij.2))
      (Sum.elim x u)) (hode : D ∘ x = A *ᵥ x + Pi.single 0 (∑ i, u (i, 0))) :
    let L := adjoin ℚ (range fun ij : Fin n × Fin n => A ij.1 ij.2)
    let P := observability A Nat.zero_lt_one NeZero.one_le
    let X := P *ᵥ x
    let E := finCongr (Fintype.card_fin n).symm
    let B := (companionMatrix (charpolyRecurrence A)).submatrix E E
    let J := ioJets D u (fun _ : Fin 1 => x 0)
    let I := ioField L J ⊓ adjoin ℚ (range J)
    LinearIndependent L X ∧ X 0 = x 0 ∧
    D ∘ X = B *ᵥ X + (fun i => A 0 0 ^ i.val * ∑ j, u (j, 0)) ∧
    (d = 0 → (D : K → K)^[n] (x 0) +
      (∑ i : Fin n, A.charpoly.coeff i.val * (D : K → K)^[i.val] (x 0)) = 0) ∧
    (∀ i : Fin n, A.charpoly.coeff i.val ∈ I) ∧ (d = 1 → A 0 0 ∈ I)

/-- **Several measured compartments.** For a constant linear system without input with
`1 ≤ m ≤ n`, take the first `m` state coordinates as outputs and take the state generic over
the field of matrix entries. If the first `n` rows `P` of the stacked observability matrix
are invertible, the change `X = P x` preserves these outputs, has dynamics `X' = P A P⁻¹ X`,
and all entries of this new matrix belong to the IO field.

Source: [N. Meshkat, A. Ovchinnikov and T. Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§VI.C, Theorem 4, (41)–(43))][meshkat2025reparametrizations]. -/
public theorem_wanted identifiable_observability_form {K : Type*} [Field K] [CharZero K]
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (A : Matrix (Fin n) (Fin n) K)
    (D : Derivation ℚ K K) (x : Fin n → K) (hconst : ∀ i j, D (A i j) = 0)
    (hgeneric : AlgebraicIndependent (adjoin ℚ (range fun ij : Fin n × Fin n => A ij.1 ij.2)) x)
    (hode : D ∘ x = A *ᵥ x) (hinv : (observability A hm hmn).det ≠ 0) :
    let P := observability A hm hmn
    let X := P *ᵥ x
    let y := x ∘ Fin.castLE hmn
    let B := P * A * P⁻¹
    let L := adjoin ℚ (range fun ij : Fin n × Fin n => A ij.1 ij.2)
    let J := ioJets D (fun _ : Fin 0 × ℕ => 0) y
    X ∘ Fin.castLE hmn = y ∧ D ∘ X = B *ᵥ X ∧ ∀ i j, B i j ∈ ioField L J

end RationalODE
