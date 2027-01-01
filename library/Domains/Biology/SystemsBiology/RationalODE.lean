/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Input-output equations of rational ODE models

We work at a generic point. The state coordinates and all input jets are free indeterminates
over the parameter field. Substituting the iterated time derivatives of the outputs therefore
computes relations without choosing numerical initial conditions. We compare entire ideals,
not a potentially noncanonical list of generators.

The finite syntax is separate from its field semantics: an algorithm has to produce both the
new rational right-hand sides and equations specifying the algebraic change of variables.

## References

* [N. Meshkat, A. Ovchinnikov and T. Scanlon, *Algorithm to find new identifiable
  reparametrizations of parametric rational ODE models*
  (§§II–IV, VI)][meshkat2025reparametrizations].
-/

@[expose] public noncomputable section

namespace RationalODE

open Set IntermediateField

variable {K : Type*} [Field K] [CharZero K] {p n d m r s : ℕ}

/-- Input jets and the successive time derivatives of each output, starting with order zero.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§III, §IV (4))][meshkat2025reparametrizations]. -/
def ioJets (D : Derivation ℚ K K) (u : Fin d × ℕ → K) (y : Fin m → K) :
    (Fin d × ℕ) ⊕ (Fin m × ℕ) → K :=
  Sum.elim u fun jk => (D : K → K)^[jk.2] (y jk.1)

/-- All polynomial relations over `A` among a family `v`. At the generic input-output jets
these are the IO relations, with the states eliminated by substitution.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§III, Definitions 1–2 and §IV,
step 1)][meshkat2025reparametrizations]. -/
def ioIdeal {ι : Type*} (A : IntermediateField ℚ K) (v : ι → K) : Ideal (MvPolynomial ι A) :=
  RingHom.ker (MvPolynomial.eval₂Hom A.val.toRingHom v)

/-- Intersection of the subfields of `A` over which the relations among `v` are defined.
Generation uses all relations with coefficients in the smaller field, including all their
successive derivatives for a jet family with constant coefficients.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§III, Definition 1)][meshkat2025reparametrizations]. -/
def ioField {ι : Type*} (A : IntermediateField ℚ K) (v : ι → K) : IntermediateField ℚ K :=
  sInf {L | L ≤ A ∧ Ideal.span {P : MvPolynomial ι A |
    P ∈ ioIdeal A v ∧ ∀ e, (P.coeff e : K) ∈ L} = ioIdeal A v}

/-- A parameter index, a state index or an input channel and derivative order, all zero-based. -/
abbrev Slot := ℕ ⊕ ℕ ⊕ ℕ × ℕ

/-- A sum of integer multiples of products of variables. Repeated indices encode powers. -/
abbrev Terms (ι : Type) := List (ℤ × List ι)

/-- A vector of rational expressions, each a numerator and a denominator. -/
abbrev Laws := List (Terms Slot × Terms Slot)

/-- Evaluation of signed monomials at the assignment `v`, with empty products equal to one. -/
def evalTerms {R : Type*} [Ring R] {ι : Type} (v : ι → R) (P : Terms ι) : R :=
  (P.map fun t => (t.1 : R) * (t.2.map v).prod).sum

/-- Assign values to parameter, state and input slots. Out-of-range indices denote zero. -/
def assignment {R : Type*} [Zero R] (a : Fin p → R) (x : Fin n → R) (u : Fin d × ℕ → R) : Slot → R
  | .inl i => (List.ofFn a).getD i 0
  | .inr (.inl j) => (List.ofFn x).getD j 0
  | .inr (.inr (i, k)) => (List.ofFn fun j => u (j, k)).getD i 0

/-- Pair up the rows and `v` without leftover entries. In each pair the evaluated denominator
must be nonzero and the numerator must equal the entry times the denominator, in that order. -/
def Represents {R : Type*} [Ring R] (L : Laws) (ρ : Slot → R) (v : Fin n → R) : Prop :=
  List.Forall₂ (fun pair z => evalTerms ρ pair.2 ≠ 0 ∧
    evalTerms ρ pair.1 = z * evalTerms ρ pair.2) L (List.ofFn v)

/-- A generic point of the original model, before specifying its rational laws. The parameters,
states and input jets are algebraically independent over the rationals. Time differentiation
fixes the parameters and advances the input jets. The laws must specify `D ∘ x` and `y`.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§§II–III, §IV (4))][meshkat2025reparametrizations]. -/
structure Point (K : Type*) [Field K] [CharZero K] (p n d m : ℕ) where
  /-- The parameters. -/
  a : Fin p → K
  /-- The states. -/
  x : Fin n → K
  /-- The input jets: `u (i, k)` for input channel `i` and derivative order `k`. -/
  u : Fin d × ℕ → K
  /-- The outputs. -/
  y : Fin m → K
  /-- The time differentiation. -/
  D : Derivation ℚ K K
  independent : AlgebraicIndependent ℚ (Sum.elim a (Sum.elim x u))
  constant : ∀ i, D (a i) = 0
  shift : ∀ i k, D (u (i, k)) = u (i, k + 1)

namespace Point

variable (M : Point K p n d m)

/-- The original equations `x' = f, y = g`, where only undifferentiated inputs are available:
all orders on a channel in the code are interpreted as order zero.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§II (2))][meshkat2025reparametrizations]. -/
def HasLaws (f g : Laws) : Prop :=
  let ρ := assignment M.a M.x (fun ik : Fin d × ℕ => M.u (ik.1, 0))
  Represents f ρ (M.D ∘ M.x) ∧ Represents g ρ M.y

/-- The original field of globally IO-identifiable functions, inside the parameter field.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§III, Definition 1)][meshkat2025reparametrizations]. -/
def identifiable : IntermediateField ℚ K :=
  ioField (adjoin ℚ (range M.a)) (ioJets M.D M.u M.y)

/-- The sum of output orders, expressed as the transcendence degree of the output jets over
parameters and input jets, equals the state dimension.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§IV (6))][meshkat2025reparametrizations]. -/
def FullOrder : Prop :=
  let U := adjoin ℚ (range M.a ∪ range M.u)
  Algebra.trdeg U (adjoin U (range (ioJets M.D M.u M.y))) = n

/-- Each state derivative and output is a linear combination of states and current inputs over
`ℚ(a)`, with no constant term.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§VI.A, Theorem 2)][meshkat2025reparametrizations]. -/
def IsLinear : Prop :=
  range (M.D ∘ M.x) ∪ range M.y ⊆
    Submodule.span (adjoin ℚ (range M.a)) (range M.x ∪ range fun i => M.u (i, 0))

/-- A full-row-rank linear state change: the new coordinates are linearly independent over
`ℚ(a)` and each is a linear combination of the old states over that field. The new tuple
may be shorter than the old one.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§VI.A, Theorem 2)][meshkat2025reparametrizations]. -/
def IsLinearStateChange (w : Fin s → K) : Prop :=
  let A := adjoin ℚ (range M.a)
  range w ⊆ Submodule.span A (range M.x) ∧ LinearIndependent A w

/-- A local IO-identifiable reparametrization. The entries of `b` are algebraic over the IO
field and those of `w` over the field generated by parameters, states and all input jets. At
`b,w` the laws `F,G` give `D ∘ w` and `y`. Check the new model also on *free* states `x ∘ e`,
renamed into the original state alphabet by an injection. Here `F,G` give `δ ∘ x ∘ e` and `Y`,
where `δ` fixes the original parameters and advances the input jets. Require the two generic
IO ideals to agree over the common coefficient field `ℚ(a,b)`.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§II (2)–(3), §III, Definitions 1–2,
§IV (9)–(10))][meshkat2025reparametrizations]. -/
def Reparametrizes (F G : Laws) (b : Fin r → K) (w : Fin s → K) (e : Fin s ↪ Fin n)
    (δ : Derivation ℚ K K) (Y : Fin m → K) : Prop :=
  let v := assignment b w M.u
  let V := assignment b (M.x ∘ e) M.u
  let L := adjoin ℚ (range M.a ∪ range b)
  (∀ i, IsAlgebraic M.identifiable (b i)) ∧
  (∀ j, IsAlgebraic (adjoin ℚ (range M.a ∪ range M.x ∪ range M.u)) (w j)) ∧
  Represents F v (M.D ∘ w) ∧ Represents G v M.y ∧
  (∀ i, δ (M.a i) = 0) ∧ (∀ i k, δ (M.u (i, k)) = M.u (i, k + 1)) ∧
  Represents F V (δ ∘ M.x ∘ e) ∧ Represents G V Y ∧
  ioIdeal L (ioJets M.D M.u M.y) = ioIdeal L (ioJets δ M.u Y)

/-- In the orderly ranking by order then output index, `k` is no higher than the first
algebraically dependent jet of output `j`. Each lower derivative must be transcendental over
parameters, all input jets and the output jets preceding it in this ranking.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§III, §IV (4)–(6))][meshkat2025reparametrizations]. -/
def ThroughLeader (j : Fin m) (k : ℕ) : Prop :=
  ∀ t < k, Transcendental (adjoin ℚ (range M.a ∪ range M.u ∪
    {z | ∃ (i : Fin m) (l : ℕ), (l < t ∨ l = t ∧ i < j) ∧ z = (M.D : K → K)^[l] (M.y i)}))
      ((M.D : K → K)^[t] (M.y j))

/-- Up to and including the leader of each IO equation, the new output Lie derivatives use
only monomials of their old counterparts in the common state and input-jet alphabet. Compare
reduced numerators and denominators separately, treating parameter functions as coefficients.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§IV, Theorem 1, (4)–(9))][meshkat2025reparametrizations]. -/
def SupportFits (δ : Derivation ℚ K K) (Y : Fin m → K) : Prop :=
  let A := adjoin ℚ (range M.a)
  let ev := MvPolynomial.eval₂Hom A.val.toRingHom (Sum.elim M.x M.u)
  ∀ j k, M.ThroughLeader j k →
    ∃ P Q R S : MvPolynomial (Fin n ⊕ Fin d × ℕ) A,
      IsRelPrime P Q ∧ IsRelPrime R S ∧ ev Q ≠ 0 ∧ ev S ≠ 0 ∧
      ev P = (M.D : K → K)^[k] (M.y j) * ev Q ∧ ev R = (δ : K → K)^[k] (Y j) * ev S ∧
      R.support ⊆ P.support ∧ S.support ⊆ Q.support

/-- A global reparametrization exists in the prescribed Lie-derivative supports.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§IV, Theorem 1)][meshkat2025reparametrizations]. -/
def HasGlobalFit : Prop :=
  ∃ (r s : ℕ) (F G : Laws) (b : Fin r → K) (w : Fin s → K) (e : Fin s ↪ Fin n)
      (δ : Derivation ℚ K K) (Y : Fin m → K),
    M.Reparametrizes F G b w e δ Y ∧ range b ⊆ M.identifiable ∧ M.SupportFits δ Y

/-- The common zeros of a finite list of equations in the old and new coordinates. Left slots
use the old parameters and states; right slots use `b,w`. Both use the same input jets. -/
def changes (r s : ℕ) (eqs : List (Terms (Slot ⊕ Slot))) : Set ((Fin r → K) × (Fin s → K)) :=
  {bw | ∀ P ∈ eqs, evalTerms (Sum.elim (assignment M.a M.x M.u)
    (assignment bw.1 bw.2 M.u)) P = 0}

end Point

/-! ## Linear compartmental systems -/

/-- Strong connectivity for the arrows `j → i` given by nonzero off-diagonal entries,
at least one nonzero leak, and algebraic independence of all edge and leak rates together.
The leak rate in column `j` is minus the column sum, so the diagonal is accounted for as well.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§VI.B, Definitions 3–5)][meshkat2025reparametrizations]. -/
def LeakyConnected (A : Matrix (Fin n) (Fin n) K) : Prop :=
  let leak := fun j => -(∑ i, A i j)
  let rate := fun ij : Fin n × Fin n => if ij.1 = ij.2 then leak ij.2 else A ij.1 ij.2
  (∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ A b a ≠ 0) i j) ∧
    (∃ j, leak j ≠ 0) ∧ AlgebraicIndependent ℚ (fun ij : {ij // rate ij ≠ 0} => rate ij)

/-- The first compartment has unique, distinct incoming and outgoing neighbours and no return
along off-diagonal arrows of length from two through `n - 1`. To count walks, `B` has a one
at each arrow and zero elsewhere. Strong connectivity is imposed separately.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§VI.D, Definition 6)][meshkat2025reparametrizations]. -/
def SingleInOut {R : Type*} [Zero R] [NeZero n] (A : Matrix (Fin n) (Fin n) R) : Prop := by
  classical
  let B : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => if i ≠ j ∧ A i j ≠ 0 then 1 else 0
  exact (∃ i j, i ≠ j ∧ (∀ k, B 0 k ≠ 0 ↔ k = i) ∧ (∀ k, B k 0 ≠ 0 ↔ k = j)) ∧
    ∀ l : ℕ, 2 ≤ l → l < n → (B ^ l) 0 0 = 0

/-- First `n` rows of the observability matrix for measurements of the first `m` compartments.
Row `i` (zero-based) is row `i % m` of `A ^ (i / m)`. In particular, with one output these
entries sum the products along length-`i` walks to the first compartment, including diagonal
steps.

Source: [Meshkat, Ovchinnikov and Scanlon, *Algorithm to find new identifiable
reparametrizations of parametric rational ODE models*
(§VI.C, Theorems 3–4, (41))][meshkat2025reparametrizations]. -/
def observability {R : Type*} [Semiring R] (A : Matrix (Fin n) (Fin n) R) (hm : 0 < m)
    (hmn : m ≤ n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (A ^ (i.val / m)) ⟨i.val % m, (Nat.mod_lt _ hm).trans_le hmn⟩ j

end RationalODE
