/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Moment invariants of probabilistic polynomial loops

A loop starts from the all-zero valuation, makes one prescribed polynomial update, then takes
countably many possible guarded polynomial updates at its looping location. At every valuation
its enabled branch weights sum to one. The moment vector after `n` transitions is computed
from this law, not supplied alongside the loop. Its coordinates are indexed by monomials of
total degree between `1` and `order`. The degree of a polynomial in these moment variables
is not restricted. The convention omitting the constant monomial agrees with Example 5.3
and the order-one polynomial ring used in the proof of Theorem 5.10.

See J. Müllner, M. Moosbrugger and L. Kovács, *Strong Invariants Are Hard*, Proc. ACM Program.
Lang. 8 (POPL), 2024, <https://doi.org/10.1145/3632872>, §2.1 and Definitions 5.1–5.2
(numbering from arXiv:2307.10902v2).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace Cslib.Probability

/-- Relations used to enable a guarded polynomial update. -/
inductive PolynomialGuard.Relation where
  | eq
  | ne
  | lt
  | le

/-- A guard compares the values of two rational polynomials at the current valuation.
This represents the equality and inequality tests of Müllner, Moosbrugger and Kovács,
*Strong Invariants Are Hard*, <https://doi.org/10.1145/3632872>, §2.1. -/
structure PolynomialGuard (k : ℕ) where
  /-- The polynomial on the left of the comparison. -/
  left : MvPolynomial (Fin k) ℚ
  /-- The polynomial on the right of the comparison. -/
  right : MvPolynomial (Fin k) ℚ
  /-- The relation between the two evaluated polynomials. -/
  comparison : PolynomialGuard.Relation

/-- A guard holds if its comparison succeeds on the given rational valuation. -/
def PolynomialGuard.Holds {k : ℕ} (g : PolynomialGuard k) (x : Fin k → ℚ) : Prop :=
  match g.comparison with
  | .eq => g.left.eval x = g.right.eval x
  | .ne => g.left.eval x ≠ g.right.eval x
  | .lt => g.left.eval x < g.right.eval x
  | .le => g.left.eval x ≤ g.right.eval x

/-- One possible self-loop, carrying a simultaneous polynomial update and a fixed weight in
`(0, 1]`. A missing guard represents an unconditionally enabled transition.
See Müllner, Moosbrugger and Kovács, <https://doi.org/10.1145/3632872>, §2.1. -/
structure PolynomialBranch (k : ℕ) where
  /-- Each coordinate of the new valuation as a polynomial in the old valuation. -/
  update : Fin k → MvPolynomial (Fin k) ℚ
  /-- The test on the old valuation, or no test. -/
  guard : Option (PolynomialGuard k)
  /-- Fixed probability of this transition whenever it is enabled. -/
  weight : ℝ≥0
  /-- The branch has positive weight. -/
  weight_pos : 0 < weight
  /-- The probability of a branch is at most one. -/
  weight_le_one : weight ≤ 1

/-- A branch contributes its fixed weight if enabled and zero if disabled. -/
noncomputable def PolynomialBranch.mass {k : ℕ} (b : PolynomialBranch k) (x : Fin k → ℚ) : ℝ≥0∞ :=
  open Classical in
  match b.guard with
  | none => b.weight
  | some g => if g.Holds x then b.weight else 0

/-- A probabilistic polynomial loop on `k` variables, with a single probability-one transition
from its start location to its looping location. The countable branch index allows distinct
transitions to yield the same next valuation. At every valuation, enabled weights must already
sum to one; disabled weights are neither counted nor redistributed.
See Müllner, Moosbrugger and Kovács, <https://doi.org/10.1145/3632872>, §2.1.
The enabled-only weighting rule used here follows from their guarded normalization condition. -/
structure PolynomialLoop (k : ℕ) where
  /-- The polynomial update on the unique transition into the looping location. -/
  initUpdate : Fin k → MvPolynomial (Fin k) ℚ
  /-- Index type of the outgoing transitions at the looping location. -/
  Branch : Type*
  /-- There are at most countably many such transitions. -/
  countable_branch : Countable Branch
  /-- The indexed guarded updates. -/
  branch : Branch → PolynomialBranch k
  /-- At each valuation the enabled branches have total mass one. -/
  normalized : ∀ x, HasSum (fun i => (branch i).mass x) 1

/-- Exponents of a nonconstant monomial of total degree at most `order` in `k` variables.
The formal variables omit the constant moment, as in the source's order-one polynomial ring. -/
abbrev MomentExponent (k order : ℕ) := {a : Fin k → ℕ // 0 < ∑ i, a i ∧ ∑ i, a i ≤ order}

instance (k order : ℕ) : Finite (MomentExponent k order) :=
  Finite.of_injective
    (fun a i ↦ (⟨a.val i, Nat.lt_succ_of_le <|
      (Finset.single_le_sum (f := a.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        a.property.2⟩ : Fin (order + 1)))
    (fun _ _ h ↦ Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i)))

namespace PolynomialLoop

variable {k : ℕ} (loop : PolynomialLoop k)

/-- The law of the next valuation at the looping location. When several enabled transitions
have the same output, their weights add. -/
noncomputable def step (x : Fin k → ℚ) : PMF (Fin k → ℚ) :=
  let choices : PMF loop.Branch := ⟨fun i ↦ (loop.branch i).mass x, loop.normalized x⟩
  choices.map fun i j ↦ ((loop.branch i).update j).eval x

/-- Law of the valuation after exactly `n` transitions. At time zero the loop is still at the
start location and the valuation is zero. The first transition applies the initialization;
all later transitions use the weighted self-loops. The location is fixed by the step number
and so need not be included in the random outcome. This is the step-counting semantics of
Müllner, Moosbrugger and Kovács, <https://doi.org/10.1145/3632872>, §2.1, specialized to loops. -/
noncomputable def law : ℕ → PMF (Fin k → ℚ)
  | 0 => PMF.pure 0
  | 1 => PMF.pure fun j ↦ (loop.initUpdate j).eval 0
  | n + 2 => (law (n + 1)).bind loop.step

/-- One term of the expectation of the monomial `a` under the valuation law at time `n`:
probability of `x` times the real value of the monomial at `x`. This is one summand in
Müllner, Moosbrugger and Kovács, <https://doi.org/10.1145/3632872>, §2.1, equation (1). -/
noncomputable def momentTerm {order : ℕ} (n : ℕ) (a : MomentExponent k order)
    (x : Fin k → ℚ) : ℝ :=
  (loop.law n x).toReal * ∏ i, (x i : ℝ) ^ a.val i

/-- Every nonconstant moment through `order` exists as a finite real expectation at each
step, including step zero. This explicit summability condition is part of the formalization:
with countably many branches, the moments in the source's equation (1) need not all exist. -/
def HasMomentsThrough (order : ℕ) : Prop :=
  ∀ n (a : MomentExponent k order), Summable (loop.momentTerm n a)

/-- The expectation of the degree-bounded monomial `a` after `n` transitions. The summability
witness makes this a finite expectation rather than the default value of a divergent series.
See Müllner, Moosbrugger and Kovács, <https://doi.org/10.1145/3632872>, §2.1, equation (1). -/
noncomputable def moment {order : ℕ} (h : loop.HasMomentsThrough order) (n : ℕ)
    (a : MomentExponent k order) : ℝ := (h n a).choose

/-- The moment is the sum of the probability-weighted monomial values. -/
theorem moment_eq_tsum {order : ℕ} (h : loop.HasMomentsThrough order) (n : ℕ)
    (a : MomentExponent k order) : loop.moment h n a = ∑' x, loop.momentTerm n a x :=
  (h n a).choose_spec.tsum_eq.symm

/-- **Moment invariant ideal of a probabilistic loop.** Consider a probabilistic polynomial
loop for which all moments up to total degree `order` exist as finite expectations after every
number of transitions. Its moment invariant ideal consists of the polynomials with algebraic
number coefficients that vanish on every moment vector, starting with step zero. Coefficients
and real moment values are interpreted in `ℂ`, so a finite real moment need not itself be
algebraic. The moment variables index the nonconstant monomials of degree at most `order`;
there is no bound on degrees of polynomials in these variables. The construction also allows
order zero, as an extension with no formal variables.

Müllner, Moosbrugger and Kovács, *Strong Invariants Are Hard*, POPL 2024,
<https://doi.org/10.1145/3632872>, Definitions 5.1–5.2 (arXiv:2307.10902v2). -/
noncomputable def momentInvariantIdeal {order : ℕ} (h : loop.HasMomentsThrough order) :
    Ideal (MvPolynomial (MomentExponent k order) (algebraicClosure ℚ ℂ)) :=
  MvPolynomial.vanishingIdeal (algebraicClosure ℚ ℂ)
    (Set.range fun n a ↦ (loop.moment h n a : ℂ))

/-- A polynomial belongs to the moment invariant ideal exactly when its evaluation at the
moment vector is zero after every number of transitions, including zero. -/
theorem mem_momentInvariantIdeal_iff {order : ℕ} (h : loop.HasMomentsThrough order)
    (p : MvPolynomial (MomentExponent k order) (algebraicClosure ℚ ℂ)) :
    p ∈ loop.momentInvariantIdeal h ↔
      ∀ n, MvPolynomial.aeval (fun a ↦ (loop.moment h n a : ℂ)) p = 0 := by
  simp only [momentInvariantIdeal, MvPolynomial.mem_vanishingIdeal_iff, Set.forall_mem_range]

/-- The moment invariant ideal is finitely generated: the bound on monomial degree gives a
finite set of formal moment variables, so Hilbert's basis theorem applies. -/
theorem momentInvariantIdeal_fg {order : ℕ} (h : loop.HasMomentsThrough order) :
    (loop.momentInvariantIdeal h).FG :=
  IsNoetherian.noetherian _

end PolynomialLoop
end Cslib.Probability
