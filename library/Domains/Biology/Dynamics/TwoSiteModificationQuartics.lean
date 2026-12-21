/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-site modification steady states as two quartic equations

Finite sequential distributive mechanisms have nonnegative substrate and product inputs,
positive input sum for each complex, positive total substrate input and forward catalytic
efficiency, and zero reverse catalytic efficiency. With positive enzyme and substrate totals,
the reduction gives two conservation polynomials of degree exactly four and rational
reconstruction of every concentration. Optional product inputs may vanish.

The mechanism, state, and parameter declarations are:

* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.Mechanisms`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.sourceForm`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.productForm`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.kappaForward`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.kappaReverse`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.IsAdmissible`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.StronglyIrreversible`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.State`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.freeEnzyme`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.flux`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.substrateField`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.IsSteady`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.IsPositive`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.HasTotals`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.Parameters`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.parameters`

The polynomial, reconstruction, and solution-set declarations are:

* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.substrateNumerator`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.bindingNumerator`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.denominator`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.quartic`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.value`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.complexNumerator`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.reconstruct`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.positiveRoots`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.positiveSteadyStates`

## Main results

* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.steadyStates_equiv_quartic_roots`
  proves the parameter signs and total-ratio identity, characterizes strong irreversibility,
  proves exact degree four and positivity of the denominator, derives the loop-flux ratios,
  reconstructs steady states from substrate conservation, and identifies positive steady states
  with roots in `(0,1)²` by a bijection preserving the sets' extended cardinalities.

Private lemmas evaluate the polynomials, establish signs and homogeneous degrees, prove
reconstruction and conservation identities, and bound the free-enzyme fractions:

* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.reverse_nonneg`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.parameter_signs`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.reverse_zero_iff`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.value_substrate`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.value_binding`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.value_denominator`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.value_quartic`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.value_complex`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.numerator_positive`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.denominator_positive`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.complex_sum`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.loop_ratios`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.reconstructed_complex`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.reconstructed_sum`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.reconstructed_binding`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.reconstructed_substrate_total`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.reconstructed_positive`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.reconstructed_steady`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.numerator_homogeneous`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.binding_homogeneous`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.quartic_degree`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.steady_reconstruct`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.conservation_iff`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.reconstructed_totals_iff`
* `WantedExt.Biology.TwoSiteModificationQuarticsWanted.fractions_interval`

Source: K.-M. Nam, B. M. Gyori, S. V. Amethyst, D. J. Bates, J. Gunawardena,
"Robustness and parameter geography in post-translational modification systems",
PLoS Computational Biology 16(5) (2020), e1007573, Results, "Steady-state polynomial equations"
(Eqs. 2–10), "The strongly irreversible case", and Materials and methods, "Derivation of Eq 10".
https://doi.org/10.1371/journal.pcbi.1007573
-/

@[expose] public section

namespace WantedExt.Biology.TwoSiteModificationQuarticsWanted

open MvPolynomial
open scoped BigOperators

noncomputable section

/-- The four mechanisms are indexed as $S_0 \xrightarrow{E} S_1$, $S_1 \xrightarrow{E} S_2$,
$S_1 \xrightarrow{F} S_0$, $S_2 \xrightarrow{F} S_1$.
Each has finitely many intermediate complexes. The linear framework supplies coefficients
`a`, `b` for substrate and product input to each complex, and total catalytic efficiencies
`c`, `d` in the forward and reverse directions. -/
structure Mechanisms (n : Fin 4 → ℕ) where
  a : (r : Fin 4) → Fin (n r) → ℝ
  b : (r : Fin 4) → Fin (n r) → ℝ
  c : Fin 4 → ℝ
  d : Fin 4 → ℝ

/-- The source substrate form of each mechanism. -/
def sourceForm : Fin 4 → Fin 3 := ![0, 1, 1, 2]

/-- The product substrate form of each mechanism. -/
def productForm : Fin 4 → Fin 3 := ![1, 2, 0, 1]

/-- Reciprocal total generalized Michaelis–Menten constants for substrate input. -/
def kappaForward {n : Fin 4 → ℕ} (m : Mechanisms n) (r : Fin 4) : ℝ :=
  ∑ j, m.a r j

/-- Reciprocal total generalized Michaelis–Menten constants for product input. -/
def kappaReverse {n : Fin 4 → ℕ} (m : Mechanisms n) (r : Fin 4) : ℝ :=
  ∑ j, m.b r j

/-- Irreversible catalysis with nonnegative input coefficients, a nonzero substrate input
to each mechanism, and no unreachable intermediate complexes. Product input may be present. -/
def IsAdmissible {n : Fin 4 → ℕ} (m : Mechanisms n) : Prop :=
  (∀ r j, 0 ≤ m.a r j ∧ 0 ≤ m.b r j ∧ 0 < m.a r j + m.b r j) ∧
    (∀ r, 0 < kappaForward m r ∧ 0 < m.c r ∧ m.d r = 0)

/-- Strong irreversibility in the linear-framework description: no complex has product input. -/
def StronglyIrreversible {n : Fin 4 → ℕ} (m : Mechanisms n) (r : Fin 4) : Prop :=
  ∀ j, m.b r j = 0

/-- Free substrate forms, free enzymes, and every intermediate complex concentration. -/
structure State (n : Fin 4 → ℕ) where
  s : Fin 3 → ℝ
  e : ℝ
  f : ℝ
  y : (r : Fin 4) → Fin (n r) → ℝ

/-- The free enzyme acting in a mechanism. -/
def freeEnzyme {n : Fin 4 → ℕ} (x : State n) (r : Fin 4) : ℝ :=
  if r < 2 then x.e else x.f

/-- The net catalytic rate of a mechanism, including its reverse catalytic efficiency. -/
def flux {n : Fin 4 → ℕ} (m : Mechanisms n) (x : State n) (r : Fin 4) : ℝ :=
  freeEnzyme x r * (m.c r * x.s (sourceForm r) - m.d r * x.s (productForm r))

/-- The substrate formation rates after applying the linear-framework complex equations. -/
def substrateField {n : Fin 4 → ℕ} (m : Mechanisms n) (x : State n) : Fin 3 → ℝ :=
  ![-flux m x 0 + flux m x 2,
    flux m x 0 - flux m x 1 - flux m x 2 + flux m x 3,
    flux m x 1 - flux m x 3]

/-- Steady state in the linear-framework description: each complex has its prescribed
linear concentration, and all three substrate formation rates vanish. -/
def IsSteady {n : Fin 4 → ℕ} (m : Mechanisms n) (x : State n) : Prop :=
  (∀ r j, x.y r j = freeEnzyme x r *
    (m.a r j * x.s (sourceForm r) + m.b r j * x.s (productForm r))) ∧
    ∀ i, substrateField m x i = 0

/-- All species concentrations are strictly positive. -/
def IsPositive {n : Fin 4 → ℕ} (x : State n) : Prop :=
  (∀ i, 0 < x.s i) ∧ 0 < x.e ∧ 0 < x.f ∧ ∀ r j, 0 < x.y r j

/-- Conservation of both enzymes and substrate, counting one substrate in each complex. -/
def HasTotals {n : Fin 4 → ℕ} (x : State n) (Etot Ftot Stot : ℝ) : Prop :=
  x.e + (∑ j, x.y 0 j) + (∑ j, x.y 1 j) = Etot ∧
    x.f + (∑ j, x.y 2 j) + (∑ j, x.y 3 j) = Ftot ∧
    (∑ i, x.s i) + (∑ r, ∑ j, x.y r j) = Stot

/-- The eight dimensionless mechanism parameters and three dimensionless total ratios. -/
structure Parameters where
  alpha : ℝ
  beta : ℝ
  epsilon : Fin 3 → ℝ
  phi : Fin 3 → ℝ
  sigma : ℝ
  lambda : ℝ
  zeta : ℝ

/-- The parameters obtained from generalized efficiencies, binding constants, and totals. -/
def parameters {n : Fin 4 → ℕ} (m : Mechanisms n) (Etot Ftot Stot : ℝ) : Parameters where
  alpha := m.c 0 / m.c 2
  beta := m.c 1 / m.c 3
  epsilon := ![kappaForward m 0 * Etot,
    (kappaReverse m 0 + kappaForward m 1) * Etot, kappaReverse m 1 * Etot]
  phi := ![kappaReverse m 2 * Ftot,
    (kappaForward m 2 + kappaReverse m 3) * Ftot, kappaForward m 3 * Ftot]
  sigma := Stot / Etot
  lambda := Stot / Ftot
  zeta := Etot / Ftot

/-- Homogeneous numerators $v^2$, $\alpha\zeta uv$, $\alpha\beta\zeta^2u^2$ for the three free
substrate forms, as polynomials in the free-enzyme fractions $u$ and $v$. -/
def substrateNumerator (p : Parameters) : Fin 3 → MvPolynomial (Fin 2) ℝ :=
  ![X 1 ^ 2, C (p.alpha * p.zeta) * X 0 * X 1,
    C (p.alpha * p.beta * p.zeta ^ 2) * X 0 ^ 2]

/-- The quadratic binding numerators
$A_E = \epsilon_0 v^2 + \epsilon_1\alpha\zeta uv + \epsilon_2\alpha\beta\zeta^2u^2$ and
$A_F = \phi_0 v^2 + \phi_1\alpha\zeta uv + \phi_2\alpha\beta\zeta^2u^2$. -/
def bindingNumerator (p : Parameters) (i : Fin 2) : MvPolynomial (Fin 2) ℝ :=
  ∑ j, C (if i = 0 then p.epsilon j else p.phi j) * substrateNumerator p j

/-- The common substrate-conservation denominator $D = B + uA_E + vA_F$, where
$B = v^2 + \alpha\zeta uv + \alpha\beta\zeta^2u^2$ is the sum of the three substrate numerators. -/
def denominator (p : Parameters) : MvPolynomial (Fin 2) ℝ :=
  (∑ j, substrateNumerator p j) + X 0 * bindingNumerator p 0 + X 1 * bindingNumerator p 1

/-- The two enzyme-conservation polynomials $(1-u)D-\sigma uA_E$ and $(1-v)D-\lambda vA_F$.
Their coefficients depend only on `p`. -/
def quartic (p : Parameters) (i : Fin 2) : MvPolynomial (Fin 2) ℝ :=
  (1 - X i) * denominator p -
    C (if i = 0 then p.sigma else p.lambda) * X i * bindingNumerator p i

/-- Evaluation of a bivariate polynomial at the free-enzyme fractions $(u,v)$. -/
def value (q : MvPolynomial (Fin 2) ℝ) (u v : ℝ) : ℝ :=
  eval ![u, v] q

/-- Polynomial numerator for an individual intermediate complex. Its coefficients also use
the mechanism-specific linear-framework coefficients, which are fixed before solving. -/
def complexNumerator {n : Fin 4 → ℕ} (m : Mechanisms n) (p : Parameters)
    (Etot Ftot Stot : ℝ) (r : Fin 4) (j : Fin (n r)) : MvPolynomial (Fin 2) ℝ :=
  C (Stot * if r < 2 then Etot else Ftot) * X (if r < 2 then 0 else 1) *
    (C (m.a r j) * substrateNumerator p (sourceForm r) +
      C (m.b r j) * substrateNumerator p (productForm r))

/-- Rational reconstruction of every concentration from $(u,v)$. -/
def reconstruct {n : Fin 4 → ℕ} (m : Mechanisms n) (Etot Ftot Stot u v : ℝ) : State n :=
  let p := parameters m Etot Ftot Stot
  let D := value (denominator p) u v
  { s := fun i => Stot * value (substrateNumerator p i) u v / D
    e := Etot * u
    f := Ftot * v
    y := fun r j => value (complexNumerator m p Etot Ftot Stot r j) u v / D }

/-- Biologically meaningful roots of the two conservation equations. -/
def positiveRoots (p : Parameters) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1 ∧
    value (quartic p 0) z.1 z.2 = 0 ∧ value (quartic p 1) z.1 z.2 = 0}

/-- Positive steady states in a fixed conservation class. -/
def positiveSteadyStates {n : Fin 4 → ℕ} (m : Mechanisms n) (Etot Ftot Stot : ℝ) :
    Set (State n) :=
  {x | IsPositive x ∧ IsSteady m x ∧ HasTotals x Etot Ftot Stot}

private theorem reverse_nonneg {n : Fin 4 → ℕ} (m : Mechanisms n)
    (hm : IsAdmissible m) (r : Fin 4) : 0 ≤ kappaReverse m r :=
  Finset.sum_nonneg fun j _ => (hm.1 r j).2.1

private theorem parameter_signs {n : Fin 4 → ℕ} (m : Mechanisms n)
    (hm : IsAdmissible m) (Etot Ftot Stot : ℝ) (hE : 0 < Etot) (hF : 0 < Ftot) :
    let p := parameters m Etot Ftot Stot
    0 < p.alpha ∧ 0 < p.beta ∧
      0 < p.epsilon 0 ∧ 0 < p.epsilon 1 ∧ 0 ≤ p.epsilon 2 ∧
      0 ≤ p.phi 0 ∧ 0 < p.phi 1 ∧ 0 < p.phi 2 := by
  dsimp [parameters]
  exact ⟨div_pos (hm.2 0).2.1 (hm.2 2).2.1,
    div_pos (hm.2 1).2.1 (hm.2 3).2.1,
    mul_pos (hm.2 0).1 hE,
    mul_pos (add_pos_of_nonneg_of_pos (reverse_nonneg m hm 0) (hm.2 1).1) hE,
    mul_nonneg (reverse_nonneg m hm 1) hE.le,
    mul_nonneg (reverse_nonneg m hm 2) hF.le,
    mul_pos (add_pos_of_pos_of_nonneg (hm.2 2).1 (reverse_nonneg m hm 3)) hF,
    mul_pos (hm.2 3).1 hF⟩

private theorem reverse_zero_iff {n : Fin 4 → ℕ} (m : Mechanisms n)
    (hm : IsAdmissible m) (r : Fin 4) :
    kappaReverse m r = 0 ↔ StronglyIrreversible m r := by
  exact Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hm.1 r j).2.1)
    |>.trans (by simp [StronglyIrreversible])

private theorem value_substrate (p : Parameters) (u v : ℝ) (i : Fin 3) :
    value (substrateNumerator p i) u v =
      ![v ^ 2, p.alpha * p.zeta * u * v, p.alpha * p.beta * p.zeta ^ 2 * u ^ 2] i := by
  fin_cases i <;> simp [value, substrateNumerator]

private theorem value_binding (p : Parameters) (u v : ℝ) (i : Fin 2) :
    value (bindingNumerator p i) u v =
      ∑ j, (if i = 0 then p.epsilon j else p.phi j) *
        value (substrateNumerator p j) u v := by
  simp [value, bindingNumerator]

private theorem value_denominator (p : Parameters) (u v : ℝ) :
    value (denominator p) u v = (∑ j, value (substrateNumerator p j) u v) +
      u * value (bindingNumerator p 0) u v + v * value (bindingNumerator p 1) u v := by
  simp [value, denominator]

private theorem value_quartic (p : Parameters) (u v : ℝ) (i : Fin 2) :
    value (quartic p i) u v =
      (1 - ![u, v] i) * value (denominator p) u v -
        (if i = 0 then p.sigma else p.lambda) * ![u, v] i *
          value (bindingNumerator p i) u v := by
  simp [value, quartic]

private theorem value_complex {n : Fin 4 → ℕ} (m : Mechanisms n) (p : Parameters)
    (Etot Ftot Stot u v : ℝ) (r : Fin 4) (j : Fin (n r)) :
    value (complexNumerator m p Etot Ftot Stot r j) u v =
      Stot * (if r < 2 then Etot * u else Ftot * v) *
        (m.a r j * value (substrateNumerator p (sourceForm r)) u v +
          m.b r j * value (substrateNumerator p (productForm r)) u v) := by
  by_cases h : r < 2
  · simp only [value, complexNumerator, ite_eq_left h, eval_mul, eval_C, eval_X, eval_add,
      Matrix.cons_val_zero]
    ring
  · simp only [value, complexNumerator, ite_eq_right h, eval_mul, eval_C, eval_X, eval_add,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

private theorem numerator_positive (p : Parameters) (ha : 0 < p.alpha)
    (hb : 0 < p.beta) (hz : 0 < p.zeta) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (i : Fin 3) : 0 < value (substrateNumerator p i) u v := by
  rw [value_substrate]
  fin_cases i
  · simpa using pow_pos hv 2
  · exact mul_pos (mul_pos (mul_pos ha hz) hu) hv
  · exact mul_pos (mul_pos (mul_pos ha hb) (pow_pos hz 2)) (pow_pos hu 2)

private theorem denominator_positive {n : Fin 4 → ℕ} (m : Mechanisms n)
    (hm : IsAdmissible m) (Etot Ftot Stot : ℝ) (hE : 0 < Etot) (hF : 0 < Ftot)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    0 < value (denominator (parameters m Etot Ftot Stot)) u v := by
  let p := parameters m Etot Ftot Stot
  obtain ⟨ha, hb, he0, he1, he2, hf0, hf1, hf2⟩ := parameter_signs m hm Etot Ftot Stot hE hF
  have hN := numerator_positive p ha hb (div_pos hE hF) u v hu hv
  have he : ∀ i, 0 ≤ p.epsilon i := by
    intro i
    fin_cases i
    · exact he0.le
    · exact he1.le
    · exact he2
  have hf : ∀ i, 0 ≤ p.phi i := by
    intro i
    fin_cases i
    · exact hf0
    · exact hf1.le
    · exact hf2.le
  have hA (i : Fin 2) : 0 ≤ value (bindingNumerator p i) u v := by
    rw [value_binding]
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg _ (hN j).le
    split_ifs with h
    · exact he j
    · exact hf j
  rw [value_denominator]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (Finset.sum_pos (fun i _ => hN i) (by simp))
      (mul_nonneg hu.le (hA 0))) (mul_nonneg hv.le (hA 1))

private theorem complex_sum {n : Fin 4 → ℕ} (m : Mechanisms n) (x : State n)
    (hx : IsSteady m x) (r : Fin 4) :
    kappaForward m r * freeEnzyme x r * x.s (sourceForm r) +
      kappaReverse m r * freeEnzyme x r * x.s (productForm r) = ∑ j, x.y r j := by
  simp only [hx.1, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, kappaForward, kappaReverse]
  ring

private theorem loop_ratios {n : Fin 4 → ℕ} (m : Mechanisms n) (hm : IsAdmissible m)
    (x : State n) (hp : IsPositive x) (hs : IsSteady m x) :
    x.s 1 = m.c 0 / m.c 2 * (x.e / x.f) * x.s 0 ∧
      x.s 2 = m.c 1 / m.c 3 * (x.e / x.f) * x.s 1 := by
  have h0 := hs.2 0
  have h2 := hs.2 2
  simp [substrateField, flux, freeEnzyme, sourceForm, productForm,
    (hm.2 0).2.2, (hm.2 1).2.2, (hm.2 2).2.2, (hm.2 3).2.2] at h0 h2
  constructor
  · field_simp [ne_of_gt (hm.2 2).2.1, ne_of_gt hp.2.2.1]
    nlinarith [h0]
  · field_simp [ne_of_gt (hm.2 3).2.1, ne_of_gt hp.2.2.1]
    nlinarith [h2]

private theorem reconstructed_complex {n : Fin 4 → ℕ} (m : Mechanisms n)
    (Etot Ftot Stot u v : ℝ) (r : Fin 4) (j : Fin (n r)) :
    (reconstruct m Etot Ftot Stot u v).y r j =
      freeEnzyme (reconstruct m Etot Ftot Stot u v) r *
        (m.a r j * (reconstruct m Etot Ftot Stot u v).s (sourceForm r) +
          m.b r j * (reconstruct m Etot Ftot Stot u v).s (productForm r)) := by
  simp only [reconstruct, value_complex, freeEnzyme]
  split_ifs <;> ring

private theorem reconstructed_sum {n : Fin 4 → ℕ} (m : Mechanisms n)
    (Etot Ftot Stot u v : ℝ) (r : Fin 4) :
    let p := parameters m Etot Ftot Stot
    (∑ j, (reconstruct m Etot Ftot Stot u v).y r j) =
      Stot * (if r < 2 then Etot * u else Ftot * v) *
        (kappaForward m r * value (substrateNumerator p (sourceForm r)) u v +
          kappaReverse m r * value (substrateNumerator p (productForm r)) u v) /
            value (denominator p) u v := by
  simp only [reconstruct, value_complex, mul_add, add_div, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, kappaForward, kappaReverse]

private theorem reconstructed_binding {n : Fin 4 → ℕ} (m : Mechanisms n)
    (Etot Ftot Stot u v : ℝ) :
    let p := parameters m Etot Ftot Stot
    let x := reconstruct m Etot Ftot Stot u v
    ((∑ j, x.y 0 j) + (∑ j, x.y 1 j) =
      Stot * u * value (bindingNumerator p 0) u v / value (denominator p) u v) ∧
    ((∑ j, x.y 2 j) + (∑ j, x.y 3 j) =
      Stot * v * value (bindingNumerator p 1) u v / value (denominator p) u v) := by
  dsimp only
  constructor <;>
    simp [reconstructed_sum, value_binding, parameters, sourceForm, productForm,
      Fin.sum_univ_succ] <;> ring

private theorem reconstructed_substrate_total {n : Fin 4 → ℕ} (m : Mechanisms n)
    (Etot Ftot Stot u v : ℝ) (hD : value (denominator (parameters m Etot Ftot Stot)) u v ≠ 0) :
    let x := reconstruct m Etot Ftot Stot u v
    (∑ i, x.s i) + (∑ r, ∑ j, x.y r j) = Stot := by
  obtain ⟨h0, h1⟩ := reconstructed_binding m Etot Ftot Stot u v
  have hy : (∑ r, ∑ j, (reconstruct m Etot Ftot Stot u v).y r j) =
      ((∑ j, (reconstruct m Etot Ftot Stot u v).y 0 j) +
        (∑ j, (reconstruct m Etot Ftot Stot u v).y 1 j)) +
      ((∑ j, (reconstruct m Etot Ftot Stot u v).y 2 j) +
        (∑ j, (reconstruct m Etot Ftot Stot u v).y 3 j)) := by
    simp [Fin.sum_univ_succ]
    ring
  dsimp only
  rw [hy, h0, h1]
  simp only [reconstruct, ← Finset.mul_sum, ← Finset.sum_div]
  rw [← add_div, ← add_div]
  apply (div_eq_iff hD).2
  rw [value_denominator]
  ring

private theorem reconstructed_positive {n : Fin 4 → ℕ} (m : Mechanisms n)
    (hm : IsAdmissible m) (Etot Ftot Stot : ℝ)
    (hE : 0 < Etot) (hF : 0 < Ftot) (hS : 0 < Stot)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    IsPositive (reconstruct m Etot Ftot Stot u v) := by
  obtain ⟨ha, hb, _⟩ := parameter_signs m hm Etot Ftot Stot hE hF
  have hD := denominator_positive m hm Etot Ftot Stot hE hF u v hu hv
  have hN := numerator_positive (parameters m Etot Ftot Stot) ha hb (div_pos hE hF) u v hu hv
  have hs (i : Fin 3) : 0 < (reconstruct m Etot Ftot Stot u v).s i :=
    div_pos (mul_pos hS (hN i)) hD
  refine ⟨hs, mul_pos hE hu, mul_pos hF hv, ?_⟩
  intro r j
  rw [reconstructed_complex]
  have he : 0 < freeEnzyme (reconstruct m Etot Ftot Stot u v) r := by
    unfold freeEnzyme
    split_ifs
    · exact mul_pos hE hu
    · exact mul_pos hF hv
  apply mul_pos he
  obtain ⟨ha, hb, hab⟩ := hm.1 r j
  rcases eq_or_lt_of_le ha with h | h
  · have hb' : 0 < m.b r j := by linarith
    rw [← h, zero_mul, zero_add]
    exact mul_pos hb' (hs (productForm r))
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hs (sourceForm r)))
      (mul_nonneg hb (hs (productForm r)).le)

private theorem reconstructed_steady {n : Fin 4 → ℕ} (m : Mechanisms n)
    (hm : IsAdmissible m) (Etot Ftot Stot u v : ℝ) (hF : Ftot ≠ 0) :
    IsSteady m (reconstruct m Etot Ftot Stot u v) := by
  refine ⟨reconstructed_complex m Etot Ftot Stot u v, ?_⟩
  have h2 : m.c 2 ≠ 0 := ne_of_gt (hm.2 2).2.1
  have h3 : m.c 3 ≠ 0 := ne_of_gt (hm.2 3).2.1
  intro i
  fin_cases i <;>
    simp [substrateField, flux, freeEnzyme, reconstruct, value_substrate, parameters,
      sourceForm, productForm, (hm.2 0).2.2, (hm.2 1).2.2, (hm.2 2).2.2, (hm.2 3).2.2] <;>
    field_simp <;> ring

private theorem numerator_homogeneous (p : Parameters) (i : Fin 3) :
    (substrateNumerator p i).IsHomogeneous 2 := by
  fin_cases i
  · exact isHomogeneous_X_pow 1 2
  · exact ((isHomogeneous_C_mul_X (p.alpha * p.zeta) 0).mul (isHomogeneous_X ℝ 1))
  · exact isHomogeneous_C_mul_X_pow (p.alpha * p.beta * p.zeta ^ 2) 0 2

private theorem binding_homogeneous (p : Parameters) (i : Fin 2) :
    (bindingNumerator p i).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun j _ => (numerator_homogeneous p j).C_mul _

private theorem quartic_degree (p : Parameters)
    (ha : 0 < p.alpha) (hb : 0 < p.beta) (hz : 0 < p.zeta)
    (he0 : 0 < p.epsilon 0) (he1 : 0 < p.epsilon 1) (he2 : 0 ≤ p.epsilon 2)
    (hf0 : 0 ≤ p.phi 0) (hf1 : 0 < p.phi 1) (hf2 : 0 < p.phi 2) (i : Fin 2) :
    (quartic p i).totalDegree = 4 := by
  let B := ∑ j, substrateNumerator p j
  let T := X 0 * bindingNumerator p 0 + X 1 * bindingNumerator p 1
  have hB : B.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun j _ => numerator_homogeneous p j
  have hT : T.IsHomogeneous 3 :=
    ((isHomogeneous_X ℝ 0).mul (binding_homogeneous p 0)).add
      ((isHomogeneous_X ℝ 1).mul (binding_homogeneous p 1))
  have he (j : Fin 3) : 0 ≤ p.epsilon j := by
    fin_cases j
    · exact he0.le
    · exact he1.le
    · exact he2
  have hf (j : Fin 3) : 0 ≤ p.phi j := by
    fin_cases j
    · exact hf0
    · exact hf1.le
    · exact hf2.le
  have hN := numerator_positive p ha hb hz 1 1 zero_lt_one zero_lt_one
  have hA0 : 0 < value (bindingNumerator p 0) 1 1 := by
    rw [value_binding]
    exact lt_of_lt_of_le (mul_pos he0 (hN 0))
      (Finset.single_le_sum (fun j _ => mul_nonneg (he j) (hN j).le) (Finset.mem_univ 0))
  have hA1 : 0 ≤ value (bindingNumerator p 1) 1 1 := by
    rw [value_binding]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hf j) (hN j).le
  have hTv : 0 < value T 1 1 := by
    simpa [T, value] using add_pos_of_pos_of_nonneg hA0 hA1
  have hTn : T ≠ 0 := by
    intro h
    have hz : value T 1 1 = 0 := by simp [h, value]
    linarith
  have hTop : (-(X i * T)).totalDegree = 4 := by
    rw [totalDegree_neg, totalDegree_mul_of_isDomain (X_ne_zero i) hTn,
      totalDegree_X, hT.totalDegree hTn]
  let L := (1 - X i) * B + T -
    C (if i = 0 then p.sigma else p.lambda) * X i * bindingNumerator p i
  have hL : L.totalDegree ≤ 3 := by
    have h1 : (1 - X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
      simpa using totalDegree_sub (1 : MvPolynomial (Fin 2) ℝ) (X i)
    have h2 := totalDegree_mul (1 - X i) B
    have h3 := totalDegree_mul (C (if i = 0 then p.sigma else p.lambda)) (X i)
    have h4 := totalDegree_mul (C (if i = 0 then p.sigma else p.lambda) * X i)
      (bindingNumerator p i)
    have h5 := totalDegree_add ((1 - X i) * B) T
    have h6 := totalDegree_sub ((1 - X i) * B + T)
      (C (if i = 0 then p.sigma else p.lambda) * X i * bindingNumerator p i)
    have h7 := hB.totalDegree_le
    have h8 := hT.totalDegree_le
    have h9 := (binding_homogeneous p i).totalDegree_le
    simp only [totalDegree_C, totalDegree_X] at h3
    dsimp only [L]
    omega
  have hq : quartic p i = -(X i * T) + L := by
    dsimp [quartic, denominator, B, T, L]
    ring
  rw [hq, totalDegree_add_eq_left_of_totalDegree_lt (by omega)]
  exact hTop

private theorem steady_reconstruct {n : Fin 4 → ℕ} (m : Mechanisms n) (hm : IsAdmissible m)
    (Etot Ftot Stot : ℝ) (hE : 0 < Etot) (hF : 0 < Ftot)
    (x : State n) (hp : IsPositive x) (hs : IsSteady m x)
    (ht : (∑ i, x.s i) + (∑ r, ∑ j, x.y r j) = Stot) :
    x = reconstruct m Etot Ftot Stot (x.e / Etot) (x.f / Ftot) := by
  let p := parameters m Etot Ftot Stot
  let u := x.e / Etot
  let v := x.f / Ftot
  have hu : 0 < u := div_pos hp.2.1 hE
  have hv : 0 < v := div_pos hp.2.2.1 hF
  have hD := denominator_positive m hm Etot Ftot Stot hE hF u v hu hv
  obtain ⟨h1, h2⟩ := loop_ratios m hm x hp hs
  have hN (i : Fin 3) : x.s i * v ^ 2 = x.s 0 * value (substrateNumerator p i) u v := by
    fin_cases i
    · simp [value_substrate]
    · change x.s 1 * v ^ 2 = x.s 0 * value (substrateNumerator p 1) u v
      rw [h1, value_substrate]
      dsimp [p, u, v, parameters]
      field_simp [ne_of_gt hE, ne_of_gt hF, ne_of_gt hp.2.2.1,
        ne_of_gt (hm.2 2).2.1]
    · change x.s 2 * v ^ 2 = x.s 0 * value (substrateNumerator p 2) u v
      rw [h2, h1, value_substrate]
      dsimp [p, u, v, parameters]
      field_simp [ne_of_gt hE, ne_of_gt hF, ne_of_gt hp.2.2.1,
        ne_of_gt (hm.2 2).2.1, ne_of_gt (hm.2 3).2.1]
  have hY (r : Fin 4) : (∑ j, x.y r j) * v ^ 2 =
      x.s 0 * freeEnzyme x r *
        (kappaForward m r * value (substrateNumerator p (sourceForm r)) u v +
          kappaReverse m r * value (substrateNumerator p (productForm r)) u v) := by
    rw [← complex_sum m x hs]
    calc
      _ = freeEnzyme x r *
          (kappaForward m r * (x.s (sourceForm r) * v ^ 2) +
            kappaReverse m r * (x.s (productForm r) * v ^ 2)) := by ring
      _ = _ := by rw [hN, hN]; ring
  have hEbind : ((∑ j, x.y 0 j) + (∑ j, x.y 1 j)) * v ^ 2 =
      x.s 0 * u * value (bindingNumerator p 0) u v := by
    rw [add_mul, hY, hY]
    simp [value_binding, Fin.sum_univ_three, p, parameters, freeEnzyme, sourceForm, productForm]
    dsimp [u]
    field_simp
    ring
  have hFbind : ((∑ j, x.y 2 j) + (∑ j, x.y 3 j)) * v ^ 2 =
      x.s 0 * v * value (bindingNumerator p 1) u v := by
    rw [add_mul, hY, hY]
    simp [value_binding, Fin.sum_univ_three, p, parameters, freeEnzyme, sourceForm, productForm]
    dsimp [v]
    field_simp
    ring
  have hscale : x.s 0 * value (denominator p) u v = Stot * v ^ 2 := by
    rw [value_denominator]
    calc
      _ = x.s 0 * (∑ i, value (substrateNumerator p i) u v) +
          x.s 0 * u * value (bindingNumerator p 0) u v +
          x.s 0 * v * value (bindingNumerator p 1) u v := by ring
      _ = ((∑ i, x.s i) + (∑ r, ∑ j, x.y r j)) * v ^ 2 := by
        rw [← hEbind, ← hFbind]
        simp only [Fin.sum_univ_three, Fin.sum_univ_four, mul_add, ← hN]
        ring
      _ = Stot * v ^ 2 := by rw [ht]
  let z := reconstruct m Etot Ftot Stot u v
  have hsub : x.s = z.s := by
    funext i
    apply (eq_div_iff (ne_of_gt hD)).2
    apply mul_right_cancel₀ (pow_ne_zero 2 (ne_of_gt hv))
    calc
      _ = (x.s i * v ^ 2) * value (denominator p) u v := by ring
      _ = (x.s 0 * value (substrateNumerator p i) u v) *
          value (denominator p) u v := by rw [hN]
      _ = (x.s 0 * value (denominator p) u v) * value (substrateNumerator p i) u v := by ring
      _ = _ := by rw [hscale]; ring
  have he : x.e = z.e := by dsimp [z, reconstruct, u]; field_simp
  have hf : x.f = z.f := by dsimp [z, reconstruct, v]; field_simp
  have hy : x.y = z.y := by
    funext r j
    rw [hs.1, reconstructed_complex]
    simp only [freeEnzyme, hsub, he, hf]
    rfl
  change x = z
  calc
    x = ⟨x.s, x.e, x.f, x.y⟩ := by cases x; rfl
    _ = ⟨z.s, z.e, z.f, z.y⟩ := by rw [hsub, he, hf, hy]
    _ = z := by cases z; rfl

private theorem conservation_iff (E S u D A : ℝ) (hE : E ≠ 0) (hD : D ≠ 0) :
    E * u + S * u * A / D = E ↔ (1 - u) * D - (S / E) * u * A = 0 := by
  have he : (S / E) * u * A = S * u * A / E := by ring
  rw [he, sub_eq_zero, eq_div_iff hE]
  constructor
  · intro h
    have hd : S * u * A / D = E - E * u := by linarith
    have hd' := (div_eq_iff hD).1 hd
    nlinarith [hd']
  · intro h
    have hd : S * u * A / D = E - E * u :=
      (div_eq_iff hD).2 (by nlinarith [h])
    linarith

private theorem reconstructed_totals_iff {n : Fin 4 → ℕ} (m : Mechanisms n)
    (hm : IsAdmissible m) (Etot Ftot Stot : ℝ) (hE : 0 < Etot) (hF : 0 < Ftot)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    let p := parameters m Etot Ftot Stot
    HasTotals (reconstruct m Etot Ftot Stot u v) Etot Ftot Stot ↔
      value (quartic p 0) u v = 0 ∧ value (quartic p 1) u v = 0 := by
  let p := parameters m Etot Ftot Stot
  let x := reconstruct m Etot Ftot Stot u v
  have hD := ne_of_gt (denominator_positive m hm Etot Ftot Stot hE hF u v hu hv)
  obtain ⟨h0, h1⟩ := reconstructed_binding m Etot Ftot Stot u v
  have hS := reconstructed_substrate_total m Etot Ftot Stot u v hD
  have heq : x.e + (∑ j, x.y 0 j) + (∑ j, x.y 1 j) = Etot ↔
      value (quartic p 0) u v = 0 := by
    rw [add_assoc, h0, value_quartic]
    change Etot * u + Stot * u * value (bindingNumerator p 0) u v /
      value (denominator p) u v = Etot ↔
      (1 - u) * value (denominator p) u v -
        (Stot / Etot) * u * value (bindingNumerator p 0) u v = 0
    exact conservation_iff Etot Stot u _ _ (ne_of_gt hE) hD
  have hfeq : x.f + (∑ j, x.y 2 j) + (∑ j, x.y 3 j) = Ftot ↔
      value (quartic p 1) u v = 0 := by
    rw [add_assoc, h1, value_quartic]
    change Ftot * v + Stot * v * value (bindingNumerator p 1) u v /
      value (denominator p) u v = Ftot ↔
      (1 - v) * value (denominator p) u v -
        (Stot / Ftot) * v * value (bindingNumerator p 1) u v = 0
    exact conservation_iff Ftot Stot v _ _ (ne_of_gt hF) hD
  exact and_congr heq (by simpa only [hS, and_true] using hfeq)

private theorem fractions_interval {n : Fin 4 → ℕ} (m : Mechanisms n)
    (hm : IsAdmissible m) (Etot Ftot Stot : ℝ) (hE : 0 < Etot) (hF : 0 < Ftot)
    (x : State n) (hp : IsPositive x) (hs : IsSteady m x) (ht : HasTotals x Etot Ftot Stot) :
    0 < x.e / Etot ∧ x.e / Etot < 1 ∧ 0 < x.f / Ftot ∧ x.f / Ftot < 1 := by
  have hy0 : 0 < ∑ j, x.y 0 j := by
    rw [← complex_sum m x hs]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (hm.2 0).1 hp.2.1) (hp.1 0))
      (mul_nonneg (mul_nonneg (reverse_nonneg m hm 0) hp.2.1.le) (hp.1 1).le)
  have hy3 : 0 < ∑ j, x.y 3 j := by
    rw [← complex_sum m x hs]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (hm.2 3).1 hp.2.2.1) (hp.1 2))
      (mul_nonneg (mul_nonneg (reverse_nonneg m hm 3) hp.2.2.1.le) (hp.1 1).le)
  have hy1 : 0 ≤ ∑ j, x.y 1 j := Finset.sum_nonneg fun j _ => (hp.2.2.2 1 j).le
  have hy2 : 0 ≤ ∑ j, x.y 2 j := Finset.sum_nonneg fun j _ => (hp.2.2.2 2 j).le
  refine ⟨div_pos hp.2.1 hE, (div_lt_one hE).2 ?_, div_pos hp.2.2.1 hF, (div_lt_one hF).2 ?_⟩
  · linarith [ht.1]
  · linarith [ht.2.1]

/-- **Two-site modification steady states as two quartic equations.** For arbitrary finite
sequential distributive mechanisms, use their linear-framework description: each intermediate
is linear in free enzyme times substrate and product, with nonnegative coefficients, positive
total substrate input and forward catalytic efficiency, and zero reverse catalytic efficiency.
The positivity condition on each coefficient pair excludes unreachable complexes. This class is
wider than the source's: for its reasonable mechanisms every substrate coefficient is positive and
a mechanism's product coefficients are all positive or all zero (Materials and methods, "Derivation
of Eq 10"). The source does not prove the statement for the wider class.
All three conserved totals are positive.

Zero substrate formation gives the two loop-flux ratios. Substrate conservation gives the
displayed rational reconstruction, with positive denominator. Enzyme conservation is equivalent
to the two displayed polynomials of total degree exactly four, including the strongly
irreversible cases. Reconstruction and taking free-enzyme fractions are inverse bijections
between positive steady states and roots in `(0,1)²`; every individual complex is recovered
using its own fixed linear-framework coefficients. The four mandatory binding parameters are
positive, and the two optional ones vanish precisely in the indicated no-product-input cases.
The total ratios satisfy `λ = σζ`.

Equality of the two sets' cardinalities also gives the source's one-solution (monostability)
and three-solution (bistability) counting convention. It does not assert a dynamical stability
criterion from the polynomial reduction alone.

Source: K.-M. Nam, B. M. Gyori, S. V. Amethyst, D. J. Bates, J. Gunawardena,
"Robustness and parameter geography in post-translational modification systems",
PLoS Computational Biology 16(5) (2020), e1007573, Results, "Steady-state polynomial equations"
(Eqs. 2–10), "The strongly irreversible case", and Materials and methods, "Derivation of Eq 10".
https://doi.org/10.1371/journal.pcbi.1007573 -/
public theorem steadyStates_equiv_quartic_roots {n : Fin 4 → ℕ} (m : Mechanisms n)
    (hm : IsAdmissible m) (Etot Ftot Stot : ℝ)
    (hE : 0 < Etot) (hF : 0 < Ftot) (hS : 0 < Stot) :
    let p := parameters m Etot Ftot Stot
    (0 < p.alpha ∧ 0 < p.beta ∧
      0 < p.epsilon 0 ∧ 0 < p.epsilon 1 ∧ 0 ≤ p.epsilon 2 ∧
      0 ≤ p.phi 0 ∧ 0 < p.phi 1 ∧ 0 < p.phi 2) ∧
    (p.lambda = p.sigma * p.zeta) ∧
    (p.epsilon 2 = 0 ↔ StronglyIrreversible m 1) ∧
    (p.phi 0 = 0 ↔ StronglyIrreversible m 2) ∧
    (∀ i, (quartic p i).totalDegree = 4) ∧
    (∀ u v : ℝ, 0 < u → 0 < v → 0 < value (denominator p) u v) ∧
    (∀ x : State n, IsPositive x → IsSteady m x →
      x.s 1 = p.alpha * (x.e / x.f) * x.s 0 ∧
      x.s 2 = p.beta * (x.e / x.f) * x.s 1 ∧
      (∀ r, kappaForward m r * freeEnzyme x r * x.s (sourceForm r) +
        kappaReverse m r * freeEnzyme x r * x.s (productForm r) = ∑ j, x.y r j) ∧
      ((∑ i, x.s i) + (∑ r, ∑ j, x.y r j) = Stot →
        x = reconstruct m Etot Ftot Stot (x.e / Etot) (x.f / Ftot))) ∧
    (∀ u v : ℝ, 0 < u → u < 1 → 0 < v → v < 1 →
      (IsPositive (reconstruct m Etot Ftot Stot u v) ∧
        IsSteady m (reconstruct m Etot Ftot Stot u v) ∧
        HasTotals (reconstruct m Etot Ftot Stot u v) Etot Ftot Stot ↔
        value (quartic p 0) u v = 0 ∧ value (quartic p 1) u v = 0)) ∧
    Set.BijOn (fun x : State n => (x.e / Etot, x.f / Ftot))
      (positiveSteadyStates m Etot Ftot Stot) (positiveRoots p) ∧
    ((positiveSteadyStates m Etot Ftot Stot).encard = (positiveRoots p).encard)
    := by
  let p := parameters m Etot Ftot Stot
  have hparams := parameter_signs m hm Etot Ftot Stot hE hF
  obtain ⟨ha, hb, he0, he1, he2, hf0, hf1, hf2⟩ := hparams
  have hratio : p.lambda = p.sigma * p.zeta := by
    dsimp [p, parameters]
    field_simp
  have hirE : p.epsilon 2 = 0 ↔ StronglyIrreversible m 1 := by
    simpa [p, parameters, ne_of_gt hE] using reverse_zero_iff m hm 1
  have hirF : p.phi 0 = 0 ↔ StronglyIrreversible m 2 := by
    simpa [p, parameters, ne_of_gt hF] using reverse_zero_iff m hm 2
  have hdegree (i : Fin 2) : (quartic p i).totalDegree = 4 :=
    quartic_degree p ha hb (div_pos hE hF) he0 he1 he2 hf0 hf1 hf2 i
  have hden (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < value (denominator p) u v :=
    denominator_positive m hm Etot Ftot Stot hE hF u v hu hv
  have hrecon (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      IsPositive (reconstruct m Etot Ftot Stot u v) ∧
        IsSteady m (reconstruct m Etot Ftot Stot u v) ∧
        HasTotals (reconstruct m Etot Ftot Stot u v) Etot Ftot Stot ↔
      value (quartic p 0) u v = 0 ∧ value (quartic p 1) u v = 0 := by
    rw [and_iff_right (reconstructed_positive m hm Etot Ftot Stot hE hF hS u v hu hv),
      and_iff_right (reconstructed_steady m hm Etot Ftot Stot u v (ne_of_gt hF))]
    exact reconstructed_totals_iff m hm Etot Ftot Stot hE hF u v hu hv
  have hmap : Set.MapsTo (fun x : State n => (x.e / Etot, x.f / Ftot))
      (positiveSteadyStates m Etot Ftot Stot) (positiveRoots p) := by
    intro x hx
    obtain ⟨hp, hs, ht⟩ := hx
    obtain ⟨hu, hu1, hv, hv1⟩ := fractions_interval m hm Etot Ftot Stot hE hF x hp hs ht
    refine ⟨hu, hu1, hv, hv1, ?_⟩
    apply (reconstructed_totals_iff m hm Etot Ftot Stot hE hF _ _ hu hv).1
    rw [← steady_reconstruct m hm Etot Ftot Stot hE hF x hp hs ht.2.2]
    exact ht
  have hinj : Set.InjOn (fun x : State n => (x.e / Etot, x.f / Ftot))
      (positiveSteadyStates m Etot Ftot Stot) := by
    intro x hx y hy hxy
    have hx' := steady_reconstruct m hm Etot Ftot Stot hE hF x hx.1 hx.2.1 hx.2.2.2.2
    have hy' := steady_reconstruct m hm Etot Ftot Stot hE hF y hy.1 hy.2.1 hy.2.2.2.2
    calc
      x = reconstruct m Etot Ftot Stot (x.e / Etot) (x.f / Ftot) := hx'
      _ = reconstruct m Etot Ftot Stot (y.e / Etot) (y.f / Ftot) := by
        have heq : x.e / Etot = y.e / Etot := congrArg Prod.fst hxy
        have hfq : x.f / Ftot = y.f / Ftot := congrArg Prod.snd hxy
        rw [heq, hfq]
      _ = y := hy'.symm
  have hsurj : Set.SurjOn (fun x : State n => (x.e / Etot, x.f / Ftot))
      (positiveSteadyStates m Etot Ftot Stot) (positiveRoots p) := by
    intro z hz
    refine ⟨reconstruct m Etot Ftot Stot z.1 z.2,
      (hrecon z.1 z.2 hz.1 hz.2.2.1).2 hz.2.2.2.2, ?_⟩
    simp [reconstruct, ne_of_gt hE, ne_of_gt hF]
  have hbij : Set.BijOn (fun x : State n => (x.e / Etot, x.f / Ftot))
      (positiveSteadyStates m Etot Ftot Stot) (positiveRoots p) := ⟨hmap, hinj, hsurj⟩
  refine ⟨⟨ha, hb, he0, he1, he2, hf0, hf1, hf2⟩, hratio, hirE, hirF, hdegree, hden, ?_, ?_, hbij,
    Set.encard_congr hbij.equiv⟩
  · intro x hp hs
    obtain ⟨h1, h2⟩ := loop_ratios m hm x hp hs
    exact ⟨h1, h2, complex_sum m x hs,
      steady_reconstruct m hm Etot Ftot Stot hE hF x hp hs⟩
  · intro u v hu _ hv _
    exact hrecon u v hu hv

end

end WantedExt.Biology.TwoSiteModificationQuarticsWanted
