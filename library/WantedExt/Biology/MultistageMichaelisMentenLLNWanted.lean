/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticCRNLLN

/-!
# Law of large numbers for multistage Michaelis–Menten kinetics

The multistage Michaelis–Menten mechanism has `q + 1` enzyme–substrate complexes. Substrate and
product counts are of order `N`, complex and free-enzyme counts are of order one, the binding rate
is unscaled, and every other rate is multiplied by `N`. Ganguly–KhudaBukhsh (2027)'s functional law
of large numbers averages the fast complex counts and gives a two-dimensional Michaelis–Menten ODE.

## References

* [A. Ganguly and W. R. KhudaBukhsh, *Statistical inference for a multiscale stochastic model of
enzyme kinetics via propagation of chaos*](https://doi.org/10.1016/j.spa.2026.105122)
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace WantedExt.Biology.MultistageMichaelisMentenLLNWanted

open MathlibExt.Biology.Dynamics
open MathlibExt.Biology.Dynamics.StochasticCRNLLN
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- Species retained after eliminating free enzyme with the enzyme conservation law: the
`q + 1` intermediate complexes, substrate and product. -/
inductive Species (q : ℕ) where
  | complex (i : Fin (q + 1))
  | substrate
  | product
  deriving DecidableEq, Fintype

/-- Reactions of a multistage Michaelis–Menten mechanism with `q + 1` complexes: binding and
unbinding at the first complex, `q` forward and backward intermediate steps, and catalysis. -/
inductive Reaction (q : ℕ) where
  | binding
  | unbinding
  | forward (i : Fin q)
  | backward (i : Fin q)
  | catalysis
  deriving DecidableEq, Fintype

/-- Positive stochastic rate constants for a multistage Michaelis–Menten mechanism. `forward i`
and `backward i` are the rates between complexes `i` and `i + 1` (zero-based indices).

Ganguly–KhudaBukhsh (2027) describe reaction rates as nonnegative in their model statement, but
Lemma 3.2 invokes Appendix B, whose stationary-distribution lemma assumes every rate is positive;
its displayed constants also divide by these rates. The positivity fields record the assumptions
used by that proof. -/
structure Rates (q : ℕ) where
  /-- Binding rate `κ₁`. -/
  binding : ℝ
  /-- Unbinding rate `κ₋₁`. -/
  unbinding : ℝ
  /-- Forward rates `κ₂, …, κᵣ`, where `r = q + 1`. -/
  forward : Fin q → ℝ
  /-- Backward rates `κ₋₂, …, κ₋ᵣ`. -/
  backward : Fin q → ℝ
  /-- Catalytic rate `κ_P`. -/
  catalytic : ℝ
  binding_pos : 0 < binding
  unbinding_pos : 0 < unbinding
  forward_pos : ∀ i, 0 < forward i
  backward_pos : ∀ i, 0 < backward i
  catalytic_pos : 0 < catalytic

/-- The reaction network after free enzyme is eliminated using its conserved total. -/
def reactionNetwork (q : ℕ) : ReactionNetwork (Species q) (Reaction q) where
  src := fun r s => match r, s with
    | .binding, .substrate => 1
    | .unbinding, .complex j => if j = 0 then 1 else 0
    | .forward i, .complex j => if j = i.castSucc then 1 else 0
    | .backward i, .complex j => if j = i.succ then 1 else 0
    | .catalysis, .complex j => if j = Fin.last q then 1 else 0
    | _, _ => 0
  prod := fun r s => match r, s with
    | .binding, .complex j => if j = 0 then 1 else 0
    | .unbinding, .substrate => 1
    | .forward i, .complex j => if j = i.succ then 1 else 0
    | .backward i, .complex j => if j = i.castSucc then 1 else 0
    | .catalysis, .product => 1
    | _, _ => 0

/-- Number of bound enzyme molecules, the sum of all complex counts. -/
def boundEnzyme {q : ℕ} (x : Species q → ℕ) : ℕ :=
  ∑ i, x (.complex i)

/-- The scaled family of Ganguly–KhudaBukhsh (2027) is indexed here by `n : ℕ` with system
size `N = n + 1`, avoiding a zero denominator. Binding is unscaled; unbinding, intermediate
transitions and catalysis are multiplied by `N`. The substrate count itself is order `N`, so binding
also has order-`N` propensity. Truncated subtraction gives the free-enzyme count
`J - boundEnzyme x`. -/
noncomputable def modelPropensity {q : ℕ} (p : Rates q) (J n : ℕ) (r : Reaction q)
    (x : Species q → ℕ) : ℝ :=
  let N : ℝ := n + 1
  match r with
  | .binding => p.binding * x .substrate * ((J - boundEnzyme x : ℕ) : ℝ)
  | .unbinding => N * p.unbinding * x (.complex 0)
  | .forward i => N * p.forward i * x (.complex i.castSucc)
  | .backward i => N * p.backward i * x (.complex i.succ)
  | .catalysis => N * p.catalytic * x (.complex (Fin.last q))

/-- The stochastic reaction network at system size `N = n + 1`. -/
noncomputable def stochasticModel {q : ℕ} (p : Rates q) (J n : ℕ) :
    StochasticCRN (Species q) (Reaction q) where
  network := reactionNetwork q
  propensity := modelPropensity p J n
  propensity_nonneg r x := by
    cases r with
    | binding =>
        simp only [modelPropensity]
        exact mul_nonneg (mul_nonneg p.binding_pos.le (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    | unbinding =>
        have := p.unbinding_pos
        simp only [modelPropensity]
        positivity
    | forward i =>
        have := p.forward_pos i
        simp only [modelPropensity]
        positivity
    | backward i =>
        have := p.backward_pos i
        simp only [modelPropensity]
        positivity
    | catalysis =>
        have := p.catalytic_pos
        simp only [modelPropensity]
        positivity
  propensity_eq_zero r x h := by
    cases r with
    | binding =>
        have hx : x .substrate = 0 := by
          by_contra hx
          apply h
          intro s
          cases s with
          | complex j => simp [reactionNetwork]
          | substrate => simpa [reactionNetwork] using Nat.one_le_iff_ne_zero.mpr hx
          | product => simp [reactionNetwork]
        simp [modelPropensity, hx]
    | unbinding =>
        have hx : x (.complex 0) = 0 := by
          by_contra hx
          apply h
          intro s
          cases s with
          | complex j =>
              simp only [reactionNetwork]
              split_ifs with hj
              · subst j
                exact Nat.one_le_iff_ne_zero.mpr hx
              · exact Nat.zero_le _
          | substrate => simp [reactionNetwork]
          | product => simp [reactionNetwork]
        simp [modelPropensity, hx]
    | forward i =>
        have hx : x (.complex i.castSucc) = 0 := by
          by_contra hx
          apply h
          intro s
          cases s with
          | complex j =>
              simp only [reactionNetwork]
              split_ifs with hj
              · subst j
                exact Nat.one_le_iff_ne_zero.mpr hx
              · exact Nat.zero_le _
          | substrate => simp [reactionNetwork]
          | product => simp [reactionNetwork]
        simp [modelPropensity, hx]
    | backward i =>
        have hx : x (.complex i.succ) = 0 := by
          by_contra hx
          apply h
          intro s
          cases s with
          | complex j =>
              simp only [reactionNetwork]
              split_ifs with hj
              · subst j
                exact Nat.one_le_iff_ne_zero.mpr hx
              · exact Nat.zero_le _
          | substrate => simp [reactionNetwork]
          | product => simp [reactionNetwork]
        simp [modelPropensity, hx]
    | catalysis =>
        have hx : x (.complex (Fin.last q)) = 0 := by
          by_contra hx
          apply h
          intro s
          cases s with
          | complex j =>
              simp only [reactionNetwork]
              split_ifs with hj
              · subst j
                exact Nat.one_le_iff_ne_zero.mpr hx
              · exact Nat.zero_le _
          | substrate => simp [reactionNetwork]
          | product => simp [reactionNetwork]
        simp [modelPropensity, hx]

/-- The scaled substrate–product vector `(X_S / N, X_P / N)` at system size `N = n + 1`. -/
noncomputable def slowScaled {q : ℕ} (n : ℕ) (x : Species q → ℕ) : Fin 2 → ℝ :=
  fun i => if i = 0 then (x .substrate : ℝ) / (n + 1) else (x .product : ℝ) / (n + 1)

/-- Deterministic initial slow counts converging after scaling to a nonnegative vector. Zero
coordinates are allowed, as in Theorem 3.1 and Assumption 3.1 of Ganguly–KhudaBukhsh (2027). -/
def HasDeterministicInitial {q : ℕ} {Ω : Type*} (X : ℕ → Ω → ℝ → Species q → ℕ)
    (z₀ : Fin 2 → ℝ) : Prop :=
  (∀ i, 0 ≤ z₀ i) ∧ ∃ x₀ : ℕ → Fin 2 → ℕ,
    (∀ n ω i, slowScaled n (X n ω 0) i = (x₀ n i : ℝ) / (n + 1)) ∧
      Tendsto (fun n i => (x₀ n i : ℝ) / (n + 1)) atTop (𝓝 z₀)

/-- The backward recursion for `a₂, …, aᵣ`, indexed from zero. The first clause is the terminal
value `aᵣ = (κ₋ᵣ + κ_P) / κᵣ`; the second is the recursion for consecutive indices. -/
def IsEffectiveRecursion {q : ℕ} (p : Rates q) (a : Fin q → ℝ) : Prop :=
  (∀ i : Fin q, i.val + 1 = q → a i = (p.backward i + p.catalytic) / p.forward i) ∧
    ∀ i j : Fin q, j.val = i.val + 1 →
      a i = (p.backward i + p.forward j) / p.forward i -
        p.backward j / (a j * p.forward i)

/-- Product `∏_{j < m} a_{j+2}^{-1}`. Values with `j ≥ q` are ignored; the theorem only uses
`m ≤ q`. -/
noncomputable def inversePrefix {q : ℕ} (a : Fin q → ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, if h : j < q then (a ⟨j, h⟩)⁻¹ else 1

/-- The constants `c₁, c₂, c₃` of Ganguly–KhudaBukhsh (2027). -/
noncomputable def effectiveConstants {q : ℕ} (p : Rates q) (a : Fin q → ℝ) : Fin 3 → ℝ :=
  ![1 + ∑ i : Fin q, inversePrefix a (i.val + 1),
    p.unbinding / p.binding + p.catalytic / p.binding * inversePrefix a q,
    p.catalytic * inversePrefix a q]

/-- Effective multistage Michaelis–Menten rate `J c₃ y / (c₁ y + c₂)`. -/
noncomputable def effectiveRate {q : ℕ} (p : Rates q) (J : ℕ) (a : Fin q → ℝ) (y : ℝ) : ℝ :=
  let c := effectiveConstants p a
  J * c 2 * y / (c 0 * y + c 1)

/-- Stationary probability for one enzyme to occupy complex `i`. This is the continuous extension
at substrate level zero of the probabilities in Ganguly–KhudaBukhsh (2027), Lemma 3.2. -/
noncomputable def complexProbability {q : ℕ} (p : Rates q) (a : Fin q → ℝ) (y : ℝ)
    (i : Fin (q + 1)) : ℝ :=
  y / (effectiveConstants p a 0 * y + effectiveConstants p a 1) * inversePrefix a i.val

/-- Multinomial stationary weight of a vector of complex counts. States whose total exceeds the
conserved enzyme count have weight zero; the remaining category is free enzyme. -/
noncomputable def stationaryWeight {q : ℕ} (p : Rates q) (J : ℕ) (a : Fin q → ℝ) (y : ℝ)
    (z : Fin (q + 1) → ℕ) : ℝ :=
  if _h : ∑ i, z i ≤ J then
    (J.factorial : ℝ) / ((J - ∑ i, z i).factorial * ∏ i, (z i).factorial) *
      (1 - ∑ i, complexProbability p a y i) ^ (J - ∑ i, z i) *
        ∏ i, complexProbability p a y i ^ z i
  else 0

/-- The limiting substrate–product path solves `Z_S' = -h(Z_S)` and `Z_P' = h(Z_S)`, starts at
`z₀`, and remains nonnegative. -/
def IsLimitODE {q : ℕ} (p : Rates q) (J : ℕ) (a : Fin q → ℝ) (z₀ : Fin 2 → ℝ)
    (Z : ℝ → Fin 2 → ℝ) : Prop :=
  Z 0 = z₀ ∧ (∀ t, 0 ≤ t → ∀ i, 0 ≤ Z t i) ∧
    ∀ t, 0 ≤ t →
      HasDerivAt (fun s => Z s 0) (-effectiveRate p J a (Z t 0)) t ∧
        HasDerivAt (fun s => Z s 1) (effectiveRate p J a (Z t 0)) t

/-- Integral of a test function against the occupation measure of the fast complex-count path. -/
noncomputable def occupationIntegral {q : ℕ} (X : ℝ → Species q → ℕ)
    (f : (Fin (q + 1) → ℕ) → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, f (fun i => X t (.complex i)) t

/-- Integral of a test function against the averaged occupation measure
`π_{Z_S(t)}(dz) dt`. The finite sum ranges over all coordinatewise enzyme-count bounds; weights
outside the conserved-total simplex vanish. -/
noncomputable def limitOccupationIntegral {q : ℕ} (p : Rates q) (J : ℕ) (a : Fin q → ℝ)
    (Z : ℝ → Fin 2 → ℝ) (f : (Fin (q + 1) → ℕ) → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∑ z : Fin (q + 1) → Fin (J + 1),
    stationaryWeight p J a (Z t 0) (fun i => z i) * f (fun i => z i) t

/-- **Functional law of large numbers for multistage Michaelis–Menten kinetics.** Fix `q + 1`
intermediate complexes, positive reaction rates, and a deterministic total enzyme count `J`
independent of system size. At size `N = n + 1`, substrate and product counts are divided by `N`;
complex and free-enzyme counts are unscaled; binding has its original rate and every other rate is
multiplied by `N`; time is unchanged. The unit-rate Poisson clocks are mutually independent and
independent of the initial state, and they drive chain paths of this family. The bound-enzyme
count is almost surely at most the fixed total `J` at every nonnegative time.

If the scaled deterministic substrate–product initial states converge to `z₀ ∈ ℝ₊²` (zero
coordinates included), then there are constants satisfying Ganguly–KhudaBukhsh's backward
recursion and a nonnegative limit path `Z` solving
`Z_S' = -J c₃ Z_S / (c₁ Z_S + c₂)` and
`Z_P' = J c₃ Z_S / (c₁ Z_S + c₂)`. On every finite positive time interval, the slow path converges
uniformly in probability to `Z`, and the fast-state occupation measures converge weakly in
probability to `π_{Z_S(t)}(dz) dt`; weak convergence is stated by bounded continuous test
functions.

The planned page writes the initial limit as strictly positive and describes `J` only as conserved
and order one. Ganguly–KhudaBukhsh (2027), Theorem 3.1 and Assumption 3.1, instead allow a
nonnegative initial limit and require `J` to be deterministic and independent of `n`; this
declaration follows them. Ganguly–KhudaBukhsh describe rates as nonnegative, but the proof of
Lemma 3.2 invokes Appendix B's stationary-distribution lemma for positive rates, so positivity is
included here.

Source: A. Ganguly and W. R. KhudaBukhsh, *Statistical inference for a multiscale stochastic model
of enzyme kinetics via propagation of chaos*, Stochastic Processes and their Applications 203
(2027), 105122, Section 2 (the model, equations (5)–(7)); Section 3, scaling (11), Assumption 3.1,
Lemma 3.2, Theorem 3.1 and equations (27), (30)–(31),
https://doi.org/10.1016/j.spa.2026.105122. Numbering as in arXiv:2409.06565v5. -/
public theorem_wanted law_of_large_numbers
    {q : ℕ} (p : Rates q) (J : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (Y : ℕ → Reaction q → ℝ≥0 → Ω → ℕ)
    (X : ℕ → Ω → ℝ → Species q → ℕ) (z₀ : Fin 2 → ℝ)
    (hY : ∀ n r, IsPoissonProcess (Y n r) 1 μ)
    (hYindep : ∀ n, iIndepFun (fun r ω t => Y n r t ω) μ)
    (hYinitIndep : ∀ n,
      IndepFun (fun ω => X n ω 0) (fun ω r t => Y n r t ω) μ)
    (hchain : ∀ n, ∀ᵐ ω ∂μ,
      IsChainPath (stochasticModel p J n) (fun r t => Y n r t ω) (X n ω))
    (hJ : ∀ n, ∀ᵐ ω ∂μ, ∀ t, 0 ≤ t → boundEnzyme (X n ω t) ≤ J)
    (hinit : HasDeterministicInitial X z₀) :
    ∃ (a : Fin q → ℝ) (Z : ℝ → Fin 2 → ℝ),
      IsEffectiveRecursion p a ∧ IsLimitODE p J a z₀ Z ∧
        ∀ T, 0 < T →
          (∀ ε, 0 < ε → Tendsto (fun n => μ {ω | ∃ t ∈ Icc 0 T,
            ε ≤ ∑ i, |slowScaled n (X n ω t) i - Z t i|}) atTop (𝓝 0)) ∧
          ∀ f : (Fin (q + 1) → ℕ) → ℝ → ℝ,
            (∀ z, ContinuousOn (f z) (Icc 0 T)) →
            Bornology.IsBounded (Set.range fun zt : (Fin (q + 1) → ℕ) × Set.Icc 0 T =>
              f zt.1 zt.2) →
            ∀ ε, 0 < ε → Tendsto (fun n => μ {ω |
              ε ≤ |occupationIntegral (X n ω) f T - limitOccupationIntegral p J a Z f T|})
              atTop (𝓝 0)

end WantedExt.Biology.MultistageMichaelisMentenLLNWanted
