/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasi-steady-state manifolds as sliding modes of the tropicalized dynamics

For a pruned binomial fast flux `ν (M₁ - M₂) / Q` with positive binomial coefficients,
distinct numerator exponents, a nonzero fast direction `ν`, and positive coefficients
of the common polynomial denominator `Q`, the fast equilibrium equation, the monomial
balance equation, the maximum-tie tropical variety, and an affine hyperplane in
logarithmic coordinates all coincide. Under these hypotheses, strict normal attraction
of the smooth fast system implies attracting Filippov sliding of its tropicalization.
Sliding does not imply continued smooth tracking: an explicit rational system has a
smooth trajectory that exits a positive log-distance tolerance while a tropical sliding
trajectory continues.

## Main definitions

* `BinomialFastSystem`: a binomial fast flux with a common polynomial denominator.
* `monomial`, `monomialScore`: monomial evaluation and its logarithmic magnitude.
* `normal`, `normalComponent`: the normal covector and pairing with it.
* `balanceHyperplane`, `balanceSet`, `tropicalVariety`: the three coinciding sets.
* `denominator`, `denominatorScore`: the common denominator and its tropicalization.
* `smoothFast`, `tropicalBranch`: the smooth fast field and its tropical branches.
* `IsNormallyAttracting`, `HasAttractingSliding`, `IsSlidingSolution`: stability,
  sliding, and sliding solutions.
* `exampleDomain`, `exampleSmooth`, `exampleBranch`, `exampleSmoothTrace`,
  `exampleSlidingTrace`: the explicit converse-failure example.

## Main results

* `binomial_qss_sliding_and_converse_failure`: the three-clause theorem above.

## References

* V. Noel, D. Grigoriev, S. Vakulenko and O. Radulescu, "Tropical Geometries and
  Dynamics of Biochemical Networks Application to Hybrid Cell Cycle Models",
  Electronic Notes in Theoretical Computer Science 284 (2012), 75–91, Theorem 1
  (the first two clauses, in the source's general QE/QSS setting),
  https://doi.org/10.1016/j.entcs.2012.05.016;
  arXiv:1109.4085, https://doi.org/10.48550/arXiv.1109.4085. The fast-system
  formulation and the explicit example of the third clause are not in the source.
-/

@[expose] public section

namespace WantedExt.Biology.QuasiSteadyStateSlidingModesWanted

/-- A binomial fast flux in direction `ν`, with a common polynomial denominator.
A single QSS equation uses a coordinate direction; a reversible QE reaction uses its
stoichiometric direction. Slow contributions are frozen in this fast subsystem. -/
structure BinomialFastSystem (n m : ℕ) where
  c₁ : ℝ
  c₂ : ℝ
  α : Fin n → ℕ
  β : Fin n → ℕ
  ν : Fin n → ℝ
  b : Fin (m + 1) → ℝ
  γ : Fin (m + 1) → Fin n → ℕ

/-- Evaluation of a monomial on concentration coordinates. -/
def monomial {n : ℕ} (c : ℝ) (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  c * ∏ i, x i ^ α i

/-- Logarithmic magnitude of a positive monomial. -/
noncomputable def monomialScore {n : ℕ} (c : ℝ) (α : Fin n → ℕ)
    (u : Fin n → ℝ) : ℝ :=
  Real.log c + ∑ i, (α i : ℝ) * u i

/-- Normal covector of the binomial balance hyperplane. -/
def normal {n m : ℕ} (s : BinomialFastSystem n m) : Fin n → ℝ :=
  fun i => (s.α i : ℝ) - (s.β i : ℝ)

/-- Pairing with the normal covector, in logarithmic coordinates. -/
def normalComponent {n m : ℕ} (s : BinomialFastSystem n m) (v : Fin n → ℝ) : ℝ :=
  ∑ i, normal s i * v i

/-- The set of logarithmic coordinates `u` where the two logarithmic monomial magnitudes balance, `⟨α - β, u⟩ = log c₂ - log c₁` (an affine hyperplane when `α ≠ β`). -/
noncomputable def balanceHyperplane {n m : ℕ} (s : BinomialFastSystem n m) :
    Set (Fin n → ℝ) :=
  {u | normalComponent s u = Real.log s.c₂ - Real.log s.c₁}

/-- The QE/QSS balance equation pulled back from positive concentrations by `exp`. -/
noncomputable def balanceSet {n m : ℕ} (s : BinomialFastSystem n m) : Set (Fin n → ℝ) :=
  {u | monomial s.c₁ s.α (fun i => Real.exp (u i)) =
    monomial s.c₂ s.β (fun i => Real.exp (u i))}

/-- Maximum ties of the two distinct terms of the pruned binomial. -/
noncomputable def tropicalVariety {n m : ℕ} (s : BinomialFastSystem n m) :
    Set (Fin n → ℝ) :=
  {u | monomialScore s.c₁ s.α u =
      max (monomialScore s.c₁ s.α u) (monomialScore s.c₂ s.β u) ∧
    monomialScore s.c₂ s.β u =
      max (monomialScore s.c₁ s.α u) (monomialScore s.c₂ s.β u)}

/-- The common denominator evaluated on positive concentrations. -/
noncomputable def denominator {n m : ℕ} (s : BinomialFastSystem n m)
    (u : Fin n → ℝ) : ℝ :=
  ∑ k, monomial (s.b k) (s.γ k) (fun i => Real.exp (u i))

/-- Maximum logarithmic magnitude of the nonempty finite denominator support. -/
noncomputable def denominatorScore {n m : ℕ} (s : BinomialFastSystem n m)
    (u : Fin n → ℝ) : ℝ :=
  sSup (Set.range fun k => monomialScore (s.b k) (s.γ k) u)

/-- Smooth fast field in log coordinates, including the factor `1 / x_i`. -/
noncomputable def smoothFast {n m : ℕ} (s : BinomialFastSystem n m)
    (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => s.ν i *
    (monomial s.c₁ s.α (fun j => Real.exp (u j)) -
      monomial s.c₂ s.β (fun j => Real.exp (u j))) /
    (denominator s u * Real.exp (u i))

/-- The two extensions of the tropical fast field to the switching hyperplane.
`true` is the side where the positive monomial dominates, `false` the negative side. -/
noncomputable def tropicalBranch {n m : ℕ} (s : BinomialFastSystem n m)
    (positive : Bool) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (if positive then s.ν i else -s.ν i) *
    Real.exp ((if positive then monomialScore s.c₁ s.α u else monomialScore s.c₂ s.β u) -
      denominatorScore s u - u i)

/-- Strict normal attraction of the smooth fast equilibria: the derivative of their normal
velocity under a normal displacement is negative. This is a smooth linearization condition,
not a condition imposed on the tropical branches. -/
noncomputable def IsNormallyAttracting {n m : ℕ} (s : BinomialFastSystem n m) : Prop :=
  ∀ u ∈ balanceHyperplane s, ∃ rate : ℝ, rate < 0 ∧
    HasDerivAt (fun t : ℝ => normalComponent s
      (smoothFast s (fun i => u i + t * normal s i))) rate 0

/-- Attracting Filippov sliding: the two limiting fields point inward, and a strictly
interior convex combination has zero normal component at every point of the hyperplane. -/
noncomputable def HasAttractingSliding {n m : ℕ} (s : BinomialFastSystem n m) : Prop :=
  ∀ u ∈ balanceHyperplane s,
    0 < normalComponent s (tropicalBranch s false u) ∧
    normalComponent s (tropicalBranch s true u) < 0 ∧
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      normalComponent s ((1 - θ) • tropicalBranch s false u +
        θ • tropicalBranch s true u) = 0

/-- A sliding solution on a finite interval, with a genuine differential equation for an
interior convex combination of the two limiting fields. -/
def IsSlidingSolution {n : ℕ} (H : Set (Fin n → ℝ))
    (Fneg Fpos : (Fin n → ℝ) → Fin n → ℝ) (z : ℝ → Fin n → ℝ) (T : ℝ) : Prop :=
  ContinuousOn z (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, z t ∈ H) ∧
    ∀ t ∈ Set.Ioo 0 T, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt z ((1 - θ) • Fneg (z t) + θ • Fpos (z t)) t

/-- Positive domain on which `y/4` is dominated by the constant monomial at level `log 2`. -/
def exampleDomain : Set (Fin 2 → ℝ) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < 2}

/-- A rational biochemical field with unit denominators: `x' = 1 - x + y/4`, `y' = 1`. -/
noncomputable def exampleSmooth (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then 1 - x 0 + x 1 / 4 else 1

/-- Tropical branches of `exampleSmooth`, in log coordinates on `exampleDomain`.
`true` selects the positive monomial `1`, `false` the negative monomial `-x`.
Pruning the dominated `y/4` leaves the stable fast binomial `1 - x`. -/
noncomputable def exampleBranch (positive : Bool) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then (if positive then Real.exp (-u 0) else -1)
    else Real.exp (-u 1)

/-- An explicit smooth concentration trajectory `t ↦ (x, y) = (1 + t/4, 1 + t)` starting on `x = 1`. -/
noncomputable def exampleSmoothTrace (t : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then 1 + t / 4 else 1 + t

/-- An explicit tropical sliding trajectory, in logarithmic coordinates: `t ↦ u = (0, log (1 + t))`. -/
noncomputable def exampleSlidingTrace (t : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then 0 else Real.log (1 + t)

/-- A monomial evaluated on `exp` of log coordinates is its coefficient times `exp`
of the exponent pairing. -/
private theorem monomial_exp_eq {n : ℕ} (c : ℝ) (α : Fin n → ℕ) (u : Fin n → ℝ) :
    monomial c α (fun i => Real.exp (u i)) = c * Real.exp (∑ i, (α i : ℝ) * u i) := by
  rw [monomial]
  congr 1
  calc ∏ i, Real.exp (u i) ^ α i
      = ∏ i, Real.exp ((α i : ℝ) * u i) :=
        Finset.prod_congr rfl (fun i _ => (Real.exp_natCast_mul (α i) (u i)).symm)
    _ = Real.exp (∑ i, (α i : ℝ) * u i) := (Real.exp_sum _ _).symm

/-- A monomial with positive coefficient is positive on `exp` of log coordinates. -/
private theorem monomial_pos_of_exp {n : ℕ} {c : ℝ} {α : Fin n → ℕ} {u : Fin n → ℝ}
    (hc : 0 < c) : 0 < monomial c α (fun i => Real.exp (u i)) := by
  rw [monomial_exp_eq]
  exact mul_pos hc (Real.exp_pos _)

/-- The common denominator is positive on `exp` of log coordinates. -/
private theorem denominator_pos {n m : ℕ} (s : BinomialFastSystem n m)
    (hb : ∀ k, 0 < s.b k) (u : Fin n → ℝ) : 0 < denominator s u := by
  rw [denominator]
  apply Finset.sum_pos (fun k _ => monomial_pos_of_exp (hb k))
  exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- The normal covector is nonzero when the exponents differ. -/
private theorem normal_ne_zero_of_ne {n m : ℕ} {s : BinomialFastSystem n m}
    (hαβ : s.α ≠ s.β) : normal s ≠ 0 := by
  intro h
  apply hαβ
  funext i
  have hi := congrFun h i
  simp only [normal, Pi.zero_apply, sub_eq_zero] at hi
  exact Nat.cast_inj.mp hi

/-- The balance hyperplane is nonempty when the normal covector is nonzero. -/
private theorem hyperplane_nonempty {n m : ℕ} (s : BinomialFastSystem n m)
    (hn : normal s ≠ 0) : (balanceHyperplane s).Nonempty := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hn
  rw [Pi.zero_apply] at hi₀
  refine ⟨fun i => if i = i₀ then (Real.log s.c₂ - Real.log s.c₁) / normal s i₀
    else 0, ?_⟩
  simp only [balanceHyperplane, Set.mem_ofPred_eq, normalComponent]
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)
    (fun b _ hb => by rw [ite_eq_right hb, mul_zero])]
  rw [ite_eq_left rfl, mul_comm _ ((Real.log s.c₂ - Real.log s.c₁) / normal s i₀)]
  exact div_mul_cancel₀ _ hi₀

/-- The normal component is the difference of the two exponent pairings. -/
private theorem normalComponent_eq {n m : ℕ} (s : BinomialFastSystem n m)
    (u : Fin n → ℝ) :
    normalComponent s u
      = (∑ i, (s.α i : ℝ) * u i) - (∑ i, (s.β i : ℝ) * u i) := by
  simp only [normalComponent, normal, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- With a nonzero fast direction and positive denominator coefficients, the zero set
of the smooth fast field is the monomial balance set. -/
private theorem smoothFast_eq_zero_set {n m : ℕ} (s : BinomialFastSystem n m)
    (hν : s.ν ≠ 0) (hb : ∀ k, 0 < s.b k) :
    {u | smoothFast s u = 0} = balanceSet s := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hν
  rw [Pi.zero_apply] at hi₀
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have hi := congrFun h i₀
    simp only [smoothFast, Pi.zero_apply, div_eq_zero_iff, mul_eq_zero] at hi
    have hQ : denominator s u ≠ 0 := ne_of_gt (denominator_pos s hb u)
    have he : Real.exp (u i₀) ≠ 0 := ne_of_gt (Real.exp_pos _)
    rcases hi with (hν0 | hD) | hP
    · exact absurd hν0 hi₀
    · exact sub_eq_zero.mp hD
    · rcases hP with hQ0 | he0
      · exact absurd hQ0 hQ
      · exact absurd he0 he
  · intro h
    have hD : monomial s.c₁ s.α (fun j => Real.exp (u j))
        - monomial s.c₂ s.β (fun j => Real.exp (u j)) = 0 := sub_eq_zero.mpr h
    funext i
    simp only [smoothFast, Pi.zero_apply, hD, mul_zero, zero_div]

/-- The monomial balance set is the balance hyperplane. -/
private theorem balanceSet_eq_hyperplane {n m : ℕ} (s : BinomialFastSystem n m)
    (hc₁ : 0 < s.c₁) (hc₂ : 0 < s.c₂) : balanceSet s = balanceHyperplane s := by
  ext u
  simp only [balanceSet, balanceHyperplane, Set.mem_ofPred_eq]
  rw [monomial_exp_eq, monomial_exp_eq, normalComponent_eq]
  have eA : (0 : ℝ) < Real.exp (∑ i, (s.α i : ℝ) * u i) := Real.exp_pos _
  have eB : (0 : ℝ) < Real.exp (∑ i, (s.β i : ℝ) * u i) := Real.exp_pos _
  constructor
  · intro h
    have hlog := congrArg Real.log h
    simp only [Real.log_mul (ne_of_gt hc₁) (ne_of_gt eA),
      Real.log_mul (ne_of_gt hc₂) (ne_of_gt eB), Real.log_exp] at hlog
    linarith
  · intro h
    have hAB : Real.log s.c₁ + (∑ i, (s.α i : ℝ) * u i)
        = Real.log s.c₂ + (∑ i, (s.β i : ℝ) * u i) := by linarith
    have hexp := congrArg Real.exp hAB
    simp only [Real.exp_add, Real.exp_log hc₁, Real.exp_log hc₂] at hexp
    exact hexp

/-- The maximum-tie tropical variety is the balance hyperplane. -/
private theorem tropicalVariety_eq_hyperplane {n m : ℕ} (s : BinomialFastSystem n m) :
    tropicalVariety s = balanceHyperplane s := by
  ext u
  simp only [tropicalVariety, balanceHyperplane, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hSS : monomialScore s.c₁ s.α u = monomialScore s.c₂ s.β u :=
      h1.trans h2.symm
    simp only [monomialScore] at hSS
    rw [normalComponent_eq]
    linarith
  · intro h
    have hSS : monomialScore s.c₁ s.α u = monomialScore s.c₂ s.β u := by
      simp only [monomialScore]
      rw [normalComponent_eq] at h
      linarith
    rw [hSS]
    simp

/-- An interior convex combination of two numbers of opposite strict signs vanishes. -/
private theorem exists_convex_combo_eq_zero {p q : ℝ} (hp : 0 < p) (hq : q < 0) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, (1 - θ) * p + θ * q = 0 := by
  have hpos : 0 < p - q := by linarith
  have hne : p - q ≠ 0 := ne_of_gt hpos
  refine ⟨p / (p - q), ⟨div_pos hp hpos, (div_lt_one hpos).mpr (by linarith)⟩, ?_⟩
  have hcancel : p / (p - q) * (p - q) = p := div_mul_cancel₀ _ hne
  have hlin : (1 - p / (p - q)) * p + (p / (p - q)) * q
      = p - (p / (p - q)) * (p - q) := by ring
  rw [hlin, hcancel, sub_self]

/-- The normal component is linear in its vector argument. -/
private theorem normalComponent_convex {n m : ℕ} (s : BinomialFastSystem n m)
    (a b : ℝ) (x y : Fin n → ℝ) :
    normalComponent s (a • x + b • y)
      = a * normalComponent s x + b * normalComponent s y := by
  simp only [normalComponent, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- With positive binomial coefficients, distinct numerator exponents, and positive
denominator coefficients, strict normal attraction of the smooth fast system implies
attracting Filippov sliding of its tropicalization. -/
private theorem normallyAttracting_imp_sliding {n m : ℕ} (s : BinomialFastSystem n m)
    (hc₁ : 0 < s.c₁) (hc₂ : 0 < s.c₂) (hαβ : s.α ≠ s.β)
    (hb : ∀ k, 0 < s.b k) :
    IsNormallyAttracting s → HasAttractingSliding s := by
  intro hNA u hu
  obtain ⟨rate, hrate, hderiv⟩ := hNA u hu
  have hn : normal s ≠ 0 := normal_ne_zero_of_ne hαβ
  have huB : u ∈ balanceSet s := by
    rw [balanceSet_eq_hyperplane s hc₁ hc₂]
    exact hu
  have huT : u ∈ tropicalVariety s := by
    rw [tropicalVariety_eq_hyperplane s]
    exact hu
  obtain ⟨hT1, hT2⟩ := huT
  have hSS : monomialScore s.c₁ s.α u = monomialScore s.c₂ s.β u :=
    hT1.trans hT2.symm
  have hbal : monomial s.c₁ s.α (fun i => Real.exp (u i))
      = monomial s.c₂ s.β (fun i => Real.exp (u i)) := huB
  have hw : ∀ i, HasDerivAt (fun t : ℝ => u i + t * normal s i) (normal s i) 0 := by
    intro i
    have h := HasDerivAt.const_add (u i) ((hasDerivAt_id' (0 : ℝ)).mul_const (normal s i))
    simpa using h
  have hA₁ : HasDerivAt (fun t : ℝ => ∑ i, (s.α i : ℝ) * (u i + t * normal s i))
      (∑ i, (s.α i : ℝ) * normal s i) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => HasDerivAt.const_mul ((s.α i : ℝ)) (hw i))
    simpa using h
  have hA₂ : HasDerivAt (fun t : ℝ => ∑ i, (s.β i : ℝ) * (u i + t * normal s i))
      (∑ i, (s.β i : ℝ) * normal s i) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => HasDerivAt.const_mul ((s.β i : ℝ)) (hw i))
    simpa using h
  have hΓ : ∀ k, HasDerivAt
      (fun t : ℝ => ∑ i, (s.γ k i : ℝ) * (u i + t * normal s i))
      (∑ i, (s.γ k i : ℝ) * normal s i) 0 := by
    intro k
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => HasDerivAt.const_mul ((s.γ k i : ℝ)) (hw i))
    simpa using h
  have rA₁ : (∑ i, (s.α i : ℝ) * (u i + 0 * normal s i))
      = (∑ i, (s.α i : ℝ) * u i) := by simp
  have rA₂ : (∑ i, (s.β i : ℝ) * (u i + 0 * normal s i))
      = (∑ i, (s.β i : ℝ) * u i) := by simp
  have rΓ : ∀ k, (∑ i, (s.γ k i : ℝ) * (u i + 0 * normal s i))
      = (∑ i, (s.γ k i : ℝ) * u i) := fun k => by simp
  have rw0 : ∀ i, u i + 0 * normal s i = u i := fun i => by simp
  have hM₁ : HasDerivAt
      (fun t : ℝ => s.c₁ * Real.exp (∑ i, (s.α i : ℝ) * (u i + t * normal s i)))
      (s.c₁ * (Real.exp (∑ i, (s.α i : ℝ) * u i)
        * (∑ i, (s.α i : ℝ) * normal s i))) 0 := by
    have h := HasDerivAt.const_mul s.c₁ ((Real.hasDerivAt_exp _).comp (0 : ℝ) hA₁)
    simpa [Function.comp_apply, rA₁] using h
  have hM₂ : HasDerivAt
      (fun t : ℝ => s.c₂ * Real.exp (∑ i, (s.β i : ℝ) * (u i + t * normal s i)))
      (s.c₂ * (Real.exp (∑ i, (s.β i : ℝ) * u i)
        * (∑ i, (s.β i : ℝ) * normal s i))) 0 := by
    have h := HasDerivAt.const_mul s.c₂ ((Real.hasDerivAt_exp _).comp (0 : ℝ) hA₂)
    simpa [Function.comp_apply, rA₂] using h
  have hQ : HasDerivAt
      (fun t : ℝ => ∑ k, s.b k
        * Real.exp (∑ i, (s.γ k i : ℝ) * (u i + t * normal s i)))
      (∑ k, s.b k * (Real.exp (∑ i, (s.γ k i : ℝ) * u i)
        * (∑ i, (s.γ k i : ℝ) * normal s i))) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
      HasDerivAt.const_mul (s.b k) ((Real.hasDerivAt_exp _).comp (0 : ℝ) (hΓ k)))
    simpa [Function.comp_apply, rΓ] using h
  have hE : ∀ i, HasDerivAt (fun t : ℝ => Real.exp (u i + t * normal s i))
      (Real.exp (u i) * normal s i) 0 := by
    intro i
    have h := (Real.hasDerivAt_exp _).comp (0 : ℝ) (hw i)
    simpa [Function.comp_def, rw0] using h
  have hP : ∀ i, HasDerivAt
      (fun t : ℝ => (∑ k, s.b k
          * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + t * normal s j)))
        * Real.exp (u i + t * normal s i))
      ((∑ k, s.b k * (Real.exp (∑ j, (s.γ k j : ℝ) * u j)
          * (∑ j, (s.γ k j : ℝ) * normal s j)))
        * Real.exp (u i + 0 * normal s i)
        + (∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
          * (Real.exp (u i) * normal s i)) 0 :=
    fun i => hQ.mul (hE i)
  have hQ0unred : 0 < (∑ k, s.b k
      * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j))) := by
    have hQe : ∀ t, denominator s (fun i => u i + t * normal s i)
        = (∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + t * normal s j))) := by
      intro t
      rw [denominator]
      apply Finset.sum_congr rfl
      intro k _
      exact monomial_exp_eq _ _ _
    rw [← hQe 0]
    exact denominator_pos s hb _
  have hP0 : ∀ i, ((∑ k, s.b k
        * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
      * Real.exp (u i + 0 * normal s i)) ≠ 0 := by
    intro i
    exact mul_ne_zero (ne_of_gt hQ0unred) (ne_of_gt (Real.exp_pos _))
  have hH : ∀ i, HasDerivAt
      (fun t : ℝ => ((∑ k, s.b k
          * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + t * normal s j)))
        * Real.exp (u i + t * normal s i))⁻¹)
      (-((∑ k, s.b k * (Real.exp (∑ j, (s.γ k j : ℝ) * u j)
            * (∑ j, (s.γ k j : ℝ) * normal s j)))
          * Real.exp (u i + 0 * normal s i)
          + (∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
            * (Real.exp (u i) * normal s i))
        / ((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
          * Real.exp (u i + 0 * normal s i)) ^ 2) 0 :=
    fun i => (hP i).inv (hP0 i)
  have hD : HasDerivAt
      (fun t : ℝ => (s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * (u j + t * normal s j)))
        - (s.c₂ * Real.exp (∑ j, (s.β j : ℝ) * (u j + t * normal s j))))
      ((s.c₁ * (Real.exp (∑ j, (s.α j : ℝ) * u j)
          * (∑ j, (s.α j : ℝ) * normal s j)))
        - (s.c₂ * (Real.exp (∑ j, (s.β j : ℝ) * u j)
          * (∑ j, (s.β j : ℝ) * normal s j)))) 0 :=
    hM₁.sub hM₂
  have hT : ∀ i, HasDerivAt
      (fun t : ℝ => (normal s i * s.ν i)
        * (((s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * (u j + t * normal s j)))
            - (s.c₂ * Real.exp (∑ j, (s.β j : ℝ) * (u j + t * normal s j))))
          * (((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + t * normal s j)))
            * Real.exp (u i + t * normal s i)))⁻¹))
      ((normal s i * s.ν i)
        * (((s.c₁ * (Real.exp (∑ j, (s.α j : ℝ) * u j)
              * (∑ j, (s.α j : ℝ) * normal s j)))
            - (s.c₂ * (Real.exp (∑ j, (s.β j : ℝ) * u j)
              * (∑ j, (s.β j : ℝ) * normal s j))))
          * (((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
            * Real.exp (u i + 0 * normal s i)))⁻¹
          + ((s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * (u j + 0 * normal s j)))
            - (s.c₂ * Real.exp (∑ j, (s.β j : ℝ) * (u j + 0 * normal s j))))
            * (-((∑ k, s.b k * (Real.exp (∑ j, (s.γ k j : ℝ) * u j)
                  * (∑ j, (s.γ k j : ℝ) * normal s j)))
                * Real.exp (u i + 0 * normal s i)
                + (∑ k, s.b k
                  * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
                  * (Real.exp (u i) * normal s i))
              / ((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
                * Real.exp (u i + 0 * normal s i)) ^ 2))) 0 :=
    fun i => HasDerivAt.const_mul _ (hD.mul (hH i))
  have hG : HasDerivAt
      (fun t : ℝ => ∑ i, (normal s i * s.ν i)
        * (((s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * (u j + t * normal s j)))
            - (s.c₂ * Real.exp (∑ j, (s.β j : ℝ) * (u j + t * normal s j))))
          * (((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + t * normal s j)))
            * Real.exp (u i + t * normal s i)))⁻¹))
      (∑ i, (normal s i * s.ν i)
        * (((s.c₁ * (Real.exp (∑ j, (s.α j : ℝ) * u j)
              * (∑ j, (s.α j : ℝ) * normal s j)))
            - (s.c₂ * (Real.exp (∑ j, (s.β j : ℝ) * u j)
              * (∑ j, (s.β j : ℝ) * normal s j))))
          * (((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
            * Real.exp (u i + 0 * normal s i)))⁻¹
          + ((s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * (u j + 0 * normal s j)))
            - (s.c₂ * Real.exp (∑ j, (s.β j : ℝ) * (u j + 0 * normal s j))))
            * (-((∑ k, s.b k * (Real.exp (∑ j, (s.γ k j : ℝ) * u j)
                  * (∑ j, (s.γ k j : ℝ) * normal s j)))
                * Real.exp (u i + 0 * normal s i)
                + (∑ k, s.b k
                  * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
                  * (Real.exp (u i) * normal s i))
              / ((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
                * Real.exp (u i + 0 * normal s i)) ^ 2))) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hT i)
  have hM0 : (s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * (u j + 0 * normal s j)))
      = (s.c₂ * Real.exp (∑ j, (s.β j : ℝ) * (u j + 0 * normal s j))) := by
    rw [rA₁, rA₂]
    have e1 := (monomial_exp_eq s.c₁ s.α u).symm
    have e2 := (monomial_exp_eq s.c₂ s.β u).symm
    rw [e1, e2]
    exact hbal
  have hD0 : ((s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * (u j + 0 * normal s j)))
      - (s.c₂ * Real.exp (∑ j, (s.β j : ℝ) * (u j + 0 * normal s j)))) = 0 :=
    sub_eq_zero.mpr hM0
  have hMbal : (s.c₂ * Real.exp (∑ j, (s.β j : ℝ) * u j))
      = (s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * u j)) := by
    have e1 := (monomial_exp_eq s.c₁ s.α u).symm
    have e2 := (monomial_exp_eq s.c₂ s.β u).symm
    rw [e2, e1]
    exact hbal.symm
  have hDprime : ((s.c₁ * (Real.exp (∑ j, (s.α j : ℝ) * u j)
          * (∑ j, (s.α j : ℝ) * normal s j)))
        - (s.c₂ * (Real.exp (∑ j, (s.β j : ℝ) * u j)
          * (∑ j, (s.β j : ℝ) * normal s j))))
      = (s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * u j))
        * ((∑ j, (s.α j : ℝ) * normal s j) - (∑ j, (s.β j : ℝ) * normal s j)) := by
    have t1 : (s.c₁ * (Real.exp (∑ j, (s.α j : ℝ) * u j)
          * (∑ j, (s.α j : ℝ) * normal s j)))
        = (s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * u j))
          * (∑ j, (s.α j : ℝ) * normal s j) := by ring
    have t2 : (s.c₂ * Real.exp (∑ j, (s.β j : ℝ) * u j))
        * (∑ j, (s.β j : ℝ) * normal s j)
        = (s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * u j))
          * (∑ j, (s.β j : ℝ) * normal s j) := by rw [hMbal]
    have t2' : (s.c₂ * (Real.exp (∑ j, (s.β j : ℝ) * u j)
          * (∑ j, (s.β j : ℝ) * normal s j)))
        = (s.c₂ * Real.exp (∑ j, (s.β j : ℝ) * u j))
          * (∑ j, (s.β j : ℝ) * normal s j) := by ring
    rw [t1, t2', t2]
    ring
  have hM : 0 < s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * u j) :=
    mul_pos hc₁ (Real.exp_pos _)
  have hS : 0 < ((∑ j, (s.α j : ℝ) * normal s j)
      - (∑ j, (s.β j : ℝ) * normal s j)) := by
    have hSq : ((∑ j, (s.α j : ℝ) * normal s j)
        - (∑ j, (s.β j : ℝ) * normal s j))
        = ∑ i, (normal s i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [normal]
      ring
    rw [hSq]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hn
    rw [Pi.zero_apply] at hi₀
    have hsq : (0 : ℝ) < (normal s i₀) ^ 2 := by
      rw [pow_two]
      exact mul_self_pos.mpr hi₀
    exact lt_of_lt_of_le hsq
      (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
  have hQ0 : 0 < (∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * u j)) := by
    have hQe : (∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * u j))
        = denominator s u := by
      rw [denominator]
      apply Finset.sum_congr rfl
      intro k _
      exact (monomial_exp_eq _ _ _).symm
    rw [hQe]
    exact denominator_pos s hb u
  have hPinv : ∀ i, (((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * u j))
        * Real.exp (u i))⁻¹)
      = ((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * u j)))⁻¹
        * Real.exp (-u i) := by
    intro i
    rw [mul_inv, ← Real.exp_neg]
  have hR_eq : (∑ i, (normal s i * s.ν i)
        * (((s.c₁ * (Real.exp (∑ j, (s.α j : ℝ) * u j)
              * (∑ j, (s.α j : ℝ) * normal s j)))
            - (s.c₂ * (Real.exp (∑ j, (s.β j : ℝ) * u j)
              * (∑ j, (s.β j : ℝ) * normal s j))))
          * (((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
            * Real.exp (u i + 0 * normal s i)))⁻¹
          + ((s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * (u j + 0 * normal s j)))
            - (s.c₂ * Real.exp (∑ j, (s.β j : ℝ) * (u j + 0 * normal s j))))
            * (-((∑ k, s.b k * (Real.exp (∑ j, (s.γ k j : ℝ) * u j)
                  * (∑ j, (s.γ k j : ℝ) * normal s j)))
                * Real.exp (u i + 0 * normal s i)
                + (∑ k, s.b k
                  * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
                  * (Real.exp (u i) * normal s i))
              / ((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
                * Real.exp (u i + 0 * normal s i)) ^ 2)))
      = ((s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * u j))
          * ((∑ j, (s.α j : ℝ) * normal s j) - (∑ j, (s.β j : ℝ) * normal s j)))
        * ((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * u j)))⁻¹
        * (∑ i, normal s i * (s.ν i * Real.exp (-u i))) := by
    rw [hD0]
    simp only [zero_mul, add_zero]
    rw [hDprime]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hPinv i]
    ring
  have hC : 0 < ((s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * u j))
      * ((∑ j, (s.α j : ℝ) * normal s j) - (∑ j, (s.β j : ℝ) * normal s j)))
      * ((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * u j)))⁻¹ :=
    mul_pos (mul_pos hM hS) (inv_pos.mpr hQ0)
  have hmon1 : ∀ t, monomial s.c₁ s.α (fun j => Real.exp (u j + t * normal s j))
      = s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * (u j + t * normal s j)) :=
    fun t => monomial_exp_eq _ _ _
  have hmon2 : ∀ t, monomial s.c₂ s.β (fun j => Real.exp (u j + t * normal s j))
      = s.c₂ * Real.exp (∑ j, (s.β j : ℝ) * (u j + t * normal s j)) :=
    fun t => monomial_exp_eq _ _ _
  have hdenom : ∀ t, denominator s (fun i => u i + t * normal s i)
      = (∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + t * normal s j))) := by
    intro t
    rw [denominator]
    apply Finset.sum_congr rfl
    intro k _
    exact monomial_exp_eq _ _ _
  have hGtrans : HasDerivAt
      (fun t : ℝ => normalComponent s (smoothFast s (fun i => u i + t * normal s i)))
      (∑ i, (normal s i * s.ν i)
        * (((s.c₁ * (Real.exp (∑ j, (s.α j : ℝ) * u j)
              * (∑ j, (s.α j : ℝ) * normal s j)))
            - (s.c₂ * (Real.exp (∑ j, (s.β j : ℝ) * u j)
              * (∑ j, (s.β j : ℝ) * normal s j))))
          * (((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
            * Real.exp (u i + 0 * normal s i)))⁻¹
          + ((s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * (u j + 0 * normal s j)))
            - (s.c₂ * Real.exp (∑ j, (s.β j : ℝ) * (u j + 0 * normal s j))))
            * (-((∑ k, s.b k * (Real.exp (∑ j, (s.γ k j : ℝ) * u j)
                  * (∑ j, (s.γ k j : ℝ) * normal s j)))
                * Real.exp (u i + 0 * normal s i)
                + (∑ k, s.b k
                  * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
                  * (Real.exp (u i) * normal s i))
              / ((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * (u j + 0 * normal s j)))
                * Real.exp (u i + 0 * normal s i)) ^ 2))) 0 :=
    hG.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by
      simp only [normalComponent, smoothFast]
      apply Finset.sum_congr rfl
      intro i _
      rw [hmon1 t, hmon2 t, hdenom t, div_eq_mul_inv]
      ring))
  have hrate_eq : rate = ((s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * u j))
      * ((∑ j, (s.α j : ℝ) * normal s j) - (∑ j, (s.β j : ℝ) * normal s j)))
      * ((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * u j)))⁻¹
      * (∑ i, normal s i * (s.ν i * Real.exp (-u i))) := by
    have huniq := hderiv.unique hGtrans
    rw [hR_eq] at huniq
    exact huniq
  have hCK : ((s.c₁ * Real.exp (∑ j, (s.α j : ℝ) * u j))
      * ((∑ j, (s.α j : ℝ) * normal s j) - (∑ j, (s.β j : ℝ) * normal s j)))
      * ((∑ k, s.b k * Real.exp (∑ j, (s.γ k j : ℝ) * u j)))⁻¹
      * (∑ i, normal s i * (s.ν i * Real.exp (-u i))) < 0 := by
    rw [← hrate_eq]
    exact hrate
  have hK : (∑ i, normal s i * (s.ν i * Real.exp (-u i))) < 0 := by
    by_contra hcon
    have hcon' : 0 ≤ (∑ i, normal s i * (s.ν i * Real.exp (-u i))) :=
      le_of_not_gt hcon
    exact absurd (mul_nonneg (le_of_lt hC) hcon') (not_le_of_gt hCK)
  have hbrp : ∀ i, tropicalBranch s true u i
      = s.ν i * Real.exp (monomialScore s.c₁ s.α u - denominatorScore s u - u i) :=
    fun i => rfl
  have hbrm : ∀ i, tropicalBranch s false u i
      = (-s.ν i)
        * Real.exp (monomialScore s.c₂ s.β u - denominatorScore s u - u i) :=
    fun i => rfl
  have hexp1 : ∀ i, Real.exp (monomialScore s.c₁ s.α u - denominatorScore s u - u i)
      = Real.exp (monomialScore s.c₁ s.α u - denominatorScore s u)
        * Real.exp (-u i) := by
    intro i
    have hring : monomialScore s.c₁ s.α u - denominatorScore s u - u i
        = (monomialScore s.c₁ s.α u - denominatorScore s u) + (-u i) := by ring
    rw [hring, Real.exp_add]
  have hNCp : normalComponent s (tropicalBranch s true u)
      = Real.exp (monomialScore s.c₁ s.α u - denominatorScore s u)
        * (∑ i, normal s i * (s.ν i * Real.exp (-u i))) := by
    simp only [normalComponent, hbrp, hexp1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hNCneg : normalComponent s (tropicalBranch s false u)
      = -normalComponent s (tropicalBranch s true u) := by
    simp only [normalComponent, hbrm, hbrp]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hSS]
    ring
  have hEpos : 0 < Real.exp (monomialScore s.c₁ s.α u - denominatorScore s u) :=
    Real.exp_pos _
  have hq0 : normalComponent s (tropicalBranch s true u) < 0 := by
    rw [hNCp]
    exact mul_neg_of_pos_of_neg hEpos hK
  have hp0 : 0 < normalComponent s (tropicalBranch s false u) := by
    rw [hNCneg]
    exact neg_pos.mpr hq0
  refine ⟨hp0, hq0, ?_⟩
  simp only [normalComponent_convex]
  exact exists_convex_combo_eq_zero hp0 hq0

/-- On the positive domain, the `y/4` monomial is dominated by the constant monomial
at level `log 2`. -/
private theorem example_dominance :
    ∀ x ∈ exampleDomain, Real.log (x 1 / 4) + Real.log 2 < 0 := by
  intro x hx
  obtain ⟨-, hx1, hx12⟩ := hx
  have hlog : Real.log (x 1 / 4) + Real.log 2 = Real.log (x 1 / 2) := by
    rw [← Real.log_mul (ne_of_gt (by linarith : (0:ℝ) < x 1 / 4)) (by norm_num)]
    congr 1
    ring
  rw [hlog]
  exact Real.log_neg (by linarith) (by linarith)

/-- The explicit rational system has a smooth trajectory exiting every small positive
log-distance tolerance while a tropical sliding trajectory continues on `x = 1`. -/
private theorem example_converse_failure :
    ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.log (5 / 4)),
      ∃ t₀ τ T : ℝ, 0 < t₀ ∧ t₀ < τ ∧ τ < T ∧ T < 1 ∧
        (∀ t ∈ Set.Icc 0 T, exampleSmoothTrace t ∈ exampleDomain) ∧
        (∀ t ∈ Set.Ioo 0 T,
          HasDerivAt exampleSmoothTrace (exampleSmooth (exampleSmoothTrace t)) t) ∧
        IsSlidingSolution {u | u 0 = 0}
          (exampleBranch true) (exampleBranch false) exampleSlidingTrace T ∧
        (∀ t ∈ Set.Icc 0 T, 0 < exampleBranch true (exampleSlidingTrace t) 0 ∧
          exampleBranch false (exampleSlidingTrace t) 0 < 0) ∧
        (∀ t ∈ Set.Icc 0 t₀,
          ‖(fun i => Real.log (exampleSmoothTrace t i)) - exampleSlidingTrace t‖ ≤ δ) ∧
        δ < ‖(fun i => Real.log (exampleSmoothTrace τ i)) - exampleSlidingTrace τ‖ := by
  intro δ hδ
  obtain ⟨hδ0, hδ54⟩ := hδ
  have hE1 : (1:ℝ) < Real.exp δ := by
    calc (1:ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ < Real.exp δ := Real.exp_lt_exp.mpr hδ0
  have hE54 : Real.exp δ < 5 / 4 := by
    have hlog54 : Real.exp (Real.log (5 / 4)) = 5 / 4 := Real.exp_log (by norm_num)
    rw [← hlog54]
    exact Real.exp_lt_exp.mpr hδ54
  have hst0 : ∀ t, exampleSmoothTrace t 0 = 1 + t / 4 := fun t => rfl
  have hst1 : ∀ t, exampleSmoothTrace t 1 = 1 + t := fun t => rfl
  have hsl0 : ∀ t, exampleSlidingTrace t 0 = 0 := fun t => rfl
  have hsl1 : ∀ t, exampleSlidingTrace t 1 = Real.log (1 + t) := fun t => rfl
  set t₀ : ℝ := 2 * (Real.exp δ - 1) with ht₀def
  set τ : ℝ := (4 * (Real.exp δ - 1) + 1) / 2 with hτdef
  set T : ℝ := (τ + 1) / 2 with hTdef
  have h0t₀ : 0 < t₀ := by rw [ht₀def]; linarith
  have ht₀τ : t₀ < τ := by rw [ht₀def, hτdef]; linarith
  have hτ1 : τ < 1 := by rw [hτdef]; linarith
  have hτ0 : 0 < τ := lt_trans h0t₀ ht₀τ
  have hτT : τ < T := by rw [hTdef]; linarith
  have hT1 : T < 1 := by rw [hTdef]; linarith
  refine ⟨t₀, τ, T, h0t₀, ht₀τ, hτT, hT1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [Set.mem_Icc] at ht
    obtain ⟨ht0, htT⟩ := ht
    simp only [exampleDomain, Set.mem_ofPred_eq, hst0, hst1]
    refine ⟨by linarith, by linarith, by linarith⟩
  · intro t ht
    have h1 : HasDerivAt (fun t : ℝ => t / 4) ((1 : ℝ) / 4) t :=
      (hasDerivAt_id' t).div_const 4
    have hc0 : HasDerivAt (fun t : ℝ => exampleSmoothTrace t 0) ((1 : ℝ) / 4) t :=
      HasDerivAt.const_add 1 h1
    have hdeq : (fun i : Fin 2 => if i = 0 then ((1 : ℝ) / 4) else 1)
        = exampleSmooth (exampleSmoothTrace t) := by
      funext i
      by_cases hi : i = 0
      · subst hi
        have hring : ((1 : ℝ) / 4) = 1 - (1 + t / 4) + (1 + t) / 4 := by ring
        exact hring
      · rw [ite_eq_right hi]
        have he : exampleSmooth (exampleSmoothTrace t) i = 1 := by
          simp only [exampleSmooth]
          rw [ite_eq_right hi]
        rw [he]
    rw [← hdeq]
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = 0
    · subst hi
      exact hc0
    · rw [ite_eq_right hi]
      have hfun : (fun t : ℝ => exampleSmoothTrace t i) = fun t => 1 + t := by
        funext t
        simp only [exampleSmoothTrace]
        rw [ite_eq_right hi]
      rw [hfun]
      exact HasDerivAt.const_add 1 (hasDerivAt_id' t)
  · refine ⟨?_, ?_, ?_⟩
    · rw [continuousOn_pi]
      intro i
      by_cases hi : i = 0
      · subst hi
        have hfun : (fun t : ℝ => exampleSlidingTrace t 0) = fun _ => (0 : ℝ) :=
          funext fun t => hsl0 t
        rw [hfun]
        exact continuousOn_const
      · have hfun : (fun t : ℝ => exampleSlidingTrace t i)
            = fun t => Real.log (1 + t) := by
          funext t
          simp only [exampleSlidingTrace]
          rw [ite_eq_right hi]
        rw [hfun]
        have hcont : ContinuousOn (fun t : ℝ => 1 + t) (Set.Icc 0 T) :=
          continuousOn_id.const_add 1
        exact Real.continuousOn_log.comp hcont (fun t ht => by
          have ht0 : (0:ℝ) ≤ t := (Set.mem_Icc.mp ht).1
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          intro hcon
          change (1:ℝ) + t = 0 at hcon
          linarith)
    · intro t ht
      exact hsl0 t
    · intro t ht
      have ht0 : (0:ℝ) < t := (Set.mem_Ioo.mp ht).1
      have h1t : (0:ℝ) < 1 + t := by linarith
      refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hcombo : ((1 - (1/2 : ℝ)) • exampleBranch true (exampleSlidingTrace t)
          + (1/2 : ℝ) • exampleBranch false (exampleSlidingTrace t))
          = (fun i : Fin 2 => if i = 0 then (0:ℝ) else (1 + t)⁻¹) := by
        funext i
        by_cases hi : i = 0
        · subst hi
          have eb0 : exampleBranch true (exampleSlidingTrace t) 0 = 1 := by
            have e : exampleBranch true (exampleSlidingTrace t) 0
                = Real.exp (-(exampleSlidingTrace t 0)) := rfl
            rw [e, hsl0 t, neg_zero, Real.exp_zero]
          have eb1 : exampleBranch false (exampleSlidingTrace t) 0 = -1 := rfl
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [eb0, eb1]
          norm_num
        · have rhs1 : (fun i' : Fin 2 => if i' = 0 then (0:ℝ) else (1 + t)⁻¹) i
              = (1 + t)⁻¹ := ite_eq_right hi
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rhs1]
          have eb : ∀ (b : Bool), exampleBranch b (exampleSlidingTrace t) i
              = Real.exp (-(Real.log (1 + t))) := by
            intro b
            have e : exampleBranch b (exampleSlidingTrace t) i
                = (if i = 0
                  then ((if b then Real.exp (-(exampleSlidingTrace t 0)) else (-1 : ℝ)))
                  else Real.exp (-(exampleSlidingTrace t 1))) := rfl
            rw [e, ite_eq_right hi, hsl1 t]
          have eexp : Real.exp (-(Real.log (1 + t))) = (1 + t)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log h1t]
          rw [eb true, eb false, eexp]
          ring
      rw [hcombo]
      apply hasDerivAt_pi.mpr
      intro i
      by_cases hi : i = 0
      · subst hi
        exact hasDerivAt_const t 0
      · rw [ite_eq_right hi]
        have hfun : (fun t : ℝ => exampleSlidingTrace t i)
            = fun t => Real.log (1 + t) := by
          funext t
          simp only [exampleSlidingTrace]
          rw [ite_eq_right hi]
        rw [hfun]
        have hlogd : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + t)⁻¹ * 1) t :=
          (Real.hasDerivAt_log (by linarith : (1:ℝ) + t ≠ 0)).comp t
            (HasDerivAt.const_add 1 (hasDerivAt_id' t))
        simpa using hlogd
  · intro t ht
    constructor
    · have e : exampleBranch true (exampleSlidingTrace t) 0
        = Real.exp (-(exampleSlidingTrace t 0)) := rfl
      rw [e, hsl0 t, neg_zero]
      exact Real.exp_pos 0
    · have e : exampleBranch false (exampleSlidingTrace t) 0 = -1 := rfl
      rw [e]
      norm_num
  · intro t ht
    rw [Set.mem_Icc] at ht
    obtain ⟨ht0, ht1⟩ := ht
    rw [pi_norm_le_iff_of_nonempty]
    intro i
    by_cases hi : i = 0
    · subst hi
      have hdiff : ((fun i => Real.log (exampleSmoothTrace t i)) - exampleSlidingTrace t) 0
          = Real.log (1 + t / 4) := by
        simp only [Pi.sub_apply]
        rw [hst0 t, hsl0 t, sub_zero]
      rw [hdiff]
      have hnn : (0:ℝ) ≤ Real.log (1 + t / 4) :=
        Real.log_nonneg (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have ht₀le : t ≤ 2 * (Real.exp δ - 1) := by rw [← ht₀def]; exact ht1
      have hle : 1 + t / 4 ≤ Real.exp δ := by linarith [ht₀le, hE1]
      calc Real.log (1 + t / 4) ≤ Real.log (Real.exp δ) :=
            (Real.log_le_log_iff (by linarith) (Real.exp_pos _)).mpr hle
        _ = δ := Real.log_exp δ
    · have hsti : exampleSmoothTrace t i = 1 + t := by
        simp only [exampleSmoothTrace]
        rw [ite_eq_right hi]
      have hsli : exampleSlidingTrace t i = Real.log (1 + t) := by
        simp only [exampleSlidingTrace]
        rw [ite_eq_right hi]
      have hdiff : ((fun i => Real.log (exampleSmoothTrace t i)) - exampleSlidingTrace t) i
          = 0 := by
        simp only [Pi.sub_apply]
        rw [hsti, hsli, sub_self]
      rw [hdiff, norm_zero]
      exact le_of_lt hδ0
  · have hlt : δ < ‖((fun i => Real.log (exampleSmoothTrace τ i)) - exampleSlidingTrace τ) 0‖ := by
      have hdiff : ((fun i => Real.log (exampleSmoothTrace τ i)) - exampleSlidingTrace τ) 0
          = Real.log (1 + τ / 4) := by
        simp only [Pi.sub_apply]
        rw [hst0 τ, hsl0 τ, sub_zero]
      rw [hdiff]
      have hnn : (0:ℝ) ≤ Real.log (1 + τ / 4) :=
        Real.log_nonneg (by linarith [le_of_lt hτ0])
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hgt : Real.exp δ < 1 + τ / 4 := by
        rw [hτdef]
        linarith [hE54]
      calc δ = Real.log (Real.exp δ) := (Real.log_exp δ).symm
        _ < Real.log (1 + τ / 4) :=
          (Real.log_lt_log_iff (Real.exp_pos _) (by linarith [le_of_lt hτ0])).mpr hgt
    exact lt_of_lt_of_le hlt (norm_le_pi_norm _ 0)

/-- **Binomial QE/QSS manifolds and sliding.** For a pruned fast flux
`ν (M₁ - M₂) / Q`, its fast equilibrium equation, monomial balance, maximum-tie tropical
variety, and affine log hyperplane coincide. Strict normal attraction of the smooth fast
system implies attracting Filippov sliding of its tropicalization. Sliding does not imply
continued smooth tracking: the explicit rational system `x' = 1 - x + y/4`, `y' = 1` has a
smooth trajectory that exits a positive log-distance tolerance while a tropical sliding
trajectory continues on `x = 1`.

The fast-system formulation freezes slow contributions and covers a single QSS equation
(`ν` a coordinate vector) or a reversible QE reaction (`ν` its stoichiometric vector).
Stability is stated as strict normal attraction, the transverse linearization condition.
The binomial has positive magnitudes and distinct exponents, with a nonzero fast direction;
the denominator has distinct exponents, nonempty finite support and positive coefficients,
so division is valid.
The existential example includes its ODE, positive domain, dominance bound, sliding equation,
an initial tracking interval for every sufficiently small positive tolerance, and a later
departure before that sliding interval ends.

Source: V. Noel, D. Grigoriev, S. Vakulenko and O. Radulescu, "Tropical Geometries and
Dynamics of Biochemical Networks Application to Hybrid Cell Cycle Models", Electronic Notes
in Theoretical Computer Science 284 (2012), 75–91, Theorem 1 (the first two clauses, in the
source's general QE/QSS setting), https://doi.org/10.1016/j.entcs.2012.05.016;
arXiv:1109.4085, https://doi.org/10.48550/arXiv.1109.4085. The fast-system formulation and
the explicit example of the third clause are not in the source. -/
public theorem binomial_qss_sliding_and_converse_failure
    {n m : ℕ} (s : BinomialFastSystem n m)
    (hc₁ : 0 < s.c₁) (hc₂ : 0 < s.c₂) (hαβ : s.α ≠ s.β)
    (hν : s.ν ≠ 0) (hb : ∀ k, 0 < s.b k) (hγ : Function.Injective s.γ) :
    (normal s ≠ 0 ∧ (balanceHyperplane s).Nonempty ∧
      {u | smoothFast s u = 0} = balanceSet s ∧
      balanceSet s = balanceHyperplane s ∧
      tropicalVariety s = balanceHyperplane s) ∧
    (IsNormallyAttracting s → HasAttractingSliding s) ∧
    ((∀ x ∈ exampleDomain, Real.log (x 1 / 4) + Real.log 2 < 0) ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.log (5 / 4)),
      ∃ t₀ τ T : ℝ, 0 < t₀ ∧ t₀ < τ ∧ τ < T ∧ T < 1 ∧
        (∀ t ∈ Set.Icc 0 T, exampleSmoothTrace t ∈ exampleDomain) ∧
        (∀ t ∈ Set.Ioo 0 T,
          HasDerivAt exampleSmoothTrace (exampleSmooth (exampleSmoothTrace t)) t) ∧
        IsSlidingSolution {u | u 0 = 0}
          (exampleBranch true) (exampleBranch false) exampleSlidingTrace T ∧
        (∀ t ∈ Set.Icc 0 T, 0 < exampleBranch true (exampleSlidingTrace t) 0 ∧
          exampleBranch false (exampleSlidingTrace t) 0 < 0) ∧
        (∀ t ∈ Set.Icc 0 t₀,
          ‖(fun i => Real.log (exampleSmoothTrace t i)) - exampleSlidingTrace t‖ ≤ δ) ∧
        δ < ‖(fun i => Real.log (exampleSmoothTrace τ i)) - exampleSlidingTrace τ‖) := by
  -- Keep the denominator's distinct exponents; positivity needs only `hb`.
  have _ := hγ
  have hn : normal s ≠ 0 := normal_ne_zero_of_ne hαβ
  refine ⟨⟨hn, hyperplane_nonempty s hn, smoothFast_eq_zero_set s hν hb,
    balanceSet_eq_hyperplane s hc₁ hc₂, tropicalVariety_eq_hyperplane s⟩,
    normallyAttracting_imp_sliding s hc₁ hc₂ hαβ hb,
    example_dominance, example_converse_failure⟩

end WantedExt.Biology.QuasiSteadyStateSlidingModesWanted
