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
        Finset.prod_congr rfl (fun i _ => (Real.exp_nat_mul (u i) (α i)).symm)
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

/-- Equality of the two scores is the affine equation of the balance hyperplane. -/
private theorem monomialScore_eq_iff {n m : ℕ} (s : BinomialFastSystem n m) (u : Fin n → ℝ) :
    monomialScore s.c₁ s.α u = monomialScore s.c₂ s.β u ↔ u ∈ balanceHyperplane s := by
  simp only [monomialScore, balanceHyperplane, Set.mem_ofPred_eq, normalComponent_eq]
  constructor <;> intro h <;> linarith

/-- The monomial balance set is the balance hyperplane. -/
private theorem balanceSet_eq_hyperplane {n m : ℕ} (s : BinomialFastSystem n m)
    (hc₁ : 0 < s.c₁) (hc₂ : 0 < s.c₂) : balanceSet s = balanceHyperplane s := by
  ext u
  rw [← monomialScore_eq_iff, ← Real.exp_eq_exp]
  simp only [balanceSet, Set.mem_ofPred_eq, monomial_exp_eq, monomialScore, Real.exp_add,
    Real.exp_log hc₁, Real.exp_log hc₂]

/-- The maximum-tie tropical variety is the balance hyperplane. -/
private theorem tropicalVariety_eq_hyperplane {n m : ℕ} (s : BinomialFastSystem n m) :
    tropicalVariety s = balanceHyperplane s := by
  ext u
  rw [← monomialScore_eq_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact h₁.trans h₂.symm
  · intro h
    simp [tropicalVariety, h]

/-- Along a line in log coordinates the monomial derivative is its value times
the pairing of its exponent with the direction. -/
private theorem hasDerivAt_monomial_exp {n : ℕ} (c : ℝ) (α : Fin n → ℕ) (u v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => monomial c α (fun i => Real.exp (u i + t * v i)))
      (monomial c α (fun i => Real.exp (u i)) * ∑ i, (α i : ℝ) * v i) 0 := by
  have hline (i : Fin n) : HasDerivAt (fun t : ℝ => u i + t * v i) (v i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (u i)
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hline i).const_mul (α i : ℝ)
  simpa only [monomial_exp_eq, zero_mul, add_zero, mul_assoc] using h.exp.const_mul c

/-- At balance the numerator vanishes, so the derivative of the normal velocity
has no term involving the derivative of the positive denominator. -/
private theorem hasDerivAt_normalVelocity {n m : ℕ} (s : BinomialFastSystem n m)
    (hb : ∀ k, 0 < s.b k) (u : Fin n → ℝ) (hu : u ∈ balanceSet s) :
    HasDerivAt (fun t : ℝ => normalComponent s
      (smoothFast s (fun i => u i + t * normal s i)))
      (monomial s.c₁ s.α (fun i => Real.exp (u i)) * normalComponent s (normal s) *
        (denominator s u)⁻¹ * ∑ i, normal s i * (s.ν i * Real.exp (-u i))) 0 := by
  have hbal : monomial s.c₁ s.α (fun i => Real.exp (u i)) =
      monomial s.c₂ s.β (fun i => Real.exp (u i)) := hu
  have hD := (hasDerivAt_monomial_exp s.c₁ s.α u (normal s)).sub
    (hasDerivAt_monomial_exp s.c₂ s.β u (normal s))
  rw [← hbal, ← mul_sub, ← normalComponent_eq] at hD
  have hQ := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    hasDerivAt_monomial_exp (s.b k) (s.γ k) u (normal s)
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have hE := (((hasDerivAt_id' (0 : ℝ)).mul_const (normal s i)).const_add (u i)).exp
  have hP := (hQ.mul hE).inv (mul_ne_zero (denominator_pos s hb _).ne' (Real.exp_pos _).ne')
  simp only [smoothFast, div_eq_mul_inv]
  refine (((hD.const_mul (s.ν i)).mul hP).const_mul (normal s i)).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.inv_apply, Pi.mul_apply, zero_mul, add_zero, hbal, sub_self,
    mul_zero, mul_inv, Real.exp_neg, denominator]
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
  have huB : u ∈ balanceSet s := (balanceSet_eq_hyperplane s hc₁ hc₂).symm ▸ hu
  have hSS := (monomialScore_eq_iff s u).mpr hu
  have hS : 0 < normalComponent s (normal s) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (normal_ne_zero_of_ne hαβ)
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (normal s j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  rw [hderiv.unique (hasDerivAt_normalVelocity s hb u huB)] at hrate
  have hC := mul_pos (mul_pos (monomial_pos_of_exp (α := s.α) (u := u) hc₁) hS)
    (inv_pos.mpr (denominator_pos s hb u))
  have hK := neg_of_mul_neg_right hrate hC.le
  have hq : normalComponent s (tropicalBranch s true u) < 0 := by
    have hNC : normalComponent s (tropicalBranch s true u) =
        Real.exp (monomialScore s.c₁ s.α u - denominatorScore s u) *
          (∑ i, normal s i * (s.ν i * Real.exp (-u i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [tropicalBranch, ite_true, sub_eq_add_neg, Real.exp_add]
      ring
    rw [hNC]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hK
  have hopp : tropicalBranch s false u = -tropicalBranch s true u := by
    funext i
    simp [tropicalBranch, hSS]
  rw [hopp]
  refine ⟨?_, hq, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · simpa [normalComponent, Finset.sum_neg_distrib] using neg_pos.mpr hq
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_add, neg_add_cancel]
    simp [normalComponent]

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

/-- The two branches have opposite unit first coordinates along the sliding trace. -/
private theorem exampleBranch_zero (b : Bool) (t : ℝ) :
    exampleBranch b (exampleSlidingTrace t) 0 = if b then 1 else -1 := by
  simp [exampleBranch, exampleSlidingTrace]

/-- For nonnegative times the sliding trace has derivative equal to the branch midpoint. -/
private theorem hasDerivAt_exampleSlidingTrace {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt exampleSlidingTrace
      ((1 - (1 / 2 : ℝ)) • exampleBranch true (exampleSlidingTrace t) +
        (1 / 2 : ℝ) • exampleBranch false (exampleSlidingTrace t)) t := by
  have hpos : 0 < 1 + t := by linarith
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i = 0
  · subst i
    norm_num [Pi.add_apply, Pi.smul_apply, exampleBranch_zero]
    exact hasDerivAt_const t 0
  · have hlog := ((hasDerivAt_id' t).const_add (1 : ℝ)).log hpos.ne'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, exampleBranch, exampleSlidingTrace,
      ite_eq_right hi, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), Real.exp_neg,
      Real.exp_log hpos]
    refine hlog.congr_deriv ?_
    ring

/-- The second coordinates agree, so the first coordinate determines the log-distance. -/
private theorem exampleTrace_distance {t : ℝ} (ht : 0 ≤ t) :
    ‖(fun i => Real.log (exampleSmoothTrace t i)) - exampleSlidingTrace t‖ =
      Real.log (1 + t / 4) := by
  have hdiff : (fun i => Real.log (exampleSmoothTrace t i)) - exampleSlidingTrace t =
      Pi.single (0 : Fin 2) (Real.log (1 + t / 4)) := by
    funext i
    by_cases hi : i = 0 <;> simp [hi, exampleSmoothTrace, exampleSlidingTrace]
  rw [hdiff, Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]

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
  have hE1 := Real.one_lt_exp_iff.mpr hδ0
  have hE54 := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 5 / 4)).mp hδ54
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
    obtain ⟨ht0, htT⟩ := ht
    change 0 < 1 + t / 4 ∧ 0 < 1 + t ∧ 1 + t < 2
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro t _
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = 0
    · subst i
      have h := ((hasDerivAt_id' t).div_const 4).const_add (1 : ℝ)
      refine h.congr_deriv ?_
      change (1 : ℝ) / 4 = 1 - (1 + t / 4) + (1 + t) / 4
      ring
    · simpa [exampleSmooth, exampleSmoothTrace, hi] using (hasDerivAt_id' t).const_add (1 : ℝ)
  · refine ⟨fun t ht => (hasDerivAt_exampleSlidingTrace ht.1).continuousAt.continuousWithinAt,
      fun _ _ => rfl, ?_⟩
    exact fun t ht => ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hasDerivAt_exampleSlidingTrace ht.1.le⟩
  · intro t _
    norm_num [exampleBranch_zero]
  · intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    rw [exampleTrace_distance ht0, Real.log_le_iff_le_exp (by linarith)]
    rw [ht₀def] at ht1
    linarith
  · rw [exampleTrace_distance hτ0.le, Real.lt_log_iff_exp_lt (by linarith)]
    rw [hτdef]
    linarith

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
