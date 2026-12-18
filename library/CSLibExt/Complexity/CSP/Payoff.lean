/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Optimization.ValuedCSP
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Generalized constraint satisfaction problems with payoff functions

A fixed finite family of $k$-ary payoffs on a nonempty alphabet of size $q$ takes values in
$[0,1]$. An instance of this family on a finite variable type is a probability distribution
over pairs of a payoff index and an ordered scope (which may repeat variables). Its objective
is the expected payoff, maximized over all assignments. The same instance can be evaluated in
Mathlib's valued CSP model by charging the mass of each constraint times one minus its payoff.
Max-$P$ uses one predicate with a cyclic shift specified at each argument position. The shifts
are absorbed into the family of payoff functions; the constraint law need not factorize.

## References

* Prasad Raghavendra, *Optimal Algorithms and Inapproximability Results for Every CSP?*,
  STOC 2008, pp. 245–254, §3.1, Definitions 3.1–3.2. We use the fixed-arity, nonnegative
  maximization setting.
* Prasad Raghavendra and David Steurer, *How to Round Any CSP*, FOCS 2009, pp. 586–594, §1.
* Per Austrin and Elchanan Mossel, *Approximation Resistant Predicates From Pairwise
  Independence*, CCC 2008, §1 (the cyclic-shift convention for literals).
-/

public section

namespace Cslib.Complexity.CSP

open MeasureTheory
open scoped BigOperators

/-- **Generalized CSP instance for a fixed payoff family.** Fix a positive alphabet size `q`,
an arity `k`, finite variables `V`, and a family `payoff` of functions `(Fin k → Fin q) → [0,1]`
indexed by a finite type `Λ`. An instance is a probability mass function on pairs of a payoff
index and a `k`-tuple of variables. Scopes are ordered and can repeat variables. A constraint
space with no elements admits no instance. See Raghavendra, STOC 2008, Definitions 3.1–3.2,
in the fixed-arity, nonnegative maximization setting. -/
structure PayoffInstance {q k : ℕ} (V : Type*) {Λ : Type*} [NeZero q] [Fintype V] [Fintype Λ]
    (payoff : Λ → (Fin k → Fin q) → Set.Icc (0 : ℝ) 1) where
  /-- The constraint law: a random payoff index paired with a scope. -/
  constraints : PMF (Λ × (Fin k → V))

namespace PayoffInstance

variable {q k : ℕ} {V Λ : Type*} [NeZero q] [Fintype V] [Fintype Λ]
variable {payoff : Λ → (Fin k → Fin q) → Set.Icc (0 : ℝ) 1}

/-- **Assignment value.** The expectation of the fixed family's payoff at the assigned scope
under the instance's probability law, with the constraint space given the discrete measurable
structure. See Raghavendra, STOC 2008, Definition 3.2. -/
noncomputable def value (I : PayoffInstance V payoff) (x : V → Fin q) : ℝ := by
  letI : MeasurableSpace (Λ × (Fin k → V)) := ⊤
  exact ∫ c, (payoff c.1 (x ∘ c.2)).val ∂I.constraints.toMeasure

/-- **Finite weighted sum for assignment value.** Sum the mass times the payoff over all
constraints, including zero-mass constraints. -/
theorem value_eq_sum (I : PayoffInstance V payoff) (x : V → Fin q) :
    I.value x = ∑ c, (I.constraints c).toReal * (payoff c.1 (x ∘ c.2)).val := by
  let : MeasurableSpace (Λ × (Fin k → V)) := ⊤
  let : MeasurableSingletonClass (Λ × (Fin k → V)) := ⟨fun _ => trivial⟩
  exact PMF.integral_eq_sum I.constraints (fun c => (payoff c.1 (x ∘ c.2)).val)

/-- **Optimal value.** The maximum expected payoff over all assignments. The assignment space
is finite and nonempty because `q > 0`; when `V` is empty there is one assignment.
See Raghavendra, STOC 2008, Definition 3.2. -/
noncomputable def optimum (I : PayoffInstance V payoff) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty I.value

/-- **Characterization of the optimum.** The optimal value is the greatest element of the
range of assignment values; in particular it is attained. -/
theorem isGreatest_optimum (I : PayoffInstance V payoff) :
    IsGreatest (Set.range I.value) I.optimum := by
  classical
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty I.value
  refine ⟨⟨x, hx.symm⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact Finset.le_sup' I.value (Finset.mem_univ y)

/-- **Cost template of a payoff family.** For each payoff, allow one minus that payoff scaled
by any real weight in `[0,1]`. The template is independent of the constraint law. -/
def costTemplate (payoff : Λ → (Fin k → Fin q) → Set.Icc (0 : ℝ) 1) : ValuedCSP (Fin q) ℝ :=
  {g | ∃ i : Λ, ∃ w ∈ Set.Icc (0 : ℝ) 1, g = ⟨k, fun y => w * (1 - (payoff i y).val)⟩}

/-- **Weighted costs as a valued CSP instance.** Instantiate the cost template once for each
payoff index and scope, using the constraint's probability as the weight. Terms of weight zero
contribute zero; scopes and their order are unchanged. -/
noncomputable def toValuedCSP (I : PayoffInstance V payoff) : (costTemplate payoff).Instance V :=
  (Finset.univ : Finset (Λ × (Fin k → V))).val.map fun c =>
    { n := k
      f := fun y => (I.constraints c).toReal * (1 - (payoff c.1 y).val)
      inΓ := ⟨c.1, (I.constraints c).toReal,
        ⟨ENNReal.toReal_nonneg, by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top (I.constraints.coe_le_one c)⟩, rfl⟩
      app := c.2 }

private theorem evalSolution_toValuedCSP_eq_sum (I : PayoffInstance V payoff) (x : V → Fin q) :
    I.toValuedCSP.evalSolution x =
      ∑ c, (I.constraints c).toReal * (1 - (payoff c.1 (x ∘ c.2)).val) := by
  simp only [toValuedCSP, ValuedCSP.Instance.evalSolution, Multiset.map_map, Finset.sum_map_val]
  rfl

/-- **Valued CSP cost is one minus payoff.** On every assignment, the cost evaluation in
Mathlib's valued CSP model equals one minus its expected payoff, since the constraint masses
sum to one. Thus minimizing cost and maximizing payoff rank assignments in opposite order. -/
theorem evalSolution_toValuedCSP (I : PayoffInstance V payoff) (x : V → Fin q) :
    I.toValuedCSP.evalSolution x = 1 - I.value x := by
  have hmass : (∑ c, I.constraints c) = 1 := by
    simpa only [tsum_fintype] using I.constraints.tsum_coe
  have hsum : (∑ c, (I.constraints c).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun c _ => I.constraints.apply_ne_top c), hmass,
      ENNReal.toReal_one]
  simp only [evalSolution_toValuedCSP_eq_sum, value_eq_sum, mul_sub, mul_one,
    Finset.sum_sub_distrib, hsum]

open Classical in
/-- **Shifted predicate payoff.** For the fixed predicate `P`, add the given shifts to the
respective coordinates modulo `q`, paying one if the resulting tuple belongs to `P`, zero
otherwise. -/
noncomputable def shiftedIndicator (P : Set (Fin k → Fin q)) (a y : Fin k → Fin q) :
    Set.Icc (0 : ℝ) 1 :=
  if (fun j => y j + a j) ∈ P then ⟨1, by simp⟩ else ⟨0, by simp⟩

/-- **Max-`P` as a generalized CSP.** The template is fixed by `P`: it consists of its
indicator payoffs for all per-position cyclic shifts. The supplied probability mass function
allows arbitrary weights and correlations among the shifts and scopes. -/
noncomputable def ofMaxP (P : Set (Fin k → Fin q))
    (w : PMF ((Fin k → Fin q) × (Fin k → V))) : PayoffInstance V (shiftedIndicator P) :=
  ⟨w⟩

open Classical in
/-- **Max-`P` value.** The expected payoff equals the total mass of constraints whose
shifted tuple of assigned values lies in `P`. -/
theorem value_ofMaxP (P : Set (Fin k → Fin q))
    (w : PMF ((Fin k → Fin q) × (Fin k → V))) (x : V → Fin q) :
    (ofMaxP P w).value x = ∑ c with (fun j => x (c.2 j) + c.1 j) ∈ P, (w c).toReal := by
  rw [value_eq_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : (fun j => x (c.2 j) + c.1 j) ∈ P <;>
    simp [ofMaxP, shiftedIndicator, h]

end PayoffInstance

open Classical in
/-- **Generalized CSPs with payoff functions.** For a fixed finite family of `k`-ary payoffs
on `Fin q` valued in `[0,1]`, an instance is a probability distribution over payoff indices
and ordered variable scopes. Each assignment's expected payoff is the corresponding weighted
sum, and the optimum is its attained maximum over assignments. Max-`P` is the indicator-payoff
special case with arbitrary coordinatewise cyclic shifts: its constraint law is unchanged
and its value is the probability mass of satisfied shifted constraints.

We require the standard finite-instance setting and a nonempty alphabet (`q > 0`), so the
assignment space is finite and nonempty. Scopes may repeat variables, and the joint law of
shifts and scopes is unrestricted.

Sources: Prasad Raghavendra, "Optimal Algorithms and Inapproximability Results for Every
CSP?", STOC 2008, §3.1, Definitions 3.1–3.2; Prasad Raghavendra and David Steurer, "How to
Round Any CSP", FOCS 2009, §1. The cyclic-shift convention for literals is also described in
Per Austrin and Elchanan Mossel, "Approximation Resistant Predicates From Pairwise
Independence", CCC 2008, §1. -/
theorem generalized_csp_spec (q k : ℕ) (V Λ : Type*)
    [NeZero q] [Fintype V] [Fintype Λ]
    (payoff : Λ → (Fin k → Fin q) → Set.Icc (0 : ℝ) 1) :
    (∀ I : PayoffInstance V payoff,
      (∀ x : V → Fin q,
        I.value x = ∑ c, (I.constraints c).toReal * (payoff c.1 (x ∘ c.2)).val) ∧
      IsGreatest (Set.range I.value) I.optimum) ∧
    (∀ (P : Set (Fin k → Fin q)) (w : PMF ((Fin k → Fin q) × (Fin k → V))),
      (PayoffInstance.ofMaxP P w).constraints = w ∧
      ∀ x : V → Fin q,
        (PayoffInstance.ofMaxP P w).value x =
          ∑ c with (fun j => x (c.2 j) + c.1 j) ∈ P, (w c).toReal) :=
  ⟨fun I => ⟨fun x => I.value_eq_sum x, I.isGreatest_optimum⟩,
    fun P w => ⟨rfl, fun x => PayoffInstance.value_ofMaxP P w x⟩⟩

end Cslib.Complexity.CSP
