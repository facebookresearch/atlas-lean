/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The finite probability estimates and graph construction are adapted from
yooeonwoo/ramsey-r3k-short-lean at e91e7dd9f968390db8767c33ab3908d65b33f0b0,
in the RamseyR3kShort directory, from the following files
  Concentration.lean, Independence.lean, Exposure.lean, Projection.lean,
  Construction.lean, RandomGraph.lean, Deletions.lean, GoodEvent.lean,
  GoodProb.lean, Survival.lean, Parameters.lean, Numerics.lean and UnionBound.lean.
Author and copyright holder of the adapted code: Eonwoo Yoo.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The adaptation combines the modules, uses Mathlib's clique predicates, and changes
the triangle argument and the interface to the Ramsey bounds.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeUpper
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Logic.Function.DependsOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The order of the Ramsey number of a triangle against a clique

`MathlibExt.Combinatorics.RamseyThreeTWanted.graphRamsey_three_isTheta` proves
that `R(3,t)` has order `t² / log t`. For the lower bound we pull back two random graphs
along independent random maps and delete edges to eliminate triangles. We bound the
probability of a large independent set by revealing the edges in order. We combine
the resulting lower bound with the existing upper bound for the same Ramsey number.

The construction follows S. Harris, Z. Hefty, P. Horn, D. King and F. Pfender,
*A short proof that R(3,k) = Θ(k²/log k)*, arXiv:2609.01782 (2026), Sections 2–4.
-/

namespace MathlibExt.Combinatorics.RamseyThreeTWanted

/- Finite probability spaces and exponential tail bounds for sums of bounded variables. -/

namespace LowerBound.FiniteProbability

open Finset

/-- A probability law specified by its finite table of real weights. -/
structure Law (Ω : Type*) [Fintype Ω] where
  /-- The mass of each outcome. -/
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

variable {Ω : Type*} [Fintype Ω]

/-- Mass of a finite event. -/
noncomputable def Law.prob (P : Law Ω) (E : Finset Ω) : ℝ := ∑ x ∈ E, P.weight x

/-- Expectation of a real random variable. -/
noncomputable def Law.ev (P : Law Ω) (f : Ω → ℝ) : ℝ := ∑ x, P.weight x * f x

open scoped Classical in
/-- Probability of an event given as a predicate on outcomes. -/
noncomputable def Law.pr (P : Law Ω) (A : Ω → Prop) : ℝ := ∑ x, if A x then P.weight x else 0

theorem Law.prob_mono (P : Law Ω) {E F : Finset Ω} (h : E ⊆ F) : P.prob E ≤ P.prob F :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _ => P.nonneg x)

theorem Law.union_bound {ι : Type*} [DecidableEq Ω] (P : Law Ω) (t : Finset ι)
    (E : ι → Finset Ω) : P.prob (t.biUnion E) ≤ ∑ i ∈ t, P.prob (E i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Law.prob]
  | @insert i t hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have he := sum_union_inter (s₁ := E i) (s₂ := t.biUnion E) (f := P.weight)
    have hn := sum_nonneg (s := E i ∩ t.biUnion E) (fun x _ => P.nonneg x)
    unfold Law.prob at *
    linarith

theorem Law.pr_eq_prob (P : Law Ω) (A : Ω → Prop) [DecidablePred A] :
    P.pr A = P.prob (univ.filter A) := by
  unfold Law.pr Law.prob
  rw [sum_filter]
  exact sum_congr rfl fun x _ => by split_ifs <;> rfl

theorem Law.ev_mono (P : Law Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : P.ev f ≤ P.ev g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

theorem Law.ev_nonneg (P : Law Ω) {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.ev f :=
  sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (h x)

theorem Law.ev_const (P : Law Ω) (c : ℝ) : P.ev (fun _ => c) = c := by
  simp [Law.ev, ← sum_mul, P.total]

theorem Law.ev_add (P : Law Ω) (f g : Ω → ℝ) :
    P.ev (fun x => f x + g x) = P.ev f + P.ev g := by
  simp [Law.ev, mul_add, sum_add_distrib]

theorem Law.ev_const_mul (P : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    P.ev (fun x => c * f x) = c * P.ev f := by
  simp only [Law.ev, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem Law.ev_sum {κ : Type*} (P : Law Ω) (A : Finset κ) (f : κ → Ω → ℝ) :
    P.ev (fun x => ∑ k ∈ A, f k x) = ∑ k ∈ A, P.ev (f k) := by
  simp only [Law.ev, mul_sum]
  exact sum_comm

theorem Law.pr_mono (P : Law Ω) {A B : Ω → Prop} (h : ∀ x, A x → B x) : P.pr A ≤ P.pr B := by
  classical
  unfold Law.pr
  refine sum_le_sum fun x _ => ?_
  have := P.nonneg x
  by_cases hA : A x
  · simp [hA, h x hA]
  · by_cases hB : B x <;> simp [hA, hB, this]

theorem Law.pr_eq_zero (P : Law Ω) {A : Ω → Prop} (h : ∀ x, ¬ A x) : P.pr A = 0 := by
  simp [Law.pr, h]

theorem Law.pr_or_le (P : Law Ω) (A B : Ω → Prop) :
    P.pr (fun x => A x ∨ B x) ≤ P.pr A + P.pr B := by
  classical
  unfold Law.pr
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := P.nonneg x
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB, this]

/-- The union bound for a finite family of events. -/
theorem Law.pr_exists_le {ι : Type*} (P : Law Ω) (t : Finset ι) (A : ι → Ω → Prop) :
    P.pr (fun x => ∃ i ∈ t, A i x) ≤ ∑ i ∈ t, P.pr (A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Law.pr]
  | @insert i t hi ih =>
    rw [sum_insert hi]
    refine (P.pr_mono (B := fun x => A i x ∨ ∃ j ∈ t, A j x) ?_).trans
      ((P.pr_or_le _ _).trans (add_le_add_right ih _))
    rintro x ⟨j, hj, hx⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact Or.inl hx
    · exact Or.inr ⟨j, hj, hx⟩

/-- A uniform bound on each event of a finite family bounds the union. -/
theorem Law.pr_exists_le_card {ι : Type*} (P : Law Ω) (t : Finset ι) (A : ι → Ω → Prop)
    {c : ℝ} (h : ∀ i ∈ t, P.pr (A i) ≤ c) :
    P.pr (fun x => ∃ i ∈ t, A i x) ≤ t.card * c := by
  refine (P.pr_exists_le t A).trans ?_
  simpa using sum_le_sum h

/-- An event of probability below one fails at some outcome. -/
theorem Law.exists_not_of_pr_lt_one (P : Law Ω) {A : Ω → Prop} (h : P.pr A < 1) :
    ∃ x, ¬ A x := by
  classical
  by_contra! h'
  have : P.pr A = 1 := by simp [Law.pr, h', P.total]
  linarith

/-- Markov's inequality against a nonnegative witness function. -/
theorem Law.pr_mul_le_ev (P : Law Ω) {A : Ω → Prop} {f : Ω → ℝ} {c : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hA : ∀ x, A x → c ≤ f x) : P.pr A * c ≤ P.ev f := by
  classical
  unfold Law.pr Law.ev
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases h : A x
  · simpa [h] using mul_le_mul_of_nonneg_left (hA x h) (P.nonneg x)
  · simpa [h] using mul_nonneg (P.nonneg x) (hf x)

section Pair

variable {Ξ : Type*} [Fintype Ξ]

/-- Independent sampling from two finite laws. -/
noncomputable def Law.independent (P : Law Ω) (Q : Law Ξ) : Law (Ω × Ξ) where
  weight z := P.weight z.1 * Q.weight z.2
  nonneg z := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, Law.total]

theorem Law.prob_independent (P : Law Ω) (Q : Law Ξ) (E : Finset Ω) (F : Finset Ξ) :
    (P.independent Q).prob (E ×ˢ F) = P.prob E * Q.prob F := by
  simp only [Law.prob, Law.independent, sum_product, sum_mul, mul_sum]
  exact sum_comm

/-- Probability in a product space, integrating the second coordinate first. -/
theorem Law.pr_independent (P : Law Ω) (Q : Law Ξ) (A : Ω × Ξ → Prop) :
    (P.independent Q).pr A = P.ev (fun x => Q.pr (fun y => A (x, y))) := by
  classical
  unfold Law.pr Law.ev
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by simp [Law.independent]

/-- Probability in a product space, integrating the first coordinate first. -/
theorem Law.pr_independent' (P : Law Ω) (Q : Law Ξ) (A : Ω × Ξ → Prop) :
    (P.independent Q).pr A = Q.ev (fun y => P.pr (fun x => A (x, y))) := by
  classical
  unfold Law.pr Law.ev
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by simp [Law.independent, mul_comm]

theorem Law.pr_independent_le_right (P : Law Ω) (Q : Law Ξ) {A : Ω × Ξ → Prop} {c : ℝ}
    (h : ∀ y, P.pr (fun x => A (x, y)) ≤ c) : (P.independent Q).pr A ≤ c := by
  rw [P.pr_independent']
  exact (Q.ev_mono h).trans_eq (Q.ev_const c)

theorem Law.pr_independent_fst (P : Law Ω) (Q : Law Ξ) (A : Ω → Prop) :
    (P.independent Q).pr (fun z => A z.1) = P.pr A := by
  rw [P.pr_independent']
  exact Q.ev_const (P.pr A)

theorem Law.pr_independent_snd (P : Law Ω) (Q : Law Ξ) (A : Ξ → Prop) :
    (P.independent Q).pr (fun z => A z.2) = Q.pr A := by
  rw [P.pr_independent]
  exact P.ev_const (Q.pr A)

theorem Law.ev_independent_snd (P : Law Ω) (Q : Law Ξ) (f : Ξ → ℝ) :
    (P.independent Q).ev (fun z => f z.2) = Q.ev f := by
  unfold Law.ev
  rw [Fintype.sum_prod_type]
  simp only [Law.independent, mul_assoc, ← mul_sum, ← sum_mul, P.total, one_mul]

/-- Exchanging the two coordinates preserves probabilities. -/
theorem Law.pr_independent_swap (P : Law Ω) (Q : Law Ξ) (A : Ξ × Ω → Prop) :
    (P.independent Q).pr (fun z => A z.swap) = (Q.independent P).pr A := by
  rw [P.pr_independent, Q.pr_independent']
  rfl

/-- An event that only involves the second coordinates of two independent pairs. -/
theorem Law.pr_independent_snd_snd {Ω' Ξ' : Type*} [Fintype Ω'] [Fintype Ξ'] (P : Law Ω)
    (Q : Law Ξ) (P' : Law Ω') (Q' : Law Ξ') (A : Ξ × Ξ' → Prop) :
    ((P.independent Q).independent (P'.independent Q')).pr (fun z => A (z.1.2, z.2.2)) =
      (Q.independent Q').pr A := by
  rw [Law.pr_independent, Law.pr_independent]
  have h1 : ∀ c : Ω × Ξ, (P'.independent Q').pr (fun c' => A (c.2, c'.2)) =
      Q'.pr (fun y => A (c.2, y)) :=
    fun c => Law.pr_independent_snd P' Q' (fun y => A (c.2, y))
  simp only [h1]
  exact Law.ev_independent_snd P Q (fun x => Q'.pr (fun y => A (x, y)))

end Pair

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Finite independent product law with possibly different coordinate spaces. -/
noncomputable def product (P : ∀ i, Law (α i)) : Law (∀ i, α i) where
  weight x := ∏ i, (P i).weight (x i)
  nonneg _ := prod_nonneg (fun i _ => (P i).nonneg _)
  total := by rw [← Fintype.prod_sum]; simp [Law.total]

/-- Cylinder probability factors over the coordinates. -/
theorem prob_box (P : ∀ i, Law (α i)) (E : ∀ i, Finset (α i)) :
    (product P).prob (Fintype.piFinset E) = ∏ i, (P i).prob (E i) := by
  classical
  unfold Law.prob product
  exact (Finset.prod_univ_sum E _).symm

/-- A sum over the product space of a product of coordinate functions factors. -/
theorem sum_prod_coord (h : ∀ i, α i → ℝ) :
    (∑ z : ∀ i, α i, ∏ i, h i (z i)) = ∏ i, ∑ x, h i x := by
  rw [Fintype.prod_sum]

/-- The generating function for a sum of independent finite coordinates. -/
theorem mgf_product (P : ∀ i, Law (α i)) (X : ∀ i, α i → ℝ) (tilt : ℝ) :
    (product P).ev (fun z => Real.exp (tilt * ∑ i, X i (z i))) =
      ∏ i, (P i).ev (fun x => Real.exp (tilt * X i x)) := by
  simp only [Law.ev, product, mul_sum, Real.exp_sum, ← prod_mul_distrib, Fintype.prod_sum]

end Product

/-- The real-weight Bernoulli law, with `true` designating a present edge. -/
noncomputable def bernoulli (p : ℝ) (hp : p ∈ Set.Icc 0 1) : Law Bool where
  weight b := if b then p else 1 - p
  nonneg b := by cases b <;> simp [hp.1, sub_nonneg.mpr hp.2]
  total := by simp

/-- Uniform distribution on a nonempty finite vertex set. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Law Ω where
  weight _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

theorem bernoulli_ev (p : ℝ) (hp : p ∈ Set.Icc 0 1) (f : Bool → ℝ) :
    (bernoulli p hp).ev f = p * f true + (1 - p) * f false := by
  simp [Law.ev, bernoulli]

/-- The exponential Markov bound. -/
theorem markov_exp (P : Law Ω) (X : Ω → ℝ) {tilt : ℝ} (htilt : 0 ≤ tilt) (a : ℝ) :
    P.pr (fun x => a ≤ X x) * Real.exp (tilt * a) ≤ P.ev (fun x => Real.exp (tilt * X x)) :=
  P.pr_mul_le_ev (fun _ => (Real.exp_pos _).le)
    (fun _ hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx htilt))

/-- A unit-interval variable lies below the chord of the exponential. -/
theorem exp_chord {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    Real.exp x ≤ 1 + (Real.exp 1 - 1) * x := by
  have hh := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx.2) hx.1 (by ring)
  simp at hh
  linarith

/-- The generating function of a variable in `[0,b]` at tilt `1/b` is controlled by its mean. -/
theorem mgf_le_of_bounded (P : Law Ω) {Y : Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (hY : ∀ x, Y x ∈ Set.Icc 0 b) :
    P.ev (fun x => Real.exp (b⁻¹ * Y x)) ≤ Real.exp ((Real.exp 1 - 1) / b * P.ev Y) := by
  set c := (Real.exp 1 - 1) / b
  calc
    _ ≤ P.ev (fun x => 1 + c * Y x) := by
      refine P.ev_mono fun x => ?_
      have hx' : Y x / b ∈ Set.Icc 0 1 :=
        ⟨div_nonneg (hY x).1 hb.le, (div_le_one hb).mpr (hY x).2⟩
      simpa [c, div_eq_inv_mul, mul_assoc, mul_comm, mul_left_comm] using exp_chord hx'
    _ = 1 + c * P.ev Y := by rw [P.ev_add, P.ev_const, P.ev_const_mul]
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (c * P.ev Y)

/-- Chernoff bound for a sum of independent coordinates with values in `[0,b]`, in terms
of an upper bound `μ` for the mean. -/
theorem bounded_sum_tail {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (P : ∀ i, Law (α i)) (X : ∀ i, α i → ℝ) {b : ℝ} (hb : 0 < b)
    (hX : ∀ i x, X i x ∈ Set.Icc 0 b) {μ : ℝ} (hμ : ∑ i, (P i).ev (X i) ≤ μ) (a : ℝ) :
    (product P).pr (fun z => a ≤ ∑ i, X i (z i)) ≤
      Real.exp (((Real.exp 1 - 1) * μ - a) / b) := by
  have he : (0 : ℝ) ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hh := markov_exp (product P) (fun z => ∑ i, X i (z i)) (inv_nonneg.mpr hb.le) a
  rw [mgf_product] at hh
  have hm := prod_le_prod₀ (s := univ)
    (fun i _ => (P i).ev_nonneg (fun x => (Real.exp_pos (b⁻¹ * X i x)).le))
    (fun i _ => mgf_le_of_bounded (P i) hb (hX i))
  rw [← Real.exp_sum, ← mul_sum] at hm
  have := (le_div_iff₀ (Real.exp_pos _)).mpr (hh.trans hm)
  refine this.trans ?_
  rw [← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (Real.exp 1 - 1) / b * ∑ i, (P i).ev (X i) ≤ (Real.exp 1 - 1) / b * μ :=
    mul_le_mul_of_nonneg_left hμ (div_nonneg he hb.le)
  have h2 : ((Real.exp 1 - 1) * μ - a) / b = (Real.exp 1 - 1) / b * μ - b⁻¹ * a := by
    field_simp
  linarith

end LowerBound.FiniteProbability

/- Gluing samples along a coordinate set lets us apply the tail bounds to functions
of disjoint blocks of coordinates. -/

namespace LowerBound.FiniteProbability

open Finset

section GlueDef

variable {ι : Type*} {α : ι → Type*}

open scoped Classical in
/-- Take the coordinates in `S` from `z` and all other coordinates from `z'`. -/
noncomputable def glue (S : Set ι) (z z' : ∀ i, α i) : ∀ i, α i :=
  fun i => if i ∈ S then z i else z' i

theorem glue_apply_of_mem {S : Set ι} (z z' : ∀ i, α i) {i : ι} (hi : i ∈ S) :
    glue S z z' i = z i := by
  simp [glue, hi]

theorem glue_apply_of_notMem {S : Set ι} (z z' : ∀ i, α i) {i : ι} (hi : i ∉ S) :
    glue S z z' i = z' i := by
  simp [glue, hi]

theorem glue_glue (S : Set ι) (z z' : ∀ i, α i) :
    glue S (glue S z z') (glue S z' z) = z := by
  funext i
  by_cases hi : i ∈ S <;> simp [glue, hi]

end GlueDef

section Glue

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Exchanging the coordinates outside `S` of two samples preserves the joint weight. -/
theorem weight_glue (P : ∀ i, Law (α i)) (S : Set ι) (z z' : ∀ i, α i) :
    (product P).weight (glue S z z') * (product P).weight (glue S z' z) =
      (product P).weight z * (product P).weight z' := by
  simp only [product, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [glue, hi, mul_comm]

/-- Gluing two independent samples produces a sample of the same product law. -/
theorem ev_glue (P : ∀ i, Law (α i)) (S : Set ι) (F : (∀ i, α i) → ℝ) :
    (∑ z, ∑ z', (product P).weight z * (product P).weight z' * F (glue S z z')) =
      (product P).ev F := by
  let σ : (∀ i, α i) × (∀ i, α i) → (∀ i, α i) × (∀ i, α i) :=
    fun q => (glue S q.1 q.2, glue S q.2 q.1)
  have hσ : Function.Involutive σ := fun q => by
    simp only [σ, glue_glue]
  have h1 : (∑ z, ∑ z', (product P).weight z * (product P).weight z' * F (glue S z z')) =
      ∑ q : (∀ i, α i) × (∀ i, α i),
        (product P).weight q.1 * (product P).weight q.2 * F (glue S q.1 q.2) :=
    (Fintype.sum_prod_type'
      (fun z z' => (product P).weight z * (product P).weight z' * F (glue S z z'))).symm
  rw [h1, ← Equiv.sum_comp (hσ.toPerm σ)]
  have h2 : ∀ q : (∀ i, α i) × (∀ i, α i),
      (product P).weight (hσ.toPerm σ q).1 * (product P).weight (hσ.toPerm σ q).2 *
        F (glue S (hσ.toPerm σ q).1 (hσ.toPerm σ q).2) =
      (product P).weight q.1 * (product P).weight q.2 * F q.1 := by
    intro q
    simp only [Function.Involutive.coe_toPerm, σ, glue_glue, weight_glue]
  rw [Fintype.sum_congr _ _ h2, Fintype.sum_prod_type]
  unfold Law.ev
  refine sum_congr rfl fun z _ => ?_
  calc (∑ y, (product P).weight z * (product P).weight y * F z)
      = (product P).weight z * F z * ∑ y, (product P).weight y := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ = _ := by rw [(product P).total, mul_one]

/-- Random variables depending on disjoint sets of coordinates are uncorrelated. -/
theorem ev_mul_of_dependsOn (P : ∀ i, Law (α i)) {f g : (∀ i, α i) → ℝ} {S T : Set ι}
    (hf : DependsOn f S) (hg : DependsOn g T) (hST : Disjoint S T) :
    (product P).ev (fun z => f z * g z) = (product P).ev f * (product P).ev g := by
  rw [← ev_glue P S (fun z => f z * g z)]
  unfold Law.ev
  rw [sum_mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun z' _ => ?_
  have h1 : f (glue S z z') = f z := hf fun i hi => glue_apply_of_mem z z' hi
  have h2 : g (glue S z z') = g z' :=
    hg fun i hi => glue_apply_of_notMem z z' (Set.disjoint_right.mp hST hi)
  rw [h1, h2]
  ring

/-- The expectation of a product of variables supported on pairwise disjoint blocks. -/
theorem ev_prod_of_dependsOn (P : ∀ i, Law (α i)) {κ : Type*} (A : Finset κ)
    (f : κ → (∀ i, α i) → ℝ) (S : κ → Set ι) (hf : ∀ k ∈ A, DependsOn (f k) (S k))
    (hS : (A : Set κ).PairwiseDisjoint S) :
    (product P).ev (fun z => ∏ k ∈ A, f k z) = ∏ k ∈ A, (product P).ev (f k) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [Law.ev, (product P).total]
  | @insert a A ha ih =>
    simp only [prod_insert ha]
    have hdep : DependsOn (fun z => ∏ k ∈ A, f k z) (⋃ k ∈ A, S k) := by
      intro x y hxy
      refine prod_congr rfl fun k hk => ?_
      exact hf k (mem_insert_of_mem hk) fun i hi => hxy i (Set.mem_biUnion hk hi)
    have hdisj : Disjoint (S a) (⋃ k ∈ A, S k) := by
      refine Set.disjoint_iUnion₂_right.mpr fun k hk => ?_
      exact hS (mem_coe.mpr (mem_insert_self a A)) (mem_coe.mpr (mem_insert_of_mem hk))
        (fun h => ha (h ▸ hk))
    rw [ev_mul_of_dependsOn P (hf a (mem_insert_self a A)) hdep hdisj]
    rw [ih (fun k hk => hf k (mem_insert_of_mem hk))
      (hS.subset (by simp [Set.subset_insert]))]

/-- Chernoff bound for a sum of variables with values in `[0,b]` that depend on pairwise
disjoint blocks of coordinates, in terms of an upper bound `μ` for the mean. -/
theorem block_tail (P : ∀ i, Law (α i)) {κ : Type*} (A : Finset κ)
    (Y : κ → (∀ i, α i) → ℝ) (S : κ → Set ι) (hdep : ∀ k ∈ A, DependsOn (Y k) (S k))
    (hS : (A : Set κ).PairwiseDisjoint S) {b : ℝ} (hb : 0 < b)
    (hY : ∀ k ∈ A, ∀ z, Y k z ∈ Set.Icc 0 b) {μ : ℝ}
    (hμ : ∑ k ∈ A, (product P).ev (Y k) ≤ μ) (a : ℝ) :
    (product P).pr (fun z => a ≤ ∑ k ∈ A, Y k z) ≤
      Real.exp (((Real.exp 1 - 1) * μ - a) / b) := by
  classical
  have he : (0 : ℝ) ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  -- replace each variable by its truncation, which is bounded everywhere
  let Y' : κ → (∀ i, α i) → ℝ := fun k z => if k ∈ A then Y k z else 0
  have hY' : ∀ k z, Y' k z ∈ Set.Icc 0 b := fun k z => by
    by_cases hk : k ∈ A
    · simpa [Y', hk] using hY k hk z
    · simpa [Y', hk] using hb.le
  have hh := markov_exp (product P) (fun z => ∑ k ∈ A, Y k z) (inv_nonneg.mpr hb.le) a
  have hfac : (product P).ev (fun z => Real.exp (b⁻¹ * ∑ k ∈ A, Y k z)) =
      ∏ k ∈ A, (product P).ev (fun z => Real.exp (b⁻¹ * Y k z)) := by
    rw [← ev_prod_of_dependsOn P A (fun k z => Real.exp (b⁻¹ * Y k z)) S
      (fun k hk x y hxy => by simp only [hdep k hk hxy]) hS]
    congr 1
    funext z
    rw [mul_sum, Real.exp_sum]
  rw [hfac] at hh
  have hm : (∏ k ∈ A, (product P).ev (fun z => Real.exp (b⁻¹ * Y k z))) ≤
      ∏ k ∈ A, Real.exp ((Real.exp 1 - 1) / b * (product P).ev (Y k)) := by
    refine prod_le_prod₀ (fun k _ => (product P).ev_nonneg fun z => (Real.exp_pos _).le)
      (fun k hk => ?_)
    have := mgf_le_of_bounded (product P) hb (hY' k)
    simpa [Y', hk] using this
  rw [← Real.exp_sum, ← mul_sum] at hm
  have := (le_div_iff₀ (Real.exp_pos _)).mpr (hh.trans hm)
  refine this.trans ?_
  rw [← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (Real.exp 1 - 1) / b * ∑ k ∈ A, (product P).ev (Y k) ≤ (Real.exp 1 - 1) / b * μ :=
    mul_le_mul_of_nonneg_left hμ (div_nonneg he hb.le)
  have h2 : ((Real.exp 1 - 1) * μ - a) / b = (Real.exp 1 - 1) / b * μ - b⁻¹ * a := by
    field_simp
  linarith

end Glue

section Homogeneous

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]

/-- The law of one coordinate of a product of laws on a common space. -/
theorem ev_coord (P : ι → Law α) (i : ι) (g : α → ℝ) :
    (product P).ev (fun z => g (z i)) = (P i).ev g := by
  have h1 : ∀ z : ι → α, (product P).weight z * g (z i) =
      ∏ j, ((P j).weight (z j) * if j = i then g (z j) else 1) := by
    intro z
    rw [prod_mul_distrib, prod_ite_eq' univ i (fun j => g (z j))]
    simp [product]
  unfold Law.ev
  rw [Fintype.sum_congr _ _ h1,
    sum_prod_coord (fun j x => (P j).weight x * if j = i then g x else 1)]
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, (P j).total]
  · intro h
    exact absurd (mem_univ i) h

/-- Two distinct coordinates of a product law are independent. -/
theorem ev_coord_mul (P : ι → Law α) {i j : ι} (hij : i ≠ j) (g h : α → ℝ) :
    (product P).ev (fun z => g (z i) * h (z j)) = (P i).ev g * (P j).ev h := by
  rw [← ev_coord P i g, ← ev_coord P j h]
  refine ev_mul_of_dependsOn P (S := {i}) (T := {j}) ?_ ?_ (by simpa using hij)
  · intro x y hxy
    simp only [hxy i rfl]
  · intro x y hxy
    simp only [hxy j rfl]

/-- Resampling one coordinate of a product law preserves expectations. -/
theorem ev_resample (P : ι → Law α) (i : ι) (F : (ι → α) → ℝ) :
    (product P).ev F =
      (product P).ev (fun z => (P i).ev (fun b => F (Function.update z i b))) := by
  have hg : ∀ z z' : ι → α, glue {j | j ≠ i} z z' = Function.update z i (z' i) := by
    intro z z'
    funext j
    by_cases hj : j = i
    · subst hj
      simp [glue]
    · simp [glue, hj]
  rw [← ev_glue P {j | j ≠ i} F]
  simp only [Law.ev]
  refine sum_congr rfl fun z _ => ?_
  have := ev_coord P i (fun b => F (Function.update z i b))
  simp only [Law.ev] at this
  rw [← this, mul_sum]
  refine sum_congr rfl fun z' _ => ?_
  rw [hg]
  ring

end Homogeneous

end LowerBound.FiniteProbability

/- Reveal one edge bit at a time. Its eligibility can depend on earlier bits. -/

namespace LowerBound.Exposure

open Finset FiniteProbability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- Lemma 4.2 in abstract form. The eligibility of the bit `i` may depend only on the bits
of strictly smaller rank. -/
theorem exposure_bound {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hp1 : p < 1) (rk : ι → ℕ)
    (elig : ι → (ι → Bool) → Prop)
    (hadapt : ∀ i u u', (∀ j, rk j < rk i → u j = u' j) → (elig i u ↔ elig i u')) (q : ℕ) :
    (product (fun _ : ι => bernoulli p hp)).pr
        (fun u => (∀ i, elig i u → u i = false) ∧ q ≤ (univ.filter (fun i => elig i u)).card) ≤
      (1 - p) ^ q := by
  set P := product (fun _ : ι => bernoulli p hp) with hP
  have h1p : 0 < 1 - p := by linarith
  have hinv : 1 ≤ (1 - p)⁻¹ := (one_le_inv₀ h1p).mpr (by linarith [hp.1])
  let g : ι → (ι → Bool) → ℝ := fun i u =>
    if elig i u then (if u i = true then 0 else (1 - p)⁻¹) else 1
  have hg0 : ∀ i u, 0 ≤ g i u := fun i u => by
    simp only [g]
    split_ifs <;> positivity
  -- the martingale has expectation one over any set of processed coordinates
  have key : ∀ S : Finset ι, P.ev (fun u => ∏ i ∈ S, g i u) = 1 := by
    intro S
    induction S using Finset.induction_on_max_value rk with
    | empty => simp [Law.ev, P.total]
    | insert a S haS hmax ih =>
      rw [hP, ev_resample _ a, ← hP, ← ih]
      congr 1
      funext u
      have hS : ∀ b, ∏ i ∈ S, g i (Function.update u a b) = ∏ i ∈ S, g i u := by
        intro b
        refine prod_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun h => haS (h ▸ hi)
        have he : elig i (Function.update u a b) ↔ elig i u := by
          refine hadapt i _ _ fun j hj => ?_
          have hja : j ≠ a := by
            rintro rfl
            exact absurd (hmax i hi) (not_le.mpr hj)
          exact Function.update_of_ne hja _ _
        simp only [g, he, Function.update_of_ne hia]
      have ha : ∀ b, elig a (Function.update u a b) ↔ elig a u := by
        intro b
        refine hadapt a _ _ fun j hj => ?_
        have hja : j ≠ a := by
          rintro rfl
          exact lt_irrefl _ hj
        exact Function.update_of_ne hja _ _
      have hgt : g a (Function.update u a true) = if elig a u then 0 else 1 := by
        simp only [g, ha, Function.update_self]
        simp
      have hgf : g a (Function.update u a false) = if elig a u then (1 - p)⁻¹ else 1 := by
        simp only [g, ha, Function.update_self]
        simp
      rw [bernoulli_ev]
      simp only [prod_insert haS, hS]
      rw [hgt, hgf]
      by_cases he : elig a u
      · simp only [he, ite_true]
        rw [zero_mul, mul_zero, zero_add, ← mul_assoc, mul_inv_cancel₀ h1p.ne', one_mul]
      · simp only [he, ite_false]
        ring
  have hM := key univ
  -- Markov's inequality against the martingale
  have hmark := P.pr_mul_le_ev (A := fun u => (∀ i, elig i u → u i = false) ∧
      q ≤ (univ.filter (fun i => elig i u)).card) (f := fun u => ∏ i, g i u)
      (c := ((1 - p)⁻¹) ^ q) (fun u => prod_nonneg fun i _ => hg0 i u) (by
    rintro u ⟨habs, hq⟩
    have hval : ∏ i, g i u = ((1 - p)⁻¹) ^ (univ.filter (fun i => elig i u)).card := by
      rw [← prod_const, prod_filter]
      refine prod_congr rfl fun i _ => ?_
      by_cases he : elig i u
      · simp [g, he, habs i he]
      · simp [g, he]
    rw [hval]
    exact pow_le_pow_right₀ hinv hq)
  rw [hM, inv_pow] at hmark
  have hpos : 0 < (1 - p) ^ q := pow_pos h1p q
  calc P.pr _ = P.pr _ * ((1 - p) ^ q)⁻¹ * (1 - p) ^ q := by
        field_simp
    _ ≤ 1 * (1 - p) ^ q := mul_le_mul_of_nonneg_right hmark hpos.le
    _ = _ := one_mul _

end LowerBound.Exposure

/- Large sets have many distinct images under at least one of the two projections
except on an event of small probability. -/

namespace LowerBound

open Finset

namespace Projection
open FiniteProbability

variable {V A : Type*} [Fintype V] [Fintype A] [Nonempty A] [DecidableEq V] [DecidableEq A]

/-- Independent uniform choices of a base vertex for every vertex of a blow-up. -/
noncomputable def law (V A : Type*) [Fintype V] [Fintype A] [Nonempty A] [DecidableEq V] :
    Law (V → A) := product (fun _ : V => uniform A)

/-- All vertices of `I` project into a specified `J`. -/
def box (I : Finset V) (J : Finset A) : Finset (V → A) :=
  Fintype.piFinset (fun v => if v ∈ I then J else univ)

omit [DecidableEq A] in
theorem box_prob (I : Finset V) (J : Finset A) :
    (law V A).prob (box I J) = ((J.card : ℝ) / Fintype.card A)^I.card := by
  rw [law, box, prob_box]
  have he (v : V) : (uniform A).prob (if v ∈ I then J else univ) =
      if v ∈ I then (J.card : ℝ) / Fintype.card A else 1 := by
    by_cases h : v ∈ I <;> simp [h, Law.prob, uniform, Fintype.card_ne_zero, div_eq_mul_inv]
  simp_rw [he]
  rw [← prod_filter]
  simp [div_pow]

/-- Finite form of the one-color estimate in Lemma 4.1. -/
theorem small_image (I : Finset V) (a : ℕ) (ha : a ≤ Fintype.card A) :
    (law V A).prob (univ.filter (fun r : V → A => (I.image r).card ≤ a)) ≤
      ((Fintype.card A).choose a : ℝ) * ((a : ℝ) / Fintype.card A)^I.card := by
  classical
  let fam := (univ : Finset A).powersetCard a
  have hsub : univ.filter (fun r : V → A => (I.image r).card ≤ a) ⊆ fam.biUnion (box I) := by
    intro r hr
    obtain ⟨J, hJ, _, hcard⟩ := exists_subsuperset_card_eq (subset_univ (I.image r))
      (mem_filter.mp hr).2 (by simpa using ha)
    refine mem_biUnion.mpr ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro v
    split_ifs with h
    · exact hJ (mem_image_of_mem r h)
    · exact mem_univ _
  calc
    _ ≤ _ := (law V A).prob_mono hsub
    _ ≤ _ := (law V A).union_bound fam (box I)
    _ = _ := by
      calc
        _ = ∑ _J ∈ fam, ((a : ℝ) / Fintype.card A)^I.card := by
          apply sum_congr rfl
          intro J hJ
          rw [box_prob, (mem_powersetCard.mp hJ).2]
        _ = _ := by simp [fam]

/-- Independent red and blue maps have no common small projection except on an event
bounded by the union over all `K`-sets. -/
theorem small_both (K a : ℕ) (ha : a ≤ Fintype.card A) :
    let P := (law V A).independent (law V A)
    let E (I : Finset V) := univ.filter (fun r : V → A => (I.image r).card ≤ a)
    P.prob (((univ : Finset V).powersetCard K).biUnion (fun I => E I ×ˢ E I)) ≤
      ((Fintype.card V).choose K : ℝ) *
      (((Fintype.card A).choose a : ℝ) * ((a : ℝ) / Fintype.card A)^K)^2 := by
  classical
  dsimp only
  apply (Law.union_bound _ _ _).trans
  calc
    _ ≤ ∑ _I ∈ (univ : Finset V).powersetCard K,
        (((Fintype.card A).choose a : ℝ) * ((a : ℝ) / Fintype.card A)^K)^2 := by
      apply sum_le_sum
      intro I hI
      rw [Law.prob_independent, sq, ← (mem_powersetCard.mp hI).2]
      have h := small_image (A := A) I a ha
      exact mul_self_le_mul_self (sum_nonneg (fun r _ => (law V A).nonneg r)) h
    _ = _ := by simp

/-- Lemma 4.1 as a statement about events: some `K`-set has a small image under both of
two independent uniform maps. -/
theorem small_both_pr (K a : ℕ) (ha : a ≤ Fintype.card A) :
    ((law V A).independent (law V A)).pr (fun q : (V → A) × (V → A) =>
        ∃ I : Finset V, I.card = K ∧ (I.image q.1).card ≤ a ∧ (I.image q.2).card ≤ a) ≤
      ((Fintype.card V).choose K : ℝ) *
        (((Fintype.card A).choose a : ℝ) * ((a : ℝ) / Fintype.card A) ^ K) ^ 2 := by
  classical
  rw [Law.pr_eq_prob]
  refine le_trans (Law.prob_mono _ fun q hq => ?_) (small_both (V := V) (A := A) K a ha)
  obtain ⟨I, hI, h1, h2⟩ := (mem_filter.mp hq).2
  exact mem_biUnion.mpr ⟨I, mem_powersetCard.mpr ⟨subset_univ _, hI⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩⟩

omit [Fintype V] [Fintype A] [Nonempty A] [DecidableEq V] in
/-- A set with a large image contains a set of prescribed size on which the map is
injective. -/
theorem exists_injOn_subset (I : Finset V) (r : V → A) {s : ℕ} (hs : s ≤ (I.image r).card) :
    ∃ J ⊆ I, J.card = s ∧ Set.InjOn r (J : Set V) := by
  have h : Set.SurjOn r (I : Set V) (I.image r : Finset A) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact ⟨x, hx, rfl⟩
  obtain ⟨J, hJ, hi, he⟩ := exists_subset_injOn_image_eq_of_surjOn (I : Set V) (I.image r) h
  have hc : J.card = (I.image r).card :=
    (card_image_of_injOn hi).symm.trans (congrArg card he)
  obtain ⟨J', hJ', hc'⟩ := exists_subset_card_eq (hs.trans hc.ge)
  exact ⟨J', hJ'.trans hJ, hc', hi.mono (coe_subset.mpr hJ')⟩

end Projection
end LowerBound

/- Pull each colour back to the common vertex set and remove edges to break triangles. -/

namespace LowerBound

namespace Construction

variable {V A B : Type*} [LinearOrder A] [LinearOrder B]

/-- A red edge that survives both triangle deletion rules. The two conditions run over
actual vertices, so a vertex of the base graph with empty fiber causes no deletion. -/
def Survives (R : SimpleGraph A) (B₀ : SimpleGraph B) (r : V → A) (b : V → B)
    (v w : V) : Prop :=
  R.Adj (r v) (r w) ∧
    (∀ z, r z < r v → r z < r w → R.Adj (r z) (r v) → ¬ R.Adj (r z) (r w)) ∧
    (∀ z, B₀.Adj (b z) (b v) → ¬ B₀.Adj (b z) (b w))

omit [LinearOrder B] in
theorem survives_symm {R : SimpleGraph A} {B₀ : SimpleGraph B} {r : V → A} {b : V → B}
    {v w : V} (h : Survives R B₀ r b v w) : Survives R B₀ r b w v :=
  ⟨h.1.symm, fun z hz₁ hz₂ h₁ h₂ => h.2.1 z hz₂ hz₁ h₂ h₁,
    fun z h₁ h₂ => h.2.2 z h₂ h₁⟩

/-- The simple graph underlying the surviving red and blue edges. -/
def graph (R : SimpleGraph A) (B₀ : SimpleGraph B) (r : V → A) (b : V → B) : SimpleGraph V where
  Adj v w := Survives R B₀ r b v w ∨ Survives B₀ R b r v w
  symm := ⟨fun _ _ => Or.imp survives_symm survives_symm⟩
  loopless := ⟨fun _ h => h.elim (fun a => R.loopless.irrefl _ a.1)
    (fun a => B₀.loopless.irrefl _ a.1)⟩

omit [LinearOrder B] in
theorem no_monochromatic_triangle {R : SimpleGraph A} {S : SimpleGraph B}
    {r : V → A} {b : V → B}
    {u v w : V} (e : Survives R S r b u v) (f : Survives R S r b u w)
    (g : Survives R S r b v w) : False := by
  have hu := e.1.ne
  have hv := f.1.ne
  have hw := g.1.ne
  by_cases h : r w < r u ∧ r w < r v
  · exact e.2.1 w h.1 h.2 f.1.symm g.1.symm
  by_cases h' : r u < r v
  · exact g.2.1 u h' (by grind) e.1 f.1
  · exact f.2.1 v (by grind) (by grind) e.1.symm g.1

/-- Every pair of input graphs and projections yields a triangle-free graph. -/
theorem triangle_free (R : SimpleGraph A) (B₀ : SimpleGraph B) (r : V → A) (b : V → B) :
    (graph R B₀ r b).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp ht
  rcases hxy with hr | hb <;> rcases hxz with hr' | hb' <;> rcases hyz with hr'' | hb''
  · exact no_monochromatic_triangle hr hr' hr''
  · exact hb''.2.2 x hr.1 hr'.1
  · exact hb'.2.2 y hr.1.symm hr''.1
  · exact hr.2.2 z hb'.1.symm hb''.1.symm
  · exact hb.2.2 z hr'.1.symm hr''.1.symm
  · exact hr'.2.2 y hb.1.symm hb''.1
  · exact hr''.2.2 x hb.1 hb'.1
  · exact no_monochromatic_triangle hb hb' hb''

/-- The construction is symmetric in the two colours. -/
theorem graph_comm (R : SimpleGraph A) (B₀ : SimpleGraph B) (r : V → A) (b : V → B) :
    graph R B₀ r b = graph B₀ R b r :=
  SimpleGraph.ext (funext fun _ => funext fun _ => propext or_comm)

end Construction
end LowerBound

/- Each colour uses independent Bernoulli edges and a uniformly random projection. -/

namespace LowerBound.Construction

open FiniteProbability Finset

/-- Coordinates of the edge bits. Only the sorted pairs are ever read. -/
abbrev Coord (m : ℕ) := Fin m × Fin m

/-- The coordinate carrying the bit of the unordered pair `{a,b}`. -/
def key {m : ℕ} (a b : Fin m) : Coord m := (min a b, max a b)

theorem key_comm {m : ℕ} (a b : Fin m) : key a b = key b a := by
  simp [key, min_comm, max_comm]

theorem key_of_lt {m : ℕ} {a b : Fin m} (h : a < b) : key a b = (a, b) := by
  simp [key, min_eq_left h.le, max_eq_right h.le]

theorem key_eq_key_iff {m : ℕ} {a b c d : Fin m} :
    key a b = key c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [key, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
    · rw [min_eq_left hab, min_eq_left hcd] at h1
      rw [max_eq_right hab, max_eq_right hcd] at h2
      exact Or.inl ⟨h1, h2⟩
    · rw [min_eq_left hab, min_eq_right hcd] at h1
      rw [max_eq_right hab, max_eq_left hcd] at h2
      exact Or.inr ⟨h1, h2⟩
    · rw [min_eq_right hab, min_eq_left hcd] at h1
      rw [max_eq_left hab, max_eq_right hcd] at h2
      exact Or.inr ⟨h2, h1⟩
    · rw [min_eq_right hab, min_eq_right hcd] at h1
      rw [max_eq_left hab, max_eq_left hcd] at h2
      exact Or.inl ⟨h2, h1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨min_comm _ _, max_comm _ _⟩

theorem key_left_inj {m : ℕ} {x a b : Fin m} : key x a = key x b ↔ a = b := by
  rw [key_eq_key_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h1, h2⟩)
    · exact h
    · exact h2.trans h1
  · exact fun h => Or.inl ⟨rfl, h⟩

/-- At most two ordered pairs share a coordinate. -/
theorem card_key_fiber_le {m : ℕ} (e : Coord m) :
    (univ.filter (fun q : Coord m => key q.1 q.2 = e)).card ≤ 2 := by
  have hsub : univ.filter (fun q : Coord m => key q.1 q.2 = e) ⊆ {(e.1, e.2), (e.2, e.1)} := by
    rintro ⟨a, b⟩ hq
    have hq' : key a b = e := (mem_filter.mp hq).2
    simp only [key] at hq'
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, max_eq_right hab] at hq'
      simp [← hq']
    · rw [min_eq_right hab, max_eq_left hab] at hq'
      simp [← hq']
  exact (card_le_card hsub).trans card_le_two

/-- Reconstruct an undirected simple graph from its independent edge bits. -/
def baseGraph {m : ℕ} (u : Coord m → Bool) : SimpleGraph (Fin m) where
  Adj a b := a ≠ b ∧ u (key a b) = true
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [key_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem baseGraph_adj {m : ℕ} {u : Coord m → Bool} {a b : Fin m} :
    (baseGraph u).Adj a b ↔ a ≠ b ∧ u (key a b) = true := Iff.rfl

/-- Independent edge bits of density `p`. -/
noncomputable def edgeLaw (m : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) : Law (Coord m → Bool) :=
  product (fun _ : Coord m => bernoulli p hp)

/-- Independent uniform choices of a base vertex for each vertex. -/
noncomputable def mapLaw (n m : ℕ) [NeZero m] : Law (Fin n → Fin m) :=
  Projection.law (Fin n) (Fin m)

/-- One colour: a base graph together with a projection of the vertices. -/
abbrev Color (n m : ℕ) := (Coord m → Bool) × (Fin n → Fin m)

/-- Two independent colours. The first is called red and the second blue. -/
abbrev Sample (n m : ℕ) := Color n m × Color n m

/-- The law of one colour. -/
noncomputable def colorLaw (n m : ℕ) [NeZero m] (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    Law (Color n m) :=
  (edgeLaw m p hp).independent (mapLaw n m)

/-- Joint finite product law from Section 2. -/
noncomputable def sampleLaw (n m : ℕ) [NeZero m] (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    Law (Sample n m) :=
  (colorLaw n m p hp).independent (colorLaw n m p hp)

/-- The final graph generated by one draw of all the random variables. -/
def realization {n m : ℕ} (z : Sample n m) : SimpleGraph (Fin n) :=
  graph (baseGraph z.1.1) (baseGraph z.2.1) z.1.2 z.2.2

/-- Every outcome in the product space produces a triangle-free graph. -/
theorem realization_free {n m : ℕ} (z : Sample n m) : (realization z).CliqueFree 3 :=
  triangle_free _ _ _ _

/-- Exchanging the two colours does not change the final graph. -/
theorem realization_swap {n m : ℕ} (z : Sample n m) : realization z.swap = realization z :=
  graph_comm _ _ _ _

open scoped Classical in
/-- Chernoff bound for the `ω`-weighted number of edges leaving the base vertices in `B`.
The weights are bounded by `c₀`, and each edge bit is counted from at most two sides. -/
theorem wdeg_tail {m : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (B : Finset (Fin m))
    (ω : Fin m → ℝ) (hω0 : ∀ z, 0 ≤ ω z) {c₀ : ℝ} (hc₀ : 0 < c₀) (hω : ∀ z, ω z ≤ c₀)
    {μ : ℝ} (hμ : p * (B.card * ∑ z, ω z) ≤ μ) (a : ℝ) :
    (edgeLaw m p hp).pr
        (fun u => a ≤ ∑ x ∈ B, ∑ z, if (baseGraph u).Adj x z then ω z else 0) ≤
      Real.exp (((Real.exp 1 - 1) * μ - a) / (2 * c₀)) := by
  let c : Coord m → ℝ := fun q => if q.1 ∈ B ∧ q.1 ≠ q.2 then ω q.2 else 0
  let c' : Coord m → ℝ := fun e => ∑ q ∈ univ.filter (fun q : Coord m => key q.1 q.2 = e), c q
  have hc0 : ∀ q, 0 ≤ c q := fun q => by
    simp only [c]
    split_ifs
    · exact hω0 _
    · exact le_rfl
  have hcle : ∀ q, c q ≤ c₀ := fun q => by
    simp only [c]
    split_ifs
    · exact hω _
    · exact hc₀.le
  have hc'0 : ∀ e, 0 ≤ c' e := fun e => sum_nonneg fun q _ => hc0 q
  have hc'le : ∀ e, c' e ≤ 2 * c₀ := fun e => by
    calc c' e ≤ ∑ _q ∈ univ.filter (fun q : Coord m => key q.1 q.2 = e), c₀ :=
          sum_le_sum fun q _ => hcle q
      _ = (univ.filter (fun q : Coord m => key q.1 q.2 = e)).card * c₀ := by simp
      _ ≤ 2 * c₀ := by
        have : ((univ.filter (fun q : Coord m => key q.1 q.2 = e)).card : ℝ) ≤ 2 := by
          exact_mod_cast card_key_fiber_le e
        exact mul_le_mul_of_nonneg_right this hc₀.le
  -- rewrite the weighted count as a sum over coordinates
  have hrew : ∀ u : Coord m → Bool,
      (∑ x ∈ B, ∑ z, if (baseGraph u).Adj x z then ω z else 0) =
        ∑ e, if u e = true then c' e else 0 := by
    intro u
    have h1 : (∑ x ∈ B, ∑ z, if (baseGraph u).Adj x z then ω z else 0) =
        ∑ q : Coord m, if u (key q.1 q.2) = true then c q else 0 := by
      rw [Fintype.sum_prod_type]
      refine Eq.trans (sum_congr rfl fun x hx => sum_congr rfl fun z _ => ?_)
        (sum_subset (subset_univ B) fun x _ hx => sum_eq_zero fun z _ => ?_)
      · by_cases hxz : x = z <;> by_cases hu : u (key x z) = true <;>
          simp [baseGraph, c, hx, hxz, hu]
      · simp [c, hx]
    rw [h1, ← sum_fiberwise univ (fun q : Coord m => key q.1 q.2)]
    refine sum_congr rfl fun e _ => ?_
    by_cases hu : u e = true
    · rw [ite_eq_left hu]
      refine sum_congr rfl fun q hq => ?_
      rw [(mem_filter.mp hq).2, ite_eq_left hu]
    · rw [ite_eq_right hu]
      refine sum_eq_zero fun q hq => ?_
      rw [(mem_filter.mp hq).2, ite_eq_right hu]
  have hmean : ∑ e : Coord m, (bernoulli p hp).ev (fun b => if b = true then c' e else 0) ≤ μ := by
    have h2 : ∑ e : Coord m, (bernoulli p hp).ev (fun b => if b = true then c' e else 0) =
        p * ∑ q : Coord m, c q := by
      simp only [bernoulli_ev, ite_true, Bool.false_eq_true, ite_false, mul_zero, add_zero]
      rw [← mul_sum]
      congr 1
      exact sum_fiberwise univ (fun q : Coord m => key q.1 q.2) c
    rw [h2]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hp.1) hμ
    rw [Fintype.sum_prod_type]
    calc (∑ x, ∑ z, c (x, z)) ≤ ∑ x, if x ∈ B then ∑ z, ω z else 0 := by
          refine sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ B
          · rw [ite_eq_left hx]
            refine sum_le_sum fun z _ => ?_
            simp only [c]
            split_ifs
            · exact le_rfl
            · exact hω0 z
          · rw [ite_eq_right hx]
            refine (sum_eq_zero fun z _ => ?_).le
            simp [c, hx]
      _ = B.card * ∑ z, ω z := by
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  have := bounded_sum_tail (fun _ : Coord m => bernoulli p hp)
    (fun e b => if b = true then c' e else 0) (b := 2 * c₀) (by positivity)
    (fun e b => by
      by_cases hb : b = true
      · simpa [hb] using ⟨hc'0 e, hc'le e⟩
      · simpa [hb] using hc₀.le) hmean a
  simpa only [edgeLaw, hrew] using this

end LowerBound.Construction

/- Count pairs blocked by a common neighbour. Count pairs within a fibre only once,
even when their images have several common neighbours. -/

namespace LowerBound.Deletions

open Finset

section Incidence

variable {V A : Type*} [DecidableEq V]

/-- First two terms of inclusion-exclusion, using a uniform codegree bound. -/
theorem incidence_le (T : Finset A) (X : A → Finset V) (b : ℕ)
    (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (X i ∩ X j).card ≤ b) :
    ∑ i ∈ T, (X i).card ≤ (T.biUnion X).card + T.card.choose 2 * b := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have ho : X i ∩ T.biUnion X = T.biUnion (fun j => X i ∩ X j) := by ext; simp; aesop
    have hcross : (X i ∩ T.biUnion X).card ≤ T.card * b := by
      rw [ho]
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _j ∈ T, b := sum_le_sum fun j hj => h i (mem_insert_self ..) j
          (mem_insert_of_mem hj) (fun e => hi (e.symm ▸ hj))
        _ = _ := by simp
    have hprev := ih (fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have hcount := card_union_add_card_inter (X i) (T.biUnion X)
    rw [sum_insert hi, biUnion_insert, card_insert_of_notMem hi, Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, add_mul]
    change (X i).card + ∑ j ∈ T, (X j).card ≤
      (X i ∪ T.biUnion X).card + (T.card * b + T.card.choose 2 * b)
    omega

end Incidence

variable {n m : ℕ}

/-- Strictly increasing pairs of vertices of `J`: one representative of each unordered pair. -/
def pairsLt (J : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (J ×ˢ J).filter (fun e => e.1 < e.2)

theorem card_pairsLt (J : Finset (Fin n)) :
    ((pairsLt J).card : ℝ) = J.card * (J.card - 1) / 2 := by
  rw [pairsLt, card_product_filter_lt, Nat.cast_choose_two]

theorem card_pairsLt_le (J : Finset (Fin n)) : ((pairsLt J).card : ℝ) ≤ (J.card : ℝ) ^ 2 / 2 := by
  rw [card_pairsLt]
  nlinarith [(Nat.cast_nonneg J.card : (0 : ℝ) ≤ J.card)]

theorem mem_pairsLt {J : Finset (Fin n)} {e : Fin n × Fin n} :
    e ∈ pairsLt J ↔ e.1 ∈ J ∧ e.2 ∈ J ∧ e.1 < e.2 := by
  simp [pairsLt, and_assoc]

/-- Pairs of `J` inside a fibre of the projection. -/
def fiberPairs (π : Fin n → Fin m) (J : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (pairsLt J).filter (fun e => π e.1 = π e.2)

theorem fiberPairs_eq_empty {π : Fin n → Fin m} {J : Finset (Fin n)}
    (hinj : Set.InjOn π (J : Set (Fin n))) : fiberPairs π J = ∅ := by
  refine filter_eq_empty_iff.mpr fun e he hf => ?_
  obtain ⟨h1, h2, hlt⟩ := mem_pairsLt.mp he
  exact hlt.ne (hinj (mem_coe.mpr h1) (mem_coe.mpr h2) hf)

/-- Few pairs lie inside fibres when every fibre is small. -/
theorem fiberPairs_card_le (π : Fin n → Fin m) {φ : ℝ}
    (hφ : ∀ a, ((univ.filter (fun v => π v = a)).card : ℝ) ≤ φ) (J : Finset (Fin n)) :
    ((fiberPairs π J).card : ℝ) ≤ φ * J.card / 2 := by
  have hsub : fiberPairs π J ⊆ univ.biUnion (fun a => pairsLt (J.filter (fun v => π v = a))) := by
    intro e he
    obtain ⟨hp, hf⟩ := mem_filter.mp he
    obtain ⟨h1, h2, hlt⟩ := mem_pairsLt.mp hp
    exact mem_biUnion.mpr ⟨π e.1, mem_univ _, mem_pairsLt.mpr
      ⟨mem_filter.mpr ⟨h1, rfl⟩, mem_filter.mpr ⟨h2, hf.symm⟩, hlt⟩⟩
  have h1 : ((fiberPairs π J).card : ℝ) ≤
      ∑ a, ((pairsLt (J.filter (fun v => π v = a))).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h2 : ∀ a, ((pairsLt (J.filter (fun v => π v = a))).card : ℝ) ≤
      φ / 2 * (J.filter (fun v => π v = a)).card := by
    intro a
    have hk : ((J.filter (fun v => π v = a)).card : ℝ) ≤ φ :=
      le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ J))) (hφ a)
    have hk0 : (0 : ℝ) ≤ (J.filter (fun v => π v = a)).card := Nat.cast_nonneg _
    rw [card_pairsLt]
    nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hk)]
  have h3 : (∑ a, ((J.filter (fun v => π v = a)).card : ℝ)) = J.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := π) (s := J) (t := univ)
      (fun _ _ => mem_univ _)).symm
  calc _ ≤ ∑ a, φ / 2 * ((J.filter (fun v => π v = a)).card : ℝ) :=
        h1.trans (sum_le_sum fun a _ => h2 a)
    _ = φ * J.card / 2 := by
      rw [← mul_sum, h3]
      ring

section Cherries

variable (H : SimpleGraph (Fin m)) (π : Fin n → Fin m)

open scoped Classical in
/-- Number of vertices of `J` whose projection is adjacent to `x`. -/
noncomputable def dcount (J : Finset (Fin n)) (x : Fin m) : ℕ :=
  (J.filter (fun v => H.Adj x (π v))).card

open scoped Classical in
/-- Pairs of `J` in distinct fibres whose projections are both adjacent to `x`. -/
noncomputable def cherry (J : Finset (Fin n)) (x : Fin m) : Finset (Fin n × Fin n) :=
  (pairsLt J).filter (fun e => π e.1 ≠ π e.2 ∧ H.Adj x (π e.1) ∧ H.Adj x (π e.2))

open scoped Classical in
/-- Pairs of `J` whose projections have a common neighbour in the base graph. -/
noncomputable def closedPairs (J : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (pairsLt J).filter (fun e => ∃ x, H.Adj x (π e.1) ∧ H.Adj x (π e.2))

/-- The cherry count at `x`, discarded when more than `t` vertices of `J` lie over the
neighbourhood of `x`. -/
noncomputable def smallCherries (t : ℝ) (J : Finset (Fin n)) (x : Fin m) : ℝ :=
  if (dcount H π J x : ℝ) ≤ t then ((cherry H π J x).card : ℝ) else 0

theorem cherry_card_le (J : Finset (Fin n)) (x : Fin m) :
    ((cherry H π J x).card : ℝ) ≤ (dcount H π J x : ℝ) ^ 2 / 2 := by
  classical
  have hsub : cherry H π J x ⊆ pairsLt (J.filter (fun v => H.Adj x (π v))) := by
    intro e he
    obtain ⟨hp, -, h1, h2⟩ := mem_filter.mp he
    obtain ⟨hj1, hj2, hlt⟩ := mem_pairsLt.mp hp
    exact mem_pairsLt.mpr ⟨mem_filter.mpr ⟨hj1, h1⟩, mem_filter.mpr ⟨hj2, h2⟩, hlt⟩
  calc ((cherry H π J x).card : ℝ)
      ≤ ((pairsLt (J.filter (fun v => H.Adj x (π v)))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ _ := card_pairsLt_le _

theorem smallCherries_nonneg (t : ℝ) (J : Finset (Fin n)) (x : Fin m) :
    0 ≤ smallCherries H π t J x := by
  unfold smallCherries
  split_ifs <;> positivity

theorem smallCherries_le {t : ℝ} (ht : 0 ≤ t) (J : Finset (Fin n)) (x : Fin m) :
    smallCherries H π t J x ≤ t ^ 2 / 2 := by
  unfold smallCherries
  split_ifs with h
  · have h0 : (0 : ℝ) ≤ dcount H π J x := Nat.cast_nonneg _
    exact (cherry_card_le H π J x).trans (by nlinarith)
  · positivity

/-- A closed pair lies in a fibre or is a cherry over some base vertex. -/
theorem closedPairs_card_le (J : Finset (Fin n)) :
    ((closedPairs H π J).card : ℝ) ≤
      (fiberPairs π J).card + ∑ x, ((cherry H π J x).card : ℝ) := by
  classical
  have hsub : closedPairs H π J ⊆ fiberPairs π J ∪ univ.biUnion (cherry H π J) := by
    intro e he
    obtain ⟨hp, x, h1, h2⟩ := mem_filter.mp he
    by_cases hf : π e.1 = π e.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hf⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x, mem_univ _, mem_filter.mpr ⟨hp, hf, h1, h2⟩⟩)
  have := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  exact_mod_cast this

open scoped Classical in
theorem dcount_le_card_filter (J : Finset (Fin n)) (x : Fin m) :
    dcount H π J x ≤ (univ.filter (fun v => H.Adj x (π v))).card :=
  card_le_card (filter_subset_filter _ (subset_univ J))

open scoped Classical in
/-- On a set where the projection is injective, `dcount` is at most the base degree. -/
theorem dcount_le_of_injOn {J : Finset (Fin n)} (hinj : Set.InjOn π (J : Set (Fin n)))
    (x : Fin m) : dcount H π J x ≤ (univ.filter (fun z => H.Adj x z)).card := by
  unfold dcount
  rw [← card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ J)))]
  refine card_le_card fun z hz => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩

open scoped Classical in
/-- Two blown-up neighbourhoods meet in at most a base codegree times a fibre size. -/
theorem inter_card_le {φ β₀ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ : ∀ a, ((univ.filter (fun v => π v = a)).card : ℝ) ≤ φ) {x y : Fin m}
    (hc : ((univ.filter (fun z => H.Adj x z ∧ H.Adj y z)).card : ℝ) ≤ β₀)
    (J : Finset (Fin n)) :
    ((J.filter (fun v => H.Adj x (π v)) ∩ J.filter (fun v => H.Adj y (π v))).card : ℝ) ≤
      β₀ * φ := by
  set A := univ.filter (fun v : Fin n => H.Adj x (π v) ∧ H.Adj y (π v)) with hA
  set CN := univ.filter (fun z => H.Adj x z ∧ H.Adj y z) with hCN
  have hsub : J.filter (fun v => H.Adj x (π v)) ∩ J.filter (fun v => H.Adj y (π v)) ⊆ A := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
  have hAc : (A.card : ℝ) = ∑ z ∈ CN, ((A.filter (fun v => π v = z)).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (f := π) (s := A) (t := CN)
      (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)
  calc _ ≤ (A.card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = _ := hAc
    _ ≤ ∑ _z ∈ CN, φ := sum_le_sum fun z _ =>
        le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ A))) (hφ z)
    _ = CN.card * φ := by simp
    _ ≤ β₀ * φ := mul_le_mul_of_nonneg_right hc hφ0

open scoped Classical in
/-- The deterministic core of Lemma 3.2: the total number of cherries over all base
vertices, split according to the size of `dcount`. -/
theorem sum_cherry_le {J : Finset (Fin n)} {b₀ : ℕ} {t₁ t₂ Y₀ β aS Dj : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 ≤ t₂) (ht : t₂ ≤ t₁) (hb₀ : b₀ ≤ m) (hY : Y₀ ≤ b₀ * t₂)
    (hβ : 0 ≤ β) (hDj : 0 ≤ Dj)
    (hM : ∀ B : Finset (Fin m), B.card = b₀ → (∑ x ∈ B, (dcount H π J x : ℝ)) < Y₀)
    (hS : (∑ x ∈ (J.image π)ᶜ, smallCherries H π t₂ J x) ≤ aS)
    (hcod : ∀ x y, x ≠ y →
      ((J.filter (fun v => H.Adj x (π v)) ∩ J.filter (fun v => H.Adj y (π v))).card : ℝ) ≤ β)
    (hD : ∀ x, (dcount H π J x : ℝ) ≤ Dj) :
    (∑ x, ((cherry H π J x).card : ℝ)) ≤
      Dj / 2 * (J.card + (Y₀ / t₁) ^ 2 * β / 2) + t₁ * Y₀ / 2 + J.card * t₂ ^ 2 / 2 + aS := by
  have hd0 : ∀ x, (0 : ℝ) ≤ dcount H π J x := fun x => Nat.cast_nonneg _
  have hq : ∀ x, ((cherry H π J x).card : ℝ) ≤ (dcount H π J x : ℝ) ^ 2 / 2 :=
    fun x => cherry_card_le H π J x
  set U := univ.filter (fun x => t₂ < (dcount H π J x : ℝ)) with hU
  set Lc := univ.filter (fun x => t₁ < (dcount H π J x : ℝ)) with hLc
  -- the vertices above the small threshold carry a bounded total
  have hA : (∑ x ∈ U, (dcount H π J x : ℝ)) < Y₀ := by
    rcases le_or_gt b₀ U.card with hle | hlt
    · obtain ⟨B, hBU, hBc⟩ := exists_subset_card_eq hle
      have h1 := hM B hBc
      have h2 : (b₀ : ℝ) * t₂ ≤ ∑ x ∈ B, (dcount H π J x : ℝ) := by
        rw [← hBc]
        calc (B.card : ℝ) * t₂ = ∑ _x ∈ B, t₂ := by simp
          _ ≤ ∑ x ∈ B, (dcount H π J x : ℝ) :=
            sum_le_sum fun x hx => (mem_filter.mp (hBU hx)).2.le
      linarith
    · obtain ⟨B, hUB, -, hBc⟩ :=
        exists_subsuperset_card_eq (subset_univ U) hlt.le (by simpa using hb₀)
      exact (sum_le_sum_of_subset_of_nonneg hUB (fun x _ _ => hd0 x)).trans_lt (hM B hBc)
  have hLU : Lc ⊆ U := fun x hx =>
    mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt ht (mem_filter.mp hx).2⟩
  -- few vertices are above the large threshold
  have hB1 : (Lc.card : ℝ) * t₁ ≤ ∑ x ∈ Lc, (dcount H π J x : ℝ) := by
    calc (Lc.card : ℝ) * t₁ = ∑ _x ∈ Lc, t₁ := by simp
      _ ≤ _ := sum_le_sum fun x hx => (mem_filter.mp hx).2.le
  have hB2 : (∑ x ∈ Lc, (dcount H π J x : ℝ)) ≤ ∑ x ∈ U, (dcount H π J x : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hLU (fun x _ _ => hd0 x)
  have hB : (Lc.card : ℝ) ≤ Y₀ / t₁ := by
    rw [le_div_iff₀ ht₁]
    linarith
  -- inclusion-exclusion over the large vertices
  have hC : (∑ x ∈ Lc, (dcount H π J x : ℝ)) ≤ J.card + (Lc.card : ℝ) ^ 2 * β / 2 := by
    have hnat : ∑ x ∈ Lc, dcount H π J x ≤
        (Lc.biUnion (fun x => J.filter (fun v => H.Adj x (π v)))).card +
          Lc.card.choose 2 * ⌊β⌋₊ :=
      incidence_le Lc (fun x => J.filter (fun v => H.Adj x (π v))) ⌊β⌋₊
        (fun x _ y _ hxy => Nat.le_floor (hcod x y hxy))
    have hun : (Lc.biUnion (fun x => J.filter (fun v => H.Adj x (π v)))).card ≤ J.card :=
      card_le_card (biUnion_subset.mpr fun x _ => filter_subset _ _)
    have h1 : (∑ x ∈ Lc, (dcount H π J x : ℝ)) ≤
        (J.card : ℝ) + (Lc.card.choose 2 : ℝ) * (⌊β⌋₊ : ℝ) := by
      have := hnat.trans (Nat.add_le_add_right hun _)
      exact_mod_cast this
    have h2 : (Lc.card.choose 2 : ℝ) ≤ (Lc.card : ℝ) ^ 2 / 2 := by
      rw [Nat.cast_choose_two]
      nlinarith [(Nat.cast_nonneg Lc.card : (0 : ℝ) ≤ Lc.card)]
    have h3 : (⌊β⌋₊ : ℝ) ≤ β := Nat.floor_le hβ
    have h4 : (Lc.card.choose 2 : ℝ) * (⌊β⌋₊ : ℝ) ≤ (Lc.card : ℝ) ^ 2 / 2 * β :=
      mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity)
    linarith
  -- each vertex is charged to its class
  have hpt : ∀ x, ((cherry H π J x).card : ℝ) ≤
      smallCherries H π t₂ J x + (if x ∈ U then t₁ / 2 * (dcount H π J x : ℝ) else 0) +
        (if x ∈ Lc then Dj / 2 * (dcount H π J x : ℝ) else 0) := by
    intro x
    have hx0 := hd0 x
    by_cases h2 : (dcount H π J x : ℝ) ≤ t₂
    · have hU' : x ∉ U := fun h => absurd (mem_filter.mp h).2 (not_lt.mpr h2)
      have hL' : x ∉ Lc := fun h => hU' (hLU h)
      have hs : smallCherries H π t₂ J x = ((cherry H π J x).card : ℝ) := by
        simp [smallCherries, h2]
      simp [hs, hU', hL']
    · have hU' : x ∈ U := mem_filter.mpr ⟨mem_univ _, not_le.mp h2⟩
      have hs : smallCherries H π t₂ J x = 0 := by simp [smallCherries, h2]
      by_cases h1 : (dcount H π J x : ℝ) ≤ t₁
      · have hL' : x ∉ Lc := fun h => absurd (mem_filter.mp h).2 (not_lt.mpr h1)
        have : ((cherry H π J x).card : ℝ) ≤ t₁ / 2 * (dcount H π J x : ℝ) :=
          (hq x).trans (by nlinarith)
        simpa [hs, hU', hL'] using this
      · have hL' : x ∈ Lc := mem_filter.mpr ⟨mem_univ _, not_le.mp h1⟩
        have h5 : ((cherry H π J x).card : ℝ) ≤ Dj / 2 * (dcount H π J x : ℝ) :=
          (hq x).trans (by nlinarith [hD x])
        have h6 : 0 ≤ t₁ / 2 * (dcount H π J x : ℝ) := by positivity
        simp only [hs, hU', hL', ite_true, zero_add]
        linarith
  have hsum1 : (∑ x, smallCherries H π t₂ J x) ≤ J.card * t₂ ^ 2 / 2 + aS := by
    rw [← sum_add_sum_compl (J.image π)]
    have : (∑ x ∈ J.image π, smallCherries H π t₂ J x) ≤ J.card * t₂ ^ 2 / 2 := by
      calc _ ≤ ∑ _x ∈ J.image π, t₂ ^ 2 / 2 :=
            sum_le_sum fun x _ => smallCherries_le H π ht₂ J x
        _ = (J.image π).card * (t₂ ^ 2 / 2) := by simp
        _ ≤ J.card * (t₂ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_image_le) (by positivity)
        _ = _ := by ring
    linarith
  have hsum2 : (∑ x, if x ∈ U then t₁ / 2 * (dcount H π J x : ℝ) else 0) ≤ t₁ * Y₀ / 2 := by
    rw [sum_ite_mem, univ_inter, ← mul_sum]
    nlinarith
  have hsum3 : (∑ x, if x ∈ Lc then Dj / 2 * (dcount H π J x : ℝ) else 0) ≤
      Dj / 2 * (J.card + (Y₀ / t₁) ^ 2 * β / 2) := by
    rw [sum_ite_mem, univ_inter, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h7 : (Lc.card : ℝ) ^ 2 ≤ (Y₀ / t₁) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB 2
    nlinarith
  calc (∑ x, ((cherry H π J x).card : ℝ))
      ≤ ∑ x, (smallCherries H π t₂ J x +
          (if x ∈ U then t₁ / 2 * (dcount H π J x : ℝ) else 0) +
          (if x ∈ Lc then Dj / 2 * (dcount H π J x : ℝ) else 0)) :=
        sum_le_sum fun x _ => hpt x
    _ = (∑ x, smallCherries H π t₂ J x) +
          (∑ x, if x ∈ U then t₁ / 2 * (dcount H π J x : ℝ) else 0) +
          ∑ x, if x ∈ Lc then Dj / 2 * (dcount H π J x : ℝ) else 0 := by
        rw [sum_add_distrib, sum_add_distrib]
    _ ≤ _ := by linarith

end Cherries

end LowerBound.Deletions

/- Conditions on one colour that bound the number of blocked pairs. -/

namespace LowerBound.Construction

open Finset Deletions

/-- Numerical thresholds of the good event. -/
structure Thr where
  /-- Size of the vertex sets over which the union bounds run. -/
  s : ℕ
  /-- Number of base vertices in the medium-class union bound. -/
  b₀ : ℕ
  /-- Bound on the fibre sizes. -/
  φ : ℝ
  /-- Bound on the base degrees. -/
  Db : ℝ
  /-- Bound on the base codegrees. -/
  β₀ : ℝ
  /-- Bound on the blown-up neighbourhoods. -/
  D : ℝ
  /-- Threshold between the medium and the large class. -/
  t₁ : ℝ
  /-- Threshold between the small and the medium class. -/
  t₂ : ℝ
  /-- Bound on the total over the medium and large classes. -/
  Y₀ : ℝ
  /-- Bound on the truncated cherry count of the small class. -/
  aS : ℝ

/-- The side conditions on the thresholds used by the deterministic estimates. -/
structure Thr.Valid (θ : Thr) (m : ℕ) : Prop where
  ht₁ : 0 < θ.t₁
  ht₂ : 0 ≤ θ.t₂
  ht : θ.t₂ ≤ θ.t₁
  hb₀ : θ.b₀ ≤ m
  hY : θ.Y₀ ≤ θ.b₀ * θ.t₂
  hφ : 0 ≤ θ.φ
  hβ₀ : 0 ≤ θ.β₀
  hD : 0 ≤ θ.D
  hDb : 0 ≤ θ.Db

/-- The bound on the number of cherries when at most `Dj` vertices of the set lie over
any neighbourhood. -/
noncomputable def Thr.cherryCap (θ : Thr) (Dj : ℝ) : ℝ :=
  Dj / 2 * (θ.s + (θ.Y₀ / θ.t₁) ^ 2 * (θ.β₀ * θ.φ) / 2) + θ.t₁ * θ.Y₀ / 2 +
    θ.s * θ.t₂ ^ 2 / 2 + θ.aS

variable {n m : ℕ}

/-- Every fibre of the projection has at most `φ` vertices. -/
def FiberOK (θ : Thr) (π : Fin n → Fin m) : Prop :=
  ∀ a : Fin m, ((univ.filter (fun v => π v = a)).card : ℝ) ≤ θ.φ

section Neighbourhoods

open scoped Classical in
/-- Every base vertex has degree at most `Db`. -/
def DegOK (θ : Thr) (H : SimpleGraph (Fin m)) : Prop :=
  ∀ x, ((univ.filter (fun z => H.Adj x z)).card : ℝ) ≤ θ.Db

open scoped Classical in
/-- Two distinct base vertices have at most `β₀` common neighbours. -/
def CodegOK (θ : Thr) (H : SimpleGraph (Fin m)) : Prop :=
  ∀ x y, x ≠ y → ((univ.filter (fun z => H.Adj x z ∧ H.Adj y z)).card : ℝ) ≤ θ.β₀

open scoped Classical in
/-- Every blown-up neighbourhood has at most `D` vertices. -/
def XOK (θ : Thr) (H : SimpleGraph (Fin m)) (π : Fin n → Fin m) : Prop :=
  ∀ x, ((univ.filter (fun v => H.Adj x (π v))).card : ℝ) ≤ θ.D

/-- For every `s`-set `J`, any `b₀` base vertices see fewer than `Y₀` vertices of `J` in
total. -/
def MOK (θ : Thr) (H : SimpleGraph (Fin m)) (π : Fin n → Fin m) : Prop :=
  ∀ (J : Finset (Fin n)) (B : Finset (Fin m)), J.card = θ.s → B.card = θ.b₀ →
    (∑ x ∈ B, (dcount H π J x : ℝ)) < θ.Y₀

/-- For every `s`-set `J`, the truncated cherry counts over the base vertices outside the
projection of `J` total less than `aS`. -/
def SOK (θ : Thr) (H : SimpleGraph (Fin m)) (π : Fin n → Fin m) : Prop :=
  ∀ J : Finset (Fin n), J.card = θ.s →
    (∑ x ∈ (J.image π)ᶜ, smallCherries H π θ.t₂ J x) < θ.aS

/-- The good event for one colour. -/
def Good₁ (θ : Thr) (H : SimpleGraph (Fin m)) (π : Fin n → Fin m) : Prop :=
  FiberOK θ π ∧ DegOK θ H ∧ CodegOK θ H ∧ XOK θ H π ∧ MOK θ H π ∧ SOK θ H π

variable {θ : Thr} {H : SimpleGraph (Fin m)} {π : Fin n → Fin m}

/-- On the good event, the cherries of an `s`-set are bounded in terms of a cap for the
number of its vertices over a single neighbourhood. -/
theorem sum_cherry_le_of_good (hv : θ.Valid m) (hG : Good₁ θ H π) {J : Finset (Fin n)}
    (hJ : J.card = θ.s) {Dj : ℝ} (hDj0 : 0 ≤ Dj) (hDj : ∀ x, (dcount H π J x : ℝ) ≤ Dj) :
    (∑ x, ((cherry H π J x).card : ℝ)) ≤ θ.cherryCap Dj := by
  obtain ⟨hF, -, hC, -, hM, hS⟩ := hG
  have := sum_cherry_le H π (J := J) (b₀ := θ.b₀) (t₁ := θ.t₁) (t₂ := θ.t₂) (Y₀ := θ.Y₀)
    (β := θ.β₀ * θ.φ) (aS := θ.aS) (Dj := Dj) hv.ht₁ hv.ht₂ hv.ht hv.hb₀ hv.hY
    (mul_nonneg hv.hβ₀ hv.hφ) hDj0 (fun B hB => hM J B hJ hB) (hS J hJ).le
    (fun x y hxy => inter_card_le H π hv.hφ hF (hC x y hxy) J) hDj
  simpa [Thr.cherryCap, hJ] using this

/-- On the good event, an `s`-set has few closed pairs. -/
theorem closedPairs_le_of_good (hv : θ.Valid m) (hG : Good₁ θ H π) {J : Finset (Fin n)}
    (hJ : J.card = θ.s) :
    ((closedPairs H π J).card : ℝ) ≤ θ.φ * θ.s / 2 + θ.cherryCap θ.D := by
  have h1 := closedPairs_card_le H π J
  have h2 := fiberPairs_card_le π hG.1 J
  have h3 := sum_cherry_le_of_good hv hG hJ hv.hD fun x =>
    le_trans (by exact_mod_cast dcount_le_card_filter H π J x) (hG.2.2.2.1 x)
  rw [hJ] at h2
  linarith

/-- On the good event, an `s`-set on which the projection is injective has very few closed
pairs: the cap is the base degree. -/
theorem closedPairs_le_of_good_injOn (hv : θ.Valid m) (hG : Good₁ θ H π)
    {J : Finset (Fin n)} (hJ : J.card = θ.s) (hinj : Set.InjOn π (J : Set (Fin n))) :
    ((closedPairs H π J).card : ℝ) ≤ θ.cherryCap θ.Db := by
  have h1 := closedPairs_card_le H π J
  have h3 := sum_cherry_le_of_good hv hG hJ hv.hDb fun x =>
    le_trans (by exact_mod_cast dcount_le_of_injOn H π hinj x) (hG.2.1 x)
  rw [fiberPairs_eq_empty hinj] at h1
  simp only [card_empty, Nat.cast_zero, zero_add] at h1
  linarith

open scoped Classical in
/-- The number of vertices of `J` over the neighbourhood of `x`, as a weighted count of
the neighbours of `x`. -/
theorem dcount_eq_sum (H : SimpleGraph (Fin m)) (π : Fin n → Fin m) (J : Finset (Fin n))
    (x : Fin m) :
    (dcount H π J x : ℝ) =
      ∑ z, if H.Adj x z then ((J.filter (fun v => π v = z)).card : ℝ) else 0 := by
  have h1 : dcount H π J x =
      ∑ z, ((J.filter (fun v => H.Adj x (π v))).filter (fun v => π v = z)).card :=
    card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => mem_univ _)
  rw [h1, Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : H.Adj x z
  · rw [ite_eq_left hz, filter_filter]
    congr 2
    refine filter_congr fun v _ => ?_
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h ▸ hz, h⟩
  · rw [ite_eq_right hz, filter_filter]
    have : J.filter (fun v => H.Adj x (π v) ∧ π v = z) = ∅ :=
      filter_eq_empty_iff.mpr fun v _ h => hz (h.2 ▸ h.1)
    simp [this]

end Neighbourhoods

end LowerBound.Construction

/- Bound the probability of each failure separately before summing over colours. -/

namespace LowerBound.Construction

open Finset Deletions FiniteProbability

variable {n m : ℕ}

/-- Lemma 3.1, fibres: some fibre exceeds `φ` with small probability. -/
theorem pr_not_fiberOK (θ : Thr) (n m : ℕ) [NeZero m] :
    (mapLaw n m).pr (fun π => ¬ FiberOK θ π) ≤
      m * Real.exp ((Real.exp 1 - 1) * ((n : ℝ) / m) - θ.φ) := by
  have hone : ∀ a : Fin m,
      (mapLaw n m).pr (fun π => θ.φ ≤ ((univ.filter (fun v => π v = a)).card : ℝ)) ≤
        Real.exp ((Real.exp 1 - 1) * ((n : ℝ) / m) - θ.φ) := by
    intro a
    have hmean : ∑ _v : Fin n, (uniform (Fin m)).ev (fun y => if y = a then (1 : ℝ) else 0) ≤
        (n : ℝ) / m := by
      simp [Law.ev, uniform, div_eq_mul_inv]
    have := bounded_sum_tail (fun _ : Fin n => uniform (Fin m))
      (fun _ y => if y = a then (1 : ℝ) else 0) (b := 1) one_pos
      (fun _ y => by by_cases h : y = a <;> simp [h]) hmean θ.φ
    simp only [div_one] at this
    refine le_trans ((product fun _ : Fin n => uniform (Fin m)).pr_mono fun π hπ => ?_) this
    rwa [natCast_card_filter] at hπ
  refine le_trans ((mapLaw n m).pr_mono (B := fun π => ∃ a ∈ (univ : Finset (Fin m)),
    θ.φ ≤ ((univ.filter (fun v => π v = a)).card : ℝ)) fun π h => ?_) ?_
  · simp only [FiberOK, not_forall, not_le] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, mem_univ _, ha.le⟩
  · simpa using (mapLaw n m).pr_exists_le_card univ _ fun a _ => hone a

/-- Base degrees: some base vertex has degree above `Db` with small probability. -/
theorem pr_not_degOK (θ : Thr) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (edgeLaw m p hp).pr (fun u => ¬ DegOK θ (baseGraph u)) ≤
      m * Real.exp (((Real.exp 1 - 1) * (p * m) - θ.Db) / 2) := by
  classical
  have hone : ∀ x : Fin m, (edgeLaw m p hp).pr
      (fun u => θ.Db ≤ ((univ.filter (fun z => (baseGraph u).Adj x z)).card : ℝ)) ≤
        Real.exp (((Real.exp 1 - 1) * (p * m) - θ.Db) / 2) := by
    intro x
    have := wdeg_tail hp {x} (fun _ => 1) (fun _ => zero_le_one) one_pos (fun _ => le_rfl)
      (μ := p * m) (by simp) θ.Db
    simp only [sum_singleton, mul_one] at this
    refine le_trans ((edgeLaw m p hp).pr_mono fun u hu => ?_) this
    rwa [natCast_card_filter] at hu
  refine le_trans ((edgeLaw m p hp).pr_mono (B := fun u => ∃ x ∈ (univ : Finset (Fin m)),
    θ.Db ≤ ((univ.filter (fun z => (baseGraph u).Adj x z)).card : ℝ)) fun u h => ?_) ?_
  · simp only [DegOK, not_forall, not_le] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, mem_univ _, hx.le⟩
  · simpa using (edgeLaw m p hp).pr_exists_le_card univ _ fun x _ => hone x

/-- Lemma 3.1, neighbourhoods: given small fibres, some blown-up neighbourhood exceeds `D`
with small probability. -/
theorem pr_not_XOK (θ : Thr) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {π : Fin n → Fin m}
    (hπ : FiberOK θ π) (hφ : 0 < θ.φ) :
    (edgeLaw m p hp).pr (fun u => ¬ XOK θ (baseGraph u) π) ≤
      m * Real.exp (((Real.exp 1 - 1) * (p * n) - θ.D) / (2 * θ.φ)) := by
  classical
  have hsum : (∑ z : Fin m, ((univ.filter (fun v => π v = z)).card : ℝ)) = n := by
    have := card_eq_sum_card_fiberwise (f := π) (s := (univ : Finset (Fin n))) (t := univ)
      (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  have hone : ∀ x : Fin m, (edgeLaw m p hp).pr
      (fun u => θ.D ≤ ((univ.filter (fun v => (baseGraph u).Adj x (π v))).card : ℝ)) ≤
        Real.exp (((Real.exp 1 - 1) * (p * n) - θ.D) / (2 * θ.φ)) := by
    intro x
    have := wdeg_tail hp {x} (fun z => ((univ.filter (fun v => π v = z)).card : ℝ))
      (fun _ => Nat.cast_nonneg _) hφ hπ (μ := p * n) (by simp [hsum]) θ.D
    simp only [sum_singleton] at this
    refine le_trans ((edgeLaw m p hp).pr_mono fun u hu => ?_) this
    have h := dcount_eq_sum (baseGraph u) π univ x
    simp only [dcount] at h
    rwa [h] at hu
  refine le_trans ((edgeLaw m p hp).pr_mono (B := fun u => ∃ x ∈ (univ : Finset (Fin m)),
    θ.D ≤ ((univ.filter (fun v => (baseGraph u).Adj x (π v))).card : ℝ)) fun u h => ?_) ?_
  · simp only [XOK, not_forall, not_le] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, mem_univ _, hx.le⟩
  · simpa using (edgeLaw m p hp).pr_exists_le_card univ _ fun x _ => hone x

/-- Lemma 3.2, medium class: given small fibres, with small probability some `s`-set `J`
and some `b₀` base vertices see at least `Y₀` vertices of `J` in total. -/
theorem pr_not_MOK (θ : Thr) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {π : Fin n → Fin m}
    (hπ : FiberOK θ π) (hφ : 0 < θ.φ) :
    (edgeLaw m p hp).pr (fun u => ¬ MOK θ (baseGraph u) π) ≤
      (n.choose θ.s) * ((m.choose θ.b₀) *
        Real.exp (((Real.exp 1 - 1) * (p * (θ.b₀ * θ.s)) - θ.Y₀) / (2 * θ.φ))) := by
  classical
  have hone : ∀ J ∈ (univ : Finset (Fin n)).powersetCard θ.s,
      ∀ B ∈ (univ : Finset (Fin m)).powersetCard θ.b₀,
      (edgeLaw m p hp).pr (fun u => θ.Y₀ ≤ ∑ x ∈ B, (dcount (baseGraph u) π J x : ℝ)) ≤
        Real.exp (((Real.exp 1 - 1) * (p * (θ.b₀ * θ.s)) - θ.Y₀) / (2 * θ.φ)) := by
    intro J hJ B hB
    have hJc := (mem_powersetCard.mp hJ).2
    have hBc := (mem_powersetCard.mp hB).2
    have hsum : (∑ z : Fin m, ((J.filter (fun v => π v = z)).card : ℝ)) = θ.s := by
      have := card_eq_sum_card_fiberwise (f := π) (s := J) (t := univ) (fun _ _ => mem_univ _)
      rw [hJc] at this
      exact_mod_cast this.symm
    have hω : ∀ z : Fin m, ((J.filter (fun v => π v = z)).card : ℝ) ≤ θ.φ := by
      intro z
      have h1 : (J.filter (fun v => π v = z)).card ≤ (univ.filter (fun v => π v = z)).card :=
        card_le_card (filter_subset_filter _ (subset_univ J))
      exact le_trans (by exact_mod_cast h1) (hπ z)
    have := wdeg_tail hp B (fun z => ((J.filter (fun v => π v = z)).card : ℝ))
      (fun _ => Nat.cast_nonneg _) hφ hω
      (μ := p * (θ.b₀ * θ.s)) (by rw [hsum, hBc]) θ.Y₀
    refine le_trans ((edgeLaw m p hp).pr_mono fun u hu => ?_) this
    simpa only [dcount_eq_sum] using hu
  refine le_trans ((edgeLaw m p hp).pr_mono (B := fun u =>
    ∃ J ∈ (univ : Finset (Fin n)).powersetCard θ.s,
      ∃ B ∈ (univ : Finset (Fin m)).powersetCard θ.b₀,
        θ.Y₀ ≤ ∑ x ∈ B, (dcount (baseGraph u) π J x : ℝ)) fun u h => ?_) ?_
  · simp only [MOK, not_forall, not_lt] at h
    obtain ⟨J, B, hJ, hB, h⟩ := h
    exact ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hJ⟩, B,
      mem_powersetCard.mpr ⟨subset_univ _, hB⟩, h⟩
  · have h1 := (edgeLaw m p hp).pr_exists_le_card ((univ : Finset (Fin n)).powersetCard θ.s)
      (fun J u => ∃ B ∈ (univ : Finset (Fin m)).powersetCard θ.b₀,
        θ.Y₀ ≤ ∑ x ∈ B, (dcount (baseGraph u) π J x : ℝ))
      (c := (m.choose θ.b₀) *
        Real.exp (((Real.exp 1 - 1) * (p * (θ.b₀ * θ.s)) - θ.Y₀) / (2 * θ.φ)))
      (fun J hJ => by
        simpa using (edgeLaw m p hp).pr_exists_le_card
          ((univ : Finset (Fin m)).powersetCard θ.b₀) _ fun B hB => hone J hJ B hB)
    simpa using h1

/-- The indicator of an edge bit. -/
noncomputable def bit (b : Bool) : ℝ := if b = true then 1 else 0

theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by
  unfold bit
  split_ifs <;> norm_num

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by
  unfold bit
  split_ifs <;> norm_num

/-- Two distinct edge bits are both present with probability `p ^ 2`. -/
theorem ev_bit_mul {p : ℝ} (hp : p ∈ Set.Icc 0 1) {e₁ e₂ : Coord m} (h : e₁ ≠ e₂) :
    (edgeLaw m p hp).ev (fun u => bit (u e₁) * bit (u e₂)) = p ^ 2 := by
  rw [edgeLaw, ev_coord_mul _ h, bernoulli_ev]
  simp [bit, sq]

/-- Base codegrees: two distinct base vertices have at least `β₀` common neighbours with
small probability. -/
theorem pr_not_codegOK (θ : Thr) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (edgeLaw m p hp).pr (fun u => ¬ CodegOK θ (baseGraph u)) ≤
      (m : ℝ) ^ 2 * Real.exp ((Real.exp 1 - 1) * (m * p ^ 2) - θ.β₀) := by
  classical
  have hone : ∀ x y : Fin m, x ≠ y → (edgeLaw m p hp).pr (fun u => θ.β₀ ≤
      ((univ.filter (fun z => (baseGraph u).Adj x z ∧ (baseGraph u).Adj y z)).card : ℝ)) ≤
        Real.exp ((Real.exp 1 - 1) * (m * p ^ 2) - θ.β₀) := by
    intro x y hxy
    let A : Finset (Fin m) := ({x, y} : Finset (Fin m))ᶜ
    let Y : Fin m → (Coord m → Bool) → ℝ := fun z u => bit (u (key x z)) * bit (u (key y z))
    let S : Fin m → Set (Coord m) := fun z => {key x z, key y z}
    have hdep : ∀ z ∈ A, DependsOn (Y z) (S z) := by
      intro z _ u u' h
      simp only [Y, h (key x z) (by simp [S]), h (key y z) (by simp [S])]
    have hS : (A : Set (Fin m)).PairwiseDisjoint S := by
      intro z hz z' hz' hne
      have hz1 : z ≠ x ∧ z ≠ y := by
        constructor <;>
        · rintro rfl
          simp [A] at hz
      refine Set.disjoint_left.mpr fun e he he' => ?_
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
      rcases he with rfl | rfl <;> rcases he' with h | h
      · exact hne (key_left_inj.mp h)
      · rcases key_eq_key_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact hxy h1
        · exact hz1.2 h2
      · rcases key_eq_key_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact hxy h1.symm
        · exact hz1.1 h2
      · exact hne (key_left_inj.mp h)
    have hY : ∀ z ∈ A, ∀ u, Y z u ∈ Set.Icc 0 1 := fun z _ u =>
      ⟨mul_nonneg (bit_nonneg _) (bit_nonneg _), by
        nlinarith [bit_nonneg (u (key x z)), bit_le_one (u (key x z)),
          bit_nonneg (u (key y z)), bit_le_one (u (key y z))]⟩
    have hmean : ∑ z ∈ A, (edgeLaw m p hp).ev (Y z) ≤ m * p ^ 2 := by
      have h1 : ∀ z ∈ A, (edgeLaw m p hp).ev (Y z) = p ^ 2 := by
        intro z _
        refine ev_bit_mul hp fun h => ?_
        rcases key_eq_key_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact hxy h1
        · exact hxy (h1.trans h2)
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg p)
      have : A.card ≤ m := (card_le_univ A).trans_eq (by simp)
      exact_mod_cast this
    have := block_tail (fun _ : Coord m => bernoulli p hp) A Y S hdep hS one_pos hY hmean θ.β₀
    simp only [div_one] at this
    refine le_trans ((edgeLaw m p hp).pr_mono fun u hu => ?_) this
    have hcard : (univ.filter (fun z => (baseGraph u).Adj x z ∧ (baseGraph u).Adj y z)) =
        A.filter (fun z => u (key x z) = true ∧ u (key y z) = true) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, baseGraph_adj, A, mem_compl, mem_insert,
        mem_singleton, not_or]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨fun h => h1 h.symm, fun h => h3 h.symm⟩, h2, h4⟩
      · rintro ⟨⟨h1, h3⟩, h2, h4⟩
        exact ⟨⟨fun h => h1 h.symm, h2⟩, fun h => h3 h.symm, h4⟩
    rw [hcard, natCast_card_filter] at hu
    refine hu.trans (le_of_eq (sum_congr rfl fun z _ => ?_))
    by_cases h1 : u (key x z) = true <;> by_cases h2 : u (key y z) = true <;>
      simp [Y, bit, h1, h2]
  refine le_trans ((edgeLaw m p hp).pr_mono (B := fun u =>
    ∃ q ∈ (univ : Finset (Fin m × Fin m)).filter (fun q => q.1 ≠ q.2), θ.β₀ ≤
      ((univ.filter (fun z => (baseGraph u).Adj q.1 z ∧ (baseGraph u).Adj q.2 z)).card : ℝ))
    fun u h => ?_) ?_
  · simp only [CodegOK, not_forall, not_le] at h
    obtain ⟨x, y, hxy, h⟩ := h
    exact ⟨(x, y), mem_filter.mpr ⟨mem_univ _, hxy⟩, h.le⟩
  · refine le_trans ((edgeLaw m p hp).pr_exists_le_card _ _
      fun q hq => hone q.1 q.2 (mem_filter.mp hq).2) ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : ((univ : Finset (Fin m × Fin m)).filter (fun q => q.1 ≠ q.2)).card ≤ m ^ 2 :=
      (card_le_univ _).trans_eq (by simp [sq])
    exact_mod_cast this

/-- Lemma 3.2, small class: with small probability some `s`-set has truncated cherry
counts, over the base vertices outside its projection, totalling at least `aS`. -/
theorem pr_not_SOK (θ : Thr) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (π : Fin n → Fin m)
    (ht₂ : 0 < θ.t₂) :
    (edgeLaw m p hp).pr (fun u => ¬ SOK θ (baseGraph u) π) ≤
      (n.choose θ.s) *
        Real.exp (((Real.exp 1 - 1) * (m * ((θ.s : ℝ) ^ 2 / 2 * p ^ 2)) - θ.aS) /
          (θ.t₂ ^ 2 / 2)) := by
  classical
  have hone : ∀ J ∈ (univ : Finset (Fin n)).powersetCard θ.s,
      (edgeLaw m p hp).pr (fun u => θ.aS ≤
        ∑ x ∈ (J.image π)ᶜ, smallCherries (baseGraph u) π θ.t₂ J x) ≤
        Real.exp (((Real.exp 1 - 1) * (m * ((θ.s : ℝ) ^ 2 / 2 * p ^ 2)) - θ.aS) /
          (θ.t₂ ^ 2 / 2)) := by
    intro J hJ
    have hJc := (mem_powersetCard.mp hJ).2
    let T : Finset (Fin m) := J.image π
    let Y : Fin m → (Coord m → Bool) → ℝ :=
      fun x u => smallCherries (baseGraph u) π θ.t₂ J x
    let S : Fin m → Set (Coord m) := fun x => {e | ∃ z ∈ T, e = key x z}
    have hadj : ∀ x, ∀ u u' : Coord m → Bool, (∀ e ∈ S x, u e = u' e) → ∀ v ∈ J,
        ((baseGraph u).Adj x (π v) ↔ (baseGraph u').Adj x (π v)) := by
      intro x u u' h v hv
      simp only [baseGraph_adj, h (key x (π v)) ⟨π v, mem_image_of_mem π hv, rfl⟩]
    have hdep : ∀ x ∈ Tᶜ, DependsOn (Y x) (S x) := by
      intro x _ u u' h
      have hd : dcount (baseGraph u) π J x = dcount (baseGraph u') π J x := by
        unfold dcount
        congr 1
        exact filter_congr fun v hv => hadj x u u' h v hv
      have hc : cherry (baseGraph u) π J x = cherry (baseGraph u') π J x := by
        unfold cherry
        refine filter_congr fun e he => ?_
        obtain ⟨h1, h2, -⟩ := mem_pairsLt.mp he
        rw [hadj x u u' h e.1 h1, hadj x u u' h e.2 h2]
      simp only [Y, smallCherries, hd, hc]
    have hS : ((Tᶜ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint S := by
      intro x hx x' hx' hne
      have hxT : x ∉ T := by simpa using hx
      refine Set.disjoint_left.mpr fun e he he' => ?_
      obtain ⟨z, -, rfl⟩ := he
      obtain ⟨z', hz', h⟩ := he'
      rcases key_eq_key_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hne h1
      · exact hxT (h1 ▸ hz')
    have hY : ∀ x ∈ Tᶜ, ∀ u, Y x u ∈ Set.Icc 0 (θ.t₂ ^ 2 / 2) := fun x _ u =>
      ⟨smallCherries_nonneg _ _ _ _ _, smallCherries_le _ _ ht₂.le _ _⟩
    have hmean : ∑ x ∈ Tᶜ, (edgeLaw m p hp).ev (Y x) ≤ m * ((θ.s : ℝ) ^ 2 / 2 * p ^ 2) := by
      have h1 : ∀ x ∈ Tᶜ, (edgeLaw m p hp).ev (Y x) ≤ (θ.s : ℝ) ^ 2 / 2 * p ^ 2 := by
        intro x hx
        have hxT : x ∉ T := by simpa using hx
        -- dominate the truncated count by a sum of products of two distinct bits
        have hdom : ∀ u, Y x u ≤ ∑ e ∈ pairsLt J,
            if π e.1 ≠ π e.2 then bit (u (key x (π e.1))) * bit (u (key x (π e.2))) else 0 := by
          intro u
          have h2 : Y x u ≤ ((cherry (baseGraph u) π J x).card : ℝ) := by
            simp only [Y, smallCherries]
            split_ifs
            · exact le_rfl
            · exact Nat.cast_nonneg _
          refine h2.trans ?_
          unfold cherry
          rw [natCast_card_filter]
          refine sum_le_sum fun e _ => ?_
          by_cases hf : π e.1 ≠ π e.2
          · by_cases hc : (baseGraph u).Adj x (π e.1) ∧ (baseGraph u).Adj x (π e.2)
            · have h3 := hc.1.2
              have h4 := hc.2.2
              simp [hf, hc, bit, h3, h4]
            · have : ¬ (π e.1 ≠ π e.2 ∧ (baseGraph u).Adj x (π e.1) ∧
                  (baseGraph u).Adj x (π e.2)) := fun h => hc h.2
              rw [ite_eq_right this, ite_eq_left hf]
              exact mul_nonneg (bit_nonneg _) (bit_nonneg _)
          · have : ¬ (π e.1 ≠ π e.2 ∧ (baseGraph u).Adj x (π e.1) ∧
                (baseGraph u).Adj x (π e.2)) := fun h => hf h.1
            rw [ite_eq_right this, ite_eq_right hf]
        refine ((edgeLaw m p hp).ev_mono hdom).trans ?_
        rw [Law.ev_sum]
        have h3 : ∀ e ∈ pairsLt J, (edgeLaw m p hp).ev (fun u =>
            if π e.1 ≠ π e.2 then bit (u (key x (π e.1))) * bit (u (key x (π e.2))) else 0) ≤
              p ^ 2 := by
          intro e _
          by_cases hf : π e.1 ≠ π e.2
          · have he : (fun u : Coord m → Bool => if π e.1 ≠ π e.2 then
                bit (u (key x (π e.1))) * bit (u (key x (π e.2))) else 0) =
                fun u => bit (u (key x (π e.1))) * bit (u (key x (π e.2))) := by
              funext u
              rw [ite_eq_left hf]
            rw [he]
            exact (ev_bit_mul hp fun h => hf (key_left_inj.mp h)).le
          · have he : (fun u : Coord m → Bool => if π e.1 ≠ π e.2 then
                bit (u (key x (π e.1))) * bit (u (key x (π e.2))) else 0) = fun _ => 0 := by
              funext u
              rw [ite_eq_right hf]
            rw [he, Law.ev_const]
            exact sq_nonneg p
        refine (sum_le_sum h3).trans ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg p)
        have := card_pairsLt_le J
        rwa [hJc] at this
      refine (sum_le_sum h1).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (Tᶜ : Finset (Fin m)).card ≤ m := (card_le_univ _).trans_eq (by simp)
      exact_mod_cast this
    exact block_tail (fun _ : Coord m => bernoulli p hp) Tᶜ Y S hdep hS (by positivity) hY
      hmean θ.aS
  refine le_trans ((edgeLaw m p hp).pr_mono (B := fun u =>
    ∃ J ∈ (univ : Finset (Fin n)).powersetCard θ.s, θ.aS ≤
      ∑ x ∈ (J.image π)ᶜ, smallCherries (baseGraph u) π θ.t₂ J x) fun u h => ?_) ?_
  · simp only [SOK, not_forall, not_lt] at h
    obtain ⟨J, hJ, h⟩ := h
    exact ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hJ⟩, h⟩
  · simpa using (edgeLaw m p hp).pr_exists_le_card _ _ hone

/-- The sum of the six failure probabilities of the good event for one colour. -/
noncomputable def badBound (θ : Thr) (n m : ℕ) (p : ℝ) : ℝ :=
  m * Real.exp ((Real.exp 1 - 1) * ((n : ℝ) / m) - θ.φ) +
  m * Real.exp (((Real.exp 1 - 1) * (p * m) - θ.Db) / 2) +
  (m : ℝ) ^ 2 * Real.exp ((Real.exp 1 - 1) * (m * p ^ 2) - θ.β₀) +
  m * Real.exp (((Real.exp 1 - 1) * (p * n) - θ.D) / (2 * θ.φ)) +
  (n.choose θ.s) * ((m.choose θ.b₀) *
    Real.exp (((Real.exp 1 - 1) * (p * (θ.b₀ * θ.s)) - θ.Y₀) / (2 * θ.φ))) +
  (n.choose θ.s) *
    Real.exp (((Real.exp 1 - 1) * (m * ((θ.s : ℝ) ^ 2 / 2 * p ^ 2)) - θ.aS) / (θ.t₂ ^ 2 / 2))

/-- Lemma 3.1 and the probabilistic part of Lemma 3.2 for one colour. -/
theorem pr_not_good₁ (θ : Thr) (n m : ℕ) [NeZero m] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hφ : 0 < θ.φ) (ht₂ : 0 < θ.t₂) :
    (colorLaw n m p hp).pr (fun z => ¬ Good₁ θ (baseGraph z.1) z.2) ≤ badBound θ n m p := by
  classical
  set P := colorLaw n m p hp with hP
  have h1 : P.pr (fun z => ¬ FiberOK θ z.2) ≤
      m * Real.exp ((Real.exp 1 - 1) * ((n : ℝ) / m) - θ.φ) := by
    rw [hP, colorLaw, Law.pr_independent_snd (A := fun π => ¬ FiberOK θ π)]
    exact pr_not_fiberOK θ n m
  have h2 : P.pr (fun z => ¬ DegOK θ (baseGraph z.1)) ≤
      m * Real.exp (((Real.exp 1 - 1) * (p * m) - θ.Db) / 2) := by
    rw [hP, colorLaw, Law.pr_independent_fst (A := fun u => ¬ DegOK θ (baseGraph u))]
    exact pr_not_degOK θ hp
  have h3 : P.pr (fun z => ¬ CodegOK θ (baseGraph z.1)) ≤
      (m : ℝ) ^ 2 * Real.exp ((Real.exp 1 - 1) * (m * p ^ 2) - θ.β₀) := by
    rw [hP, colorLaw, Law.pr_independent_fst (A := fun u => ¬ CodegOK θ (baseGraph u))]
    exact pr_not_codegOK θ hp
  have h4 : P.pr (fun z => FiberOK θ z.2 ∧ ¬ XOK θ (baseGraph z.1) z.2) ≤
      m * Real.exp (((Real.exp 1 - 1) * (p * n) - θ.D) / (2 * θ.φ)) := by
    refine Law.pr_independent_le_right _ _ fun π => ?_
    by_cases hπ : FiberOK θ π
    · exact le_trans (Law.pr_mono _ fun u h => h.2) (pr_not_XOK θ hp hπ hφ)
    · rw [Law.pr_eq_zero _ fun u h => hπ h.1]
      positivity
  have h5 : P.pr (fun z => FiberOK θ z.2 ∧ ¬ MOK θ (baseGraph z.1) z.2) ≤
      (n.choose θ.s) * ((m.choose θ.b₀) *
        Real.exp (((Real.exp 1 - 1) * (p * (θ.b₀ * θ.s)) - θ.Y₀) / (2 * θ.φ))) := by
    refine Law.pr_independent_le_right _ _ fun π => ?_
    by_cases hπ : FiberOK θ π
    · exact le_trans (Law.pr_mono _ fun u h => h.2) (pr_not_MOK θ hp hπ hφ)
    · rw [Law.pr_eq_zero _ fun u h => hπ h.1]
      positivity
  have h6 : P.pr (fun z => ¬ SOK θ (baseGraph z.1) z.2) ≤
      (n.choose θ.s) * Real.exp (((Real.exp 1 - 1) * (m * ((θ.s : ℝ) ^ 2 / 2 * p ^ 2)) -
        θ.aS) / (θ.t₂ ^ 2 / 2)) :=
    Law.pr_independent_le_right _ _ fun π => pr_not_SOK θ hp π ht₂
  have hsplit : ∀ z : Color n m, ¬ Good₁ θ (baseGraph z.1) z.2 →
      (((((¬ FiberOK θ z.2 ∨ ¬ DegOK θ (baseGraph z.1)) ∨ ¬ CodegOK θ (baseGraph z.1)) ∨
        (FiberOK θ z.2 ∧ ¬ XOK θ (baseGraph z.1) z.2)) ∨
        (FiberOK θ z.2 ∧ ¬ MOK θ (baseGraph z.1) z.2)) ∨ ¬ SOK θ (baseGraph z.1) z.2) := by
    intro z h
    unfold Good₁ at h
    tauto
  refine (P.pr_mono hsplit).trans ?_
  unfold badBound
  refine (P.pr_or_le _ _).trans (add_le_add ?_ h6)
  refine (P.pr_or_le _ _).trans (add_le_add ?_ h5)
  refine (P.pr_or_le _ _).trans (add_le_add ?_ h4)
  refine (P.pr_or_le _ _).trans (add_le_add ?_ h3)
  exact (P.pr_or_le _ _).trans (add_le_add h1 h2)

end LowerBound.Construction

/- If a projection is injective on a candidate independent set, many distinct edge
bits must be absent. Apply ordered exposure to the corresponding colour. -/

namespace LowerBound.Construction

open Finset Deletions FiniteProbability

variable {n m : ℕ}

/-- The total bound on closed pairs of both colours inside a set on which the exposed
colour is injective. -/
noncomputable def Thr.closedCap (θ : Thr) : ℝ :=
  θ.φ * θ.s / 2 + θ.cherryCap θ.D + θ.cherryCap θ.Db

/-- The number of red bits that are forced to be absent. -/
noncomputable def Thr.forced (θ : Thr) : ℕ :=
  ⌊(θ.s : ℝ) * (θ.s - 1) / 2 - θ.closedCap⌋₊

open scoped Classical in
/-- Lemma 4.2 with the projections and the blue base graph fixed. -/
theorem pr_indep_red (θ : Thr) (hv : θ.Valid m) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hp1 : p < 1)
    (J : Finset (Fin n)) (hJ : J.card = θ.s) (πR : Fin n → Fin m) (cB : Color n m) :
    (edgeLaw m p hp).pr (fun uR => Set.InjOn πR (J : Set (Fin n)) ∧
        (realization ((uR, πR), cB)).IsIndepSet (J : Set (Fin n)) ∧
        Good₁ θ (baseGraph uR) πR ∧ Good₁ θ (baseGraph cB.1) cB.2) ≤
      (1 - p) ^ θ.forced := by
  by_cases hinj : Set.InjOn πR (J : Set (Fin n))
  swap
  · rw [Law.pr_eq_zero _ fun u h => hinj h.1]
    exact pow_nonneg (by linarith) _
  let elig : Coord m → (Coord m → Bool) → Prop := fun e u =>
    ∃ v ∈ J, ∃ w ∈ J, πR v < πR w ∧ e = (πR v, πR w) ∧
      (∀ x, ¬ ((baseGraph cB.1).Adj x (cB.2 v) ∧ (baseGraph cB.1).Adj x (cB.2 w))) ∧
      (∀ x, x < πR v → ¬ ((baseGraph u).Adj x (πR v) ∧ (baseGraph u).Adj x (πR w)))
  let rk : Coord m → ℕ := fun e => (e.1 : ℕ)
  have hstep : ∀ e u u', (∀ j, rk j < rk e → u j = u' j) → elig e u → elig e u' := by
    rintro e u u' h ⟨v, hv, w, hw, hlt, he, hB, hR⟩
    refine ⟨v, hv, w, hw, hlt, he, hB, fun x hx hadj => hR x hx ?_⟩
    have h1 : u (x, πR v) = u' (x, πR v) := h (x, πR v) (by
      simp only [rk, he]
      exact Fin.lt_def.mp hx)
    have h2 : u (x, πR w) = u' (x, πR w) := h (x, πR w) (by
      simp only [rk, he]
      exact Fin.lt_def.mp hx)
    rw [baseGraph_adj, baseGraph_adj, key_of_lt hx, key_of_lt (hx.trans hlt)] at hadj ⊢
    rw [h1, h2]
    exact hadj
  have hadapt : ∀ e u u', (∀ j, rk j < rk e → u j = u' j) → (elig e u ↔ elig e u') :=
    fun e u u' h => ⟨hstep e u u' h, hstep e u' u fun j hj => (h j hj).symm⟩
  have hexp := Exposure.exposure_bound hp hp1 rk elig hadapt θ.forced
  refine le_trans ((edgeLaw m p hp).pr_mono fun u hu => ?_) hexp
  obtain ⟨-, hI, hGR, hGB⟩ := hu
  refine ⟨?_, ?_⟩
  · -- an eligible present bit would be a surviving red edge inside `J`
    rintro e ⟨v, hv, w, hw, hlt, he, hB, hR⟩
    by_contra hne
    have htrue : u e = true := by simpa using hne
    have hvw : v ≠ w := fun h => hlt.ne (congrArg πR h)
    refine hI (mem_coe.mpr hv) (mem_coe.mpr hw) hvw (Or.inl ⟨?_, ?_, ?_⟩)
    · exact ⟨hlt.ne, by rw [key_of_lt hlt, ← he]; exact htrue⟩
    · exact fun z h1 _ h2 h3 => hR (πR z) h1 ⟨h2, h3⟩
    · exact fun z h1 h2 => hB (cB.2 z) ⟨h1, h2⟩
  · -- every pair of `J` that is not closed gives an eligible bit
    set CB := closedPairs (baseGraph cB.1) cB.2 J with hCB
    set CR := closedPairs (baseGraph u) πR J with hCR
    let ψ : Fin n × Fin n → Coord m := fun e => key (πR e.1) (πR e.2)
    have hψ : Set.InjOn ψ ((pairsLt J \ (CB ∪ CR) : Finset (Fin n × Fin n)) : Set _) := by
      intro e he e' he' h
      obtain ⟨h1, h2, hlt⟩ := mem_pairsLt.mp (mem_sdiff.mp (mem_coe.mp he)).1
      obtain ⟨h1', h2', hlt'⟩ := mem_pairsLt.mp (mem_sdiff.mp (mem_coe.mp he')).1
      rcases key_eq_key_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (hinj (mem_coe.mpr h1) (mem_coe.mpr h1') ha)
          (hinj (mem_coe.mpr h2) (mem_coe.mpr h2') hb)
      · have e1 := hinj (mem_coe.mpr h1) (mem_coe.mpr h2') ha
        have e2 := hinj (mem_coe.mpr h2) (mem_coe.mpr h1') hb
        rw [e1, e2] at hlt
        exact absurd hlt (lt_asymm hlt')
    have himg : ∀ i ∈ (pairsLt J \ (CB ∪ CR)).image ψ, elig i u := by
      intro i hi
      obtain ⟨e, he, rfl⟩ := mem_image.mp hi
      obtain ⟨hp', hnot⟩ := mem_sdiff.mp he
      obtain ⟨h1, h2, hlt⟩ := mem_pairsLt.mp hp'
      have hnB : ∀ x, ¬ ((baseGraph cB.1).Adj x (cB.2 e.1) ∧ (baseGraph cB.1).Adj x (cB.2 e.2)) :=
        fun x hx => hnot (mem_union_left _ (mem_filter.mpr ⟨hp', x, hx⟩))
      have hnR : ∀ x, ¬ ((baseGraph u).Adj x (πR e.1) ∧ (baseGraph u).Adj x (πR e.2)) :=
        fun x hx => hnot (mem_union_right _ (mem_filter.mpr ⟨hp', x, hx⟩))
      have hne : πR e.1 ≠ πR e.2 := fun h =>
        hlt.ne (hinj (mem_coe.mpr h1) (mem_coe.mpr h2) h)
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact ⟨e.1, h1, e.2, h2, hl, key_of_lt hl, hnB, fun x _ => hnR x⟩
      · refine ⟨e.2, h2, e.1, h1, hl, ?_, fun x hx => hnB x hx.symm, fun x _ hx => hnR x hx.symm⟩
        simp only [ψ]
        rw [key_comm, key_of_lt hl]
    have hcard : ∀ inst : DecidablePred fun i => elig i u,
        (pairsLt J \ (CB ∪ CR)).card ≤ (@Finset.filter _ (fun i => elig i u) inst univ).card := by
      intro inst
      rw [← card_image_of_injOn hψ]
      exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, himg i hi⟩
    have hsd : (pairsLt J).card ≤ (pairsLt J \ (CB ∪ CR)).card + (CB.card + CR.card) := by
      have h1 := le_card_sdiff (CB ∪ CR) (pairsLt J)
      have h2 := card_union_le CB CR
      omega
    have hB : (CB.card : ℝ) ≤ θ.φ * θ.s / 2 + θ.cherryCap θ.D :=
      closedPairs_le_of_good hv hGB hJ
    have hR : (CR.card : ℝ) ≤ θ.cherryCap θ.Db :=
      closedPairs_le_of_good_injOn hv hGR hJ hinj
    have hP := card_pairsLt J
    rw [hJ] at hP
    refine Nat.floor_le_of_le (le_trans ?_ (Nat.cast_le.mpr (hcard _)))
    have h3 : ((pairsLt J).card : ℝ) ≤
        ((pairsLt J \ (CB ∪ CR)).card : ℝ) + ((CB.card : ℝ) + (CR.card : ℝ)) := by
      exact_mod_cast hsd
    unfold Thr.closedCap
    linarith

/-- The good event for a sample: both colours are good and every `K`-set has a large
projection in one of the colours (Lemma 4.1). -/
def ProjOK (θ : Thr) (K : ℕ) (πR πB : Fin n → Fin m) : Prop :=
  ∀ I : Finset (Fin n), I.card = K → θ.s ≤ (I.image πR).card ∨ θ.s ≤ (I.image πB).card

/-- The good event of the whole construction. -/
def Good (θ : Thr) (K : ℕ) (z : Sample n m) : Prop :=
  Good₁ θ (baseGraph z.1.1) z.1.2 ∧ Good₁ θ (baseGraph z.2.1) z.2.2 ∧
    ProjOK θ K z.1.2 z.2.2

theorem Good.swap {θ : Thr} {K : ℕ} {z : Sample n m} (h : Good θ K z) : Good θ K z.swap :=
  ⟨h.2.1, h.1, fun I hI => (h.2.2 I hI).symm⟩

/-- Lemma 4.2 for the red colour: a set on which the red projection is injective is
independent, jointly with the good event, with small probability. -/
theorem pr_red_event (θ : Thr) (hv : θ.Valid m) [NeZero m] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hp1 : p < 1) (K : ℕ) (J : Finset (Fin n)) (hJ : J.card = θ.s) :
    (sampleLaw n m p hp).pr (fun z => Set.InjOn z.1.2 (J : Set (Fin n)) ∧
        (realization z).IsIndepSet (J : Set (Fin n)) ∧ Good θ K z) ≤ (1 - p) ^ θ.forced := by
  classical
  refine Law.pr_independent_le_right _ _ fun cB => ?_
  refine Law.pr_independent_le_right _ _ fun πR => ?_
  refine le_trans (Law.pr_mono _ fun uR h => ?_) (pr_indep_red θ hv hp hp1 J hJ πR cB)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Lemma 4.2 for the blue colour, by the symmetry of the construction. -/
theorem pr_blue_event (θ : Thr) (hv : θ.Valid m) [NeZero m] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hp1 : p < 1) (K : ℕ) (J : Finset (Fin n)) (hJ : J.card = θ.s) :
    (sampleLaw n m p hp).pr (fun z => Set.InjOn z.2.2 (J : Set (Fin n)) ∧
        (realization z).IsIndepSet (J : Set (Fin n)) ∧ Good θ K z) ≤ (1 - p) ^ θ.forced := by
  have hswap := Law.pr_independent_swap (colorLaw n m p hp) (colorLaw n m p hp)
    (fun z : Sample n m => Set.InjOn z.1.2 (J : Set (Fin n)) ∧
      (realization z).IsIndepSet (J : Set (Fin n)) ∧ Good θ K z)
  refine le_trans (Law.pr_mono _ fun z h => ?_) (hswap.trans_le (pr_red_event θ hv hp hp1 K J hJ))
  exact ⟨h.1, by rw [realization_swap]; exact h.2.1, h.2.2.swap⟩

end LowerBound.Construction

/- Round the sizes of the base graphs, candidate sets and projected sets to integers. -/

namespace LowerBound.Construction

open Filter

/-- The rounded threshold at which independent sets must be ruled out. -/
noncomputable def cutoff (n : ℕ) : ℕ := ⌊10 * Real.sqrt ((n : ℝ) * Real.log n)⌋₊ + 1

/-- The rounded order of each base graph, positive even for small inputs. -/
noncomputable def baseSize (n : ℕ) : ℕ := ⌊(n : ℝ) / (Real.log n) ^ 2⌋₊ + 1

/-- Edge probability used in both base graphs. -/
noncomputable def density (n : ℕ) : ℝ := Real.sqrt (Real.log n / n)

/-- The size of the representative sets to which the exposure argument is applied. -/
noncomputable def repSize (n : ℕ) : ℕ := ⌊4 * Real.sqrt ((n : ℝ) * Real.log n)⌋₊ + 1

/-- The thresholds of the good event as functions of the basic quantities. -/
noncomputable def mkThr (L w p : ℝ) (m s b₀ : ℕ) : Thr where
  s := s
  b₀ := b₀
  φ := 3 * L ^ 2
  Db := 2 * (p * m)
  β₀ := 4 * L
  D := 2 * w
  t₁ := Real.sqrt (w * L ^ 12)
  t₂ := L ^ 4
  Y₀ := 100 * s * L ^ 3
  aS := s * w / 100

/-- The thresholds used at order `n`. -/
noncomputable def paperThr (n : ℕ) : Thr :=
  mkThr (Real.log n) (Real.sqrt ((n : ℝ) * Real.log n)) (density n) (baseSize n) (repSize n)
    ⌈100 * (repSize n : ℝ) / Real.log n⌉₊

/-- The order `n` is large enough for all numerical estimates of the proof. -/
def Large (n : ℕ) : Prop := 2000 ≤ Real.log n ∧ Real.log n ^ 64 ≤ (n : ℝ)

theorem eventually_large : ∀ᶠ n : ℕ in atTop, Large n := by
  have h1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2000
  have h2 : ∀ᶠ x : ℝ in atTop, Real.log x ^ 64 ≤ x := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 64)).def one_pos
    filter_upwards [h, eventually_ge_atTop 0] with x hx hx0
    calc Real.log x ^ 64 ≤ ‖Real.log x ^ 64‖ := le_abs_self _
      _ ≤ 1 * ‖id x‖ := hx
      _ = x := by simp [abs_of_nonneg hx0]
  filter_upwards [h1, tendsto_natCast_atTop_atTop.eventually h2] with n hn1 hn2
  exact ⟨hn1, hn2⟩

/-- The elementary relations between the parameters at a large order: `L = log n`,
`w = √(n L)`, `p = √(L / n)`, and the rounded quantities `m`, `s`, `K`, `b₀`. -/
structure Basic (n : ℕ) (L w p : ℝ) (m s K b₀ : ℕ) : Prop where
  hL : 2000 ≤ L
  hlog : Real.log n = L
  hn : 0 < n
  hw2 : w ^ 2 = n * L
  hw0 : 0 < w
  hw : L ^ 30 ≤ w
  hpw : p * w = L
  hpn : p * n = w
  hm1 : (n : ℝ) / L ^ 2 ≤ m
  hm2 : (m : ℝ) ≤ n / L ^ 2 + 1
  hs1 : 4 * w < s
  hs2 : (s : ℝ) ≤ 4 * w + 1
  hK1 : 10 * w < K
  hK2 : (K : ℝ) ≤ 10 * w + 1
  hb1 : 100 * s / L ≤ b₀
  hb2 : (b₀ : ℝ) ≤ 100 * s / L + 1
  hlog4 : Real.log (4 * L ^ 3) ≤ L / 20

theorem basic_of_large {n : ℕ} (h : Large n) :
    Basic n (Real.log n) (Real.sqrt ((n : ℝ) * Real.log n)) (density n) (baseSize n)
      (repSize n) (cutoff n) (paperThr n).b₀ := by
  obtain ⟨hL, hn64⟩ := h
  set L := Real.log n with hLdef
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn64
  have hnL : (0 : ℝ) ≤ n * L := by positivity
  have h60 : (L ^ 30) ^ 2 ≤ n * L := by
    have h1 : L ^ 60 ≤ L ^ 65 := pow_le_pow_right₀ hL1 (by norm_num)
    calc (L ^ 30) ^ 2 = L ^ 60 := by ring
      _ ≤ L ^ 65 := h1
      _ = L ^ 64 * L := by ring
      _ ≤ n * L := mul_le_mul_of_nonneg_right hn64 hL0.le
  have hw0 : 0 < Real.sqrt ((n : ℝ) * L) := Real.sqrt_pos.mpr (by positivity)
  refine
    { hL := hL
      hlog := rfl
      hn := Nat.cast_pos.mp hn0
      hw2 := Real.sq_sqrt hnL
      hw0 := hw0
      hw := ?_
      hpw := ?_
      hpn := ?_
      hm1 := ?_
      hm2 := ?_
      hs1 := ?_
      hs2 := ?_
      hK1 := ?_
      hK2 := ?_
      hb1 := ?_
      hb2 := ?_
      hlog4 := ?_ }
  · calc L ^ 30 = Real.sqrt ((L ^ 30) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n * L) := Real.sqrt_le_sqrt h60
  · rw [density, ← Real.sqrt_mul (div_nonneg hL0.le hn0.le)]
    have : L / n * (n * L) = L * L := by field_simp
    rw [this, Real.sqrt_mul_self hL0.le]
  · calc density n * n = Real.sqrt (L / n) * Real.sqrt ((n : ℝ) ^ 2) := by
          rw [density, Real.sqrt_sq hn0.le]
      _ = Real.sqrt (L / n * (n : ℝ) ^ 2) := (Real.sqrt_mul (div_nonneg hL0.le hn0.le) _).symm
      _ = Real.sqrt (n * L) := by
          congr 1
          field_simp
  · unfold baseSize
    push_cast
    exact (Nat.lt_floor_add_one _).le
  · unfold baseSize
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ n / L ^ 2 by positivity)]
  · unfold repSize
    push_cast
    exact Nat.lt_floor_add_one _
  · unfold repSize
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 4 * Real.sqrt (n * L) by positivity)]
  · unfold cutoff
    push_cast
    exact Nat.lt_floor_add_one _
  · unfold cutoff
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 10 * Real.sqrt (n * L) by positivity)]
  · exact Nat.le_ceil _
  · exact (Nat.ceil_lt_add_one (by positivity)).le
  · have h4 : (4 * L ^ 3) ^ 20 ≤ (n : ℝ) := by
      have h5 : (4 : ℝ) ^ 20 ≤ L ^ 4 :=
        calc (4 : ℝ) ^ 20 ≤ 2000 ^ 4 := by norm_num
          _ ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
      calc (4 * L ^ 3) ^ 20 = 4 ^ 20 * L ^ 60 := by ring
        _ ≤ L ^ 4 * L ^ 60 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = L ^ 64 := by ring
        _ ≤ n := hn64
    have h6 := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at h6
    push_cast at h6
    linarith

namespace Basic

variable {n : ℕ} {L w p : ℝ} {m s K b₀ : ℕ}

theorem L_pos (h : Basic n L w p m s K b₀) : 0 < L := by linarith [h.hL]

theorem one_le_L (h : Basic n L w p m s K b₀) : 1 ≤ L := by linarith [h.hL]

theorem n_pos (h : Basic n L w p m s K b₀) : (0 : ℝ) < n := Nat.cast_pos.mpr h.hn

theorem exp_L (h : Basic n L w p m s K b₀) : Real.exp L = n := by
  rw [← h.hlog, Real.exp_log h.n_pos]

/-- The quantity `w` dominates every moderate power of `L`. -/
theorem w_ge (h : Basic n L w p m s K b₀) (k : ℕ) (hk : k ≤ 27) :
    (10 : ℝ) ^ 9 * L ^ k ≤ w := by
  have h3 : (10 : ℝ) ^ 9 ≤ L ^ 3 :=
    calc (10 : ℝ) ^ 9 ≤ 2000 ^ 3 := by norm_num
      _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) h.hL 3
  have hk' : L ^ k ≤ L ^ 27 := pow_le_pow_right₀ h.one_le_L hk
  have hLk : (0 : ℝ) ≤ L ^ k := pow_nonneg h.L_pos.le k
  calc (10 : ℝ) ^ 9 * L ^ k ≤ L ^ 3 * L ^ 27 :=
        mul_le_mul h3 hk' hLk (pow_nonneg h.L_pos.le 3)
    _ = L ^ 30 := by ring
    _ ≤ w := h.hw

theorem w_ge_one (h : Basic n L w p m s K b₀) : (10 : ℝ) ^ 9 ≤ w := by
  simpa using h.w_ge 0 (by norm_num)

theorem L_le_w (h : Basic n L w p m s K b₀) : L ≤ w := by
  have := h.w_ge 1 (by norm_num)
  nlinarith [h.L_pos]

theorem p_eq (h : Basic n L w p m s K b₀) : p = L / w := eq_div_of_mul_eq h.hw0.ne' h.hpw

theorem p_pos (h : Basic n L w p m s K b₀) : 0 < p := by
  rw [h.p_eq]
  exact div_pos h.L_pos h.hw0

theorem p_le_one (h : Basic n L w p m s K b₀) : p ≤ 1 := by
  rw [h.p_eq, div_le_one h.hw0]
  exact h.L_le_w

theorem p_lt_one (h : Basic n L w p m s K b₀) : p < 1 := by
  rw [h.p_eq, div_lt_one h.hw0]
  have := h.w_ge 1 (by norm_num)
  nlinarith [h.L_pos]

theorem p_mem (h : Basic n L w p m s K b₀) : p ∈ Set.Icc (0 : ℝ) 1 := ⟨h.p_pos.le, h.p_le_one⟩

theorem w_le_n (h : Basic n L w p m s K b₀) : w ≤ n := by
  have := h.hpn
  nlinarith [h.p_le_one, h.n_pos]

theorem p_sq (h : Basic n L w p m s K b₀) : p ^ 2 * n = L := by
  rw [sq, mul_assoc, h.hpn, h.hpw]

theorem m_pos (h : Basic n L w p m s K b₀) : (0 : ℝ) < m :=
  lt_of_lt_of_le (div_pos h.n_pos (pow_pos h.L_pos 2)) h.hm1

theorem m_le_n (h : Basic n L w p m s K b₀) : (m : ℝ) ≤ n := by
  have h1 : (n : ℝ) / L ^ 2 ≤ n / 4 :=
    div_le_div_of_nonneg_left h.n_pos.le (by norm_num) (by nlinarith [h.hL])
  linarith [h.hm2, h.w_le_n, h.w_ge_one]

theorem sq_L_le_n (h : Basic n L w p m s K b₀) : L * L ≤ n := by
  have := h.w_ge 2 (by norm_num)
  nlinarith [h.w_le_n, h.L_pos]

theorem mp2_le (h : Basic n L w p m s K b₀) : (m : ℝ) * p ^ 2 ≤ 2 / L := by
  have h1 : p ^ 2 * L ≤ 1 := by
    have h2 : p ^ 2 * L * n = L * L := by rw [mul_right_comm, h.p_sq]
    by_contra hc
    have hc' : 1 < p ^ 2 * L := not_le.mp hc
    nlinarith [h.n_pos, h.sq_L_le_n]
  rw [le_div_iff₀ h.L_pos]
  have hp2 : 0 ≤ p ^ 2 * L := mul_nonneg (sq_nonneg p) h.L_pos.le
  calc (m : ℝ) * p ^ 2 * L = m * (p ^ 2 * L) := by ring
    _ ≤ (n / L ^ 2 + 1) * (p ^ 2 * L) := mul_le_mul_of_nonneg_right h.hm2 hp2
    _ = p ^ 2 * n / L + p ^ 2 * L := by
        have := h.L_pos.ne'
        field_simp
    _ = 1 + p ^ 2 * L := by rw [h.p_sq, div_self h.L_pos.ne']
    _ ≤ 2 := by linarith

theorem pm_ge (h : Basic n L w p m s K b₀) : w / L ^ 2 ≤ p * m :=
  calc w / L ^ 2 = p * (n / L ^ 2) := by rw [← h.hpn]; ring
    _ ≤ p * m := mul_le_mul_of_nonneg_left h.hm1 h.p_pos.le

theorem pm_le (h : Basic n L w p m s K b₀) : p * m ≤ w / L ^ 2 + p :=
  calc p * m ≤ p * (n / L ^ 2 + 1) := mul_le_mul_of_nonneg_left h.hm2 h.p_pos.le
    _ = w / L ^ 2 + p := by rw [← h.hpn]; ring

theorem n_div_m_le (h : Basic n L w p m s K b₀) : (n : ℝ) / m ≤ L ^ 2 := by
  rw [div_le_iff₀ h.m_pos]
  have := (div_le_iff₀ (pow_pos h.L_pos 2)).mp h.hm1
  linarith [mul_comm (m : ℝ) (L ^ 2)]

theorem s_pos (h : Basic n L w p m s K b₀) : (0 : ℝ) < s := by linarith [h.hs1, h.hw0]

theorem one_le_s (h : Basic n L w p m s K b₀) : (1 : ℝ) ≤ s := by
  linarith [h.hs1, h.w_ge_one]

theorem ps_le (h : Basic n L w p m s K b₀) : p * s ≤ 5 * L :=
  calc p * s ≤ p * (4 * w + 1) := mul_le_mul_of_nonneg_left h.hs2 h.p_pos.le
    _ = 4 * (p * w) + p := by ring
    _ ≤ 5 * L := by rw [h.hpw]; linarith [h.p_le_one, h.one_le_L]

theorem ps_gt (h : Basic n L w p m s K b₀) : 4 * L < p * s :=
  calc 4 * L = p * (4 * w) := by rw [← h.hpw]; ring
    _ < p * s := mul_lt_mul_of_pos_left h.hs1 h.p_pos

theorem s_le (h : Basic n L w p m s K b₀) : (s : ℝ) ≤ 5 * w := by
  linarith [h.hs2, h.w_ge_one]

theorem s_sq_le (h : Basic n L w p m s K b₀) : (s : ℝ) ^ 2 ≤ 5 * s * w := by
  nlinarith [h.s_le, h.s_pos]

end Basic

end LowerBound.Construction

/- Estimate all terms in the union bound for these parameters. -/

namespace LowerBound.Construction

open Finset

theorem e1_le : Real.exp 1 - 1 ≤ 172 / 100 := by linarith [Real.exp_one_lt_d9]

/-- A factor bounded by an exponential can be absorbed into the exponent. -/
theorem mul_exp_le {a c X Y : ℝ} (ha : a ≤ Real.exp c) (hX : c + X ≤ Y) :
    a * Real.exp X ≤ Real.exp Y :=
  calc a * Real.exp X ≤ Real.exp c * Real.exp X :=
        mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
    _ = Real.exp (c + X) := (Real.exp_add _ _).symm
    _ ≤ Real.exp Y := Real.exp_le_exp.mpr hX

/-- Elementary entropy estimate from the degree-`k` term of the exponential series. -/
theorem choose_le_exp (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (n.choose k : ℝ) ≤ Real.exp ((k : ℝ) * (1 + Real.log ((n : ℝ) / k))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
  calc
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
    _ = ((n : ℝ) / k) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by rw [div_pow]; field_simp
    _ ≤ ((n : ℝ) / k) ^ k * Real.exp k := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [mul_add, mul_one, Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hn' hk')]
      ring

/-- The entropy estimate for subsets of size at least `√n`. -/
theorem choose_le_exp_half {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (h : Real.sqrt n ≤ k) :
    (n.choose k : ℝ) ≤ Real.exp ((k : ℝ) * (1 + Real.log n / 2)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine (choose_le_exp n k hn hk).trans (Real.exp_le_exp.mpr ?_)
  have hratio : (n : ℝ) / k ≤ Real.sqrt n := by
    rw [div_le_iff₀ hk']
    calc (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn'.le).symm
      _ ≤ Real.sqrt n * k := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
  have hlog := Real.log_le_log (div_pos hn' hk') hratio
  rw [Real.log_sqrt hn'.le] at hlog
  exact mul_le_mul_of_nonneg_left (by linarith) hk'.le

/-- A crude bound for binomial coefficients with a small lower index. -/
theorem choose_le_exp_mul {m b : ℕ} {L : ℝ} (hm : (m : ℝ) ≤ Real.exp L) :
    (m.choose b : ℝ) ≤ Real.exp (L * b) :=
  calc (m.choose b : ℝ) ≤ (m : ℝ) ^ b := by exact_mod_cast Nat.choose_le_pow m b
    _ ≤ Real.exp L ^ b := pow_le_pow_left₀ (Nat.cast_nonneg m) hm b
    _ = Real.exp (L * b) := by rw [← Real.exp_nat_mul, mul_comm]

namespace Basic

variable {n : ℕ} {L w p : ℝ} {m s K b₀ : ℕ}

theorem m_le_exp (h : Basic n L w p m s K b₀) : (m : ℝ) ≤ Real.exp L := by
  rw [h.exp_L]
  exact h.m_le_n

theorem sqrt_n_le_w (h : Basic n L w p m s K b₀) : Real.sqrt n ≤ w := by
  refine Real.sqrt_le_iff.mpr ⟨h.hw0.le, ?_⟩
  rw [h.hw2]
  nlinarith [h.n_pos, h.one_le_L]

theorem choose_s_le (h : Basic n L w p m s K b₀) :
    (n.choose s : ℝ) ≤ Real.exp (s * (1 + L / 2)) := by
  have hs : 0 < s := by exact_mod_cast h.s_pos
  have := choose_le_exp_half h.hn hs (h.sqrt_n_le_w.trans (by linarith [h.hs1, h.hw0]))
  rwa [h.hlog] at this

theorem choose_K_le (h : Basic n L w p m s K b₀) :
    (n.choose K : ℝ) ≤ Real.exp (K * (1 + L / 2)) := by
  have hK0 : (0 : ℝ) < K := by linarith [h.hK1, h.hw0]
  have hK : 0 < K := by exact_mod_cast hK0
  have := choose_le_exp_half h.hn hK (h.sqrt_n_le_w.trans (by linarith [h.hK1, h.hw0]))
  rwa [h.hlog] at this

/-- Fibres (Lemma 3.1). -/
theorem fiber_term (h : Basic n L w p m s K b₀) :
    (m : ℝ) * Real.exp ((Real.exp 1 - 1) * ((n : ℝ) / m) - 3 * L ^ 2) ≤ Real.exp (-L) := by
  have h1 : (Real.exp 1 - 1) * ((n : ℝ) / m) ≤ 172 / 100 * L ^ 2 :=
    mul_le_mul e1_le h.n_div_m_le (div_nonneg h.n_pos.le h.m_pos.le) (by norm_num)
  refine mul_exp_le h.m_le_exp ?_
  nlinarith [h.hL, mul_nonneg h.L_pos.le (sub_nonneg.mpr h.hL)]

/-- Base degrees. -/
theorem deg_term (h : Basic n L w p m s K b₀) :
    (m : ℝ) * Real.exp (((Real.exp 1 - 1) * (p * m) - 2 * (p * m)) / 2) ≤ Real.exp (-L) := by
  have hpm : 100 * L ≤ p * m := by
    refine le_trans ?_ h.pm_ge
    rw [le_div_iff₀ (pow_pos h.L_pos 2)]
    have h3 := h.w_ge 3 (by norm_num)
    have hL3 := pow_pos h.L_pos 3
    calc 100 * L * L ^ 2 = 100 * L ^ 3 := by ring
      _ ≤ 10 ^ 9 * L ^ 3 := by nlinarith
      _ ≤ w := h3
  have hpm0 : 0 ≤ p * m := by linarith [h.L_pos]
  refine mul_exp_le h.m_le_exp ?_
  have hX : ((Real.exp 1 - 1) * (p * m) - 2 * (p * m)) / 2 ≤ -2 * L := by
    rw [div_le_iff₀ two_pos]
    nlinarith [mul_nonneg (sub_nonneg.mpr e1_le) hpm0, h.L_pos]
  linarith

/-- Base codegrees. -/
theorem codeg_term (h : Basic n L w p m s K b₀) :
    (m : ℝ) ^ 2 * Real.exp ((Real.exp 1 - 1) * (m * p ^ 2) - 4 * L) ≤ Real.exp (-L) := by
  have hm2 : (m : ℝ) ^ 2 ≤ Real.exp (2 * L) := by
    have h2 : Real.exp (2 * L) = Real.exp L ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2]
    exact pow_le_pow_left₀ h.m_pos.le h.m_le_exp 2
  have h1 : (m : ℝ) * p ^ 2 ≤ 1 :=
    h.mp2_le.trans (by rw [div_le_one h.L_pos]; linarith [h.hL])
  have h0 : (0 : ℝ) ≤ m * p ^ 2 := by positivity
  have h2 : (Real.exp 1 - 1) * (m * p ^ 2) ≤ 172 / 100 * 1 :=
    mul_le_mul e1_le h1 h0 (by norm_num)
  refine mul_exp_le hm2 ?_
  linarith [h.hL]

/-- Blown-up neighbourhoods (Lemma 3.1). -/
theorem nbhd_term (h : Basic n L w p m s K b₀) :
    (m : ℝ) * Real.exp (((Real.exp 1 - 1) * (p * n) - 2 * w) / (2 * (3 * L ^ 2))) ≤
      Real.exp (-L) := by
  have h3 := h.w_ge 3 (by norm_num)
  have hL3 := pow_pos h.L_pos 3
  have hL2 := pow_pos h.L_pos 2
  refine mul_exp_le h.m_le_exp ?_
  have hX : ((Real.exp 1 - 1) * (p * n) - 2 * w) / (2 * (3 * L ^ 2)) ≤ -2 * L := by
    rw [h.hpn, div_le_iff₀ (by positivity)]
    have h4 : -2 * L * (2 * (3 * L ^ 2)) = -12 * L ^ 3 := by ring
    rw [h4]
    nlinarith [mul_nonneg (sub_nonneg.mpr e1_le) h.hw0.le]
  linarith

/-- The medium class (Lemma 3.2). -/
theorem medium_term (h : Basic n L w p m s K b₀) :
    (n.choose s : ℝ) * ((m.choose b₀ : ℝ) *
      Real.exp (((Real.exp 1 - 1) * (p * (b₀ * s)) - 100 * s * L ^ 3) / (2 * (3 * L ^ 2)))) ≤
      Real.exp (-L) := by
  have hS := h.one_le_s
  have hS0 := h.s_pos
  have hL := h.hL
  have hL0 := h.L_pos
  have hb0 : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
  have hLb : L * b₀ ≤ 100 * s + L := by
    calc L * b₀ ≤ L * (100 * s / L + 1) := mul_le_mul_of_nonneg_left h.hb2 hL0.le
      _ = 100 * s + L := by
        have := hL0.ne'
        field_simp
  have hpbs : p * (b₀ * s) ≤ 500 * s + 5 * L := by
    calc p * (b₀ * s) = (p * s) * b₀ := by ring
      _ ≤ (5 * L) * b₀ := mul_le_mul_of_nonneg_right h.ps_le hb0
      _ = 5 * (L * b₀) := by ring
      _ ≤ 5 * (100 * s + L) := by linarith
      _ = _ := by ring
  have hnum : (Real.exp 1 - 1) * (p * (b₀ * s)) ≤ 860 * s + 86 / 10 * L := by
    have h0 : (0 : ℝ) ≤ p * (b₀ * s) := by
      have := h.p_pos
      positivity
    calc _ ≤ 172 / 100 * (p * (b₀ * s)) := mul_le_mul_of_nonneg_right e1_le h0
      _ ≤ 172 / 100 * (500 * s + 5 * L) := by linarith
      _ = _ := by ring
  have hL3 : (1000 : ℝ) ≤ L ^ 3 :=
    calc (1000 : ℝ) ≤ 2000 ^ 3 := by norm_num
      _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hA : 1000 * (s : ℝ) ≤ s * L ^ 3 := by nlinarith
  have hB : 10 * L ≤ s * L ^ 3 := by
    have h1 : 10 * L ≤ L ^ 3 := by nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr hL)]
    nlinarith [pow_pos hL0 3]
  have hX : ((Real.exp 1 - 1) * (p * (b₀ * s)) - 100 * s * L ^ 3) / (2 * (3 * L ^ 2)) ≤
      -16 * s * L := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : -16 * (s : ℝ) * L * (2 * (3 * L ^ 2)) = -96 * (s * L ^ 3) := by ring
    rw [h4]
    linarith
  have hSL : 2000 * (s : ℝ) ≤ s * L := by nlinarith
  have hSL2 : 4 * L ≤ s * L := by nlinarith [h.hs1, h.w_ge_one]
  have h1 := h.choose_s_le
  have h2 : (m.choose b₀ : ℝ) ≤ Real.exp (L * b₀) := choose_le_exp_mul h.m_le_exp
  calc _ ≤ Real.exp (s * (1 + L / 2)) * (Real.exp (L * b₀) * Real.exp
          (((Real.exp 1 - 1) * (p * (b₀ * s)) - 100 * s * L ^ 3) / (2 * (3 * L ^ 2)))) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
    _ = Real.exp (s * (1 + L / 2) + (L * b₀ +
          ((Real.exp 1 - 1) * (p * (b₀ * s)) - 100 * s * L ^ 3) / (2 * (3 * L ^ 2)))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)

/-- The small class (Lemma 3.2). -/
theorem small_term (h : Basic n L w p m s K b₀) :
    (n.choose s : ℝ) * Real.exp (((Real.exp 1 - 1) * (m * ((s : ℝ) ^ 2 / 2 * p ^ 2)) -
      s * w / 100) / ((L ^ 4) ^ 2 / 2)) ≤ Real.exp (-L) := by
  have hS := h.one_le_s
  have hS0 := h.s_pos
  have hL := h.hL
  have hL0 := h.L_pos
  have hw0 := h.hw0
  have hsw : 0 < (s : ℝ) * w := mul_pos hS0 hw0
  have hmean : (m : ℝ) * ((s : ℝ) ^ 2 / 2 * p ^ 2) ≤ 5 * s * w / L := by
    calc (m : ℝ) * ((s : ℝ) ^ 2 / 2 * p ^ 2) = (m * p ^ 2) * ((s : ℝ) ^ 2 / 2) := by ring
      _ ≤ (2 / L) * (5 * s * w / 2) :=
        mul_le_mul h.mp2_le (by linarith [h.s_sq_le]) (by positivity) (by positivity)
      _ = 5 * s * w / L := by
        have := hL0.ne'
        field_simp
  have hnum : (Real.exp 1 - 1) * (m * ((s : ℝ) ^ 2 / 2 * p ^ 2)) ≤ s * w / 200 := by
    have h0 : (0 : ℝ) ≤ m * ((s : ℝ) ^ 2 / 2 * p ^ 2) := by positivity
    calc _ ≤ 172 / 100 * (m * ((s : ℝ) ^ 2 / 2 * p ^ 2)) :=
          mul_le_mul_of_nonneg_right e1_le h0
      _ ≤ 172 / 100 * (5 * s * w / L) := by linarith
      _ = 86 / 10 * (s * w) / L := by ring
      _ ≤ s * w / 200 := by
        rw [div_le_div_iff₀ hL0 (by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_left hL hsw.le]
  have h9 := h.w_ge 9 (by norm_num)
  have hL9 := pow_pos hL0 9
  have hX : ((Real.exp 1 - 1) * (m * ((s : ℝ) ^ 2 / 2 * p ^ 2)) - s * w / 100) /
      ((L ^ 4) ^ 2 / 2) ≤ -2 * s * L := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : -2 * (s : ℝ) * L * ((L ^ 4) ^ 2 / 2) = -(s * L ^ 9) := by ring
    rw [h4]
    have h5 : (s : ℝ) * (10 ^ 9 * L ^ 9) ≤ s * w := mul_le_mul_of_nonneg_left h9 hS0.le
    nlinarith [mul_pos hS0 hL9]
  have hSL : 2000 * (s : ℝ) ≤ s * L := by nlinarith
  have hSL2 : L ≤ s * L := by nlinarith
  refine mul_exp_le h.choose_s_le ?_
  linarith

/-- The exponent of Lemma 4.1 for the projections. -/
theorem proj_term (h : Basic n L w p m s K b₀) :
    (n.choose K : ℝ) * ((m.choose (s - 1) : ℝ) * (((s - 1 : ℕ) : ℝ) / m) ^ K) ^ 2 ≤
      Real.exp (-L) := by
  have hL := h.hL
  have hL0 := h.L_pos
  have hw0 := h.hw0
  have hw1 := h.w_ge_one
  have hs1 : 1 ≤ s := by exact_mod_cast h.one_le_s
  have hacast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub hs1]
    norm_num
  set a : ℕ := s - 1 with ha
  have ha1 : 4 * w - 1 < (a : ℝ) := by
    rw [hacast]
    linarith [h.hs1]
  have ha2 : (a : ℝ) ≤ 4 * w := by
    rw [hacast]
    linarith [h.hs2]
  have ha0 : (0 : ℝ) < a := by linarith
  have ha' : 0 < a := by exact_mod_cast ha0
  have hm' : 0 < m := by exact_mod_cast h.m_pos
  have hL3 : (0 : ℝ) < 4 * L ^ 3 := by positivity
  set lam := Real.log ((m : ℝ) / a) with hlamdef
  have hratio : w / (4 * L ^ 3) ≤ (m : ℝ) / a := by
    rw [div_le_div_iff₀ hL3 ha0]
    have h1 : (n : ℝ) ≤ m * L ^ 2 := (div_le_iff₀ (pow_pos hL0 2)).mp h.hm1
    calc w * a ≤ w * (4 * w) := mul_le_mul_of_nonneg_left ha2 hw0.le
      _ = 4 * (n * L) := by rw [← h.hw2]; ring
      _ ≤ 4 * (m * L ^ 2 * L) := by
        have := mul_le_mul_of_nonneg_right h1 hL0.le
        linarith
      _ = m * (4 * L ^ 3) := by ring
  have hlogw : L / 2 ≤ Real.log w := by
    have h1 : Real.log (w ^ 2) = Real.log n + Real.log L := by
      rw [h.hw2, Real.log_mul h.n_pos.ne' hL0.ne']
    rw [Real.log_pow, h.hlog] at h1
    have h2 : 0 ≤ Real.log L := Real.log_nonneg h.one_le_L
    push_cast at h1
    linarith
  have hlam : 9 / 20 * L ≤ lam := by
    have h1 := Real.log_le_log (div_pos hw0 hL3) hratio
    rw [Real.log_div hw0.ne' hL3.ne'] at h1
    linarith [h.hlog4]
  have hC1 := h.choose_K_le
  have hC2 : (m.choose a : ℝ) ≤ Real.exp (a * (1 + lam)) := choose_le_exp m a hm' ha'
  have hpow : ((a : ℝ) / m) ^ K = Real.exp (-(K * lam)) := by
    have h1 : (a : ℝ) / m = Real.exp (-lam) := by
      rw [hlamdef, ← Real.log_inv, inv_div, Real.exp_log (div_pos ha0 h.m_pos)]
    rw [h1, ← Real.exp_nat_mul]
    congr 1
    ring
  have hsq : ((m.choose a : ℝ) * ((a : ℝ) / m) ^ K) ^ 2 ≤
      Real.exp (2 * (a * (1 + lam) - K * lam)) := by
    rw [hpow]
    have h1 : (m.choose a : ℝ) * Real.exp (-(K * lam)) ≤
        Real.exp (a * (1 + lam) - K * lam) := by
      calc (m.choose a : ℝ) * Real.exp (-(K * lam))
          ≤ Real.exp (a * (1 + lam)) * Real.exp (-(K * lam)) :=
            mul_le_mul_of_nonneg_right hC2 (Real.exp_pos _).le
        _ = Real.exp (a * (1 + lam) - K * lam) := by rw [← Real.exp_add, sub_eq_add_neg]
    have h2 : Real.exp (2 * (a * (1 + lam) - K * lam)) =
        Real.exp (a * (1 + lam) - K * lam) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hK1' : (K : ℝ) * (1 + L / 2) ≤ (10 * w + 1) * (1 + L / 2) :=
    mul_le_mul_of_nonneg_right h.hK2 (by linarith)
  have hKa : 6 * w * (9 / 20 * L) ≤ ((K : ℝ) - a) * lam :=
    mul_le_mul (by linarith [h.hK1]) hlam (by positivity) (by linarith [h.hK1])
  have hwL : 2000 * w ≤ w * L := by nlinarith
  have hLw := h.L_le_w
  calc _ ≤ Real.exp (K * (1 + L / 2)) * Real.exp (2 * (a * (1 + lam) - K * lam)) :=
        mul_le_mul hC1 hsq (by positivity) (Real.exp_pos _).le
    _ = Real.exp (K * (1 + L / 2) + 2 * (a * (1 + lam) - K * lam)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by nlinarith)

/-- The thresholds satisfy the side conditions of the deterministic estimates. -/
theorem valid (h : Basic n L w p m s K b₀) : (mkThr L w p m s b₀).Valid m := by
  have hL0 := h.L_pos
  have hw0 := h.hw0
  have hL1 := h.one_le_L
  refine
    { ht₁ := Real.sqrt_pos.mpr (by positivity)
      ht₂ := by
        change (0 : ℝ) ≤ L ^ 4
        positivity
      ht := ?_
      hb₀ := ?_
      hY := ?_
      hφ := by
        change (0 : ℝ) ≤ 3 * L ^ 2
        positivity
      hβ₀ := by
        change (0 : ℝ) ≤ 4 * L
        positivity
      hD := by
        change (0 : ℝ) ≤ 2 * w
        positivity
      hDb := by
        change (0 : ℝ) ≤ 2 * (p * m)
        have := h.p_pos
        positivity }
  · change L ^ 4 ≤ Real.sqrt (w * L ^ 12)
    have h1 : (L ^ 4) ^ 2 ≤ w * L ^ 12 := by
      have h2 : L ^ 8 ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
      have h3 : L ^ 12 ≤ w * L ^ 12 := by nlinarith [pow_pos hL0 12, h.w_ge_one]
      calc (L ^ 4) ^ 2 = L ^ 8 := by ring
        _ ≤ L ^ 12 := h2
        _ ≤ w * L ^ 12 := h3
    calc L ^ 4 = Real.sqrt ((L ^ 4) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (w * L ^ 12) := Real.sqrt_le_sqrt h1
  · change b₀ ≤ m
    have h3 := h.w_ge 3 (by norm_num)
    have hL2 := pow_pos hL0 2
    have hL3 := pow_pos hL0 3
    have h1 : (100 * (s : ℝ) + L) * L ^ 2 ≤ n * L := by
      rw [← h.hw2]
      have h4 : 100 * (s : ℝ) + L ≤ 501 * w := by linarith [h.s_le, h.L_le_w]
      have h5 : 501 * L ^ 2 ≤ w := by nlinarith
      calc (100 * (s : ℝ) + L) * L ^ 2 ≤ 501 * w * L ^ 2 :=
            mul_le_mul_of_nonneg_right h4 hL2.le
        _ = w * (501 * L ^ 2) := by ring
        _ ≤ w * w := mul_le_mul_of_nonneg_left h5 hw0.le
        _ = w ^ 2 := by ring
    have h2 : 100 * (s : ℝ) / L + 1 ≤ n / L ^ 2 := by
      rw [div_add_one hL0.ne', div_le_div_iff₀ hL0 hL2]
      linarith
    have h6 : (b₀ : ℝ) ≤ m := (h.hb2.trans h2).trans h.hm1
    exact_mod_cast h6
  · change 100 * (s : ℝ) * L ^ 3 ≤ b₀ * L ^ 4
    have h1 : 100 * (s : ℝ) ≤ b₀ * L := (div_le_iff₀ hL0).mp h.hb1
    calc 100 * (s : ℝ) * L ^ 3 ≤ b₀ * L * L ^ 3 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = b₀ * L ^ 4 := by ring

theorem s_sub_one_le (h : Basic n L w p m s K b₀) : s - 1 ≤ m := by
  have hs1 : 1 ≤ s := by exact_mod_cast h.one_le_s
  have h3 := h.w_ge 3 (by norm_num)
  have hL0 := h.L_pos
  have hL2 := pow_pos hL0 2
  have hL3 := pow_pos hL0 3
  have h1 : 4 * w ≤ (n : ℝ) / L ^ 2 := by
    rw [le_div_iff₀ hL2]
    have h2 : 4 * w * L ^ 2 * L ≤ n * L := by
      rw [← h.hw2]
      have h5 : 4 * L ^ 3 ≤ w := by nlinarith
      calc 4 * w * L ^ 2 * L = w * (4 * L ^ 3) := by ring
        _ ≤ w * w := mul_le_mul_of_nonneg_left h5 h.hw0.le
        _ = w ^ 2 := by ring
    exact le_of_mul_le_mul_right h2 hL0
  have h6 : ((s - 1 : ℕ) : ℝ) ≤ m := by
    rw [Nat.cast_sub hs1]
    push_cast
    linarith [h.hs2, h.hm1]
  exact_mod_cast h6

/-- On the good event the closed pairs of both colours occupy little more than half of
the available pairs. -/
theorem closedCap_le (h : Basic n L w p m s K b₀) :
    (mkThr L w p m s b₀).closedCap ≤ 12 / 10 * s * w := by
  have hL := h.hL
  have hL0 := h.L_pos
  have hw0 := h.hw0
  have hS0 := h.s_pos
  have hsw : 0 < (s : ℝ) * w := mul_pos hS0 hw0
  set t₁ := Real.sqrt (w * L ^ 12) with ht₁
  have ht₁sq : t₁ ^ 2 = w * L ^ 12 := Real.sq_sqrt (by positivity)
  have ht₁0 : 0 < t₁ := Real.sqrt_pos.mpr (by positivity)
  have hLc : (3 * 10 ^ 6 : ℝ) ≤ L ^ 3 :=
    calc (3 * 10 ^ 6 : ℝ) ≤ 2000 ^ 3 := by norm_num
      _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  -- the inclusion-exclusion error is a small fraction of `s`
  have hE0 : 0 ≤ (100 * (s : ℝ) * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2 := by positivity
  have hE : (100 * (s : ℝ) * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2 ≤ s / 10 := by
    rw [div_pow, ht₁sq, div_mul_eq_mul_div, div_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsw' : 6 * 10 ^ 5 * (s : ℝ) ≤ w * L ^ 3 := by nlinarith [h.s_le]
    calc (100 * (s : ℝ) * L ^ 3) ^ 2 * (4 * L * (3 * L ^ 2)) * 10
        = (6 * 10 ^ 5 * s) * (2 * s * L ^ 9) := by ring
      _ ≤ (w * L ^ 3) * (2 * s * L ^ 9) := mul_le_mul_of_nonneg_right hsw' (by positivity)
      _ = s * (w * L ^ 12 * 2) := by ring
  -- the medium class
  have hT : t₁ * (100 * s * L ^ 3) ≤ s * w / 100 := by
    have h18 := h.w_ge 18 (by norm_num)
    have h1 : t₁ * L ^ 3 ≤ w / 10 ^ 4 := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, ht₁sq, div_pow, le_div_iff₀ (by positivity)]
      calc w * L ^ 12 * (L ^ 3) ^ 2 * (10 ^ 4) ^ 2 = w * (10 ^ 8 * L ^ 18) := by ring
        _ ≤ w * w := mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hL0 18]) hw0.le
        _ = w ^ 2 := by ring
    calc t₁ * (100 * s * L ^ 3) = (100 * s) * (t₁ * L ^ 3) := by ring
      _ ≤ (100 * s) * (w / 10 ^ 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = s * w / 100 := by ring
  -- the small class inside the projection
  have hL8 : (s : ℝ) * (L ^ 4) ^ 2 ≤ s * w / 100 := by
    have h8 := h.w_ge 8 (by norm_num)
    have : (L ^ 4) ^ 2 ≤ w / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      calc (L ^ 4) ^ 2 * 100 = 100 * L ^ 8 := by ring
        _ ≤ 10 ^ 9 * L ^ 8 := by nlinarith [pow_pos hL0 8]
        _ ≤ w := h8
    calc (s : ℝ) * (L ^ 4) ^ 2 ≤ s * (w / 100) := mul_le_mul_of_nonneg_left this hS0.le
      _ = s * w / 100 := by ring
  -- the base degree is negligible
  have hpm : p * m ≤ w / 100 := by
    have h1 : w / L ^ 2 ≤ w / 200 :=
      div_le_div_of_nonneg_left hw0.le (by norm_num) (by nlinarith)
    linarith [h.pm_le, h.p_le_one, h.w_ge_one]
  have hpm0 : 0 ≤ p * m := mul_nonneg h.p_pos.le (Nat.cast_nonneg _)
  -- fibre pairs
  have hφ : 3 * L ^ 2 * s / 2 ≤ s * w / 100 := by
    have h2 := h.w_ge 2 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h2 hS0.le, mul_pos hS0 (pow_pos hL0 2)]
  have hsE : (s : ℝ) + (100 * (s : ℝ) * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2 ≤
      11 / 10 * s := by linarith
  have h1 : w * ((s : ℝ) + (100 * (s : ℝ) * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2) ≤
      w * (11 / 10 * s) := mul_le_mul_of_nonneg_left hsE hw0.le
  have h2 : (p * m) * ((s : ℝ) + (100 * (s : ℝ) * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2) ≤
      (w / 100) * (11 / 10 * s) :=
    mul_le_mul hpm hsE (by positivity) (by positivity)
  change 3 * L ^ 2 * s / 2 +
      (2 * w / 2 * ((s : ℝ) + (100 * s * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2) +
        t₁ * (100 * s * L ^ 3) / 2 + s * (L ^ 4) ^ 2 / 2 + s * w / 100) +
      (2 * (p * m) / 2 * ((s : ℝ) + (100 * s * L ^ 3 / t₁) ^ 2 * (4 * L * (3 * L ^ 2)) / 2) +
        t₁ * (100 * s * L ^ 3) / 2 + s * (L ^ 4) ^ 2 / 2 + s * w / 100) ≤ 12 / 10 * s * w
  nlinarith

/-- The final union bound over the representative sets (Lemma 4.2 and the proof of
Theorem 1.3). -/
theorem expo_term (h : Basic n L w p m s K b₀) :
    (n.choose s : ℝ) * (2 * (1 - p) ^ (mkThr L w p m s b₀).forced) ≤ Real.exp (-L) := by
  have hL := h.hL
  have hS0 := h.s_pos
  have hp0 := h.p_pos
  have hp1 := h.p_le_one
  have hcap := h.closedCap_le
  have hforced : (s : ℝ) * (s - 1) / 2 - 12 / 10 * s * w - 1 ≤
      ((mkThr L w p m s b₀).forced : ℝ) := by
    have := Nat.sub_one_lt_floor
      ((s : ℝ) * (s - 1) / 2 - (mkThr L w p m s b₀).closedCap)
    change (s : ℝ) * (s - 1) / 2 - (mkThr L w p m s b₀).closedCap - 1 <
      ((mkThr L w p m s b₀).forced : ℝ) at this
    linarith
  have hpow : (1 - p) ^ (mkThr L w p m s b₀).forced ≤
      Real.exp (-(p * (mkThr L w p m s b₀).forced)) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ (mkThr L w p m s b₀).forced
        ≤ Real.exp (-p) ^ (mkThr L w p m s b₀).forced :=
          pow_le_pow_left₀ (by linarith) h1 _
      _ = Real.exp (-(p * (mkThr L w p m s b₀).forced)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmul : p * ((s : ℝ) * (s - 1) / 2 - 12 / 10 * s * w - 1) ≤
      p * ((mkThr L w p m s b₀).forced : ℝ) := mul_le_mul_of_nonneg_left hforced hp0.le
  have hpS1 : 4 * L - 1 ≤ p * ((s : ℝ) - 1) := by linarith [h.ps_gt]
  have hmulS : (s : ℝ) * (4 * L - 1) ≤ s * (p * ((s : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hpS1 hS0.le
  have hSpw : (s : ℝ) * (p * w) = s * L := by rw [h.hpw]
  have hSL1 : 2000 * (s : ℝ) ≤ s * L := by nlinarith
  have hSL2 : 10 * L ≤ s * L := by nlinarith [h.hs1, h.w_ge_one, h.L_pos]
  calc _ ≤ Real.exp (s * (1 + L / 2)) *
          (Real.exp 1 * Real.exp (-(p * (mkThr L w p m s b₀).forced))) :=
        mul_le_mul h.choose_s_le (mul_le_mul h2 hpow (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = Real.exp (s * (1 + L / 2) + (1 + -(p * (mkThr L w p m s b₀).forced))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by nlinarith)

/-- The six failure probabilities of the good event for one colour are all small. -/
theorem badBound_le (h : Basic n L w p m s K b₀) :
    badBound (mkThr L w p m s b₀) n m p ≤ 6 * Real.exp (-L) := by
  have h1 := h.fiber_term
  have h2 := h.deg_term
  have h3 := h.codeg_term
  have h4 := h.nbhd_term
  have h5 := h.medium_term
  have h6 := h.small_term
  change (m : ℝ) * Real.exp ((Real.exp 1 - 1) * ((n : ℝ) / m) - 3 * L ^ 2) +
    m * Real.exp (((Real.exp 1 - 1) * (p * m) - 2 * (p * m)) / 2) +
    (m : ℝ) ^ 2 * Real.exp ((Real.exp 1 - 1) * (m * p ^ 2) - 4 * L) +
    m * Real.exp (((Real.exp 1 - 1) * (p * n) - 2 * w) / (2 * (3 * L ^ 2))) +
    (n.choose s) * ((m.choose b₀) *
      Real.exp (((Real.exp 1 - 1) * (p * (b₀ * s)) - 100 * s * L ^ 3) / (2 * (3 * L ^ 2)))) +
    (n.choose s) *
      Real.exp (((Real.exp 1 - 1) * (m * ((s : ℝ) ^ 2 / 2 * p ^ 2)) - s * w / 100) /
        ((L ^ 4) ^ 2 / 2)) ≤ 6 * Real.exp (-L)
  linarith

theorem exp_neg_L_lt (h : Basic n L w p m s K b₀) : 14 * Real.exp (-L) < 1 := by
  have h1 : (2001 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L, h.hL]
  rw [Real.exp_neg]
  have h2 : (Real.exp L)⁻¹ ≤ (2001 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
  linarith [show (14 : ℝ) * (2001 : ℝ)⁻¹ < 1 by norm_num]

end Basic

end LowerBound.Construction

/- Exclude large independent sets by a union bound over subsets on which one of
the projections is injective. -/

namespace LowerBound.Construction

open Finset FiniteProbability

variable {n m : ℕ}

/-- Lemma 4.1 for the sample space of the construction. -/
theorem pr_not_projOK (θ : Thr) (K : ℕ) [NeZero m] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hs : θ.s - 1 ≤ m) :
    (sampleLaw n m p hp).pr (fun z => ¬ ProjOK θ K z.1.2 z.2.2) ≤
      (n.choose K : ℝ) * ((m.choose (θ.s - 1) : ℝ) * (((θ.s - 1 : ℕ) : ℝ) / m) ^ K) ^ 2 := by
  have h1 := Law.pr_independent_snd_snd (edgeLaw m p hp) (mapLaw n m) (edgeLaw m p hp)
    (mapLaw n m) (fun q : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ProjOK θ K q.1 q.2)
  have h2 := Projection.small_both_pr (V := Fin n) (A := Fin m) K (θ.s - 1) (by simpa using hs)
  simp only [Fintype.card_fin] at h2
  refine (le_of_eq h1).trans (le_trans (Law.pr_mono _ fun q h => ?_) h2)
  simp only [ProjOK, not_forall, not_or, not_le] at h
  obtain ⟨I, hI, h3, h4⟩ := h
  exact ⟨I, hI, by omega, by omega⟩

/-- If the failure probabilities add up to less than one, some outcome of the construction
is a triangle-free graph without independent sets of size `K`. -/
theorem exists_graph_of_bound (θ : Thr) (hv : θ.Valid m) [NeZero m] {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hp1 : p < 1) (hφ : 0 < θ.φ) (ht₂ : 0 < θ.t₂) (K : ℕ)
    (hs : θ.s - 1 ≤ m)
    (hsum : 2 * badBound θ n m p +
        (n.choose K : ℝ) * ((m.choose (θ.s - 1) : ℝ) * (((θ.s - 1 : ℕ) : ℝ) / m) ^ K) ^ 2 +
        (n.choose θ.s : ℝ) * (2 * (1 - p) ^ θ.forced) < 1) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ Gᶜ.CliqueFree K := by
  classical
  set P := sampleLaw n m p hp with hP
  have hgood : P.pr (fun z => ¬ Good θ K z) ≤ 2 * badBound θ n m p +
      (n.choose K : ℝ) * ((m.choose (θ.s - 1) : ℝ) * (((θ.s - 1 : ℕ) : ℝ) / m) ^ K) ^ 2 := by
    have h1 : P.pr (fun z => ¬ Good₁ θ (baseGraph z.1.1) z.1.2) ≤ badBound θ n m p := by
      rw [hP, sampleLaw, Law.pr_independent_fst
        (A := fun c : Color n m => ¬ Good₁ θ (baseGraph c.1) c.2)]
      exact pr_not_good₁ θ n m hp hφ ht₂
    have h2 : P.pr (fun z => ¬ Good₁ θ (baseGraph z.2.1) z.2.2) ≤ badBound θ n m p := by
      rw [hP, sampleLaw, Law.pr_independent_snd
        (A := fun c : Color n m => ¬ Good₁ θ (baseGraph c.1) c.2)]
      exact pr_not_good₁ θ n m hp hφ ht₂
    have h3 := pr_not_projOK (n := n) θ K hp hs
    have hsplit : ∀ z : Sample n m, ¬ Good θ K z →
        ((¬ Good₁ θ (baseGraph z.1.1) z.1.2 ∨ ¬ Good₁ θ (baseGraph z.2.1) z.2.2) ∨
          ¬ ProjOK θ K z.1.2 z.2.2) := by
      intro z h
      unfold Good at h
      tauto
    refine (P.pr_mono hsplit).trans ?_
    refine (P.pr_or_le _ _).trans ?_
    have h4 := P.pr_or_le (fun z => ¬ Good₁ θ (baseGraph z.1.1) z.1.2)
      (fun z => ¬ Good₁ θ (baseGraph z.2.1) z.2.2)
    linarith
  have hsets : P.pr (fun z => ∃ J ∈ (univ : Finset (Fin n)).powersetCard θ.s,
      (Set.InjOn z.1.2 (J : Set (Fin n)) ∧ (realization z).IsIndepSet (J : Set (Fin n)) ∧
          Good θ K z) ∨
        (Set.InjOn z.2.2 (J : Set (Fin n)) ∧ (realization z).IsIndepSet (J : Set (Fin n)) ∧
          Good θ K z)) ≤ (n.choose θ.s : ℝ) * (2 * (1 - p) ^ θ.forced) := by
    refine (P.pr_exists_le_card _ _ (c := 2 * (1 - p) ^ θ.forced) fun J hJ => ?_).trans ?_
    · have hJc := (mem_powersetCard.mp hJ).2
      refine (P.pr_or_le _ _).trans ?_
      have h1 := pr_red_event θ hv hp hp1 K J hJc
      have h2 := pr_blue_event θ hv hp hp1 K J hJc
      linarith
    · simp
  have hbad : P.pr (fun z => ¬ Good θ K z ∨
      ∃ J ∈ (univ : Finset (Fin n)).powersetCard θ.s,
        (Set.InjOn z.1.2 (J : Set (Fin n)) ∧ (realization z).IsIndepSet (J : Set (Fin n)) ∧
            Good θ K z) ∨
          (Set.InjOn z.2.2 (J : Set (Fin n)) ∧ (realization z).IsIndepSet (J : Set (Fin n)) ∧
            Good θ K z)) < 1 :=
    lt_of_le_of_lt ((P.pr_or_le _ _).trans (add_le_add hgood hsets)) hsum
  obtain ⟨z, hz⟩ := P.exists_not_of_pr_lt_one hbad
  have hG : Good θ K z := by
    by_contra hc
    exact hz (Or.inl hc)
  refine ⟨realization z, realization_free z, ?_⟩
  apply (realization z).cliqueFree_compl.mpr
  intro I hset
  have hind := hset.isIndepSet
  have hI := hset.card_eq
  rcases hG.2.2 I hI with hr | hb
  · obtain ⟨J, hJI, hJc, hinj⟩ := Projection.exists_injOn_subset I z.1.2 hr
    exact hz (Or.inr ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hJc⟩,
      Or.inl ⟨hinj, hind.mono (coe_subset.mpr hJI), hG⟩⟩)
  · obtain ⟨J, hJI, hJc, hinj⟩ := Projection.exists_injOn_subset I z.2.2 hb
    exact hz (Or.inr ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hJc⟩,
      Or.inr ⟨hinj, hind.mono (coe_subset.mpr hJI), hG⟩⟩)

/-- At every large order the construction produces a triangle-free graph without
independent sets of the cutoff size. -/
theorem exists_graph_of_large {n : ℕ} (h : Large n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ Gᶜ.CliqueFree (cutoff n) := by
  have hb := basic_of_large h
  have instNeZeroBaseSize : NeZero (baseSize n) := ⟨Nat.succ_ne_zero _⟩
  have hL0 := hb.L_pos
  refine exists_graph_of_bound (paperThr n) hb.valid hb.p_mem hb.p_lt_one ?_ ?_ (cutoff n)
    hb.s_sub_one_le ?_
  · change (0 : ℝ) < 3 * Real.log n ^ 2
    positivity
  · change (0 : ℝ) < Real.log n ^ 4
    positivity
  · have h1 := hb.badBound_le
    have h2 := hb.proj_term
    have h3 := hb.expo_term
    have h4 := hb.exp_neg_L_lt
    change 2 * badBound (paperThr n) n (baseSize n) (density n) +
      (n.choose (cutoff n) : ℝ) * (((baseSize n).choose (repSize n - 1) : ℝ) *
        (((repSize n - 1 : ℕ) : ℝ) / baseSize n) ^ cutoff n) ^ 2 +
      (n.choose (repSize n) : ℝ) * (2 * (1 - density n) ^ (paperThr n).forced) < 1
    have h1' : badBound (paperThr n) n (baseSize n) (density n) ≤ 6 * Real.exp (-Real.log n) :=
      h1
    have h3' : (n.choose (repSize n) : ℝ) * (2 * (1 - density n) ^ (paperThr n).forced) ≤
        Real.exp (-Real.log n) := h3
    linarith

end LowerBound.Construction

open Filter Asymptotics SimpleGraph
open LowerBound.Construction
open MathlibExt.Combinatorics.RamseyErdosLowerBound (exists_classicalRamsey)

private lemma ramsey_spec (t : ℕ) : classicalRamsey 3 t (graphRamsey 3 t) :=
  Nat.sInf_mem (s := {n | classicalRamsey 3 t n}) (exists_classicalRamsey 3 t)

private lemma ramsey_tendsto : Tendsto (graphRamsey 3) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro t
  rcases ramsey_spec t ⊥ with h | h
  · obtain ⟨f⟩ := h
    exact False.elim (f.toHom.map_adj
      (show (completeGraph (Fin 3)).Adj 0 1 from by decide))
  · obtain ⟨f⟩ := h
    simpa using Fintype.card_le_of_injective _ f.injective

/- At the Ramsey number the constructed triangle-free graph must have an independent
set of size t. Its cutoff therefore exceeds t, with no rounding loss. -/
private lemma forced_size {t : ℕ} (h : Large (graphRamsey 3 t)) :
    (t : ℝ) ≤ 10 * Real.sqrt (graphRamsey 3 t * Real.log (graphRamsey 3 t)) := by
  obtain ⟨G, hG, hc⟩ := exists_graph_of_large h
  have ht : t < cutoff (graphRamsey 3 t) := by
    apply lt_of_not_ge
    intro hle
    rcases ramsey_spec t G with h₃ | hₜ
    · exact h₃.not_cliqueFree hG
    · exact hₜ.not_cliqueFree (hc.mono hle)
  exact (Nat.cast_le.mpr (Nat.le_of_lt_succ ht)).trans (Nat.floor_le (by positivity))

private lemma lower_estimate :
    ∀ᶠ t : ℕ in atTop, (t : ℝ) ^ 2 / Real.log t ≤ 200 * graphRamsey 3 t := by
  filter_upwards [ramsey_tendsto.eventually eventually_large,
    ramsey_tendsto.eventually_gt_atTop 0, graphRamsey_three_upper 1 one_pos,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with t hlarge hpos hu hlog
  change 2 ≤ Real.log (t : ℝ) at hlog
  have hl : 0 < Real.log (t : ℝ) := by linarith
  let n := graphRamsey 3 t
  have hn : 0 < (n : ℝ) := by exact_mod_cast hpos
  have hs : (n : ℝ) ≤ (t : ℝ) ^ 2 := by
    refine hu.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hl, mul_comm (1 + 1 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hln : Real.log n ≤ 2 * Real.log t := by
    simpa [Real.log_pow] using Real.log_le_log hn hs
  have hnonneg : 0 ≤ (n : ℝ) * Real.log n :=
    mul_nonneg hn.le (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hpos))
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg t) (forced_size hlarge) 2
  change (t : ℝ) ^ 2 ≤ (10 * Real.sqrt (n * Real.log n)) ^ 2 at hsq
  rw [mul_pow, Real.sq_sqrt hnonneg] at hsq
  apply (div_le_iff₀ hl).mpr
  change (t : ℝ) ^ 2 ≤ 200 * n * Real.log t
  nlinarith only [hsq, mul_le_mul_of_nonneg_left hln hn.le]

/-- **`R(3, t)` has order of magnitude `t² / log t`.** `R(3, t) = Θ(t² / log t)` as `t → ∞`
(J. H. Kim, "The Ramsey number R(3,t) has order of magnitude t²/log t", *Random Structures &
Algorithms* 7 (1995), abstract and Section 1: the lower bound after Corollary 1.2 together with
the upper bound (1)). -/
public theorem graphRamsey_three_isTheta :
    (fun t : ℕ => (graphRamsey 3 t : ℝ)) =Θ[atTop] (fun t : ℕ => (t : ℝ) ^ 2 / Real.log t)
    := by
  constructor
  · apply IsBigO.of_bound 2
    filter_upwards [graphRamsey_three_upper 1 one_pos] with t ht
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
    norm_num at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  · apply IsBigO.of_bound 200
    filter_upwards [lower_estimate, eventually_gt_atTop 1] with t ht ht₁
    have hl := Real.log_pos (by exact_mod_cast ht₁ : (1 : ℝ) < t)
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]

end MathlibExt.Combinatorics.RamseyThreeTWanted
