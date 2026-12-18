/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`PhyslibAlpha/CondensedMatter/Crystal/Folner.lean` in leanprover-community/physlib,
revision `7d983883c51c3b2519026b9fff4a1d9d6bc44ad2` (the lemmas `card_box`, `image_add_box`,
`card_image_add_box`, `card_inter_box`, `card_Ico_inter`, `card_sdiff_add_card_sdiff` and
`tendsto_box_sdiff`, stated here for the integer boxes of `MathlibExt.Dynamics.OrnsteinWeiss`).
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Tom Ole Diem
-/

module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.Metrizable.Basic
import MathlibExt.Dynamics.Ergodic.ExtremeInvariant
import MathlibExt.Dynamics.OrnsteinWeiss

/-!
# Stationary measures on subshifts of finite type

For a finite window $U \subseteq G$ and a set $W$ of patterns $U \to A$, the subshift of finite
type $\langle W \rangle$ is the set of configurations $x \colon G \to A$ all of whose translated
windows $u \mapsto x(v + u)$ lie in $W$. For $G = \mathbb{Z}^D$ and a finite alphabet $A$ with the
discrete topology, a nonempty $\langle W \rangle$ carries a probability measure on
$A^{\mathbb{Z}^D}$ that is invariant under every translation and gives $\langle W \rangle$ mass
one.

## Main definitions

* `finiteTypeSubshift U W`: the subshift of finite type $\langle W \rangle$.

## Main results

* `exists_measurePreserving_shift_probabilityMeasure`: a nonempty subshift of finite type on
  $\mathbb{Z}^D$ carries a probability measure that every translation preserves and that gives it
  mass one.

## Implementation notes

Translations are Mathlib's `SymbolicDynamics.FullShift.shift`, with `shift v x u = x (v + u)`.
Measures on $A^{\mathbb{Z}^D}$ are taken for the product σ-algebra, which is the Borel σ-algebra
of the product topology because $\mathbb{Z}^D$ is countable (Mathlib's `Pi.borelSpace`).

The proof is the Krylov–Bogolyubov argument over boxes. Starting from a point `x` of the subshift,
the averages of the point masses at `shift w x` over the boxes `{0, …, n}^D`
(`MathlibExt.Dynamics.OrnsteinWeissWanted.Dynamics.boxShape D (n + 1)`) are probability
measures carried by the closed subshift. The probability measures carried by a compact set form a
compact set (`MathlibExt.Dynamics.Ergodic.isCompact_setOf_measure_eq_one`), so these averages have
a cluster point. A translate of a box differs from the box only in a share of its points that
tends to zero, so the cluster point is invariant under every translation. The box estimate is
adapted from the proof of the Følner property of these boxes in Physlib
(`PhyslibAlpha/CondensedMatter/Crystal/Folner.lean`).

## References

* [M. Pivato, *Building a stationary stochastic process from a finite-dimensional marginal*
  (§1.2, §1.5, §2.1 and the proof of Theorem 1, pp. 4–8)][pivato2001stationary]
-/

@[expose] public section

open MeasureTheory Filter Topology Set SymbolicDynamics.FullShift
open scoped ENNReal BoundedContinuousFunction

namespace MathlibExt.Dynamics.SymbolicDynamics

variable {G A : Type*}

-- Mathlib's `SymbolicDynamics.FullShift.forbidden` and `SymbolicDynamics.Subshift.ofForbidden`
-- describe subshifts by forbidden patterns, whose type `SymbolicDynamics.FullShift.Pattern`
-- needs `[Inhabited A]`, and `SymbolicDynamics.GroupSubshift` (`SFTPresentation.lean`) presents
-- subshifts on groups by forbidden patterns on words. The subshift of finite type here is given,
-- as in the source, by a set of allowed patterns on one finite window.
/-- **Subshift of finite type of a set of allowed patterns.** Let $G$ carry an addition, let
$U \subseteq G$ be a finite set, and let $W$ be a set of patterns $U \to A$. The subshift of finite
type $\langle W \rangle$ is the set of configurations $x \colon G \to A$ such that, for every
$v \in G$, the pattern $u \mapsto x(v + u)$ on $U$, which is $x$ on $v + U$ translated back to $U$,
lies in $W$.

Source: introduced here, for the subshift of finite type $\langle W \rangle$ of
[M. Pivato, *Building a stationary stochastic process from a finite-dimensional marginal*
(§2.1, p. 7)][pivato2001stationary], which is defined there for $G = \mathbb{Z}^D$ with $D > 0$,
a finite alphabet $A$ and a finite window $U$. -/
def finiteTypeSubshift [Add G] (U : Finset G) (W : Set (U → A)) : Set (G → A) :=
  {x | ∀ v, (fun u : U => x (v + u)) ∈ W}

-- A subshift of finite type is closed in the product of discrete topologies.
theorem isClosed_finiteTypeSubshift [Add G] [TopologicalSpace A] [DiscreteTopology A]
    (U : Finset G) (W : Set (U → A)) : IsClosed (finiteTypeSubshift U W) := by
  have h : finiteTypeSubshift U W = ⋂ v : G, (fun x : G → A => fun u : U => x (v + u)) ⁻¹' W := by
    ext x
    simp [finiteTypeSubshift]
  rw [h]
  exact isClosed_iInter fun v =>
    (isClosed_discrete W).preimage (continuous_pi fun u => continuous_apply _)

-- Every translation maps a subshift of finite type into itself.
theorem mapsTo_shift_finiteTypeSubshift [AddMonoid G] (U : Finset G) (W : Set (U → A)) (w : G) :
    MapsTo (shift w) (finiteTypeSubshift U W) (finiteTypeSubshift U W) := by
  intro x hx v
  simpa only [shift_apply, add_assoc] using hx (w + v)

/-! ### Boxes of `ℤ^D` and their translates -/

open MathlibExt.Dynamics.OrnsteinWeissWanted.Dynamics (boxShape)

private theorem card_box (D m : ℕ) : (boxShape D m).card = m ^ D := by
  simp [boxShape, Fintype.card_piFinset]

private theorem image_add_box (D m : ℕ) (v : Fin D → ℤ) :
    (boxShape D m).image (· + v) = Fintype.piFinset fun j => Finset.Ico (v j) (m + v j) := by
  ext x
  simp only [boxShape, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Ico]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    have := hy j
    simp only [Pi.add_apply]
    omega
  · intro hx
    refine ⟨x - v, fun j => ?_, by simp⟩
    have := hx j
    simp only [Pi.sub_apply]
    omega

private theorem card_inter_box (D m : ℕ) (v : Fin D → ℤ) :
    ((boxShape D m).image (· + v) ∩ boxShape D m).card =
      ∏ j, (Finset.Ico (v j) (m + v j) ∩ Finset.Ico (0 : ℤ) m).card := by
  rw [image_add_box, boxShape, ← Fintype.piFinset_inter, Fintype.card_piFinset]

private theorem card_Ico_inter (m : ℕ) (a : ℤ) (ha : |a| ≤ m) :
    (Finset.Ico a (m + a) ∩ Finset.Ico (0 : ℤ) m).card = m - a.natAbs := by
  rw [Finset.Ico_inter_Ico, Int.card_Ico]
  rw [abs_le] at ha
  omega

/-- The number of points of a box and of its translate that the other one misses. -/
private theorem card_sdiff_add_card_sdiff (D m : ℕ) (v : Fin D → ℤ) :
    (((boxShape D m).image (· + v) \ boxShape D m).card +
        (boxShape D m \ (boxShape D m).image (· + v)).card : ℝ) =
      2 * ((m : ℝ) ^ D -
        ∏ j, ((Finset.Ico (v j) (m + v j) ∩ Finset.Ico (0 : ℤ) m).card : ℝ)) := by
  have h₁ := Finset.card_sdiff_add_card_inter ((boxShape D m).image (· + v)) (boxShape D m)
  have h₂ := Finset.card_sdiff_add_card_inter (boxShape D m) ((boxShape D m).image (· + v))
  rw [Finset.inter_comm, card_inter_box, card_box] at h₂
  rw [card_inter_box, Finset.card_image_of_injective _ (add_left_injective v), card_box] at h₁
  have h₁' : (((boxShape D m).image (· + v) \ boxShape D m).card : ℝ) +
      ∏ j, ((Finset.Ico (v j) (m + v j) ∩ Finset.Ico (0 : ℤ) m).card : ℝ) = (m : ℝ) ^ D := by
    exact_mod_cast h₁
  have h₂' : ((boxShape D m \ (boxShape D m).image (· + v)).card : ℝ) +
      ∏ j, ((Finset.Ico (v j) (m + v j) ∩ Finset.Ico (0 : ℤ) m).card : ℝ) = (m : ℝ) ^ D := by
    exact_mod_cast h₂
  linarith

/-- The boxes `{0, …, n}^D` are asymptotically invariant under every translation: the share of
the points of the box and of its translate that the other one misses tends to zero. -/
private theorem tendsto_card_sdiff_box (D : ℕ) (v : Fin D → ℤ) :
    Tendsto (fun n : ℕ => (((boxShape D (n + 1)).image (· + v) \ boxShape D (n + 1)).card +
      (boxShape D (n + 1) \ (boxShape D (n + 1)).image (· + v)).card : ℝ) / ((n + 1 : ℕ) : ℝ) ^ D)
      atTop (𝓝 0) := by
  have hprod : Tendsto (fun n : ℕ => ∏ j, (((Finset.Ico (v j) ((n + 1 : ℕ) + v j) ∩
      Finset.Ico (0 : ℤ) (n + 1 : ℕ)).card : ℝ) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 (∏ _j : Fin D, 1)) := by
    refine tendsto_finsetProd _ fun j _ => ?_
    have h₁ : Tendsto (fun n : ℕ => 1 - ((v j).natAbs : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop
        (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    rw [sub_zero] at h₁
    refine h₁.congr' ?_
    filter_upwards [eventually_ge_atTop (v j).natAbs] with n hn
    have hv : |v j| ≤ ((n + 1 : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (by omega : (v j).natAbs ≤ n + 1)
    rw [card_Ico_inter _ _ hv, Nat.cast_sub (by omega : (v j).natAbs ≤ n + 1), sub_div,
      div_self (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
  simp only [Finset.prod_const_one] at hprod
  have key : Tendsto (fun n : ℕ => 2 * (1 - ∏ j, (((Finset.Ico (v j) ((n + 1 : ℕ) + v j) ∩
      Finset.Ico (0 : ℤ) (n + 1 : ℕ)).card : ℝ) / ((n + 1 : ℕ) : ℝ)))) atTop
      (𝓝 (2 * (1 - 1))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hprod)
  rw [sub_self, mul_zero] at key
  refine key.congr fun n => ?_
  rw [card_sdiff_add_card_sdiff, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ D := by positivity
  field_simp

/-! ### Averages of point masses over boxes -/

variable {D : ℕ}

/-- The average of the point masses at the translates `shift w x` of a configuration `x`, for `w`
in the box `{0, …, n}^D`. -/
private noncomputable def boxAverage [MeasurableSpace A] (x : (Fin D → ℤ) → A) (n : ℕ) :
    Measure ((Fin D → ℤ) → A) :=
  ((boxShape D (n + 1)).card : ℝ≥0∞)⁻¹ • ∑ w ∈ boxShape D (n + 1), Measure.dirac (shift w x)

private theorem card_box_ne_zero (n : ℕ) : ((boxShape D (n + 1)).card : ℝ≥0∞) ≠ 0 := by
  rw [card_box]
  exact_mod_cast (pow_pos (Nat.succ_pos n) D).ne'

/-- A box average gives mass one to every set that contains all the translates. -/
private theorem boxAverage_apply_eq_one [MeasurableSpace A] {x : (Fin D → ℤ) → A}
    {s : Set ((Fin D → ℤ) → A)} (h : ∀ w, shift w x ∈ s) (n : ℕ) :
    boxAverage x n s = 1 := by
  simp only [boxAverage, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Measure.dirac_apply_of_mem (h _), Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (card_box_ne_zero n) (ENNReal.natCast_ne_top _)

private instance isProbabilityMeasure_boxAverage [MeasurableSpace A] (x : (Fin D → ℤ) → A)
    (n : ℕ) : IsProbabilityMeasure (boxAverage x n) :=
  ⟨boxAverage_apply_eq_one (fun _ => mem_univ _) n⟩

variable [Finite A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]

/-- The integral of a bounded continuous function against a box average. -/
private theorem integral_boxAverage (x : (Fin D → ℤ) → A) (n : ℕ)
    (g : ((Fin D → ℤ) → A) →ᵇ ℝ) :
    ∫ y, g y ∂(boxAverage x n) =
      ((boxShape D (n + 1)).card : ℝ)⁻¹ * ∑ w ∈ boxShape D (n + 1), g (shift w x) := by
  rw [boxAverage, integral_smul_measure, integral_finsetSum_measure (fun w _ => ?_),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  · congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    exact integral_dirac' _ _ g.continuous.stronglyMeasurable
  · exact g.integrable _

/-- Translating by `v` changes the integral of a bounded continuous function against the box
averages by an amount that tends to zero. -/
private theorem tendsto_integral_comp_shift_sub (x : (Fin D → ℤ) → A)
    (g : ((Fin D → ℤ) → A) →ᵇ ℝ) (v : Fin D → ℤ) :
    Tendsto (fun n => ∫ y, (g ∘ shift v) y ∂(boxAverage x n) - ∫ y, g y ∂(boxAverage x n))
      atTop (𝓝 0) := by
  classical
  have hdiff (n : ℕ) : ∫ y, (g ∘ shift v) y ∂(boxAverage x n) - ∫ y, g y ∂(boxAverage x n) =
      ((boxShape D (n + 1)).card : ℝ)⁻¹ *
        (∑ u ∈ (boxShape D (n + 1)).image (· + v) \ boxShape D (n + 1), g (shift u x) -
          ∑ u ∈ boxShape D (n + 1) \ (boxShape D (n + 1)).image (· + v), g (shift u x)) := by
    have hcomp : ∫ y, (g ∘ shift v) y ∂(boxAverage x n) =
        ∫ y, (g.compContinuous ⟨shift v, continuous_shift v⟩) y ∂(boxAverage x n) := rfl
    rw [hcomp, integral_boxAverage, integral_boxAverage, ← mul_sub, Finset.sum_sdiff_sub_sum_sdiff]
    congr 2
    rw [Finset.sum_image fun a _ b _ hab => add_right_cancel hab]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, shift_add]
  have hbound (n : ℕ) :
      |∫ y, (g ∘ shift v) y ∂(boxAverage x n) - ∫ y, g y ∂(boxAverage x n)| ≤
        ‖g‖ * ((((boxShape D (n + 1)).image (· + v) \ boxShape D (n + 1)).card +
          (boxShape D (n + 1) \ (boxShape D (n + 1)).image (· + v)).card : ℝ) /
            ((n + 1 : ℕ) : ℝ) ^ D) := by
    rw [hdiff, abs_mul, abs_inv, Nat.abs_cast, card_box, Nat.cast_pow]
    have hsum (t : Finset (Fin D → ℤ)) : |∑ u ∈ t, g (shift u x)| ≤ t.card * ‖g‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa using Finset.sum_le_sum fun u _ => (g.norm_coe_le_norm (shift u x))
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ D := by positivity
    calc (((n + 1 : ℕ) : ℝ) ^ D)⁻¹ *
          |∑ u ∈ (boxShape D (n + 1)).image (· + v) \ boxShape D (n + 1), g (shift u x) -
            ∑ u ∈ boxShape D (n + 1) \ (boxShape D (n + 1)).image (· + v), g (shift u x)|
        ≤ (((n + 1 : ℕ) : ℝ) ^ D)⁻¹ *
          ((((boxShape D (n + 1)).image (· + v) \ boxShape D (n + 1)).card : ℝ) * ‖g‖ +
            ((boxShape D (n + 1) \ (boxShape D (n + 1)).image (· + v)).card : ℝ) * ‖g‖) := by
          gcongr
          exact (abs_sub _ _).trans (add_le_add (hsum _) (hsum _))
      _ = _ := by field_simp
  have hlim := (tendsto_card_sdiff_box D v).const_mul ‖g‖
  rw [mul_zero] at hlim
  exact squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using hbound n) hlim

/-- **Invariant measures on nonempty subshifts of finite type.** Let $D \in \mathbb{N}$,
let $A$ be a finite alphabet with the discrete topology and the σ-algebra of all its subsets, let
$U \subseteq \mathbb{Z}^D$ be a finite set and let $W$ be a set of patterns $U \to A$. Let
$\langle W \rangle \subseteq A^{\mathbb{Z}^D}$ be the subshift of finite type of the
configurations $x$ such that, for every $v \in \mathbb{Z}^D$, the pattern $u \mapsto x(v + u)$ on
$U$ lies in $W$. Give $A^{\mathbb{Z}^D}$ the product σ-algebra. If $\langle W \rangle$ is
nonempty, then there is a probability measure $\mu$ on $A^{\mathbb{Z}^D}$ with
$\mu(\langle W \rangle) = 1$ that is invariant under every translation: for every
$v \in \mathbb{Z}^D$, the map sending a configuration $x$ to the configuration $u \mapsto x(v + u)$
is measurable and preserves $\mu$.

Source: [M. Pivato, *Building a stationary stochastic process from a finite-dimensional marginal*
(§2.1, proof of Theorem 1, p. 8)][pivato2001stationary], which deduces this for $D > 0$ from the
Krylov–Bogolyubov theorem, in the form that the support of $\mu$ lies in $\langle W \rangle$;
derived here for every $D \in \mathbb{N}$. -/
theorem exists_measurePreserving_shift_probabilityMeasure (U : Finset (Fin D → ℤ))
    (W : Set (U → A)) (h : (finiteTypeSubshift U W).Nonempty) :
    ∃ μ : Measure ((Fin D → ℤ) → A), IsProbabilityMeasure μ ∧
      (∀ v : Fin D → ℤ, MeasurePreserving (shift v) μ μ) ∧ μ (finiteTypeSubshift U W) = 1 := by
  obtain ⟨x, hx⟩ := h
  have hS := isClosed_finiteTypeSubshift (G := Fin D → ℤ) U W
  have hmem (n : ℕ) : boxAverage x n (finiteTypeSubshift U W) = 1 :=
    boxAverage_apply_eq_one (fun w => mapsTo_shift_finiteTypeSubshift U W w hx) n
  obtain ⟨μ, hμS, hμ⟩ :=
    (MathlibExt.Dynamics.Ergodic.isCompact_setOf_measure_eq_one hS.isCompact).exists_mapClusterPt
      (u := fun n => ⟨boxAverage x n, inferInstance⟩) (f := atTop)
      (tendsto_principal.2 (Filter.Eventually.of_forall hmem))
  refine ⟨μ, inferInstance, fun v => ⟨(continuous_shift v).measurable, ?_⟩, hμS⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map (continuous_shift v).aemeasurable g.continuous.aestronglyMeasurable]
  exact ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt (continuous_shift v) hμ
    (tendsto_integral_comp_shift_sub x g v)

end MathlibExt.Dynamics.SymbolicDynamics
