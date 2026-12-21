/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.RepresentationTheory.Continuous.DiscreteGModules
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

@[expose] public noncomputable section

open CategoryTheory
open scoped DiscreteGModules

universe u v

namespace WantedExt.RepresentationTheory.ProfiniteGroupCohomology

/-- The given discrete continuous module as a topological integer representation. -/
def coefficient (G : ProfiniteGrp.{u})
    (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G) : TopRep.{max u v} ℤ G :=
  let M := (Rep.ActionToRep ℤ G).obj A.obj.obj
  letI : TopologicalSpace M := ⊥
  haveI : DiscreteTopology M := ⟨rfl⟩
  haveI : IsTopologicalAddGroup M := isTopologicalAddGroup_of_discreteTopology
  letI : SMul ℤ M := M.hV2.toSMul
  letI : ContinuousSMul ℤ M := ⟨continuous_of_discreteTopology⟩
  TopRep.of <| ContRepresentation.ofMonoidHom
    { toFun g := ⟨M.ρ g, continuous_of_discreteTopology⟩
      map_one' := by ext x; simp
      map_mul' g h := by ext x; simp }

instance (G : ProfiniteGrp.{u})
    (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G) :
    DiscreteTopology (coefficient G A) := ⟨rfl⟩

instance (G : ProfiniteGrp.{u})
    (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G) :
    Module ℤ (coefficient G A) := (coefficient G A).hV2

/-- Evaluate an iterated continuous function on an ordered tuple. -/
def evaluate (G : ProfiniteGrp.{u}) (V : TopRep.{max u v} ℤ G) :
    (n : ℕ) → TopRep.resolutionX V n → (Fin n → G) → V
  | 0, x, _ => x
  | n + 1, x, t => evaluate G V n (x (t 0)) (fun i => t i.succ)

/-- The tuple of successive prefix products, beginning with the empty product `1`. -/
def prefixProducts (G : ProfiniteGrp.{u}) (n : ℕ) (t : Fin n → G)
    (i : Fin (n + 1)) : G :=
  ((List.ofFn t).take i.val).prod

/-- The finite-tuple homogeneous cochain model, with comparisons preserving its maps. For a
profinite group `G` and a discrete continuous integer `G`-module `A`, its cochains of degree `n`
are the continuous functions `x : Gⁿ⁺¹ → A` that are equivariant,
`x (g t₀, …, g tₙ) = g • x (t₀, …, tₙ)`, that is, the invariants of the action
`(g • x) (t₀, …, tₙ) = g • x (g⁻¹ t₀, …, g⁻¹ tₙ)`. Its differential is the alternating sum of the
coordinate deletions, `(d x) (t₀, …, tₙ₊₁) = ∑ᵢ (-1)ⁱ x (t₀, …, tᵢ₋₁, tᵢ₊₁, …, tₙ₊₁)`, and squares
to zero; its cohomology is the cocycles modulo the coboundaries, with zero coboundaries in degree
zero. Currying identifies the continuous functions on `Gⁿ⁺¹` with Mathlib's iterated continuous
functions, compatibly with the action, and so identifies this complex, its cocycles and its
cohomology with Mathlib's homogeneous cochains, their cocycles and `continuousCohomology`; in
degree zero, Mathlib's isomorphism with the invariants of `A` takes the class of a cocycle `x` to
`x (1)`. Evaluation on the successive prefix products `(1, t₁, t₁ t₂, …, t₁ ⋯ tₙ)` identifies the
cochains of degree `n` with the continuous functions `Gⁿ → A`, the inhomogeneous cochains. -/
structure CohomologyModel (G : ProfiniteGrp.{u})
    (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G) where
  /-- The inverse-translation action on continuous homogeneous functions. -/
  action : (n : ℕ) → Representation ℤ G C(Fin (n + 1) → G, coefficient G A)
  action_apply : ∀ (n : ℕ) (g : G) (x : C(Fin (n + 1) → G, coefficient G A))
    (t : Fin (n + 1) → G),
    action n g x t = (coefficient G A).ρ g (x (fun i => g⁻¹ * t i))
  /-- Invariant homogeneous functions are precisely equivariant functions. -/
  invariant_iff : ∀ (n : ℕ) (x : C(Fin (n + 1) → G, coefficient G A)),
    x ∈ (action n).invariants ↔
      ∀ (g : G) (t : Fin (n + 1) → G),
        x (fun i => g * t i) = (coefficient G A).ρ g (x t)
  /-- The homogeneous coboundary. -/
  differential : (n : ℕ) → (action n).invariants →ₗ[ℤ] (action (n + 1)).invariants
  differential_apply : ∀ (n : ℕ) (x : (action n).invariants) (t : Fin (n + 2) → G),
    (differential n x).val t =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • x.val (fun j => t (i.succAbove j))
  square_zero : ∀ n : ℕ, (differential (n + 1)).comp (differential n) = 0
  /-- Coboundaries, including the degree-zero convention. -/
  boundaries : (n : ℕ) → Submodule ℤ (action n).invariants
  boundaries_zero : boundaries 0 = ⊥
  boundaries_succ : ∀ n : ℕ, boundaries (n + 1) = LinearMap.range (differential n)
  boundaries_le_cycles : ∀ n : ℕ, boundaries n ≤ LinearMap.ker (differential n)
  /-- Compact-open currying of all homogeneous functions. -/
  curry : (n : ℕ) → C(Fin (n + 1) → G, coefficient G A) ≃L[ℤ]
    TopRep.resolution'X (coefficient G A) n
  curry_apply : ∀ (n : ℕ) (x : C(Fin (n + 1) → G, coefficient G A))
    (t : Fin (n + 1) → G),
    evaluate.{u, v} G (coefficient.{u, v} G A) (n + 1) (curry n x) t = x t
  curry_action : ∀ (n : ℕ) (g : G) (x : C(Fin (n + 1) → G, coefficient G A)),
    curry n (action n g x) = (TopRep.resolution'X (coefficient G A) n).ρ g (curry n x)
  /-- The restriction of currying to invariant functions. -/
  cochainsComparison : (n : ℕ) → (action n).invariants ≃ₗ[ℤ]
    (TopRep.homogeneousCochains (coefficient G A)).X n
  cochainsComparison_apply : ∀ (n : ℕ) (x : (action n).invariants),
    (cochainsComparison n x).val = curry n x.val
  comparison_differential : ∀ (n : ℕ) (x : (action n).invariants),
    cochainsComparison (n + 1) (differential n x) =
      ((TopRep.homogeneousCochains (coefficient G A)).d n (n + 1)).hom
        (cochainsComparison n x)
  /-- Cocycles are the kernels of the homogeneous coboundaries. -/
  cyclesComparison : (n : ℕ) → LinearMap.ker (differential n) ≃ₗ[ℤ]
    ContinuousCohomology.cocycles (coefficient G A) n
  cyclesComparison_apply : ∀ (n : ℕ) (z : LinearMap.ker (differential n)),
    ((TopRep.homogeneousCochains (coefficient G A)).iCycles n).hom
      (cyclesComparison n z) = cochainsComparison n z.val
  /-- Cohomology is cocycles modulo coboundaries and agrees with continuous cohomology. -/
  cohomologyComparison : (n : ℕ) →
    (LinearMap.ker (differential n) ⧸
      (boundaries n).comap (LinearMap.ker (differential n)).subtype) ≃ₗ[ℤ]
        continuousCohomology n (coefficient G A)
  cohomologyComparison_apply : ∀ (n : ℕ) (z : LinearMap.ker (differential n)),
    cohomologyComparison n (Submodule.Quotient.mk z) =
      (ContinuousCohomology.π (coefficient G A) n).hom (cyclesComparison n z)
  /-- Mathlib's degree-zero isomorphism is evaluation at the identity. -/
  zeroComparison_apply : ∀ z : LinearMap.ker (differential 0),
    ((ContinuousCohomology.zeroIso (coefficient G A)).hom.hom
      (cohomologyComparison 0 (Submodule.Quotient.mk z))).val = z.val.val (fun _ => 1)
  /-- Inhomogeneous cochains obtained by evaluating on successive prefix products. -/
  inhomogeneousComparison : (n : ℕ) → (action n).invariants ≃ₗ[ℤ]
    C(Fin n → G, coefficient G A)
  inhomogeneousComparison_apply : ∀ (n : ℕ) (x : (action n).invariants) (t : Fin n → G),
    inhomogeneousComparison n x t = x.val (prefixProducts G n t)

/-- **Cohomology of a profinite group with discrete coefficients.** For a profinite group
`G` and a discrete continuous integer `G`-module `A`, construct the homogeneous continuous
cochain model: the inverse-translation action, its equivariant invariants, the alternating
omission coboundary with square zero, and cohomology as its kernel modulo the preceding image
(with zero coboundaries in degree zero). Evaluation at `1` identifies degree-zero cohomology
with `A^G`. Evaluation on successive prefix products identifies homogeneous and inhomogeneous
continuous cochains. Compactness of `G` gives compact-open currying to Mathlib's iterated
continuous functions; this comparison respects the action, differential, cocycles and quotient
maps and identifies the cohomology with `continuousCohomology` over `ℤ` on the same discrete
coefficients.

Sources: Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, second edition, electronic
version 2.3 (May 2020), Chapter I, §2, pp. 12–14, Definition (1.2.2), and Chapter II, §7,
the remark after (2.7.1), p. 137,
https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/;
Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, §§1,4,
https://www.jmilne.org/math/CourseNotes/CFT.pdf;
Sharifi, *Group and Galois Cohomology*, Definition 2.2.11,
https://www.math.ucla.edu/~sharifi/groupcoh.pdf. -/
public def_wanted profiniteGroupCohomology
    (G : ProfiniteGrp.{u}) (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G) :
    CohomologyModel G A

end WantedExt.RepresentationTheory.ProfiniteGroupCohomology
