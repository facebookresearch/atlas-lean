/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic

/-!
# The lifted cellular chains of the circle
-/

@[expose] public noncomputable section
namespace CellularTopology.CircleMonodromy
variable {A : Type} [AddCommGroup A]

abbrev shift : (ℤ →₀ A) →+ (ℤ →₀ A) := Finsupp.liftAddHom fun i => Finsupp.singleAddHom (i + 1)
abbrev boundary : (ℤ →₀ A) →+ (ℤ →₀ A) := shift - AddMonoidHom.id _

lemma boundary_single (i : ℤ) (a : A) : boundary (Finsupp.single i a) =
    Finsupp.single (i + 1) a - Finsupp.single i a := by simp [boundary, shift]

def segment (i : ℤ) : A →+ (ℤ →₀ A) := match i with
  | .ofNat n => ∑ t ∈ Finset.range n, Finsupp.singleAddHom (M := A) (t : ℤ)
  | .negSucc n => -∑ t ∈ Finset.range (n+1), Finsupp.singleAddHom (M := A) (Int.negSucc t)

lemma segment_succ (i : ℤ) :
    segment (A := A) (i + 1) = segment (A := A) i + Finsupp.singleAddHom i := by
  cases i with
  | ofNat n => exact Finset.sum_range_succ _ _
  | negSucc n => cases n with
    | zero => simp [segment]
    | succ n => change -(∑ t ∈ Finset.range (n+1), _) = -(∑ t ∈ Finset.range (n+2), _) + _
                rw [Finset.sum_range_succ _ (n+1)]; abel

abbrev contract : (ℤ →₀ A) →+ (ℤ →₀ A) := Finsupp.liftAddHom segment

lemma boundary_segment (i : ℤ) (a : A) : boundary (segment i a) =
    Finsupp.single i a - Finsupp.single 0 a := by
  induction i using Int.induction_on with
  | zero => simp [segment]
  | succ i ih =>
    rw [segment_succ, AddMonoidHom.add_apply, map_add, ih, Finsupp.singleAddHom_apply,
      boundary_single]; abel
  | pred i ih =>
    have h := segment_succ (A := A) (-(i : ℤ)-1)
    rw [sub_add_cancel] at h
    have v := congrArg (fun f : A →+ (ℤ →₀ A) => boundary (f a)) h
    rw [ih, AddMonoidHom.add_apply, map_add, Finsupp.singleAddHom_apply, boundary_single,
      sub_add_cancel] at v
    rw [eq_sub_of_add_eq v.symm]; abel

lemma contract_boundary (x : (ℤ →₀ A)) : contract (boundary x) = x := by
  suffices contract.comp boundary = AddMonoidHom.id (ℤ →₀ A) from DFunLike.congr_fun this x
  apply Finsupp.addHom_ext; intro i a
  change contract (boundary (Finsupp.single i a)) = Finsupp.single i a
  rw [boundary_single, map_sub]; simp only [contract, Finsupp.liftAddHom_apply_single, segment_succ,
    AddMonoidHom.add_apply, Finsupp.singleAddHom_apply]; abel

lemma boundary_contract (x : (ℤ →₀ A)) :
    boundary (contract x) = x - Finsupp.single 0 (Finsupp.degree x) := by
  suffices boundary.comp contract =
      AddMonoidHom.id (ℤ →₀ A) - (Finsupp.singleAddHom 0).comp Finsupp.degree
    from DFunLike.congr_fun this x
  apply Finsupp.addHom_ext; intro i a
  simpa [contract] using boundary_segment i a

/-- **The augmented cellular chain sequence of the integer line is exact.**
The finitely supported vertex and edge chains of the lifted circle are indexed by the integers.
The edge at $i$ has boundary $[i+1]-[i]$. This boundary is injective, its image is the kernel
of the sum of the vertex coefficients, and that sum is surjective.

Source: Derived here for the cellular model of the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 1, printed p. 336, for the nontrivial integral line. The marked augmented
cellular sequence with arbitrary additive coefficients is derived here. -/
theorem line_exact : Function.Injective (boundary (A := A)) ∧
    Function.Exact boundary (Finsupp.degree : (ℤ →₀ A) →+ A) ∧
    Function.Surjective (Finsupp.degree : (ℤ →₀ A) →+ A) := by
  refine ⟨Function.LeftInverse.injective contract_boundary, ?_, fun a => ⟨Finsupp.single 0 a, by
    simp⟩⟩
  intro x; constructor
  · intro h; exact ⟨contract x, by rw [boundary_contract, h, Finsupp.single_zero, sub_zero]⟩
  · rintro ⟨y, rfl⟩
    suffices (Finsupp.degree : (ℤ →₀ A) →+ A).comp boundary = 0 from DFunLike.congr_fun this y
    apply Finsupp.addHom_ext; intro i a
    change Finsupp.degree (boundary (Finsupp.single i a)) = 0
    rw [boundary_single, map_sub]; simp

end CellularTopology.CircleMonodromy
