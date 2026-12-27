/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic

/-!
# The degree-two coboundary for inner conjugation

## References

* J. S. Milne, *Class Field Theory*, II, Example 1.27(d).
-/

universe u
namespace groupCohomology
open CategoryTheory Representation

/-- **Inner conjugation changes a two-cocycle by an explicit coboundary.**
Let $g$ be an element of a group $G$ acting on a module $A$, and let $c$ be a two-cocycle. Then
$d(x,y)=g^{-1}\cdot c(gxg^{-1},gyg^{-1})$ is a two-cocycle, and $d-c$ is the coboundary of the
one-cochain $b(x)=g^{-1}\cdot\bigl(c(gxg^{-1},g)-c(g,x)\bigr)$, so $d$ and $c$ have the same
cohomology class. No centrality is required.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter II, Example 1.27(d), p. 69. The triviality on cohomology is stated there;
the cochain $b$ is derived here. -/
public theorem inner_conjugation_two_cocycle_explicit_coboundary {k G : Type u}
    [CommRing k] [Group G] (A : Rep k G) (g : G) (c : cocycles₂ A) :
    let s := MulAut.conj g
    let b := fun x => A.ρ g⁻¹ (c (s x,g)-c (g,x))
    ∃ d : cocycles₂ A, (∀ x y, d (x,y)=A.ρ g⁻¹ (c (s x,s y))) ∧
      (∀ x y, d (x,y)-c (x,y)=A.ρ x (b y)-b (x*y)+b x) ∧ H2π A d=H2π A c := by
  intro s b
  have C := (mem_cocycles₂_def c).mp c.2
  have mulg (x : G) : s x*g=g*x := by simp [s,MulAut.conj_apply,mul_assoc]
  have lin (x : G) (a : A) : A.ρ g (A.ρ x a)=A.ρ (s x) (A.ρ g a) := by
    rw [←mul_apply_eq_comp,←map_mul,←mul_apply_eq_comp,←map_mul,mulg]
  have gb (x : G) : A.ρ g (b x)=c (s x,g)-c (g,x) := by simp [b,Representation.self_inv_apply]
  have w (x y) : A.ρ g⁻¹ (c (s x,s y))-c (x,y)=A.ρ x (b y)-b (x*y)+b x := by
    have inj : Function.Injective (A.ρ g) := fun x y h => by
      simpa only [Representation.inv_self_apply] using congrArg (A.ρ g⁻¹) h
    apply inj
    rw [map_sub,Representation.self_inv_apply,map_add,map_sub,lin,gb,gb,gb,map_sub]
    have h₁ := C g x y; have h₂ := C (s x) g y; have h₃ := C (s x) (s y) g
    rw [mulg] at h₂; rw [mulg] at h₃; rw [map_mul]
    linear_combination (norm := abel) -h₁+h₂-h₃
  let B : cocycles₂ A := ⟨_, d₁₂_apply_mem_cocycles₂ b⟩
  refine ⟨c+B,?_,?_,?_⟩
  · intro x y; change c (x,y)+(A.ρ x (b y)-b (x*y)+b x)=_; rw [←w]; abel
  · intro x y; change c (x,y)+(A.ρ x (b y)-b (x*y)+b x)-c (x,y)=_; abel
  · apply (H2π_eq_iff _ _).mpr; refine ⟨b,?_⟩; ext ⟨x,y⟩
    change (A.ρ x (b y)-b (x*y)+b x)=c (x,y)+(A.ρ x (b y)-b (x*y)+b x)-c (x,y); abel

end groupCohomology
