/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Linear maps with two prescribed compositions

Recover a map $X:V\to W$ from $XA$ and $CX$. Compatibility requires more than the commuting
square: some input data may not descend through $A$, and some output data may not lift through
$C$. Once a solution is known, its undetermined part is exactly a map from the cokernel of $A$
to the kernel of $C$.
-/

public section

open LinearMap Submodule Module

namespace TwoSidedLinearData

variable {R U V W Z : Type*} [Ring R] [AddCommGroup U] [AddCommGroup V]
  [AddCommGroup W] [AddCommGroup Z] [Module R U] [Module R V] [Module R W] [Module R Z]

/-- **Compatibility of two prescribed compositions.**
Let $A:U\to V$, $B:U\to W$, $C:W\to Z$ and $D:V\to Z$ be maps of modules over a ring.
Suppose $V/\operatorname{range} A$ is projective, as is automatic for vector spaces over a
field. There is a linear map $X:V\to W$ with $XA=B$ and $CX=D$ exactly when
$\ker A\subseteq\ker B$, $\operatorname{range}D\subseteq\operatorname{range}C$ and $CB=DA$.

Source: proved here. -/
theorem solvable_iff (A : U →ₗ[R] V) (B : U →ₗ[R] W) (C : W →ₗ[R] Z) (D : V →ₗ[R] Z)
    [Projective R (V ⧸ range A)] :
    (∃ X : V →ₗ[R] W, X ∘ₗ A = B ∧ C ∘ₗ X = D) ↔
      ker A ≤ ker B ∧ range D ≤ range C ∧ C ∘ₗ B = D ∘ₗ A := by
  constructor
  · rintro ⟨X, rfl, rfl⟩; exact ⟨ker_le_ker_comp A X, range_comp_le_range X C, rfl⟩
  · rintro ⟨hk, hr, hcomm⟩
    let q := A.range.mkQ
    obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective A.range.range_mkQ
    have hqs (v : V ⧸ range A) : q (s v) = v := LinearMap.congr_fun hs v
    let p := (LinearMap.id : V →ₗ[R] V) - s ∘ₗ q
    have hp (v : V) : p v ∈ range A := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change q (v - s (q v)) = 0; rw [map_sub, hqs, sub_self]
    let P := p.codRestrict A.range hp
    have hk' : ker A.rangeRestrict ≤ ker B := by simpa only [ker_rangeRestrict] using hk
    let b := A.rangeRestrict.liftOfSurjective A.surjective_rangeRestrict ⟨B, hk'⟩
    have hb (u : U) : b (A.rangeRestrict u) = B u := equivOfSurjective_apply _ hk'
    have hc (v : range A) : C (b v) = D v := by
      obtain ⟨u, rfl⟩ := A.surjective_rangeRestrict v
      rw [hb]; exact LinearMap.congr_fun hcomm u
    let d := (D ∘ₗ s).codRestrict (range C) (fun v => hr (mem_range_self D (s v)))
    obtain ⟨g, hg⟩ := projective_lifting_property C.rangeRestrict d C.surjective_rangeRestrict
    have hcg (v : V ⧸ range A) : C (g v) = D (s v) :=
      congrArg Subtype.val (LinearMap.congr_fun hg v)
    refine ⟨b ∘ₗ P + g ∘ₗ q, LinearMap.ext fun u => ?_, LinearMap.ext fun v => ?_⟩
    · have hq : q (A u) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (mem_range_self A u)
      have hP : P (A u) = A.rangeRestrict u := by
        apply Subtype.ext; change A u - s (q (A u)) = A u; simp [hq]
      change b (P (A u)) + g (q (A u)) = B u; rw [hP, hb, hq, map_zero, add_zero]
    · change C (b (P v) + g (q v)) = D v
      rw [map_add, hc, hcg]; change D (v - s (q v)) + D (s (q v)) = D v
      rw [map_sub, sub_add_cancel]

private theorem factor_zero (A : U →ₗ[R] V) (C : W →ₗ[R] Z) (P : V →ₗ[R] W)
    (ha : P ∘ₗ A = 0) (hc : C ∘ₗ P = 0) :
    ∃! L : (V ⧸ range A) →ₗ[R] ker C, ∀ v, P v = (L (A.range.mkQ v) : W) := by
  let p := P.codRestrict (ker C) (fun v => range_le_ker_iff.mpr hc (mem_range_self P v))
  have hp : range A ≤ ker p := by
    rw [show ker p = ker P from ker_codRestrict ..]; exact range_le_ker_iff.mpr ha
  refine ⟨A.range.liftQ p hp, fun _ => rfl, ?_⟩
  intro L h; apply LinearMap.ext; intro x
  obtain ⟨v, rfl⟩ := A.range.mkQ_surjective x; exact Subtype.ext (h v).symm

/-- **All completions differ by a unique map from the cokernel to the kernel.**
Let $A:U\to V$, $C:W\to Z$ and $X_0,X:V\to W$ be linear maps of modules over a ring.
Then $XA=X_0A$ and $CX=CX_0$ exactly when there is a unique linear map
$L:V/\operatorname{range}A\to\ker C$ with $Xv-X_0v=L(v+\operatorname{range}A)$ for every $v$,
viewing the right side in $W$. No splitting assumption is required.

Source: proved here. -/
theorem fiber_iff (A : U →ₗ[R] V) (C : W →ₗ[R] Z) (X₀ X : V →ₗ[R] W) :
    (X ∘ₗ A = X₀ ∘ₗ A ∧ C ∘ₗ X = C ∘ₗ X₀) ↔
    ∃! L : (V ⧸ range A) →ₗ[R] ker C, ∀ v, X v - X₀ v = (L (A.range.mkQ v) : W) := by
  constructor
  · rintro ⟨hA, hC⟩; exact factor_zero A C (X - X₀) (by rw [sub_comp, hA, sub_self])
      (by rw [comp_sub, hC, sub_self])
  · rintro ⟨L, hL, _⟩
    refine ⟨LinearMap.ext fun u => sub_eq_zero.mp ?_, LinearMap.ext fun v => sub_eq_zero.mp ?_⟩
    · have hq : A.range.mkQ (A u) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (mem_range_self A u)
      change X (A u) - X₀ (A u) = 0
      simpa only [hq, map_zero, coe_zero] using hL (A u)
    · have h := (L (A.range.mkQ v)).property
      change C (L (A.range.mkQ v) : W) = 0 at h
      rwa [← hL, map_sub] at h

/-- **Dimension of the undetermined part of two-sided linear data.**
Let $A:U\to V$ and $C:W\to Z$ be linear maps over a field, with $V$ and $W$ finite dimensional.
The kernel of the observation map $X\mapsto(XA,CX)$ has dimension
$(\dim V-\operatorname{rank} A)(\dim W-\operatorname{rank} C)$.

Source: proved here. -/
theorem invisible_dimension {K : Type*} [Field K] [Module K U] [Module K V] [Module K W]
    [Module K Z] [FiniteDimensional K V] [FiniteDimensional K W] (A : U →ₗ[K] V) (C : W →ₗ[K] Z) :
    finrank K (ker ((lcomp K W A).prod (llcomp K V W Z C))) =
      (finrank K V - finrank K (range A)) * (finrank K W - finrank K (range C)) := by
  let J : ((V ⧸ range A) →ₗ[K] ker C) →ₗ[K] (V →ₗ[K] W) :=
    (llcomp K V (ker C) W C.ker.subtype) ∘ₗ lcomp K (ker C) A.range.mkQ
  have hinj : Function.Injective J := by
    intro L M he; apply LinearMap.ext; intro q
    obtain ⟨v, rfl⟩ := A.range.mkQ_surjective q
    exact Subtype.ext (LinearMap.congr_fun he v)
  have hr : range J = ker ((lcomp K W A).prod (llcomp K V W Z C)) := by
    ext X; constructor
    · rintro ⟨L, rfl⟩
      apply Prod.ext <;> apply LinearMap.ext
      · intro u; change (L (A.range.mkQ (A u)) : W) = 0
        simp [(Submodule.Quotient.mk_eq_zero _).mpr (mem_range_self A u)]
      · exact fun v => (L (A.range.mkQ v)).property
    · intro h
      obtain ⟨L, hL, _⟩ := factor_zero A C X (congrArg Prod.fst h) (congrArg Prod.snd h)
      exact ⟨L, LinearMap.ext fun v => (hL v).symm⟩
  rw [← hr, LinearMap.finrank_range_of_inj hinj, Module.finrank_linearMap]
  have hq := A.range.finrank_quotient_add_finrank
  have hc := C.finrank_range_add_finrank_ker
  congr 1 <;> omega

end TwoSidedLinearData
