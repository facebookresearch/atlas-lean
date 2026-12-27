/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic

/-!
# Finite images of actual exact fibers are kernel-image translates

For a morphism $\varphi:S\to T$ of short complexes of $R$-modules, assume $S$
is exact. Fix a middle representative $m$. The finite image of the original
fiber of $S.g$ through $m$ is precisely the translate, by $\varphi_2(m)$, of
$T.f$ applied to the actual image of $\varphi_1$. This follows from the native
exactness identity $\ker(S.g)=\operatorname{im}(S.f)$ and the original commuting
square for $f$.

Two such finite fiber images coincide when they share an actual center and
have equal actual kernel-map images. Applied to a composable pair of exact
short-complex maps, stabilization of the kernel images therefore forces
stabilization of the finite images of compatible target fibers. No inverse-limit
lift or expected comparison is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace CategoryTheory.ShortComplex

variable {R : Type*} [Ring R] (S T U : ShortComplex (ModuleCat R))

/-- **An original finite fiber image is an actual kernel translate.** Let $R$ be
a ring, $S$ an exact short complex, $T$ a short complex, $\varphi:S\to T$ their
actual morphism, and $m\in S.X_2$. Then
$\varphi_2(\{z\mid S.g(z)=S.g(m)\})=
 \{\varphi_2(m)+T.f(\varphi_1(k))\mid k\in S.X_1\}$.

Source: derived here. -/
lemma finiteFiberImage_eq_kernelTranslate (hS : S.Exact) (φ : S ⟶ T) (m : S.X₂) :
    Set.image φ.τ₂ {z : S.X₂ | S.g z = S.g m} =
      {y : T.X₂ | ∃ k : S.X₁, y = φ.τ₂ m + T.f (φ.τ₁ k)} := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzero : S.g (z - m) = 0 := by rw [map_sub, hz, sub_self]
    obtain ⟨k, hk⟩ := (moduleCat_exact_iff S).1 hS (z - m) hzero
    have hc := congrArg (fun f : S.X₁ ⟶ T.X₂ => f.hom k) φ.comm₁₂.symm
    change φ.τ₂ (S.f k) = T.f (φ.τ₁ k) at hc
    have hz' : z = m + S.f k := by rw [hk]; abel
    refine ⟨k, ?_⟩
    rw [hz', map_add, hc]
  · rintro ⟨k, rfl⟩
    have hc := congrArg (fun f : S.X₁ ⟶ T.X₂ => f.hom k) φ.comm₁₂.symm
    change φ.τ₂ (S.f k) = T.f (φ.τ₁ k) at hc
    have hzero : S.g (S.f k) = 0 := by
      have h := congrArg (fun f : S.X₁ ⟶ S.X₃ => f.hom k) S.zero
      exact h
    refine ⟨m + S.f k, ?_, ?_⟩
    · change S.g.hom (m + S.f.hom k) = S.g.hom m
      have hzero' : S.g.hom (S.f.hom k) = 0 := hzero
      rw [map_add, hzero', add_zero]
    · rw [map_add, hc]

/-- **Equal actual kernel images and a common center identify finite fibers.**
Let $S,U$ be exact module short complexes and $\varphi:S\to T$, $\psi:U\to T$
actual morphisms. If $\varphi_2(m)=\psi_2(n)$ and
$\operatorname{im}(\varphi_1)=\operatorname{im}(\psi_1)$, then the two original
finite images of the fibers through $m$ and $n$ coincide.

Source: derived here. -/
lemma finiteFiberImage_eq_of_kernelImage_eq (hS : S.Exact) (hU : U.Exact)
    (φ : S ⟶ T) (ψ : U ⟶ T) (m : S.X₂) (n : U.X₂)
    (hcenter : φ.τ₂ m = ψ.τ₂ n)
    (hkernel : LinearMap.range φ.τ₁.hom = LinearMap.range ψ.τ₁.hom) :
    Set.image φ.τ₂ {z : S.X₂ | S.g z = S.g m} =
      Set.image ψ.τ₂ {z : U.X₂ | U.g z = U.g n} := by
  rw [finiteFiberImage_eq_kernelTranslate S T hS φ m,
    finiteFiberImage_eq_kernelTranslate U T hU ψ n]
  apply Set.ext
  intro y
  constructor
  · rintro ⟨k, hk⟩
    have hv : φ.τ₁ k ∈ LinearMap.range ψ.τ₁.hom := by
      rw [← hkernel]
      exact ⟨k, rfl⟩
    obtain ⟨l, hl⟩ := hv
    refine ⟨l, ?_⟩
    rw [hl, ← hcenter]
    exact hk
  · rintro ⟨l, hl⟩
    have hv : ψ.τ₁ l ∈ LinearMap.range φ.τ₁.hom := by
      rw [hkernel]
      exact ⟨l, rfl⟩
    obtain ⟨k, hk⟩ := hv
    refine ⟨k, ?_⟩
    rw [hk, hcenter]
    exact hl

/-- **Stabilizing actual kernel images stabilizes compatible finite fiber images.**
For exact module short complexes $S,U$, composable actual maps
$\alpha:S\to U$, $\beta:U\to T$, and $m\in S.X_2$, assume
$\operatorname{im}((\beta\circ\alpha)_1)=\operatorname{im}(\beta_1)$. Then
$(\beta\circ\alpha)_2(\{z\mid S.g(z)=S.g(m)\})=
 \beta_2(\{z\mid U.g(z)=\alpha_3(S.g(m))\})$.
The common middle center is $\beta_2(\alpha_2(m))$ by actual composition.

Source: derived here. -/
lemma finiteFiberImage_comp_eq_of_stable_kernelImage (hS : S.Exact) (hU : U.Exact)
    (α : S ⟶ U) (β : U ⟶ T) (m : S.X₂)
    (hkernel : LinearMap.range (α ≫ β).τ₁.hom = LinearMap.range β.τ₁.hom) :
    Set.image (α ≫ β).τ₂ {z : S.X₂ | S.g z = S.g m} =
      Set.image β.τ₂ {z : U.X₂ | U.g z = α.τ₃ (S.g m)} := by
  have hc := congrArg (fun f : S.X₂ ⟶ U.X₃ => f.hom m) α.comm₂₃.symm
  change α.τ₃ (S.g m) = U.g (α.τ₂ m) at hc
  calc
    _ = Set.image β.τ₂ {z : U.X₂ | U.g z = U.g (α.τ₂ m)} :=
      finiteFiberImage_eq_of_kernelImage_eq S T U hS hU (α ≫ β) β m (α.τ₂ m) rfl hkernel
    _ = _ := by rw [← hc]

end CategoryTheory.ShortComplex
