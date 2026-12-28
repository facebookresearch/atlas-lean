/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Outer inverses with prescribed range and kernel

An outer inverse $G$ of $A$ satisfies $GAG=G$, but need not satisfy $AGA=A$. Specifying the
range of $G$ and the information its kernel discards turns the first equation into an ordinary
isomorphism test. This applies to modules over a ring, even when a submodule has no complement.
-/

public section

open LinearMap Submodule Function

namespace PrescribedOuterInverse

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- **Recovering the value of an outer inverse from two submodule tests.**
Let $A:V\to W$ and $G:W\to V$ be linear maps of modules over a ring, with $GAG=G$.
Then $Gy=x$ exactly when $x$ belongs to the range of $G$ and $y-Ax$ belongs to its kernel.

Source: proved here. -/
theorem value_iff {A : V →ₗ[R] W} {G : W →ₗ[R] V} (h : ∀ y, G (A (G y)) = G y) (y : W) (x : V) :
    G y = x ↔ x ∈ range G ∧ y - A x ∈ ker G := by
  constructor
  · rintro rfl; exact ⟨mem_range_self _ _, by rw [mem_ker, map_sub, h, sub_self]⟩
  · rintro ⟨⟨z, rfl⟩, hz⟩; rw [mem_ker, map_sub, h, sub_eq_zero] at hz; exact hz

/-- **An outer inverse is determined by its range and kernel.**
If $G$ and $H$ are outer inverses of the same linear map of modules over a ring, then $G=H$
exactly when their ranges agree and their kernels agree.

Source: proved here. -/
theorem equal_iff {A : V →ₗ[R] W} {G H : W →ₗ[R] V} (hg : ∀ y, G (A (G y)) = G y)
    (hh : ∀ y, H (A (H y)) = H y) : G = H ↔ range G = range H ∧ ker G = ker H := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hr, hk⟩; ext y; rw [value_iff hg, hr, hk, ← value_iff hh]

/-- **Existence of an outer inverse with prescribed range and kernel.**
Let $A:V\to W$ be a linear map of modules over a ring, and let $T\subseteq V$ and
$S\subseteq W$ be submodules. There is a linear map $G:W\to V$ with $GAG=G$, range $T$
and kernel $S$ if and only if $x\mapsto Ax+S$ maps $T$ bijectively onto $W/S$.

Source: proved here. -/
theorem prescribed_iff (A : V →ₗ[R] W) (T : Submodule R V) (S : Submodule R W) :
    (∃ G : W →ₗ[R] V, (∀ y, G (A (G y)) = G y) ∧ range G = T ∧ ker G = S) ↔
      Bijective (S.mkQ ∘ₗ A.domRestrict T) := by
  let L := S.mkQ ∘ₗ A.domRestrict T
  constructor
  · rintro ⟨G, hg, hr, hk⟩
    have get (y : W) (x : T) : G y = x ↔ S.mkQ y = L x := by
      rw [value_iff hg, hr, hk, and_iff_right x.property]; exact (Submodule.Quotient.eq S).symm
    constructor
    · intro x z hx; apply Subtype.ext
      exact ((get (A x) x).mpr rfl).symm.trans ((get (A x) z).mpr hx)
    · intro q; obtain ⟨y, rfl⟩ := S.mkQ_surjective q
      let x : T := ⟨G y, hr ▸ mem_range_self G y⟩
      exact ⟨x, ((get y x).mp rfl).symm⟩
  · intro hb
    let e := LinearEquiv.ofBijective L hb
    let G := T.subtype ∘ₗ e.symm.toLinearMap ∘ₗ S.mkQ
    have left (x : T) : G (A x) = x := congrArg Subtype.val (e.symm_apply_apply x)
    have gr (y : W) : G y ∈ T := (e.symm (S.mkQ y)).property
    have out (y : W) : G (A (G y)) = G y := left ⟨_, gr y⟩
    have hr : range G = T := le_antisymm (by rintro _ ⟨y, rfl⟩; exact gr y)
      (fun x hx => ⟨A x, left ⟨x, hx⟩⟩)
    have hk : ker G = S := by
      ext y; change ((e.symm (S.mkQ y) : T) : V) = 0 ↔ y ∈ S
      rw [Submodule.coe_eq_zero, e.symm.map_eq_zero_iff]
      change y ∈ ker S.mkQ ↔ y ∈ S
      rw [S.ker_mkQ]
    exact ⟨G, out, hr, hk⟩

/-- **When an outer inverse is also an inner inverse.**
For linear maps $A:V\to W$ and $G:W\to V$ over a ring with $GAG=G$, the second equation
$AGA=A$ holds if and only if $\operatorname{range}G+\ker A=V$.

Source: proved here. -/
theorem inner_iff {A : V →ₗ[R] W} {G : W →ₗ[R] V} (h : ∀ y, G (A (G y)) = G y) :
    (∀ x, A (G (A x)) = A x) ↔ range G ⊔ ker A = ⊤ := by
  rw [← codisjoint_iff, ← Submodule.map_eq_range_iff]
  constructor
  · intro ha; apply le_antisymm
    · rintro _ ⟨x, _, rfl⟩; exact mem_range_self _ _
    · rintro _ ⟨x, rfl⟩; exact ⟨G (A x), mem_range_self _ _, ha x⟩
  · intro he x; have hx : A x ∈ (range G).map A := he ▸ mem_range_self A x
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hx
    rw [← hy, h]

/-- **Perturbations that preserve a specified outer inverse.**
Let $G$ be an outer inverse of a linear map $A:V\to W$ of modules over a ring. For another
linear map $H:V\to W$, the same $G$ is an outer inverse of $A+H$ exactly when $H$ sends the
range of $G$ into its kernel.

Source: proved here. -/
theorem perturbation_iff {A : V →ₗ[R] W} {G : W →ₗ[R] V} (h : ∀ y, G (A (G y)) = G y)
    (H : V →ₗ[R] W) : (∀ y, G ((A + H) (G y)) = G y) ↔ (range G).map H ≤ ker G := by
  simp only [LinearMap.add_apply, map_add, h, add_eq_left]
  constructor
  · rintro hh _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact hh y
  · intro hh y; exact hh ⟨G y, mem_range_self _ _, rfl⟩

end PrescribedOuterInverse
