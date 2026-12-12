/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic

/-! # Minimum dimension of a lossless linear seed sketch -/

@[expose] public section
namespace SeedSketch
open Module

/-- **An invisible direction preserves the given readout $f$ on all parallel lines.**
For every possible seed and every scalar step in that direction the output is unchanged.
The readout itself has no linearity assumption.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes computations
depending on random choices. Defined here. -/
def invisible {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V → Y) : Submodule K V where
  carrier := {v | ∀ (x : V) (c : K),f (x+c • v)=f x}
  zero_mem' := by simp
  add_mem' := by intro u v hu hv x c; rw [smul_add,←add_assoc,hv,hu]
  smul_mem' := by intro a v hv x c; simpa only [smul_smul] using hv x (c*a)

/-- **A linear measurement is lossless when some decoder recovers every seed's original output.**
Correctness is pointwise, not only in distribution. On measurements that no seed attains
the decoder is unrestricted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the setting of an
output depending on choices. Defined here. -/
def Lossless {K V W Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (f : V → Y) (L : V →ₗ[K] W) := ∃ g : W → Y,∀ x,g (L x)=f x

/-- **The invisible subspace determines the minimum lossless sketch width.**
Over any field and finite-dimensional seed space, the kernel of a lossless linear
measurement must consist entirely of invisible directions, and this is sufficient. The
minimum width is attained by a sketch and a decoder, even for constant readouts and
zero-dimensional spaces. The output set has no algebraic structure.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes computations whose
transitions are chosen by fair coin flips. Proved here. -/
theorem dimension {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : V → Y) : let P := invisible (K:=K) f
    (∀ (k : Nat) (L : V →ₗ[K] (Fin k → K)),Lossless f L ↔ L.ker≤P) ∧
    IsLeast {k | ∃ L : V →ₗ[K] (Fin k → K),Lossless f L} (finrank K V-finrank K P) := by
  classical
  intro P
  have law (k : Nat) (L : V →ₗ[K] (Fin k → K)) : Lossless f L ↔ L.ker≤P := by
    constructor
    · rintro ⟨g,dec⟩ v hv x c; have zero : L v=0 := hv
      rw [←dec,←dec x,map_add,map_smul,zero,smul_zero,add_zero]
    · intro ok; let g (z : Fin k → K) := if h : ∃ x,L x=z then f h.choose else f 0
      refine ⟨g,?_⟩; intro x; have h : ∃ a,L a=L x := ⟨x,rfl⟩
      have mem : h.choose-x ∈ L.ker := by rw [LinearMap.mem_ker,map_sub,h.choose_spec,sub_self]
      have step := ok mem x (1 : K); simpa [g,h] using step
  let d := finrank K V-finrank K P
  have dim : finrank K (V ⧸ P)=d := by have := P.finrank_quotient_add_finrank; dsimp [d]; omega
  let e := (Module.finBasis K (V ⧸ P)).equivFun
  have witness (j : Nat) (h : finrank K (V ⧸ P)=j) : ∃ L : V →ₗ[K] (Fin j → K),Lossless f L := by
    subst j; let L := e.toLinearMap.comp P.mkQ
    refine ⟨L,(law _ _).2 ?_⟩; intro v hv; rw [←P.ker_mkQ]
    change P.mkQ v=0; apply e.injective; rw [map_zero]
    exact (show e (P.mkQ v)=0 from hv)
  refine ⟨law,witness d dim,?_⟩; rintro k ⟨L,ok⟩
  have incl := Submodule.finrank_mono ((law k L).1 ok); have null := L.finrank_range_add_finrank_ker
  have cap := L.range.finrank_le; rw [Module.finrank_fin_fun] at cap; omega

end SeedSketch
