/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann

@[expose] public section

/-!
# Client tests for the Stone–von Neumann theorem

Smoke tests exercising the Schrödinger Weyl representation, its irreducibility, the
Stone–von Neumann unitary equivalence theorem, uniqueness up to unitary equivalence,
and axiom audits.
-/

set_option autoImplicit false

open MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann

example : schrodingerWeylRep.IsIrreducible :=
  schrodingerWeylRep_isIrreducible

example : Nonempty (WeylEquiv schrodingerWeylRep schrodingerWeylRep) := by
  have : Nontrivial WaveL2 := nontrivial_waveL2
  exact stone_von_neumann schrodingerWeylRep schrodingerWeylRep_isIrreducible

example : schrodingerWeylRep.proj0 groundGaussian = groundGaussian :=
  proj0_groundGaussian

example : ‖groundGaussian‖ = 1 :=
  norm_groundGaussian

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (ρ : WeylRep H) (hirr : ρ.IsIrreducible) :
    Nonempty (WeylEquiv schrodingerWeylRep ρ) :=
  stone_von_neumann ρ hirr

example {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
    (ρ₁ : WeylRep H₁) (ρ₂ : WeylRep H₂)
    (h₁ : ρ₁.IsIrreducible) (h₂ : ρ₂.IsIrreducible) :
    Nonempty (WeylEquiv ρ₁ ρ₂) :=
  weylRep_unique ρ₁ ρ₂ h₁ h₂

#print axioms MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann.WeylRep.proj0_W_proj0
#print axioms MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann.WeylRep.proj0_idem
#print axioms MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann.WeylRep.exists_proj0_ne_zero
#print axioms MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann.inner_groundGaussian_W
#print axioms MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann.dense_span_W_groundGaussian
#print axioms MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann.schrodingerWeylRep_isIrreducible
#print axioms MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann.stone_von_neumann
#print axioms MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann.weylRep_unique
