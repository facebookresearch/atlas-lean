/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarSplitting
public import MathlibExt.Algebra.Homology.ShortComplex.ScalarAnnihilatorBezout
public import MathlibExt.Algebra.Homology.ShortComplex.ScalarProductExactLayers

/-!
# Coprime scalar-product torsion and coinvariant layers

The original scalar-product connecting map vanishes when the two integer
scalars satisfy an explicit Bezout equation: its source and target have the
corresponding coprime scalar annihilators. Both native three-term product rows
are then short exact. The computed coprime-support splitting gives the actual
torsion and coinvariant decompositions without divisibility or torsion-free
hypotheses on the original object.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (M : C) (n m a b : ℤ)

/-- Coprime original scalars kill the actual signed product connecting morphism. -/
theorem scalarProductConnecting_zero_of_coprime (hbez : a * n + b * m = 1) :
    scalarProductConnecting M n m = 0 :=
  hom_eq_zero_of_coprime_scalar_supports m n b a (scalarProductConnecting M n m)
    (scalarKernel_annihilator M m) (scalarCokernel_annihilator M n)
    (by simpa only [add_comm] using hbez)

/-- The actual three torsion objects form a short exact row for coprime scalars. -/
theorem scalarProductKernelRow_shortExact_of_coprime (hbez : a * n + b * m = 1) :
    (scalarProductKernelRow M n m).ShortExact := by
  refine { exact := scalarProductKernelRow_exact M n m, mono_f := ?_, epi_g := ?_ }
  · change Mono (scalarProductKernelFirst M n m)
    infer_instance
  · change Epi (scalarProductKernelSecond M n m)
    exact (scalarProductKernelSecond_epi_iff_connecting_zero M n m).2
      (scalarProductConnecting_zero_of_coprime M n m a b hbez)

/-- The actual three coinvariant objects form a short exact row for coprime scalars. -/
theorem scalarProductCokernelRow_shortExact_of_coprime (hbez : a * n + b * m = 1) :
    (scalarProductCokernelRow M n m).ShortExact := by
  refine { exact := scalarProductCokernelRow_exact M n m, mono_f := ?_, epi_g := ?_ }
  · change Mono (scalarProductCokernelFirst M n m)
    exact (scalarProductCokernelFirst_mono_iff_connecting_zero M n m).2
      (scalarProductConnecting_zero_of_coprime M n m a b hbez)
  · change Epi (scalarProductCokernelSecond M n m)
    infer_instance

/-- The actual product-torsion row has its computed coprime-support splitting. -/
def scalarProductKernelRow_coprimeSplitting (hbez : a * n + b * m = 1) :
    (scalarProductKernelRow M n m).Splitting :=
  coprimeScalarSplitting (scalarProductKernelRow M n m)
    (scalarProductKernelRow_shortExact_of_coprime M n m a b hbez) n m a b
    (by change n • 𝟙 (kernel (n • 𝟙 M)) = 0; exact scalarKernel_annihilator M n)
    (by change m • 𝟙 (kernel (m • 𝟙 M)) = 0; exact scalarKernel_annihilator M m) hbez

/-- The actual product-coinvariant row has its computed coprime-support splitting. -/
def scalarProductCokernelRow_coprimeSplitting (hbez : a * n + b * m = 1) :
    (scalarProductCokernelRow M n m).Splitting :=
  coprimeScalarSplitting (scalarProductCokernelRow M n m)
    (scalarProductCokernelRow_shortExact_of_coprime M n m a b hbez) n m a b
    (by change n • 𝟙 (cokernel (n • 𝟙 M)) = 0; exact scalarCokernel_annihilator M n)
    (by change m • 𝟙 (cokernel (m • 𝟙 M)) = 0; exact scalarCokernel_annihilator M m) hbez

/-- The torsion splitting keeps the original first kernel inclusion characteristic. -/
@[reassoc] theorem scalarProductKernelRow_coprimeSplitting_f_r
    (hbez : a * n + b * m = 1) :
    scalarProductKernelFirst M n m ≫
      (scalarProductKernelRow_coprimeSplitting M n m a b hbez).r = 𝟙 _ :=
  (scalarProductKernelRow_coprimeSplitting M n m a b hbez).f_r

/-- The torsion splitting keeps the original second kernel projection characteristic. -/
@[reassoc] theorem scalarProductKernelRow_coprimeSplitting_s_g
    (hbez : a * n + b * m = 1) :
    (scalarProductKernelRow_coprimeSplitting M n m a b hbez).s ≫
      scalarProductKernelSecond M n m = 𝟙 _ :=
  (scalarProductKernelRow_coprimeSplitting M n m a b hbez).s_g

/-- The coinvariant splitting keeps the original first quotient map characteristic. -/
@[reassoc] theorem scalarProductCokernelRow_coprimeSplitting_f_r
    (hbez : a * n + b * m = 1) :
    scalarProductCokernelFirst M n m ≫
      (scalarProductCokernelRow_coprimeSplitting M n m a b hbez).r = 𝟙 _ :=
  (scalarProductCokernelRow_coprimeSplitting M n m a b hbez).f_r

/-- The coinvariant splitting keeps the original second quotient map characteristic. -/
@[reassoc] theorem scalarProductCokernelRow_coprimeSplitting_s_g
    (hbez : a * n + b * m = 1) :
    (scalarProductCokernelRow_coprimeSplitting M n m a b hbez).s ≫
      scalarProductCokernelSecond M n m = 𝟙 _ :=
  (scalarProductCokernelRow_coprimeSplitting M n m a b hbez).s_g

end CategoryTheory.ShortComplex
