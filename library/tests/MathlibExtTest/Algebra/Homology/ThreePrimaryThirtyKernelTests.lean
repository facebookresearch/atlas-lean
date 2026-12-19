/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.FiniteCoprimeOperatorNaturality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Three original primary components of the cyclic group of order thirty

On the original $\mathbb Z$-module $V=\mathbb Z/30$, let $\rho(a)$ be
multiplication by $a$. The labels $2,3,5$ are pairwise coprime, and the finite
primary decomposition sends $1$ to the original components $15,10,6$.
They add to $1$, are all nonzero, and lie in the respective kernels.
Multiplication by $6$ kills the first two components while retaining the third.
The canonical naturality square accounts for this nonfaithful map directly.

Source: derived here.
-/

@[expose] public section

noncomputable section

open LinearMap.CoprimeOperators

namespace ThreePrimaryThirtyKernelTests

abbrev V := ZMod 30

/-- **Original integer multiplication on the cyclic group of order thirty.**
For $V=\mathbb Z/30$, the canonical integer ring homomorphism to
$\operatorname{End}_{\mathbb Z}(V)$ is the original scalar representation.

Source: derived here.
-/
def ρ : ℤ →+* Module.End ℤ V := Int.castRingHom _

/-- **The original scalar representation reads integer multiples.**
For $a\in\mathbb Z$ and $x\in\mathbb Z/30$, one has $\rho(a)x=a\cdot x$.

Source: derived here.
-/
theorem ρ_apply (a : ℤ) (x : V) : ρ a x = a • x := rfl

/-- **The three original primary labels are two, three and five.**
Index the integer labels by $\operatorname{Fin}(3)$ in the order $2,3,5$.

Source: derived here.
-/
def labels (i : Fin 3) : ℤ := if i = 0 then 2 else if i = 1 then 3 else 5

/-- **All three original labels are pairwise coprime.** The integer pairs
$2,3$; $2,5$; and $3,5$ admit the explicit Bezout identities
$-2+3=1$, $-4+5=1$, and $6-5=1$, respectively.

Source: derived here.
-/
theorem labels_pairwise : Pairwise (fun i j => IsCoprime (labels i) (labels j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact ⟨-1, 1, by norm_num [labels]⟩
  · exact ⟨-2, 1, by norm_num [labels]⟩
  · exact ⟨1, -1, by norm_num [labels]⟩
  · exact (hij rfl).elim
  · exact ⟨2, -1, by norm_num [labels]⟩
  · exact ⟨1, -2, by norm_num [labels]⟩
  · exact ⟨-1, 2, by norm_num [labels]⟩
  · exact (hij rfl).elim

/-- **The original finite product label is thirty.** For the labels $2,3,5$,
the native finite product in $\mathbb Z$ is $30$.

Source: derived here.
-/
theorem labels_product : (∏ i, labels i) = 30 := by
  norm_num [Fin.prod_univ_succ, labels]

/-- **One lies in the original product kernel.** Multiplication by $30$
kills $1\in\mathbb Z/30$, so it defines an original product-kernel element.

Source: derived here.
-/
def originalOne : kernel ρ (∏ i, labels i) :=
  ⟨1, by
    change ρ (∏ i, labels i) (1 : V) = 0
    rw [labels_product, ρ_apply]
    norm_num [zsmul_eq_mul]⟩

/-- **The original three primary components are fifteen, ten and six.**
In $\mathbb Z/30$, the elements $15,10,6$ belong to the kernels of
multiplication by $2,3,5$, respectively.

Source: derived here.
-/
def originalComponents : (i : Fin 3) → kernel ρ (labels i) :=
  Fin.cons ⟨15, by change ρ 2 (15 : V) = 0; norm_num [ρ_apply, zsmul_eq_mul]⟩
    (Fin.cons ⟨10, by change ρ 3 (10 : V) = 0; norm_num [ρ_apply, zsmul_eq_mul]⟩
      (Fin.cons ⟨6, by change ρ 5 (6 : V) = 0; norm_num [ρ_apply, zsmul_eq_mul]⟩
        (fun i => Fin.elim0 i)))

/-- **Original finite addition returns one.** In $\mathbb Z/30$, the
original primary components satisfy $15+10+6=1$.

Source: derived here.
-/
theorem join_originalComponents : finiteKernelJoin ρ labels originalComponents = originalOne := by
  apply Subtype.ext
  change (∑ i : Fin 3, (originalComponents i : V)) = 1
  norm_num [Fin.sum_univ_succ, originalComponents]

/-- **Canonical finite primary projection reads the actual three components.**
For original integer multiplication on $\mathbb Z/30$, the canonical
finite primary equivalence sends $1$ to $15,10,6$ in the original kernels.

Source: derived here.
-/
theorem originalOne_components :
    finiteKernelEquiv ρ labels labels_pairwise originalOne = originalComponents := by
  rw [← join_originalComponents, finiteKernelEquiv_join]

/-- **Every integer multiple intertwines the original scalar operators.**
For $a,r\in\mathbb Z$ and $x\in\mathbb Z/30$, original scalar commutation gives
$\rho(a)\rho(r)x=\rho(r)\rho(a)x$.

Source: derived here.
-/
theorem scalar_intertwines (a r : ℤ) (x : V) : ρ a (ρ r x) = ρ r (ρ a x) :=
  eval_comm ρ a r x

/-- **Canonical primary decomposition retains the original scalar square.**
For $V=\mathbb Z/30$ and integer multiplication by $a$, the primary components
of $a\cdot1$ are the transported original components
$a\cdot15,a\cdot10,a\cdot6$. This includes nonfaithful multiplication by $6$.

Source: derived here.
-/
theorem scalar_originalOne_components (a : ℤ) :
    finiteKernelEquiv ρ labels labels_pairwise
      (kernelTransport ρ ρ (ρ a) (scalar_intertwines a) (∏ i, labels i) originalOne) =
      finiteKernelProductTransport ρ ρ (ρ a) (scalar_intertwines a)
        labels originalComponents := by
  rw [finiteKernelEquiv_naturality, originalOne_components]

example : (originalComponents 0 : V) = 15 := rfl
example : (originalComponents 1 : V) = 10 := rfl
example : (originalComponents 2 : V) = 6 := rfl
example : (originalComponents 0 : V) ≠ 0 := by norm_num [originalComponents]
example : (originalComponents 1 : V) ≠ 0 := by norm_num [originalComponents]
example : (originalComponents 2 : V) ≠ 0 := by norm_num [originalComponents]

example : ρ 6 (originalComponents 0 : V) = 0 := by
  norm_num [originalComponents, ρ_apply, zsmul_eq_mul]

example : ρ 6 (originalComponents 1 : V) = 0 := by
  norm_num [originalComponents, ρ_apply, zsmul_eq_mul]

example : ρ 6 (originalComponents 2 : V) = 6 := by
  norm_num [originalComponents, ρ_apply, zsmul_eq_mul]

example : ρ 6 (originalComponents 2 : V) ≠ 0 := by
  norm_num [originalComponents, ρ_apply, zsmul_eq_mul]

example : ρ 6 (originalOne : V) = 6 := by norm_num [originalOne, ρ_apply, zsmul_eq_mul]

example : (finiteKernelEquiv ρ labels labels_pairwise
    (kernelTransport ρ ρ (ρ 6) (scalar_intertwines 6) (∏ i, labels i) originalOne) 0 : V) =
      0 := by
  rw [scalar_originalOne_components]
  norm_num [finiteKernelProductTransport_val, originalComponents, ρ_apply, zsmul_eq_mul]

example : (finiteKernelEquiv ρ labels labels_pairwise
    (kernelTransport ρ ρ (ρ 6) (scalar_intertwines 6) (∏ i, labels i) originalOne) 1 : V) =
      0 := by
  rw [scalar_originalOne_components]
  norm_num [finiteKernelProductTransport_val, originalComponents, ρ_apply, zsmul_eq_mul]

example : (finiteKernelEquiv ρ labels labels_pairwise
    (kernelTransport ρ ρ (ρ 6) (scalar_intertwines 6) (∏ i, labels i) originalOne) 2 : V) =
      6 := by
  rw [scalar_originalOne_components]
  norm_num [finiteKernelProductTransport_val, originalComponents, ρ_apply, zsmul_eq_mul]

example : (finiteKernelEquiv ρ labels labels_pairwise).symm originalComponents =
    originalOne := by
  rw [finiteKernelEquiv_symm_apply, join_originalComponents]

end ThreePrimaryThirtyKernelTests
