/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.CoprimeOperatorPowers
public import Mathlib.Order.CompleteLattice.Finset

/-!
# Finite coprime products of coefficient-linear operators

Let $M$ be an $R$-module, where $R$ may be noncommutative, and let
$\rho:S\to\operatorname{End}_R(M)$ represent a commutative ring $S$. For a finite
pairwise-coprime family $p_i$, the image of the product is the intersection of
the original images, and its kernel is the sum of the original primary kernels.
The statements include the empty family and use the original product operator.

Source: derived here.
-/

@[expose] public section

noncomputable section

namespace LinearMap.CoprimeOperators

universe uR uS uM uI

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {ι : Type uI} (ρ : S →+* Module.End R M) (p : ι → S)

/-- **Finite pairwise coprimality of the original operator labels.** For a
representation $\rho:S\to\operatorname{End}_R(M)$ and labels $p_i\in S$, require
coprimality of every two distinct labels in the actual finite set $t$.

Source: derived here.
-/
def pairwiseCoprime (t : Finset ι) : Prop :=
  ∀ i ∈ t, ∀ j ∈ t, i ≠ j → IsCoprime (p i) (p j)

/-- **One label is coprime to the product of the other finite labels.** For a
finite pairwise-coprime family indexed by $\{a\}\cup t$ with $a\notin t$, the
original label $p_a$ is coprime to $\prod_{i\in t}p_i$.

Source: derived here.
-/
theorem coprime_prod_of_insert [DecidableEq ι] (a : ι) (t : Finset ι)
    (ha : a ∉ t) (h : pairwiseCoprime p (insert a t)) :
    IsCoprime (p a) (∏ i ∈ t, p i) := by
  apply IsCoprime.prod_right
  intro i hi
  apply h a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
  intro he
  subst i
  exact ha hi

/-- **The original finite product-image membership criterion.** For an
$R$-module $M$, a representation $\rho:S\to\operatorname{End}_R(M)$ and finite
pairwise-coprime labels, an original $x\in M$ lies in the product image exactly
when it lies in every factor image.

Source: derived here.
-/
theorem mem_image_product (t : Finset ι) (h : pairwiseCoprime p t) (x : M) :
    x ∈ image ρ (∏ i ∈ t, p i) ↔ ∀ i ∈ t, x ∈ image ρ (p i) := by
  classical
  revert h
  induction t using Finset.induction_on with
  | empty =>
      intro _
      simp only [Finset.prod_empty]
      constructor
      · intro _ i hi
        exact False.elim (Finset.not_mem_empty i hi)
      · intro _
        exact ⟨x, eval_one ρ x⟩
  | @insert a t ha ih =>
      intro h
      have ht : pairwiseCoprime p t := by
        intro i hi j hj hij
        exact h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      rw [Finset.prod_insert ha,
        image_mul_eq_inf ρ (p a) (∏ i ∈ t, p i) (coprime_prod_of_insert p a t ha h)]
      change (x ∈ image ρ (p a) ∧ x ∈ image ρ (∏ i ∈ t, p i)) ↔
        ∀ i ∈ insert a t, x ∈ image ρ (p i)
      rw [ih ht]
      simp only [Finset.forall_mem_insert]

/-- **Finite coprime operator images intersect in the product image.** For an
original representation $\rho:S\to\operatorname{End}_R(M)$ and finite
pairwise-coprime labels, $\rho(\prod_i p_i)M=\bigcap_i\rho(p_i)M$. The empty
intersection is the original whole module, since the empty product acts as one.

Source: derived here.
-/
theorem image_product_eq_iInf (t : Finset ι) (h : pairwiseCoprime p t) :
    image ρ (∏ i ∈ t, p i) = ⨅ i ∈ t, image ρ (p i) := by
  apply Submodule.ext
  intro x
  simpa only [Submodule.mem_iInf] using mem_image_product ρ p t h x

/-- **The original finite product kernel is the sum of all primary kernels.**
For a representation $\rho:S\to\operatorname{End}_R(M)$ and a finite
pairwise-coprime family, $\ker\rho(\prod_i p_i)=\sum_i\ker\rho(p_i)$. For the
empty family the original product is one and both sides are zero.

Source: derived here.
-/
theorem kernel_product_eq_iSup (t : Finset ι) (h : pairwiseCoprime p t) :
    kernel ρ (∏ i ∈ t, p i) = ⨆ i ∈ t, kernel ρ (p i) := by
  classical
  revert h
  induction t using Finset.induction_on with
  | empty =>
      intro _
      simp [kernel]
  | @insert a t ha ih =>
      intro h
      have ht : pairwiseCoprime p t := by
        intro i hi j hj hij
        exact h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      rw [Finset.prod_insert ha,
        kernel_mul_eq_sup ρ (p a) (∏ i ∈ t, p i) (coprime_prod_of_insert p a t ha h),
        ih ht, Finset.iSup_insert]

end LinearMap.CoprimeOperators
