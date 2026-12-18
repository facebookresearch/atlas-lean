/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.FiniteCoprimeOperatorQuotient
public import MathlibExt.LinearAlgebra.CoprimeOperatorKernelEquiv
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Original finite primary-kernel addition and its inverse

Let $M$ be a module over a possibly noncommutative ring $R$, and let
$\rho:S\to\operatorname{End}_R(M)$ represent a commutative ring. For finitely many
pairwise-coprime labels $p_i\in S$, addition of the original primary components
gives an actual bijection $\prod_i\ker\rho(p_i)\to\ker\rho(\prod_i p_i)$.
Its inverse defines the canonical finite primary decomposition. The proof
joins the first component with the tail using the given binary kernel maps.

Source: derived here.
-/

@[expose] public section

noncomputable section

namespace LinearMap.CoprimeOperators

universe uR uS uM

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (ρ : S →+* Module.End R M)

/-- **Every original primary kernel lies in the finite product kernel.**
For a representation $\rho:S\to\operatorname{End}_R(M)$ and labels
$p:\operatorname{Fin}(n)\to S$, commutation gives
$\ker\rho(p_i)\subseteq\ker\rho(\prod_j p_j)$.

Source: derived here.
-/
theorem finiteFactor_kernel_le {n : ℕ} (p : Fin n → S) (i : Fin n) :
    kernel ρ (p i) ≤ kernel ρ (∏ j, p j) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      rw [Fin.prod_univ_succAbove p i]
      exact kernel_le_mul_left ρ (p i) (∏ j : Fin n, p (i.succAbove j))

/-- **Finite primary addition retains the original components.** For a
representation $\rho:S\to\operatorname{End}_R(M)$ and finite labels $p_i$, the
linear map from $\prod_i\ker\rho(p_i)$ to $\ker\rho(\prod_i p_i)$ sends
$(x_i)_i$ to the original sum $\sum_i x_i$ in $M$.

Source: derived here.
-/
def finiteKernelJoin {n : ℕ} (p : Fin n → S) :
    ((i : Fin n) → kernel ρ (p i)) →ₗ[R] kernel ρ (∏ i, p i) where
  toFun ξ := ⟨∑ i, (ξ i : M), by
    change ρ (∏ i, p i) (∑ i, (ξ i : M)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    exact finiteFactor_kernel_le ρ p i (ξ i).property⟩
  map_add' ξ η := by
    apply Subtype.ext
    change (∑ i, ((ξ i : M) + (η i : M))) =
      (∑ i, (ξ i : M)) + (∑ i, (η i : M))
    exact Finset.sum_add_distrib
  map_smul' a ξ := by
    apply Subtype.ext
    change (∑ i, a • (ξ i : M)) = a • (∑ i, (ξ i : M))
    exact Finset.smul_sum.symm

/-- **The finite primary joining map is original addition.** For a
representation $\rho$, finite labels $p_i$ and primary elements $x_i$, the
underlying value of the joining map is $\sum_i x_i\in M$.

Source: derived here.
-/
@[simp] theorem finiteKernelJoin_val {n : ℕ} (p : Fin n → S)
    (ξ : (i : Fin n) → kernel ρ (p i)) :
    (finiteKernelJoin ρ p ξ : M) = ∑ i, (ξ i : M) := rfl

/-- **Finite primary addition separates the first original component.**
For a representation $\rho$ and labels on $\operatorname{Fin}(n+1)$,
the value of the joining map is $x_0$ plus the joined successor components.

Source: derived here.
-/
theorem finiteKernelJoin_succ_val {n : ℕ} (p : Fin (n + 1) → S)
    (ξ : (i : Fin (n + 1)) → kernel ρ (p i)) :
    (finiteKernelJoin ρ p ξ : M) = (ξ 0 : M) +
      (finiteKernelJoin ρ (fun j : Fin n => p j.succ) (fun j => ξ j.succ) : M) := by
  exact Fin.sum_univ_succ (fun i => (ξ i : M))

/-- **Pairwise coprimality makes original finite primary addition injective.**
For a representation $\rho:S\to\operatorname{End}_R(M)$ and pairwise-coprime
labels $p_i$, equality of the sums of primary components implies equality
of every original component. Apply binary injectivity to the first component
and the tail, then repeat on the tail.

Source: derived here.
-/
theorem finiteKernelJoin_injective {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) :
    Function.Injective (finiteKernelJoin ρ p) := by
  induction n generalizing p with
  | zero =>
      intro ξ η _
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      intro ξ η hξη
      have hval := congrArg (fun z : kernel ρ (∏ i, p i) => (z : M)) hξη
      rw [finiteKernelJoin_succ_val, finiteKernelJoin_succ_val] at hval
      have hpair :
          (ξ 0, finiteKernelJoin ρ (fun j : Fin n => p j.succ) (fun j => ξ j.succ)) =
          (η 0, finiteKernelJoin ρ (fun j : Fin n => p j.succ) (fun j => η j.succ)) := by
        apply (kernelJoin_bijective ρ (p 0) (∏ j : Fin n, p j.succ)
          (first_coprime_tail_product p h)).1
        apply Subtype.ext
        exact hval
      have htail := ih (fun j => p j.succ) (pairwise_tail p h) (congrArg Prod.snd hpair)
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact congrArg Prod.fst hpair
      · exact congrFun htail j

/-- **Every original product-kernel element has finite primary components.**
For a representation $\rho:S\to\operatorname{End}_R(M)$ and pairwise-coprime
labels $p_i$, recursively split the original element by the binary kernel
map and then split its tail component. Their original sum is the input.
For the empty family the product operator is the identity and its kernel is zero.

Source: derived here.
-/
theorem finiteKernelJoin_surjective {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) :
    Function.Surjective (finiteKernelJoin ρ p) := by
  induction n generalizing p with
  | zero =>
      intro ζ
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      apply Subtype.ext
      have hz : (ζ : M) = 0 := by
        simpa using (show ρ (∏ i, p i) (ζ : M) = 0 from ζ.property)
      simpa [finiteKernelJoin] using hz.symm
  | succ n ih =>
      intro ζ
      let ζ' : kernel ρ (p 0 * ∏ j : Fin n, p j.succ) :=
        ⟨ζ, by simpa only [Fin.prod_univ_succ p] using ζ.property⟩
      obtain ⟨η, hη⟩ := (kernelJoin_bijective ρ (p 0) (∏ j : Fin n, p j.succ)
        (first_coprime_tail_product p h)).2 ζ'
      obtain ⟨ξ, hξ⟩ := ih (fun j => p j.succ) (pairwise_tail p h) η.2
      refine ⟨Fin.cons η.1 ξ, ?_⟩
      apply Subtype.ext
      rw [finiteKernelJoin_succ_val]
      have hval := congrArg
        (fun z : kernel ρ (p 0 * ∏ j : Fin n, p j.succ) => (z : M)) hη
      change (η.1 : M) + (η.2 : M) = (ζ : M) at hval
      simpa only [Fin.cons_zero, Fin.cons_succ, hξ] using hval

end LinearMap.CoprimeOperators
