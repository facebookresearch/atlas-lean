/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import MathlibExt.LinearAlgebra.TensorProduct.FaithfullyFlatCech

/-!
# Exactness of the extended Amitsur complex for faithfully flat ring maps

For a commutative ring `R`, an `R`-algebra `A` (not necessarily commutative) and an
`R`-module `M`, the extended Amitsur complex `0 → M → A ⊗ M → A ⊗ (A ⊗ M) → ⋯` has
right-associated terms `term R A M n` and differentials `differential R A M n`. When `A` is
faithfully flat over `R`, the complex is exact in every degree, with no flatness assumption on
`M`. Commutativity of `A` is not needed; the usual statement for a homomorphism of commutative
rings is the special case of commutative `A`.

## Main results

* `extendedAmitsur_exact`, in the namespace `WantedExt.AlgebraicGeometry.ExtendedAmitsur`: the
  first differential is injective and consecutive differentials are exact. It keeps the full
  name, statement and docstring of the wanted statement it proves, together with the definitions
  `term` and `differential` of that statement.

## Implementation notes

After tensoring with `A` on the left, multiplying the first two factors of `A` gives a
contracting homotopy of the complex (the multiplication map `LinearMap.mul'` tensored with the
identity), which needs no commutativity of `A`. The scalar-extended complex is therefore exact,
and faithful flatness of `A` over `R` reflects injectivity and exactness back to the original
complex.

## References

* The Stacks Project, Lemma 35.3.6 (Tag 023M), <https://stacks.math.columbia.edu/tag/023M>,
  proves the exactness of the extended complex for a faithfully flat ring map by reducing to the
  case where the ring map has a section, Lemma 35.3.5 (Tag 023L),
  <https://stacks.math.columbia.edu/tag/023L>. The contracting homotopy used here, after the
  base change along `R → A` itself, is derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u v

namespace WantedExt.AlgebraicGeometry.ExtendedAmitsur

/-- The terms of the extended Amitsur complex of an `R`-algebra `A` and an `R`-module `M`,
associated to the right: `term R A M 0 = M` and `term R A M (n + 1) = A ⊗[R] term R A M n`. -/
abbrev term (R : Type u) (A M : Type v) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] : ℕ → ModuleCat.{v} R
  | 0 => ModuleCat.of R M
  | n + 1 => ModuleCat.of R (A ⊗[R] term R A M n)

/-- The differentials of the extended Amitsur complex: `differential R A M 0` sends `m` to
`1 ⊗ m`, and `differential R A M (n + 1)` is `x ↦ 1 ⊗ x` minus `id_A ⊗ differential R A M n`. -/
def differential (R : Type u) (A M : Type v) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] :
    (n : ℕ) → term R A M n →ₗ[R] term R A M (n + 1)
  | 0 => TensorProduct.mk R A M 1
  | n + 1 => TensorProduct.mk R A (A ⊗[R] term R A M n) 1 -
      (differential R A M n).lTensor A

section Homotopy

variable (R : Type u) (A M : Type v) [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- The contracting homotopy of the scalar-extended complex, multiplying the first two factors
of `A`. -/
private def homotopy (n : ℕ) : A ⊗[R] term R A M (n + 1) →ₗ[R] A ⊗[R] term R A M n :=
  (LinearMap.rTensor (term R A M n) (LinearMap.mul' R A)).comp
    (TensorProduct.assoc R A A (term R A M n)).symm.toLinearMap

private theorem homotopy_tmul (n : ℕ) (a b : A) (c : term R A M n) :
    homotopy R A M n (a ⊗ₜ[R] (b ⊗ₜ[R] c : A ⊗[R] term R A M n)) = (a * b) ⊗ₜ[R] c := by
  simp [homotopy]

private theorem differential_succ_tmul (n : ℕ) (b : A) (c : term R A M n) :
    differential R A M (n + 1) (b ⊗ₜ[R] c : A ⊗[R] term R A M n) =
      (1 : A) ⊗ₜ[R] (b ⊗ₜ[R] c : A ⊗[R] term R A M n) - b ⊗ₜ[R] differential R A M n c :=
  rfl

private theorem homotopy_comp_lTensor_zero :
    (homotopy R A M 0).comp ((differential R A M 0).lTensor A) = LinearMap.id := by
  apply TensorProduct.ext'
  intro a m
  change homotopy R A M 0 (a ⊗ₜ[R] ((1 : A) ⊗ₜ[R] m : A ⊗[R] M)) = a ⊗ₜ[R] m
  rw [homotopy_tmul, mul_one]

private theorem homotopy_comp_lTensor_succ (n : ℕ) :
    (homotopy R A M (n + 1)).comp ((differential R A M (n + 1)).lTensor A) +
      ((differential R A M n).lTensor A).comp (homotopy R A M n) = LinearMap.id := by
  apply TensorProduct.ext'
  intro a x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      TensorProduct.tmul_add, map_add] at hx hy ⊢
    have hxy := congrArg₂ (· + ·) hx hy
    rw [← hxy]
  | tmul b c =>
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.lTensor_tmul]
    rw [differential_succ_tmul, TensorProduct.tmul_sub, map_sub, homotopy_tmul, homotopy_tmul,
      homotopy_tmul, mul_one, LinearMap.lTensor_tmul]
    abel

private theorem differential_comp_differential (n : ℕ) :
    (differential R A M (n + 1)).comp (differential R A M n) = 0 := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro m
    change differential R A M 1 ((1 : A) ⊗ₜ[R] m : A ⊗[R] M) = 0
    rw [differential_succ_tmul, sub_eq_zero]
    rfl
  | succ n ih =>
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul b c =>
      have h := LinearMap.congr_fun ih c
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
      rw [differential_succ_tmul, map_sub, differential_succ_tmul, differential_succ_tmul,
        differential_succ_tmul, h, TensorProduct.tmul_zero, sub_zero, TensorProduct.tmul_sub]
      abel

private theorem lTensor_exact (n : ℕ) :
    Function.Exact ((differential R A M n).lTensor A)
      ((differential R A M (n + 1)).lTensor A) := by
  intro x
  constructor
  · intro hx
    refine ⟨homotopy R A M n x, ?_⟩
    have h := LinearMap.congr_fun (homotopy_comp_lTensor_succ R A M n) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hx,
      map_zero, zero_add] at h
    exact h
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, differential_comp_differential,
      LinearMap.lTensor_zero, LinearMap.zero_apply]

end Homotopy

/-- **Exactness of the extended Amitsur complex.** For a commutative ring $R$, an
$R$-algebra $A$, not necessarily commutative, that is faithfully flat as an $R$-module, and
every $R$-module $M$, the extended Amitsur complex
$0 \to M \to A \otimes_R M \to A^{\otimes_R 2} \otimes_R M \to \cdots$
is exact in every degree $n \ge -1$, with no flatness assumption on $M$.
The cited result, for a faithfully flat homomorphism of commutative rings $R \to A$, is the
special case of commutative $A$.

The right-associated terms are $C_0=M$ and $C_{k+1}=A\otimes_R C_k$.
The maps are $D_0(m)=1\otimes m$ and
$D_{k+1}= (x\mapsto 1\otimes x)-(\mathrm{id}_A\otimes D_k)$.
Thus $D_0=d^{-1}$ and $D_{n+1}=d^n=
\sum_{j=0}^{n+1}(-1)^j(\delta_j^n\otimes\mathrm{id}_M)$, where
$\delta_j^n$ inserts $1$ in position $j$, numbered from zero.
Exactness means $D_0$ is injective and
$\operatorname{im}D_k=\ker D_{k+1}$ for every $k\ge0$.

Source: The Stacks Project (commit `a04446e57ec1`),
[Lemma 35.3.6, Tag 023M](https://stacks.math.columbia.edu/tag/023M), for exactness in all degrees.

Source: The Stacks Project (same commit),
[Lemma 35.3.5, Tag 023L](https://stacks.math.columbia.edu/tag/023L), for the split-map case
used in the proof.

Source: A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in
*Fundamental Algebraic Geometry*, AMS, 2005, Lemma 4.22, for the initial exact sequence only. -/
theorem extendedAmitsur_exact
    (R : Type u) (A M : Type v) [CommRing R] [Ring A] [Algebra R A]
    [Module.FaithfullyFlat R A] [AddCommGroup M] [Module R M] :
    Function.Injective (differential R A M 0) ∧
      ∀ n : ℕ, Function.Exact (differential R A M n) (differential R A M (n + 1)) := by
  refine ⟨?_, fun n =>
    Module.FaithfullyFlat.lTensor_reflects_exact R A _ _ (lTensor_exact R A M n)⟩
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective R A]
  exact Function.LeftInverse.injective (g := homotopy R A M 0)
    (fun x => LinearMap.congr_fun (homotopy_comp_lTensor_zero R A M) x)

end WantedExt.AlgebraicGeometry.ExtendedAmitsur
