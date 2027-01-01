/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ZassenhausConjecture.ElementaryPath
public import MathlibExt.GroupTheory.ZassenhausConjecture.BlockTranslation

/-!
# Interchanging assignments on two blocks

The ordinary basis unit moves a whole block. Three elementary transformations implement this
move on just two blocks while acting as the identity on their complement.
-/

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open MonoidAlgebra

private abbrev N := Multiplicative CoordinateRing
private abbrev R := MonoidAlgebra ℚ N
private abbrev S := MonoidAlgebra ℚ ExampleGroup
private noncomputable abbrev incl : R →+* S := mapDomainRingHom ℚ SemidirectProduct.inl
private noncomputable abbrev act (m : multiplierComplement) : R →+* R :=
  mapDomainRingHom ℚ (multiplierAction m).toMonoidHom
private noncomputable abbrev basisUnit (m : multiplierComplement) : Sˣ :=
  (of ℚ ExampleGroup).toHomUnits (SemidirectProduct.inr m)

private theorem transport_basis (m : multiplierComplement) (x : R) :
    (basisUnit m : S) * incl x = incl (act m x) * basisUnit m := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | single n a =>
    change single (SemidirectProduct.inr m) 1 * mapDomain SemidirectProduct.inl (single n a) =
      mapDomain SemidirectProduct.inl (mapDomain (multiplierAction m) (single n a)) *
        single (SemidirectProduct.inr m) 1
    simp only [mapDomain_single, single_mul_single, one_mul, mul_one, SemidirectProduct.inl_aut]
    simp [mul_assoc]

private theorem intertwine_sum {A : Type*} [CommRing A] (h : A →+* S) (F : A →+* A)
    (g : Sˣ) (hg : ∀ x, (g : S) * h x = h (F x) * g) (e f u v : A)
    (he : e * e = e) (hef : e * f = 0) (hFe : F e = f)
    (h₁ : F (e * u) = f * v) (h₂ : F (e * v) = f * u)
    (hr : (1 - e - f) * u = (1 - e - f) * v) :
    ∃ w ∈ polynomialEndpoints ExampleGroup, (w : S) * h u = h v * w := by
  have hge : (g : S) * h e = h f * g := hFe ▸ hg e
  obtain ⟨w, hw, hval⟩ := exists_signed_swap (h e) (h f) (by rw [← map_mul, he])
    (by rw [← map_mul, hef, map_zero]) (by rw [← map_mul, mul_comm f, hef, map_zero]) g hge
  have hc₁ : ((g : S) * h e) * h u = h v * ((g : S) * h e) := by
    rw [mul_assoc, ← map_mul, hg, h₁, hge, ← mul_assoc, ← map_mul, mul_comm v]
  have hc₂ : (h e * (↑g⁻¹ : S)) * h u = h v * (h e * (↑g⁻¹ : S)) := by
    apply g.mul_right_inj.mp
    have hb : (g : S) * (h e * (↑g⁻¹ : S)) = h f := by rw [← mul_assoc, hge]; simp
    rw [← mul_assoc, hb]
    calc
      h f * h u = h (F (e * v)) := by rw [h₂, map_mul]
      _ = (g : S) * (h (e * v) * (↑g⁻¹ : S)) := by rw [← mul_assoc, hg]; simp
      _ = _ := by rw [mul_comm e, map_mul, mul_assoc]
  have hc₀ : (1 - h e - h f) * h u = h v * (1 - h e - h f) := by
    simpa only [map_mul, map_sub, map_one] using congrArg h (hr.trans (mul_comm _ _))
  refine ⟨w, hw, ?_⟩
  rw [hval, sub_mul, add_mul, mul_sub, mul_add, hc₀, hc₁, hc₂]

/-- **Transported swap of offsets.** For two distinct slots $i,j$, a multiplier $m$ takes the
old offset at $i$ to slot $j$, and its inverse takes the offset at $j$ to $i$. Every other slot
keeps its offset.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§6, local-to-global problem; elementary interchange here)][eisele-margolis2018zassenhaus]. -/
@[expose] public def swapOffsets (i j : PlaneBlockIndex) (m : multiplierComplement)
    (n : PlaneBlockIndex → Multiplicative CoordinateRing) (k : PlaneBlockIndex) :
    Multiplicative CoordinateRing :=
  if k = i then (multiplierAction m).symm (n j)
  else if k = j then multiplierAction m (n i) else n k

private noncomputable abbrev U (n : PlaneBlockIndex → N) : R :=
  combineBlocks normalBlock complete_normalBlock (fun k ↦ of ℚ _ (n k))

private theorem residual_swap {i j : PlaneBlockIndex} (hij : i ≠ j) (m : multiplierComplement)
    (n : PlaneBlockIndex → N) : (1 - normalBlock i - normalBlock j) * U n =
      (1 - normalBlock i - normalBlock j) * U (swapOffsets i j m n) := by
  let r := 1 - normalBlock i - normalBlock j
  have hri : r * normalBlock i = 0 := by
    simp [r, sub_mul, (complete_normalBlock.idem i).eq, complete_normalBlock.ortho hij.symm]
  have hrj : r * normalBlock j = 0 := by
    simp [r, sub_mul, (complete_normalBlock.idem j).eq, complete_normalBlock.ortho hij]
  change r * (∑ k, normalBlock k * of ℚ _ (n k)) =
    r * (∑ k, normalBlock k * of ℚ _ (swapOffsets i j m n k))
  simp only [Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : k = i
  · simp [hi, hri]
  by_cases hj : k = j
  · simp [hj, hrj]
  · simp [swapOffsets, hi, hj]

/-- **Conjugacy for one transported interchange.** If multiplication by $m$ sends the normal
projector of slot $i$ to the projector of the distinct slot $j$, swapping their offsets by $m$
is implemented by a unit lying on a polynomial path from the identity.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§6, local-to-global problem; elementary interchange here)][eisele-margolis2018zassenhaus]. -/
public theorem interchange_step {i j : PlaneBlockIndex} (hij : i ≠ j) (m : multiplierComplement)
    (hm : mapDomainRingHom ℚ (multiplierAction m).toMonoidHom (normalBlock i) = normalBlock j)
    (n : PlaneBlockIndex → Multiplicative CoordinateRing) :
    ∃ w ∈ polynomialEndpoints ExampleGroup,
      (w : MonoidAlgebra ℚ ExampleGroup) * blockTranslation n =
      blockTranslation (swapOffsets i j m n) * w := by
  have hv (a : N) : act m (of ℚ N a) = of ℚ N (multiplierAction m a) := mapDomain_single
  apply intertwine_sum incl (act m) (basisUnit m) (transport_basis m) (normalBlock i)
    (normalBlock j) (U n) (U (swapOffsets i j m n)) (complete_normalBlock.idem i).eq
    (complete_normalBlock.ortho hij) hm
  · simp only [U, block_mul_combine, map_mul, hv, show act m (normalBlock i) = _ from hm]
    simp [swapOffsets, hij.symm]
  · simp only [U, block_mul_combine, map_mul, hv, show act m (normalBlock i) = _ from hm]
    simp [swapOffsets]
  · exact residual_swap hij m n

end MathlibExt.GroupTheory.ZassenhausConjecture
