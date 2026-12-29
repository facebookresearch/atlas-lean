/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.TensorProduct.Basis
public import MathlibExt.Analysis.InnerProductSpace.TensorProduct.CyclicCompletion

/-!
# The Hilbert tensor product of a countable Hilbert sum

For complex Hilbert spaces `H j` (`j ≥ 1`) and `K`, the completed tensor product of the Hilbert
sum of the `H j` with `K` is the Hilbert sum of the completed tensor products `H j ⊗̂ K`: exactly
one linear isometric equivalence sends `x ⊗ y` to `(x j ⊗ y)_j`.

## Main results

* `MathlibExt.Analysis.InnerProductSpace.HilbertSumTensor.hilbertSum_tensor_unitary`: the unitary
  identification and its pure-tensor formula.

## Implementation notes

The Hilbert sum is `lp H 2`, whose inner product is the sum of the coordinate inner products. The
completed tensor product `E ⊗̂ F` is `UniformSpace.Completion (E ⊗[ℂ] F)` with the tensor inner
product, and a unitary map is a linear isometric equivalence. The index set `j ≥ 1` is `ℕ+`.

The proof chooses Hilbert bases `b j` of the `H j` and `c` of `K`. The vectors
`lp.single 2 j (b j i)` form a Hilbert basis of the sum, and `HilbertBasis.completedTensorProduct`
turns it and `c` into a Hilbert basis of the source. The vectors `lp.single 2 j (b j i ⊗ c k)` form
a Hilbert basis of the target, and the map sends the first basis to the second. The pure-tensor
formula holds on basis vectors and extends by continuity, first in `x` and then in `y`. The map is
unique because pure tensors span a dense subspace (`TensorProduct.dense_span_completed_tmul`).
-/

public section

noncomputable section

open UniformSpace TopologicalSpace
open scoped TensorProduct

namespace MathlibExt.Analysis.InnerProductSpace.HilbertSumTensor

variable {𝕜 : Type*} [RCLike 𝕜]

/- The single-coordinate vectors of Hilbert bases of the coordinate spaces form a Hilbert basis of
the Hilbert sum. -/
private def lpHilbertBasis {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace 𝕜 (G i)] [∀ i, CompleteSpace (G i)]
    {κ : ι → Type*} (b : ∀ i, HilbertBasis (κ i) 𝕜 (G i)) :
    HilbertBasis (Σ i, κ i) 𝕜 (lp G 2) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun p => lp.single 2 p.1 (b p.1 p.2))
    (by
      classical
      rw [orthonormal_iff_ite]
      rintro ⟨i, k⟩ ⟨i', k'⟩
      simp only [lp.inner_single_left, lp.single_apply]
      by_cases h : i = i'
      · subst h
        rw [Pi.single_eq_same, orthonormal_iff_ite.1 (b i).orthonormal k k']
        simp
      · rw [Pi.single_eq_of_ne h, inner_zero_right]
        simp [h])
    (by
      rw [Submodule.eq_bot_iff]
      intro f hf
      apply lp.ext
      funext i
      have h0 : ∀ k, inner 𝕜 (b i k) (f i) = 0 := fun k => by
        have h := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨⟨i, k⟩, rfl⟩)
        simpa [lp.inner_single_left] using h
      have hr : (b i).repr (f i) = 0 := lp.ext (funext fun k => by
        rw [HilbertBasis.repr_apply_apply, h0 k]
        rfl)
      rw [lp.coeFn_zero, Pi.zero_apply]
      exact (b i).repr.injective (by rw [hr, map_zero]))

/-- **Hilbert tensor of a countable orthogonal sum.** Let $K$ and $H_j$ ($j \ge 1$) be separable
complex Hilbert spaces. Write $\bigoplus_j H_j$ for the Hilbert sum: elements are families
$x = (x_j)$ with $\sum_j \|x_j\|^2 < \infty$, with the sum of the coordinate inner products. The
canonical unitary identification

$$\left(\bigoplus_j H_j\right) \widehat\otimes K \longrightarrow
\bigoplus_j \bigl(H_j \widehat\otimes K\bigr)$$

sends $x \otimes y$ to $(x_j \otimes y)_j$. All tensor products are completed in their Hilbert
norm. The pure-tensor formula is not an assertion that an arbitrary family of component tensors is
itself a single pure tensor.

The separability of $K$ and of the $H_j$ is part of the statement; the proof does not use it,
since every Hilbert space has a Hilbert basis.

Source: [Gerald Teschl, *Mathematical Methods in Quantum Mechanics* (§1.4, (1.44)–(1.45),
pp. 53–54, and Problem 1.13, p. 54) (not read; unverified)][teschl2014mathematical]. -/
theorem hilbertSum_tensor_unitary {H : ℕ+ → Type*} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, CompleteSpace (H j)] [_hH : ∀ j, SeparableSpace (H j)]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [_hK : SeparableSpace K] :
    ∃! U : Completion (lp H 2 ⊗[ℂ] K) ≃ₗᵢ[ℂ] lp (fun j => Completion (H j ⊗[ℂ] K)) 2,
      ∀ (x : lp H 2) (y : K) (j : ℕ+),
        U ((x ⊗ₜ[ℂ] y : lp H 2 ⊗[ℂ] K) : Completion (lp H 2 ⊗[ℂ] K)) j =
          ((x j ⊗ₜ[ℂ] y : H j ⊗[ℂ] K) : Completion (H j ⊗[ℂ] K)) := by
  classical
  choose w b _ using fun j => exists_hilbertBasis ℂ (H j)
  obtain ⟨wK, c, -⟩ := exists_hilbertBasis ℂ K
  let B := HilbertBasis.completedTensorProduct (lpHilbertBasis b) c
  let C := HilbertBasis.mkOfOrthogonalEqBot
    (v := (lpHilbertBasis fun j => HilbertBasis.completedTensorProduct (b j) c) ∘
      Equiv.sigmaProdDistrib (fun j => w j) wK)
    ((lpHilbertBasis fun j => HilbertBasis.completedTensorProduct (b j) c).orthonormal.comp _
      (Equiv.sigmaProdDistrib (fun j => w j) wK).injective)
    (by
      rw [(Equiv.sigmaProdDistrib (fun j => w j) wK).surjective.range_comp]
      exact Submodule.topologicalClosure_eq_top_iff.1
        (lpHilbertBasis fun j => HilbertBasis.completedTensorProduct (b j) c).dense_span)
  let U := B.repr.trans C.repr.symm
  have hLB : ∀ p, lpHilbertBasis b p = lp.single 2 p.1 (b p.1 p.2) := fun p =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) p
  have hLC : ∀ p, lpHilbertBasis (fun j => HilbertBasis.completedTensorProduct (b j) c) p =
      lp.single 2 p.1 (HilbertBasis.completedTensorProduct (b p.1) c p.2) := fun p =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) p
  have hC : ∀ a, C a = lpHilbertBasis (fun j => HilbertBasis.completedTensorProduct (b j) c)
      (Equiv.sigmaProdDistrib (fun j => w j) wK a) := fun a =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) a
  have hU : ∀ a, U (B a) = C a := fun a => by
    simp only [U, LinearIsometryEquiv.trans_apply, HilbertBasis.repr_self,
      HilbertBasis.repr_symm_single]
  have hform : ∀ (x : lp H 2) (y : K) (j : ℕ+),
      U ((x ⊗ₜ[ℂ] y : lp H 2 ⊗[ℂ] K) : Completion (lp H 2 ⊗[ℂ] K)) j =
        ((x j ⊗ₜ[ℂ] y : H j ⊗[ℂ] K) : Completion (H j ⊗[ℂ] K)) := by
    intro x y j
    have hev₁ : ∀ f : lp H 2, lp.evalCLM ℂ H 2 j f = f j := fun _ => rfl
    have hev₂ : ∀ f : lp (fun j => Completion (H j ⊗[ℂ] K)) 2,
        lp.evalCLM ℂ (fun j => Completion (H j ⊗[ℂ] K)) 2 j f = f j := fun _ => rfl
    have hA : ∀ l, (lp.evalCLM ℂ (fun j => Completion (H j ⊗[ℂ] K)) 2 j).comp
        (U.toLinearIsometry.toContinuousLinearMap.comp
          (Completion.toComplL.comp ((TensorProduct.mkL ℂ (lp H 2) K).flip (c l)))) =
          (Completion.toComplL.comp ((TensorProduct.mkL ℂ (H j) K).flip (c l))).comp
            (lp.evalCLM ℂ H 2 j) := by
      intro l
      refine ContinuousLinearMap.ext_on
        (Submodule.dense_iff_topologicalClosure_eq_top.2 (lpHilbertBasis b).dense_span) ?_
      rintro _ ⟨⟨j', k⟩, rfl⟩
      have hB : (((lpHilbertBasis b ⟨j', k⟩ ⊗ₜ[ℂ] c l : lp H 2 ⊗[ℂ] K) :
          Completion (lp H 2 ⊗[ℂ] K))) = B (⟨j', k⟩, l) :=
        (HilbertBasis.completedTensorProduct_apply _ _ _ _).symm
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, ContinuousLinearMap.flip_apply,
        TensorProduct.mkL_apply_apply, Completion.coe_toComplL, hB, hU]
      rw [hC, show (Equiv.sigmaProdDistrib (fun j => ↥(w j)) ↥wK) (⟨j', k⟩, l) = ⟨j', (k, l)⟩
          from rfl, hLB, hLC, hev₁, hev₂]
      dsimp only
      by_cases h : j = j'
      · subst h
        rw [lp.single_apply_self, lp.single_apply_self, HilbertBasis.completedTensorProduct_apply]
      · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, TensorProduct.zero_tmul,
          Completion.coe_zero]
    have hB : (lp.evalCLM ℂ (fun j => Completion (H j ⊗[ℂ] K)) 2 j).comp
        (U.toLinearIsometry.toContinuousLinearMap.comp
          (Completion.toComplL.comp (TensorProduct.mkL ℂ (lp H 2) K x))) =
          Completion.toComplL.comp (TensorProduct.mkL ℂ (H j) K (x j)) := by
      refine ContinuousLinearMap.ext_on
        (Submodule.dense_iff_topologicalClosure_eq_top.2 c.dense_span) ?_
      rintro _ ⟨l, rfl⟩
      have h := congrArg (fun L : lp H 2 →L[ℂ] Completion (H j ⊗[ℂ] K) => L x) (hA l)
      simpa [TensorProduct.mkL_apply_apply, hev₁] using h
    have h := congrArg (fun L : K →L[ℂ] Completion (H j ⊗[ℂ] K) => L y) hB
    simpa [TensorProduct.mkL_apply_apply, hev₂] using h
  refine ⟨U, hform, fun U' hU' => ?_⟩
  have hS := TensorProduct.dense_span_completed_tmul (𝕜 := ℂ) (Set.univ : Set (lp H 2))
    (Set.univ : Set K) (by simp) (by simp)
  have hcl : U'.toLinearIsometry.toContinuousLinearMap =
      U.toLinearIsometry.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext_on hS ?_
    rintro _ ⟨x, -, y, -, rfl⟩
    apply lp.ext
    funext j
    simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [hU' x y j, hform x y j]
  exact LinearIsometryEquiv.ext fun z => congrArg (fun L => L z) hcl

end MathlibExt.Analysis.InnerProductSpace.HilbertSumTensor
