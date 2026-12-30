/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Spectral.Prespectral
public import MathlibExt.NumberTheory.TateLocal

/-!
# Test functions on an ℓ-space

The ambient ring is `LocallyConstant X ℂ` with pointwise operations. The test functions
form an ideal, so their multiplication makes sense without assuming a global identity.
-/

open Set Topology LanglandsTunnell.TateLocal

@[expose] public section

namespace EllSpace

/-- An $\ell$-space is a Hausdorff topological space in which the compact open subsets
form a basis. The basis condition is Mathlib's `PrespectralSpace`.

Source: I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic
groups. I*, Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472,
§5.3, p. 461 (not read; unverified) -/
def isEll (X : Type*) [TopologicalSpace X] : Prop := T2Space X ∧ PrespectralSpace X

/-- The ideal $S(X)$ of compactly supported functions in the ring $C^\infty(X)$ of locally
constant complex-valued functions. Membership uses `LanglandsTunnell.TateLocal.testSpace`
on the underlying function. This construction works on any topological space. -/
def tests (X : Type*) [TopologicalSpace X] : Ideal (LocallyConstant X ℂ) where
  carrier := {f | (f : X → ℂ) ∈ testSpace X}
  zero_mem' := (testSpace X).zero_mem
  add_mem' := fun hf hg => (testSpace X).add_mem hf hg
  smul_mem' := fun f _ hg => mul_mem_testSpace f.isLocallyConstant hg

variable {X : Type*} [TopologicalSpace X]

/-- On an $\ell$-space every neighborhood of $x$ supports an idempotent test function
that takes the value one at $x$. This uses `PrespectralSpace.isTopologicalBasis`,
`LocallyConstant.charFn` and `LanglandsTunnell.TateLocal.indicator_mem_testSpace`. -/
theorem bump (h : isEll X) (x : X) (U : Set X) (hu : U ∈ 𝓝 x) :
    ∃ e ∈ tests X, e x = 1 ∧ e * e = e ∧ Function.support (e : X → ℂ) ⊆ U := by
  have : T2Space X := h.1
  have : PrespectralSpace X := h.2
  have compactOpens := PrespectralSpace.isTopologicalBasis (X := X)
  obtain ⟨A, ⟨oa, ca⟩, xa, au⟩ := compactOpens.mem_nhds_iff.mp hu
  have cl : IsClopen A := ⟨ca.isClosed, oa⟩
  refine ⟨LocallyConstant.charFn ℂ cl, indicator_mem_testSpace cl ca 1,
    (LocallyConstant.charFn_eq_one ℂ x cl).mpr xa, ?_, ?_⟩
  · ext y
    rw [LocallyConstant.mul_apply]
    by_cases hy : y ∈ A
    · rw [(LocallyConstant.charFn_eq_one ℂ y cl).mpr hy, one_mul]
    · rw [(LocallyConstant.charFn_eq_zero ℂ y cl).mpr hy, zero_mul]
  · rw [LocallyConstant.coe_charFn]
    exact Set.support_indicator_subset.trans au

/-- On an $\ell$-space a locally constant complex-valued function belongs to $S(X)$
exactly when it has compact support. Both the presence of the constant one in $S(X)$
and the existence of an identity for its pointwise multiplication are equivalent to
compactness of $X$.

Membership uses `LanglandsTunnell.TateLocal.mem_testSpace_iff`. The identity criteria
are derived here using `Function.support_one` and `EllSpace.bump`. -/
theorem description (h : isEll X) :
    (∀ f : LocallyConstant X ℂ, f ∈ tests X ↔ HasCompactSupport (f : X → ℂ)) ∧
    ((1 : LocallyConstant X ℂ) ∈ tests X ↔ CompactSpace X) ∧
    ((∃ e ∈ tests X, ∀ f ∈ tests X, e * f = f) ↔ CompactSpace X) := by
  have mem (f : LocallyConstant X ℂ) : f ∈ tests X ↔ HasCompactSupport (f : X → ℂ) := by
    change (f : X → ℂ) ∈ testSpace X ↔ _
    rw [mem_testSpace_iff]
    exact and_iff_right f.isLocallyConstant
  have one : (1 : LocallyConstant X ℂ) ∈ tests X ↔ CompactSpace X := by
    rw [mem, LocallyConstant.coe_one, HasCompactSupport, tsupport, Function.support_one,
      closure_univ, isCompact_univ_iff]
  refine ⟨mem, one, ?_, fun hc => ⟨1, one.mpr hc, fun f _ => one_mul f⟩⟩
  rintro ⟨e, he, act⟩
  have eq : e = 1 := by
    ext x
    obtain ⟨f, hf, fx, -, -⟩ := bump h x univ Filter.univ_mem
    simpa only [LocallyConstant.mul_apply, fx, mul_one, LocallyConstant.one_apply] using
      DFunLike.congr_fun (act f hf) x
  exact one.mp (eq ▸ he)

end EllSpace
