/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalSplitBoundaryAdditiveFunctorComparison
public import MathlibExtTest.Algebra.Homology.DoubleModTwoTensorHomotopyControls
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Genuine split mod-four boundary and actual nonflat tensor loss

The original split row M → M⊞M → M, for M=Z/4, has vertical
coefficients (0, rank-one 2, 0). Its actual kernel-to-cokernel boundary
has original scalar-two readout, so it is nonzero and noninjective.
Native tensor-left by Z/2 kills that readout. The actual mapped split
rows and native zero-arrow comparisons then prove that the target
boundary is zero, without an exact-functor or outcome-square premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace OriginalSplitModFourBoundaryTensorLoss

open DoubleModTwoTensorHomotopyControls (T T_target_two_zero)

/-- **Original mod-four integer-module coefficient.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

In $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, let $M=\mathbb Z/4$.

Source: derived here.
-/
def M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)

/-- **Actual original split biproduct row.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

For $M$ as above, the native row is $S=[M\xrightarrow{\mathrm{inl}}M\boxplus M
\xrightarrow{\mathrm{snd}}M]$, with its actual zero composition.

Source: derived here.
-/
def S : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (biprod.inl : M ⟶ M ⊞ M) (biprod.snd : M ⊞ M ⟶ M) (biprod.inl_snd)

/-- **The original row has its actual native biproduct splitting.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

For $S$ as above, the native retraction is fst and section is inr.
The identities are the original native biproduct identities.

Source: derived here.
-/
def splitting : S.Splitting where
  r := biprod.fst
  s := biprod.inr
  f_r := biprod.inl_fst
  s_g := biprod.inr_snd
  id := biprod.total

/-- **Original nonzero scalar-two coefficient.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

For $M$ as above, let $b=2\cdot1_M$.

Source: derived here.
-/
def b : M ⟶ M := (2 : ℕ) • 𝟙 M

/-- **Actual original rank-one upper block.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

For $S,M,b$ as above, put $u=\mathrm{snd};b;\mathrm{inl}:M\boxplus M\to M\boxplus M$.
It sends the second original summand into the first by scalar two.

Source: derived here.
-/
def u : M ⊞ M ⟶ M ⊞ M := biprod.snd ≫ b ≫ biprod.inl

/-- **Actual split-row vertical coefficient diagram.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

For $S$ as above, the original diagram $\psi:S\to S$ has coefficients $(0,u,0)$.
Both original row squares follow from the native biproduct zero identities.

Source: derived here.
-/
def ψ : S ⟶ S := ShortComplex.homMk 0 u 0
  (by simp only [S, u, Category.assoc, biprod.inl_snd_assoc, comp_zero, zero_comp])
  (by simp only [S, u, Category.assoc, biprod.inl_snd, comp_zero, zero_comp])

/-- **Actual original split-row native boundary.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

The original coefficient diagram $\psi$ and the two splitting-earned short exact rows give
$\partial:\operatorname{ker}(0:M\to M)\to\operatorname{coker}(0:M\to M)$.

Source: derived here.
-/
def boundary : kernel (0 : M ⟶ M) ⟶ cokernel (0 : M ⟶ M) :=
  originalDoubleKernelCokernelBoundary ψ splitting.shortExact splitting.shortExact

/-- **The actual split-row boundary retains its original scalar-two quotient formula.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

For $M,S,b,u,\psi,\partial$ as above, the native boundary is
$\partial=\iota_0;b;\pi_0$, with actual original zero-arrow kernel and cokernel maps.

Source: derived here.
-/
theorem boundary_formula :
    boundary = kernel.ι (0 : M ⟶ M) ≫ b ≫ cokernel.π (0 : M ⟶ M) := by
  have h := originalDoubleKernelCokernelBoundary_split_formula ψ splitting splitting
  simpa only [boundary, ψ, splitting, u, Category.assoc, biprod.inr_snd_assoc,
    biprod.inl_fst_assoc, Category.id_comp] using h

/-- **Actual original module readout of the split-row boundary.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

The native zero-arrow kernel/cokernel Isos read the actual boundary as a map $M\to M$.

Source: derived here.
-/
def reader : M ⟶ M := kernelZeroIsoSource.inv ≫ boundary ≫ cokernelZeroIsoTarget.hom

/-- **The actual original boundary readout is scalar two.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

For the original reader above, $\operatorname{reader}(\partial)=b=2\cdot1_M$.

Source: derived here.
-/
theorem reader_scalar_two : reader = b := by
  rw [reader, boundary_formula, ← kernelZeroIsoSource_hom, ← cokernelZeroIsoTarget_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The actual original boundary readout is nonzero.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

The value $b(\overline1)=\overline2\ne0$ in $\mathbb Z/4$ proves the actual reader nonzero.

Source: derived here.
-/
theorem reader_nonzero : reader ≠ 0 := by
  rw [reader_scalar_two]
  intro hz
  have h := congrArg (fun q => q.hom (1 : ZMod 4)) hz
  norm_num [b, ModuleCat.hom_nsmul, ModuleCat.hom_id, ModuleCat.hom_zero] at h

/-- **The actual original native split-row boundary is nonzero.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

The proved nonzero original module readout shows $\partial\ne0$.

Source: derived here.
-/
theorem boundary_nonzero : boundary ≠ 0 := by
  intro hz
  apply reader_nonzero
  simp only [reader, hz, comp_zero, zero_comp]

/-- **The actual original boundary readout kills the nonzero element two.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

For $M=\mathbb Z/4$, $\overline2\ne0$ and $\operatorname{reader}(\partial)(\overline2)=0$.

Source: derived here.
-/
theorem reader_kills_nonzero_two :
    (2 : ZMod 4) ≠ 0 ∧ reader.hom (2 : ZMod 4) = 0 := by
  constructor
  · norm_num
  · rw [reader_scalar_two]
    norm_num [b, ModuleCat.hom_nsmul, ModuleCat.hom_id]

/-- **The actual original boundary module readout is not injective.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

The original nonzero element two and its killed image prove the reader noninjective.

Source: derived here.
-/
theorem reader_not_injective : ¬ Function.Injective reader.hom := by
  intro hr
  have h : reader.hom (2 : ZMod 4) = reader.hom 0 := by
    rw [reader_kills_nonzero_two.2, map_zero]
  exact reader_kills_nonzero_two.1 (hr h)

/-- **The actual native tensor functor kills the original scalar-two readout.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

For $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$ and the original map $b=2\cdot1_M$,
native additivity and the actual target relation $2T(M)=0$ give $T(b)=0$.

Source: derived here.
-/
theorem T_b_zero : T.map b = 0 := by
  rw [b, T.map_nsmul, T.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id, ModuleCat.hom_zero,
    LinearMap.nsmul_apply, LinearMap.id_apply, LinearMap.zero_apply]
  exact T_target_two_zero M x

/-- **The actual tensor image of the nonzero original boundary is zero.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

Native tensor functor maps preserve the two zero-arrow Isos. The actual original boundary
readout is killed, so its actual tensor image satisfies $T(\partial)=0$.

Source: derived here.
-/
theorem T_boundary_zero : T.map boundary = 0 := by
  let eK : kernel (0 : M ⟶ M) ≅ M := kernelZeroIsoSource
  let eL : cokernel (0 : M ⟶ M) ≅ M := cokernelZeroIsoTarget
  apply (cancel_epi (T.map eK.inv)).1
  apply (cancel_mono (T.map eL.hom)).1
  have h := congrArg T.map reader_scalar_two
  simpa only [reader, eK, eL, T.map_comp, T_b_zero, Category.assoc,
    comp_zero, zero_comp] using h

/-- **The actual target split-row boundary is zero after the nonflat coefficient functor.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $M=\mathbb Z/4$.
The original row is $M\to M\boxplus M\to M$ with its native biproduct splitting.
The actual coefficient diagram is $(0,\mathrm{snd};(2\cdot1_M);\mathrm{inl},0)$.
Write $\partial$ for its constructed boundary and $T=(\mathbb Z/2)\otimes_{\mathbb Z}-$
for the actual native nonflat coefficient functor; target splittings are derived by native mapping.

The original mapped splittings earn short exactness of both target rows.
Native kernel/cokernel comparisons on the original zero endpoint arrows are Isos,
so the derived additive-functor boundary square and $T(\partial)=0$ prove
$\partial_{T\psi}=0$. No exact-functor or desired boundary equality is an input.

Source: derived here.
-/
theorem actual_tensor_boundary_zero :
    originalDoubleKernelCokernelBoundary ((T.mapShortComplex).map ψ)
        (splitting.map T).shortExact (splitting.map T).shortExact = 0 := by
  letI : IsIso (kernelComparison ψ.τ₃ T) := by
    change IsIso (kernelComparison (0 : M ⟶ M) T)
    infer_instance
  letI : IsIso (cokernelComparison ψ.τ₁ T) := by
    change IsIso (cokernelComparison (0 : M ⟶ M) T)
    infer_instance
  apply (cancel_epi (kernelComparison ψ.τ₃ T)).1
  apply (cancel_mono (cokernelComparison ψ.τ₁ T)).1
  have h := originalSplitBoundary_additiveFunctor_square T ψ splitting splitting
  change kernelComparison ψ.τ₃ T ≫
      originalDoubleKernelCokernelBoundary ((T.mapShortComplex).map ψ)
        (splitting.map T).shortExact (splitting.map T).shortExact ≫
      cokernelComparison ψ.τ₁ T = T.map boundary at h
  rw [T_boundary_zero] at h
  simpa only [Category.assoc, comp_zero, zero_comp] using h

end OriginalSplitModFourBoundaryTensorLoss
