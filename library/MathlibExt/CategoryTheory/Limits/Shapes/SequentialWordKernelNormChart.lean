/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialWordLimitNormCoefficients
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodNormKernelCoherence

/-!
# Actual kernel charts for finite-word limit norms

The original endpoint operator acts on the actual finite-word kernel.
Its norm is characterized by the native kernel inclusion. When the original
left tower has zero limit, the already constructed native limit/kernel Iso
intertwines these actual operators and every finite norm. Composing the
forward refinement with the reverse kernel projection gives this norm,
including the zero repetition.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]
  (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
  (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
  (hw : ∀ i, u ≫ w i = w i ≫ t)

/-- **The original endpoint operator acts on the actual word kernel.**
For modules `M,N` over a ring, positive word `w` of length `d`, and
operators `t,u` with `u ≫ w i = w i ≫ t`, let
\[
 K\theta=K(t,u):\ker\rho_d\longrightarrow\ker\rho_d.
\]
It is the published finite coefficient kernel map on the actual original
endpoint arrows, rather than a new kernel model.

Source: the native finiteKernelMap for the original respecting coefficients. -/
def wordKernelEnd : kernel (finiteRelation M N t d w) ⟶
    kernel (finiteRelation M N t d w) :=
  finiteKernelMap t t d hd w w t u rfl (fun i => (hw i).symm)

/-- **The actual kernel operator retains its original ambient pair.**
For the preceding positive word over a ring and respecting endpoint maps,
\[
 K\theta\,\iota_d=\iota_d(t\times u).
\]
The arrow `ι_d` is the native inclusion into the original middle module.

Source: the published finiteKernelMap inclusion characteristic. -/
@[reassoc] theorem wordKernelEnd_ι :
    wordKernelEnd M N t u d hd w hw ≫ kernel.ι (finiteRelation M N t d w) =
      kernel.ι (finiteRelation M N t d w) ≫ PeriodTwo.pairMap t u := by
  exact finiteKernelMap_ι t t d hd w w t u rfl (fun i => (hw i).symm)

/-- **Every finite kernel norm retains the actual pair norm.**
For modules over a ring and the preceding respecting word data, every
`e,k : ℕ` satisfies
\[
 N_{e,k}(K\theta)\iota_d=\iota_d B_{e,k}(t,u).
\]
The exponent `e` need not equal the original word length `d`.

Source: actual operator naturality at the native kernel inclusion. -/
@[reassoc] theorem wordKernelNorm_ι (e k : ℕ) :
    normMap (wordKernelEnd M N t u d hd w hw) e k ≫
        kernel.ι (finiteRelation M N t d w) =
      kernel.ι (finiteRelation M N t d w) ≫ periodNormPair t u e k := by
  have h := normMap_naturality (wordKernelEnd M N t u d hd w hw)
    (PeriodTwo.pairMap t u) (kernel.ι (finiteRelation M N t d w))
    (wordKernelEnd_ι M N t u d hd w hw) e k
  simpa only [normMap_endpointPair] using h

/-- **The earned native kernel chart intertwines the original endpoint operators.**
For a positive word over a ring and respecting endpoint maps, assume
the actual left tower has zero limit. With
`E : limit A ≅ ker ρ_d` the existing native chart,
\[
 L\theta\,E=E\,K\theta.
\]
The chart is constructed from the original limit, not supplied as an
expected comparison isomorphism.

Source: the published finiteLimitKernelIso_naturality at the endpoint maps. -/
theorem wordLimitEnd_kernelIso
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    wordLimitEnd M N t u d hd w hw ≫
        (finiteLimitNativeKernelIso M N t d hd w hleft).hom =
      (finiteLimitNativeKernelIso M N t d hd w hleft).hom ≫
        wordKernelEnd M N t u d hd w hw := by
  exact finiteLimitKernelIso_naturality t t d hd w w t u rfl
    (fun i => (hw i).symm) hleft hleft

/-- **Every actual chosen-limit norm is carried by the earned kernel chart.**
For the preceding positive word over a ring, respecting operators, and
actual zero left limit, every `e,k : ℕ` has
\[
 N_{e,k}(L\theta)E=E\,N_{e,k}(K\theta).
\]
No square between norm maps or assumed kernel chart is required.

Source: native norm naturality on wordLimitEnd_kernelIso. -/
theorem wordLimitNorm_kernelIso
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) (e k : ℕ) :
    normMap (wordLimitEnd M N t u d hd w hw) e k ≫
        (finiteLimitNativeKernelIso M N t d hd w hleft).hom =
      (finiteLimitNativeKernelIso M N t d hd w hleft).hom ≫
        normMap (wordKernelEnd M N t u d hd w hw) e k := by
  exact normMap_naturality _ _ _ (wordLimitEnd_kernelIso M N t u d hd w hw hleft) e k

/-- **The forward refinement followed by the reverse kernel projection is the norm.**
For a positive word over a ring and actual respecting endpoint maps,
every repetition `k : ℕ`, including zero, satisfies
\[
 I_kP_k=N_{d,k}(K\theta):\ker\rho_d\longrightarrow\ker\rho_d.
\]
Both `I_k` and `P_k` are the actual native kernel maps; the identity
uses their original inclusion characteristics, without a left-limit hypothesis.

Source: the two actual refinement inclusions and wordKernelNorm_ι. -/
theorem refinementKernelMap_projection_norm (k : ℕ) :
    refinementKernelMap M N t d hd w k ≫
        refinementKernelProjection M N t u d hd w hw k =
      normMap (wordKernelEnd M N t u d hd w hw) d k := by
  apply (cancel_mono (kernel.ι (finiteRelation M N t d w))).1
  calc
    _ = refinementKernelMap M N t d hd w k ≫
        (refinementKernelProjection M N t u d hd w hw k ≫
          kernel.ι (finiteRelation M N t d w)) := Category.assoc _ _ _
    _ = refinementKernelMap M N t d hd w k ≫
        (kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
          periodNormPair t u d k) := by rw [refinementKernelProjection_ι]
    _ = (refinementKernelMap M N t d hd w k ≫
        kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k))) ≫
          periodNormPair t u d k := (Category.assoc _ _ _).symm
    _ = kernel.ι (finiteRelation M N t d w) ≫ periodNormPair t u d k := by
      rw [refinementKernelMap_ι]
    _ = _ := (wordKernelNorm_ι M N t u d hd w hw d k).symm

/-- **The actual limit chart records the reverse projection after forward refinement.**
For a positive word over a ring, respecting operators and an actual zero
left limit, every `k : ℕ` satisfies
\[
 E(I_kP_k)=N_{d,k}(L\theta)E.
\]
This compares the original chosen-limit operator with the original two
kernel arrows and includes the zero repetition.

Source: refinementKernelMap_projection_norm and the earned norm chart. -/
theorem wordLimitChart_refinement_projection
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) (k : ℕ) :
    (finiteLimitNativeKernelIso M N t d hd w hleft).hom ≫
        (refinementKernelMap M N t d hd w k ≫
          refinementKernelProjection M N t u d hd w hw k) =
      normMap (wordLimitEnd M N t u d hd w hw) d k ≫
        (finiteLimitNativeKernelIso M N t d hd w hleft).hom := by
  rw [refinementKernelMap_projection_norm]
  exact (wordLimitNorm_kernelIso M N t u d hd w hw hleft d k).symm

/-- **The actual kernel norm is the conjugate of the native chosen-limit norm.**
For a positive word over a ring, respecting operators and actual zero
left limit, the existing chart `E` gives, for every `e,k : ℕ`,
\[
 N_{e,k}(K\theta)=E^{-1}N_{e,k}(L\theta)E.
\]
The inverse is the actual field of the earned native chart.

Source: cancellation of E.hom in wordLimitNorm_kernelIso. -/
theorem wordKernelNorm_eq_limit_conjugate
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) (e k : ℕ) :
    normMap (wordKernelEnd M N t u d hd w hw) e k =
      (finiteLimitNativeKernelIso M N t d hd w hleft).inv ≫
        normMap (wordLimitEnd M N t u d hd w hw) e k ≫
          (finiteLimitNativeKernelIso M N t d hd w hleft).hom := by
  apply (cancel_epi (finiteLimitNativeKernelIso M N t d hd w hleft).hom).1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
    (wordLimitNorm_kernelIso M N t u d hd w hw hleft e k).symm

/-- **The native chosen-limit norm is the conjugate of the actual kernel norm.**
For a positive word over a ring, respecting operators and actual zero
left limit, the earned chart `E` gives, for every `e,k : ℕ`,
\[
 N_{e,k}(L\theta)=E\,N_{e,k}(K\theta)E^{-1}.
\]
Both norms act on their original native objects.

Source: cancellation of E.hom in the actual norm chart equation. -/
theorem wordLimitNorm_eq_kernel_conjugate
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) (e k : ℕ) :
    normMap (wordLimitEnd M N t u d hd w hw) e k =
      (finiteLimitNativeKernelIso M N t d hd w hleft).hom ≫
        normMap (wordKernelEnd M N t u d hd w hw) e k ≫
          (finiteLimitNativeKernelIso M N t d hd w hleft).inv := by
  apply (cancel_mono (finiteLimitNativeKernelIso M N t d hd w hleft).hom).1
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    wordLimitNorm_kernelIso M N t u d hd w hw hleft e k

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
