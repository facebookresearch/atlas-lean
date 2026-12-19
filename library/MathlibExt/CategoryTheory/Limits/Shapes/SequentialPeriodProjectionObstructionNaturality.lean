/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodProjectionKernelCokernelTransport

/-!
# Actual coefficient maps on reverse-projection obstructions

The original two endpoint squares earn the reverse-projection square.
Native kernel and cokernel maps then act on the actual obstructions. Their
limit-norm comparisons are natural in these same original coefficients:
the source chart follows from the native degree-zero projection and the
target chart is the existing inverse limit/kernel naturality law.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]

private theorem projection_source_chart_π
    (M N : ModuleCat.{vM} R) (t : M ⟶ M) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    ((refinementKernelIso M N t d hd w k hk hleft).symm ≪≫
      (finiteLimitNativeKernelIso M N t d hd w hleft).symm).hom ≫
        limit.π (finiteTower M N t d hd w) (op 0) =
      kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k)) := by
  have hi : (refinementKernelIso M N t d hd w k hk hleft).inv ≫
      kernel.ι (finiteRelation M N t d w) =
        kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k)) := by
    apply (cancel_epi (refinementKernelIso M N t d hd w k hk hleft).hom).1
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      (refinementKernelIso_hom_ι M N t d hd w k hk hleft).symm
  change ((refinementKernelIso M N t d hd w k hk hleft).inv ≫
      (finiteLimitNativeKernelIso M N t d hd w hleft).inv) ≫ _ = _
  calc
    _ = (refinementKernelIso M N t d hd w k hk hleft).inv ≫
        ((finiteLimitNativeKernelIso M N t d hd w hleft).inv ≫
          limit.π (finiteTower M N t d hd w) (op 0)) := Category.assoc _ _ _
    _ = (refinementKernelIso M N t d hd w k hk hleft).inv ≫
        kernel.ι (finiteRelation M N t d w) := by rw [finiteLimitNativeKernelIso_inv_π_zero]
    _ = _ := hi

/-- **Original coefficient maps carry the actual refined source chart.**
For modules over a ring, positive words `w,w'`, original intertwiners
`a,b`, positive repetition and actual zero left limits, let
`p = I_k⁻¹E⁻¹` and `p' = I'_k⁻¹E'⁻¹`. Then
\[
 K_k(a,b)p'=p\lim T(a,b).
\]
Only the original `t,a` and word squares are needed. The native degree-zero
projection is monic through the earned limit/kernel chart.

Source: the two actual source-chart projections and native limMap naturality. -/
theorem projectionSourceLimitChart_naturality
    {M N M' N' : ModuleCat.{vM} R} (t : M ⟶ M) (t' : M' ⟶ M')
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) (k : ℕ) (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t)))
    (hleft' : IsZero (limit (PeriodTwo.leftTower M' t'))) :
    repeatedWordKernelCoefficientMap t t' d hd w w' a b ht hw k ≫
        ((refinementKernelIso M' N' t' d hd w' k hk hleft').symm ≪≫
          (finiteLimitNativeKernelIso M' N' t' d hd w' hleft').symm).hom =
      ((refinementKernelIso M N t d hd w k hk hleft).symm ≪≫
        (finiteLimitNativeKernelIso M N t d hd w hleft).symm).hom ≫
          limMap (finiteTowerMap t t' d hd w w' a b ht hw) := by
  let p := (refinementKernelIso M N t d hd w k hk hleft).symm ≪≫
    (finiteLimitNativeKernelIso M N t d hd w hleft).symm
  let p' := (refinementKernelIso M' N' t' d hd w' k hk hleft').symm ≪≫
    (finiteLimitNativeKernelIso M' N' t' d hd w' hleft').symm
  let μ := finiteTowerMap t t' d hd w w' a b ht hw
  have hp := projection_source_chart_π M N t d hd w k hk hleft
  have hp' := projection_source_chart_π M' N' t' d hd w' k hk hleft'
  letI : Mono (limit.π (finiteTower M' N' t' d hd w') (op 0)) := by
    rw [← finiteLimitNativeKernelIso_hom_ι M' N' t' d hd w' hleft']
    infer_instance
  change repeatedWordKernelCoefficientMap t t' d hd w w' a b ht hw k ≫ p'.hom =
    p.hom ≫ limMap μ
  apply (cancel_mono (limit.π (finiteTower M' N' t' d hd w') (op 0))).1
  calc
    _ = repeatedWordKernelCoefficientMap t t' d hd w w' a b ht hw k ≫
        (p'.hom ≫ limit.π (finiteTower M' N' t' d hd w') (op 0)) := Category.assoc _ _ _
    _ = repeatedWordKernelCoefficientMap t t' d hd w w' a b ht hw k ≫
        kernel.ι (finiteRelation M' N' t' (d * k) (repeatedWord hd w' k)) := by rw [hp']
    _ = kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
        PeriodTwo.pairMap a b := repeatedWordKernelCoefficientMap_ι t t' d hd w w' a b ht hw k
    _ = (p.hom ≫ limit.π (finiteTower M N t d hd w) (op 0)) ≫
        PeriodTwo.pairMap a b := by rw [hp]
    _ = p.hom ≫ (limit.π (finiteTower M N t d hd w) (op 0) ≫
        PeriodTwo.pairMap a b) := Category.assoc _ _ _
    _ = p.hom ≫ (limMap μ ≫ limit.π (finiteTower M' N' t' d hd w') (op 0)) := by
      exact (congrArg (fun f => p.hom ≫ f) (limMap_π μ (op 0))).symm
    _ = _ := (Category.assoc _ _ _).symm

section Coefficients

variable {M N M' N' : ModuleCat.{vM} R}
  (t : M ⟶ M) (t' : M' ⟶ M') (u : N ⟶ N) (u' : N' ⟶ N')
  (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
  (hwu : ∀ i, u ≫ w i = w i ≫ t) (hwu' : ∀ i, u' ≫ w' i = w' i ≫ t')
  (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
  (hu : u ≫ b = b ≫ u') (hw : ∀ i, w i ≫ a = b ≫ w' i) (k : ℕ)

local notation "P₀" => refinementKernelProjection M N t u d hd w hwu k
local notation "P₁" => refinementKernelProjection M' N' t' u' d hd w' hwu' k
local notation "μ" => finiteTowerMap t t' d hd w w' a b ht hw
local notation "ν" => limMap μ
local notation "n₀" => normMap (wordLimitEnd M N t u d hd w hwu) d k
local notation "n₁" => normMap (wordLimitEnd M' N' t' u' d hd w' hwu') d k

/-- **Original endpoint coefficients act on the actual projection kernel.**
For modules over a ring, positive words and original `a,b` respecting both
endpoint operators and the words, every repetition `k : ℕ` has
\[
 \ker P_k\longrightarrow\ker P'_k.
\]
The native kernel map uses `K_k(a,b)` and `K(a,b)` on the earned reverse
projection square. It includes repetition zero and assumes no kernel model.

Source: native kernel.map on refinementKernelProjection_coefficients. -/
def projectionCoefficientKernelMap : kernel P₀ ⟶ kernel P₁ :=
  kernel.map P₀ P₁ (repeatedWordKernelCoefficientMap t t' d hd w w' a b ht hw k)
    (finiteKernelMap t t' d hd w w' a b ht hw)
    (refinementKernelProjection_coefficients t t' u u' d hd w w' hwu hwu' a b ht hu hw k).symm

/-- **The actual kernel coefficient retains the original refined coefficient map.**
For the preceding positive words and original endpoint intertwiners,
\[
 K_P(a,b)\iota_{P'}=\iota_P K_k(a,b).
\]
This is the native inclusion equation on the original projection kernels,
valid for every repetition including zero.

Source: the native kernel lift characteristic. -/
@[reassoc] theorem projectionCoefficientKernelMap_ι :
    projectionCoefficientKernelMap t t' u u' d hd w w' hwu hwu' a b ht hu hw k ≫
        kernel.ι P₁ = kernel.ι P₀ ≫
          repeatedWordKernelCoefficientMap t t' d hd w w' a b ht hw k := by
  simp only [projectionCoefficientKernelMap, kernel.map, kernel.lift_ι]

/-- **Original endpoint coefficients act on the actual projection cokernel.**
For positive words over a ring and original `a,b` respecting both endpoint
operators and the word components, every `k : ℕ` has
\[
 \operatorname{coker}P_k\longrightarrow\operatorname{coker}P'_k.
\]
The native cokernel map uses the same earned projection square, with the
actual original base and refined kernel coefficients.

Source: native cokernel.map on the actual reverse-projection square. -/
def projectionCoefficientCokernelMap : cokernel P₀ ⟶ cokernel P₁ :=
  cokernel.map P₀ P₁ (repeatedWordKernelCoefficientMap t t' d hd w w' a b ht hw k)
    (finiteKernelMap t t' d hd w w' a b ht hw)
    (refinementKernelProjection_coefficients t t' u u' d hd w w' hwu hwu' a b ht hu hw k).symm

/-- **The actual cokernel coefficient retains its original quotient equation.**
For the preceding positive words and original endpoint intertwiners,
\[
 \pi_P Q_P(a,b)=K(a,b)\pi_{P'}.
\]
This equation is on the native original cokernels, with no chosen
representatives or assumed norm-comparison square.

Source: the native cokernel descent characteristic. -/
@[reassoc] theorem projectionCoefficientCokernelMap_π :
    cokernel.π P₀ ≫
        projectionCoefficientCokernelMap t t' u u' d hd w w' hwu hwu' a b ht hu hw k =
      finiteKernelMap t t' d hd w w' a b ht hw ≫ cokernel.π P₁ := by
  simp only [projectionCoefficientCokernelMap, cokernel.map, cokernel.π_desc]

/-- **The actual kernel/limit-norm comparison is natural in the original coefficients.**
For positive words over a ring, original `a,b` respecting both endpoint
operators and the words, positive repetition and actual zero left limits,
\[
 K_P(a,b)\chi'_K=\chi_K\ker(\lim T(a,b)).
\]
On the right, native kernel.map uses the same limit map on both sides of
the earned norm square. The actual source-chart naturality proves the result.

Source: native inclusion extensionality and projectionSourceLimitChart_naturality. -/
theorem projectionKernelLimitNormIso_naturality (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t)))
    (hleft' : IsZero (limit (PeriodTwo.leftTower M' t'))) :
    projectionCoefficientKernelMap t t' u u' d hd w w' hwu hwu' a b ht hu hw k ≫
        (refinementProjectionKernelLimitNormIso M' N' t' u' d hd w' hwu' k hk hleft').hom =
      (refinementProjectionKernelLimitNormIso M N t u d hd w hwu k hk hleft).hom ≫
        kernel.map n₀ n₁ ν ν
          (wordLimitNorm_naturality t t' u u' d hd w w' hwu hwu' a b ht hu hw d k) := by
  apply (cancel_mono (kernel.ι n₁)).1
  have h := congrArg (fun f => kernel.ι P₀ ≫ f)
    (projectionSourceLimitChart_naturality t t' d hd w w' a b ht hw k hk hleft hleft')
  simpa only [Category.assoc, projectionCoefficientKernelMap_ι_assoc,
    refinementProjectionKernelLimitNormIso_hom_ι,
    refinementProjectionKernelLimitNormIso_hom_ι_assoc,
    kernel.map, kernel.lift_ι, Iso.trans_hom, Iso.symm_hom] using h

/-- **The actual cokernel/limit-norm comparison is natural in the original coefficients.**
For the preceding positive words and endpoint intertwiners, positive
repetition and actual zero left limits,
\[
 Q_P(a,b)\chi'_Q=\chi_Q\operatorname{coker}(\lim T(a,b)).
\]
Native cokernel.map uses the same actual limit map on the earned norm
square. The existing inverse limit/kernel naturality gives the target chart.

Source: native quotient extensionality and finiteLimitKernelIso_inv_naturality. -/
theorem projectionCokernelLimitNormIso_naturality (hk : 0 < k)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t)))
    (hleft' : IsZero (limit (PeriodTwo.leftTower M' t'))) :
    projectionCoefficientCokernelMap t t' u u' d hd w w' hwu hwu' a b ht hu hw k ≫
        (refinementProjectionCokernelLimitNormIso M' N' t' u' d hd w' hwu' k hk hleft').hom =
      (refinementProjectionCokernelLimitNormIso M N t u d hd w hwu k hk hleft).hom ≫
        cokernel.map n₀ n₁ ν ν
          (wordLimitNorm_naturality t t' u u' d hd w w' hwu hwu' a b ht hu hw d k) := by
  apply (cancel_epi (cokernel.π P₀)).1
  have h := congrArg (fun f => f ≫ cokernel.π n₁)
    (finiteLimitKernelIso_inv_naturality t t' d hd w w' a b ht hw hleft hleft')
  simpa only [Category.assoc, projectionCoefficientCokernelMap_π_assoc,
    refinementProjectionCokernelLimitNormIso_π_hom,
    refinementProjectionCokernelLimitNormIso_π_hom_assoc,
    cokernel.map, cokernel.π_desc] using h

end Coefficients

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
