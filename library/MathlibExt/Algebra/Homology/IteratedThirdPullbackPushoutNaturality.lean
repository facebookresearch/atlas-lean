/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IteratedThirdKernelProductGrouping
public import MathlibExt.Algebra.Homology.IteratedThirdCokernelCoproductGrouping

/-!
# Four original coefficients retain the actual third pullback and pushout models

The native pullback map uses the first-pair kernel coefficient, the third
single-kernel coefficient and the original common-source map. The dual
pushout map uses the first-pair and third-cokernel coefficients. Actual
total-inclusion/projection characteristics earn the model squares, with
no supplied model naturality or global limit-preservation hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {X Y Z T X' Y' Z' T' : C}

/-- The first native pullback projection retains the actual original total inclusion. -/
@[reassoc (attr := simp)]
theorem iteratedThirdKernelPullbackIso_fst_ι (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    [HasPullback (jointKernelι b c) (kernel.ι e)] :
    (iteratedThirdKernelPullbackIso b c e).hom ≫
        pullback.fst (jointKernelι b c) (kernel.ι e) ≫ jointKernelι b c =
      iteratedThirdKernelι b c e :=
  iteratedThirdKernelPullbackIso_ι b c e

/-- The second native pullback projection keeps the same original common source. -/
@[reassoc (attr := simp)]
theorem iteratedThirdKernelPullbackIso_snd_ι (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    [HasPullback (jointKernelι b c) (kernel.ι e)] :
    (iteratedThirdKernelPullbackIso b c e).hom ≫
        pullback.snd (jointKernelι b c) (kernel.ι e) ≫ kernel.ι e =
      iteratedThirdKernelι b c e := by
  change (iteratedThirdKernelPullbackIso b c e).hom ≫
    (pullback.snd (jointKernelι b c) (kernel.ι e) ≫ kernel.ι e) = _
  rw [← kernelPullbackι_snd (prod.lift b c) e]
  exact iteratedThirdKernelPullbackIso_ι b c e

/-- Four actual original coefficients retain the native third pullback model square. -/
theorem iteratedThirdKernelPullbackIso_naturality
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    (b' : X' ⟶ Y') (c' : X' ⟶ Z') (e' : X' ⟶ T')
    [HasPullback (jointKernelι b c) (kernel.ι e)]
    [HasPullback (jointKernelι b' c') (kernel.ι e')]
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') (he : e ≫ t = u ≫ e') :
    (iteratedThirdKernelPullbackIso b c e).hom ≫
      pullback.map (jointKernelι b c) (kernel.ι e) (jointKernelι b' c') (kernel.ι e')
        (jointKernelMap b c b' c' u v w hb hc) (kernel.map e e' u t he) u
        (jointKernelMap_ι b c b' c' u v w hb hc).symm
        (by simp only [kernel.map, kernel.lift_ι]) =
      iteratedThirdKernelMap b c e b' c' e' u v w t hb hc he ≫
        (iteratedThirdKernelPullbackIso b' c' e').hom := by
  apply pullback.hom_ext
  · apply (cancel_mono (jointKernelι b' c')).mp
    simp only [Category.assoc, pullback.map, pullback.lift_fst_assoc,
      jointKernelMap_ι, iteratedThirdKernelPullbackIso_fst_ι,
      iteratedThirdKernelPullbackIso_fst_ι_assoc, iteratedThirdKernelMap_ι]
  · apply (cancel_mono (kernel.ι e')).mp
    simp only [Category.assoc, pullback.map, pullback.lift_snd_assoc,
      kernel.map, kernel.lift_ι, iteratedThirdKernelPullbackIso_snd_ι,
      iteratedThirdKernelPullbackIso_snd_ι_assoc, iteratedThirdKernelMap_ι]

/-- Four original image coefficients retain the actual native third pushout model square. -/
theorem iteratedThirdCokernelPushoutIso_naturality
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    (b' : Y' ⟶ X') (c' : Z' ⟶ X') (e' : T' ⟶ X')
    [HasPushout (jointCokernelπ b c) (cokernel.π e)]
    [HasPushout (jointCokernelπ b' c') (cokernel.π e')]
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') (he : e ≫ u = t ≫ e') :
    iteratedThirdCokernelMap b c e b' c' e' u v w t hb hc he ≫
        (iteratedThirdCokernelPushoutIso b' c' e').hom =
      (iteratedThirdCokernelPushoutIso b c e).hom ≫
        pushout.map (jointCokernelπ b c) (cokernel.π e)
          (jointCokernelπ b' c') (cokernel.π e')
          (jointCokernelMap b c b' c' u v w hb hc) (cokernel.map e e' t u he) u
          (jointCokernelπ_map b c b' c' u v w hb hc)
          (by simp only [cokernel.map, cokernel.π_desc]) := by
  apply iteratedThirdCokernel_hom_ext b c e
  calc
    iteratedThirdCokernelπ b c e ≫
        (iteratedThirdCokernelMap b c e b' c' e' u v w t hb hc he ≫
          (iteratedThirdCokernelPushoutIso b' c' e').hom) =
        u ≫ cokernelPushoutπ (coprod.desc b' c') e' := by
      rw [← Category.assoc, iteratedThirdCokernelπ_map, Category.assoc,
        iteratedThirdCokernelπ_pushoutIso]
    _ = cokernelPushoutπ (coprod.desc b c) e ≫
        pushout.map (jointCokernelπ b c) (cokernel.π e)
          (jointCokernelπ b' c') (cokernel.π e')
          (jointCokernelMap b c b' c' u v w hb hc) (cokernel.map e e' t u he) u
          (jointCokernelπ_map b c b' c' u v w hb hc)
          (by simp only [cokernel.map, cokernel.π_desc]) := by
      symm
      rw [cokernelPushoutπ, Category.assoc, pushout.map, pushout.inl_desc,
        ← Category.assoc, jointCokernelπ_map, Category.assoc]
      rfl
    _ = iteratedThirdCokernelπ b c e ≫
        ((iteratedThirdCokernelPushoutIso b c e).hom ≫
          pushout.map (jointCokernelπ b c) (cokernel.π e)
            (jointCokernelπ b' c') (cokernel.π e')
            (jointCokernelMap b c b' c' u v w hb hc) (cokernel.map e e' t u he) u
            (jointCokernelπ_map b c b' c' u v w hb hc)
            (by simp only [cokernel.map, cokernel.π_desc])) := by
      rw [← Category.assoc, iteratedThirdCokernelπ_pushoutIso]

end CategoryTheory.Limits.JointEquations
