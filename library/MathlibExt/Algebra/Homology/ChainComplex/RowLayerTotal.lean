/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.FinitePrefixBicomplex
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! A single row total has the same cycle object as that row in the corresponding degree. -/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂
open scoped ZeroObject

namespace ChainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)

noncomputable def rowLayerBicomplex :
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  HomologicalComplex₂.flip ((rowLayer Q k).extend ComplexShape.embeddingDownNatToInt)

private lemma rowLayer_component_isZero {K : ChainComplex C ℤ}
    (hK : IsZero K) (p : ℤ) : IsZero (K.X p) := by
  apply (IsZero.iff_id_eq_zero (K.X p)).mpr
  have h : 𝟙 K = 0 := hK.eq_of_src _ _
  exact congrArg (fun f : K ⟶ K => f.f p) h

private lemma rowLayer_isZero_of_iso_target {X Y : C} (e : X ≅ Y)
    (hY : IsZero Y) : IsZero X := by
  apply (IsZero.iff_id_eq_zero X).mpr
  have h : e.hom ≫ 𝟙 Y ≫ e.inv = 0 := by
    rw [(IsZero.iff_id_eq_zero Y).mp hY, Limits.zero_comp, Limits.comp_zero]
  simpa only [Category.id_comp, Category.comp_id, Iso.hom_inv_id] using h

lemma rowLayerBicomplex_point_isZero (p q : ℤ) (hq : q ≠ (k : ℤ)) :
    IsZero (((rowLayerBicomplex Q k).X p).X q) := by
  rcases lt_or_ge q 0 with hq0 | hq0
  · have hK : IsZero (((rowLayer Q k).extend
        ComplexShape.embeddingDownNatToInt).X q) :=
      (rowLayer Q k).isZero_extend_X ComplexShape.embeddingDownNatToInt q (by
        intro n
        change (n : ℤ) ≠ q
        omega)
    exact rowLayer_component_isZero hK p
  · lift q to ℕ using hq0
    have hnat : q ≠ k := by omega
    have hK : IsZero ((rowLayer Q k).X q) := by
      change IsZero (rowLayerX Q k q)
      rw [rowLayerX_of_ne Q k q hnat]
      exact isZero_zero (ChainComplex C ℤ)
    exact rowLayer_isZero_of_iso_target (rowTermIso (rowLayer Q k) p q)
      (rowLayer_component_isZero hK p)

noncomputable def rowLayerRowIso :
    ((rowLayer Q k).extend ComplexShape.embeddingDownNatToInt).X (k : ℤ) ≅ Q.X k :=
  ((rowLayer Q k).extendXIso ComplexShape.embeddingDownNatToInt
    (rfl : ComplexShape.embeddingDownNatToInt.f k = (k : ℤ))).trans
      (eqToIso (rowLayerX_of_eq Q k k rfl))

noncomputable def rowLayerTermIso (p : ℤ) :
    ((rowLayerBicomplex Q k).X p).X (k : ℤ) ≅ (Q.X k).X p :=
  (HomologicalComplex.eval C (ComplexShape.down ℤ) p).mapIso (rowLayerRowIso Q k)

lemma rowLayer_vertical_d_zero (p : ℤ) :
    ((rowLayerBicomplex Q k).X p).d (k : ℤ) ((k : ℤ) - 1) = 0 := by
  cases k with
  | zero =>
    have hK : IsZero (((rowLayer Q 0).extend
        ComplexShape.embeddingDownNatToInt).X (-1)) :=
      (rowLayer Q 0).isZero_extend_X ComplexShape.embeddingDownNatToInt (-1) (by
        intro n
        change (n : ℤ) ≠ -1
        omega)
    have hd : ((rowLayer Q 0).extend ComplexShape.embeddingDownNatToInt).d 0 (-1) = 0 :=
      hK.eq_of_tgt _ _
    exact congrArg (fun f => f.f p) hd
  | succ k =>
    change (((rowLayer Q (k + 1)).extend ComplexShape.embeddingDownNatToInt).d
      ((k + 1 : ℕ) : ℤ) (((k + 1 : ℕ) : ℤ) - 1)).f p = 0
    have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hk]
    have hd : ((rowLayer Q (k + 1)).extend ComplexShape.embeddingDownNatToInt).d
        ((k + 1 : ℕ) : ℤ) (k : ℤ) = 0 := by
      rw [HomologicalComplex.extend_d_eq (K := rowLayer Q (k + 1))
        (e := ComplexShape.embeddingDownNatToInt) (i := k + 1) (j := k)
        (i' := ((k + 1 : ℕ) : ℤ)) (j' := (k : ℤ)) rfl rfl]
      simp only [rowLayer, ChainComplex.of_d, Limits.comp_zero, Limits.zero_comp]
      rfl
    exact congrArg (fun f => f.f p) hd

variable [(rowLayerBicomplex Q k).HasTotal (ComplexShape.down ℤ)]

noncomputable def rowLayerInclusion (p : ℤ) :
    (Q.X k).X p ⟶ ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).X (p + k) :=
  (rowLayerTermIso Q k p).inv ≫
    (rowLayerBicomplex Q k).ιTotal (ComplexShape.down ℤ) p (k : ℤ) (p + k) rfl

noncomputable def rowLayerProjection (p : ℤ) :
    ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).X (p + k) ⟶ (Q.X k).X p :=
  (rowLayerBicomplex Q k).totalDesc (c₁₂ := ComplexShape.down ℤ)
    (fun u v huv => if hv : v = (k : ℤ) then
      eqToHom (congrArg (fun v : ℤ => ((rowLayerBicomplex Q k).X u).X v) hv) ≫
        (rowLayerTermIso Q k u).hom ≫
          eqToHom (congrArg (Q.X k).X (by change u + v = p + k at huv; omega))
      else 0)

lemma rowLayerInclusion_comp_projection (p : ℤ) :
    rowLayerInclusion Q k p ≫ rowLayerProjection Q k p = 𝟙 _ := by
  simp only [rowLayerInclusion, rowLayerProjection, Category.assoc,
    HomologicalComplex₂.ι_totalDesc, dite_eq_left rfl, eqToHom_refl,
    Category.id_comp, Category.comp_id, Iso.inv_hom_id]

lemma rowLayerProjection_comp_inclusion (p : ℤ) :
    rowLayerProjection Q k p ≫ rowLayerInclusion Q k p = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext (K := rowLayerBicomplex Q k)
    (c₁₂ := ComplexShape.down ℤ)
  intro u v huv
  by_cases hv : v = (k : ℤ)
  · subst v
    have hu : u = p := by change u + (k : ℤ) = p + k at huv; omega
    subst u
    simp only [rowLayerInclusion, rowLayerProjection,
      HomologicalComplex₂.ι_totalDesc_assoc, dite_eq_left rfl, eqToHom_refl,
      Category.id_comp, Category.comp_id, Iso.hom_inv_id_assoc]
  · exact (rowLayerBicomplex_point_isZero Q k u v hv).eq_of_src _ _

noncomputable def rowLayerDegreeIso (p : ℤ) :
    (Q.X k).X p ≅ ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).X (p + k) where
  hom := rowLayerInclusion Q k p
  inv := rowLayerProjection Q k p
  hom_inv_id := rowLayerInclusion_comp_projection Q k p
  inv_hom_id := rowLayerProjection_comp_inclusion Q k p

lemma rowLayer_ιTotal_d (p : ℤ) :
    (rowLayerBicomplex Q k).ιTotal (ComplexShape.down ℤ) p (k : ℤ) (p + k) rfl ≫
        ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).d (p + k) (p - 1 + k) =
      (((rowLayer Q k).extend ComplexShape.embeddingDownNatToInt).X (k : ℤ)).d p (p - 1) ≫
        (rowLayerBicomplex Q k).ιTotal (ComplexShape.down ℤ) (p - 1) (k : ℤ)
          (p - 1 + k) rfl := by
  let B := rowLayerBicomplex Q k
  have h₁ : B.d₁ (ComplexShape.down ℤ) p (k : ℤ) (p - 1 + k) =
      (((rowLayer Q k).extend ComplexShape.embeddingDownNatToInt).X (k : ℤ)).d p (p - 1) ≫
        B.ιTotal (ComplexShape.down ℤ) (p - 1) (k : ℤ) (p - 1 + k) rfl := by
    rw [HomologicalComplex₂.d₁_eq (K := B) (c₁₂ := ComplexShape.down ℤ)
      (i₁ := p) (i₁' := p - 1) (by simp only [ComplexShape.down_Rel]; omega)
      (k : ℤ) (p - 1 + k) rfl]
    change (1 : ℤˣ) • _ = _
    exact one_smul (ℤˣ) _
  have h₂ : B.d₂ (ComplexShape.down ℤ) p (k : ℤ) (p - 1 + k) = 0 := by
    rw [HomologicalComplex₂.d₂_eq (K := B) (c₁₂ := ComplexShape.down ℤ)
      (i₁ := p) (i₂ := (k : ℤ)) (i₂' := (k : ℤ) - 1)
      (by simp only [ComplexShape.down_Rel]; omega) (p - 1 + k)
      (by change p + ((k : ℤ) - 1) = p - 1 + k; omega)]
    rw [rowLayer_vertical_d_zero Q k p, Limits.zero_comp, smul_zero]
  change B.ιTotal (ComplexShape.down ℤ) p (k : ℤ) (p + k) rfl ≫
      (B.D₁ (ComplexShape.down ℤ) (p + k) (p - 1 + k) +
        B.D₂ (ComplexShape.down ℤ) (p + k) (p - 1 + k)) = _
  rw [Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁ (K := B) (c₁₂ := ComplexShape.down ℤ)
      (p + k) (p - 1 + k) p (k : ℤ) rfl,
    HomologicalComplex₂.ι_D₂ (K := B) (c₁₂ := ComplexShape.down ℤ)
      (p + k) (p - 1 + k) p (k : ℤ) rfl, h₁, h₂]
  exact add_zero _

lemma rowLayerInclusion_d (p : ℤ) :
    rowLayerInclusion Q k p ≫
        ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).d (p + k) (p - 1 + k) =
      (Q.X k).d p (p - 1) ≫ rowLayerInclusion Q k (p - 1) := by
  dsimp only [rowLayerInclusion]
  rw [Category.assoc, rowLayer_ιTotal_d]
  change (rowLayerRowIso Q k).inv.f p ≫
      ((((rowLayer Q k).extend ComplexShape.embeddingDownNatToInt).X (k : ℤ)).d p (p - 1) ≫
        (rowLayerBicomplex Q k).ιTotal (ComplexShape.down ℤ) (p - 1) (k : ℤ) (p - 1 + k) rfl) =
    (Q.X k).d p (p - 1) ≫ ((rowLayerRowIso Q k).inv.f (p - 1) ≫
      (rowLayerBicomplex Q k).ιTotal (ComplexShape.down ℤ) (p - 1) (k : ℤ) (p - 1 + k) rfl)
  erw [← Category.assoc, (rowLayerRowIso Q k).inv.comm p (p - 1), Category.assoc]

lemma rowLayerProjection_d (p : ℤ) :
    rowLayerProjection Q k p ≫ (Q.X k).d p (p - 1) =
      ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).d (p + k) (p - 1 + k) ≫
        rowLayerProjection Q k (p - 1) := by
  haveI : IsIso (rowLayerInclusion Q k (p - 1)) := by
    change IsIso ((rowLayerDegreeIso Q k (p - 1)).hom)
    infer_instance
  apply (cancel_mono (rowLayerInclusion Q k (p - 1))).1
  rw [Category.assoc, ← rowLayerInclusion_d, ← Category.assoc,
    rowLayerProjection_comp_inclusion, Category.id_comp, Category.assoc,
    rowLayerProjection_comp_inclusion, Category.comp_id]

noncomputable def rowLayerCycleMap (p : ℤ) :
    (Q.X k).cycles p ⟶ ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).cycles (p + k) :=
  ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).liftCycles (i := p + k)
    ((Q.X k).iCycles p ≫ rowLayerInclusion Q k p) (p - 1 + k)
    ((ComplexShape.down ℤ).next_eq' (by simp only [ComplexShape.down_Rel]; omega))
    (by rw [Category.assoc, rowLayerInclusion_d, ← Category.assoc,
      (Q.X k).iCycles_d p (p - 1), Limits.zero_comp])

@[reassoc] lemma rowLayerCycleMap_iCycles (p : ℤ) :
    rowLayerCycleMap Q k p ≫
        ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).iCycles (p + k) =
      (Q.X k).iCycles p ≫ rowLayerInclusion Q k p := by
  simp only [rowLayerCycleMap, HomologicalComplex.liftCycles_i]

noncomputable def rowLayerCycleInv (p : ℤ) :
    ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).cycles (p + k) ⟶ (Q.X k).cycles p :=
  (Q.X k).liftCycles (i := p)
    (((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).iCycles (p + k) ≫
      rowLayerProjection Q k p) (p - 1)
    ((ComplexShape.down ℤ).next_eq' (by simp only [ComplexShape.down_Rel]; omega))
    (by rw [Category.assoc, rowLayerProjection_d, ← Category.assoc,
      ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).iCycles_d (p + k) (p - 1 + k),
      Limits.zero_comp])

@[reassoc] lemma rowLayerCycleInv_iCycles (p : ℤ) :
    rowLayerCycleInv Q k p ≫ (Q.X k).iCycles p =
      ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).iCycles (p + k) ≫
        rowLayerProjection Q k p := by
  simp only [rowLayerCycleInv, HomologicalComplex.liftCycles_i]

noncomputable def rowLayerCyclesIso (p : ℤ) :
    (Q.X k).cycles p ≅ ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).cycles (p + k) where
  hom := rowLayerCycleMap Q k p
  inv := rowLayerCycleInv Q k p
  hom_inv_id := by
    apply (cancel_mono ((Q.X k).iCycles p)).1
    rw [Category.assoc, rowLayerCycleInv_iCycles, ← Category.assoc,
      rowLayerCycleMap_iCycles, Category.assoc, rowLayerInclusion_comp_projection,
      Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).iCycles (p + k))).1
    rw [Category.assoc, rowLayerCycleMap_iCycles, ← Category.assoc,
      rowLayerCycleInv_iCycles, Category.assoc, rowLayerProjection_comp_inclusion,
      Category.comp_id, Category.id_comp]

/-- Row cycles surject onto the corresponding single-layer homology.

Let \(C\) be abelian and
\(Q\in\operatorname{ChainComplex}(\operatorname{ChainComplex}(C,\mathbb Z),\mathbb N)\),
\(k\in\mathbb N\), and \(p\in\mathbb Z\). Form \(L_kQ\) by placing \(Q_k\) in row
\(k\), extending by zero and flipping, with its actual total.
For any complex \(K\), write \(Z_j(K):=K.\operatorname{cycles}(j)\) and
\(i_j(K):=K.\operatorname{iCycles}(j):Z_j(K)\to K_j\) for its degree-\(j\) cycle inclusion.
The surviving-summand inclusion \(\iota_{k,p}:=\mathrm{rowLayerInclusion}\ Q\ k\ p\)
induces \(c_{k,p}:=\mathrm{rowLayerCycleMap}\ Q\ k\ p:Z_p(Q_k)\to
Z_{p+k}(\operatorname{Tot}L_kQ)\), characterized by
\(c_{k,p};i_{p+k}(\operatorname{Tot}L_kQ)=i_p(Q_k);\iota_{k,p}\).
For the native homology projection \(\pi\), the composite \(c_{k,p};\pi\) is epic.
The degree shift is \(p\mapsto p+k\). -/
theorem rowLayerCycleMap_homologyπ_epi (p : ℤ) :
    Epi (rowLayerCycleMap Q k p ≫
      ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homologyπ (p + k)) := by
  haveI : IsIso (rowLayerCycleMap Q k p) := by
    change IsIso ((rowLayerCyclesIso Q k p).hom)
    infer_instance
  infer_instance

end ChainComplex
