/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoKernelModel
public meta import Mathlib.Tactic

/-!
# Naturality of the actual period-two kernel model

Maps \(a:M\to M'\), \(b:N\to N'\) commuting with the original endomorphisms
and both word maps give an actual map of triangular towers and of their
finite-relation kernels. The constructed limit-to-kernel and kernel-to-limit
maps commute with these actual maps.

The two homogeneous left limits must be zero for the inverse model. This is
an explicit structural hypothesis; no outcome isomorphism or expected
naturality square is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodTwo

variable {R : Type uR} [Ring R]

/-- **Actual pair map between original middle modules.** For linear
maps \(a:M\to M'\), \(b:N\to N'\), map \((m,c)\) to \((a(m),b(c))\).
The modules and their carrier universe are otherwise arbitrary.

Source: derived here. -/
def pairMap {M N M' N' : ModuleCat.{vM} R} (a : M ⟶ M') (b : N ⟶ N') :
    middle M N ⟶ middle M' N' :=
  ModuleCat.ofHom
    { toFun := fun z => (a.hom z.1, b.hom z.2)
      map_add' := by
        intro x y
        apply Prod.ext
        · exact a.hom.map_add _ _
        · exact b.hom.map_add _ _
      map_smul' := by
        intro r x
        apply Prod.ext
        · exact a.hom.map_smul _ _
        · exact b.hom.map_smul _ _ }

/-- **Actual triangular tower map.** Suppose \(ta=at'\) and
\(w_i a=bw'_i\) for \(i=0,1\), in categorical composition notation.
The constant pair maps then intertwine every actual triangular successor map.

Source: derived here. -/
def towerMap {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (w₀ w₁ : N ⟶ M) (w₀' w₁' : N' ⟶ M')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (h₀ : w₀ ≫ a = b ≫ w₀') (h₁ : w₁ ≫ a = b ≫ w₁') :
    tower M N t w₀ w₁ ⟶ tower M' N' t' w₀' w₁' :=
  NatTrans.ofOpSequence (fun _ => pairMap a b) (fun n => by
    rw [tower_step, tower_step]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · change a.hom (t.hom z.1 + (word w₀ w₁ n).hom z.2) =
        t'.hom (a.hom z.1) + (word w₀' w₁' n).hom (b.hom z.2)
      have hta := congrArg (fun f : M ⟶ M' => f.hom z.1) ht
      have hwa := congrArg (fun f : N ⟶ M' => f.hom z.2) h₀
      have hwb := congrArg (fun f : N ⟶ M' => f.hom z.2) h₁
      change a.hom (t.hom z.1) = t'.hom (a.hom z.1) at hta
      change a.hom (w₀.hom z.2) = w₀'.hom (b.hom z.2) at hwa
      change a.hom (w₁.hom z.2) = w₁'.hom (b.hom z.2) at hwb
      by_cases hn : n % 2 = 0
      · simp only [word, if_pos hn, map_add, hta, hwa]
      · simp only [word, if_neg hn, map_add, hta, hwb]
    · rfl)

/-- **The finite-relation square is earned.** Under the same actual
endomorphism and word commutation hypotheses, the pair map intertwines
\((1-t^2)m-(w_0+w_1t)c\) with the target relation and the original \(a\).

Source: derived here. -/
theorem relation_pairMap {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (w₀ w₁ : N ⟶ M) (w₀' w₁' : N' ⟶ M')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (h₀ : w₀ ≫ a = b ≫ w₀') (h₁ : w₁ ≫ a = b ≫ w₁') :
    pairMap a b ≫ relation M' N' t' w₀' w₁' = relation M N t w₀ w₁ ≫ a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hta : ∀ m, t'.hom (a.hom m) = a.hom (t.hom m) := by
    intro m
    exact (congrArg (fun f : M ⟶ M' => f.hom m) ht).symm
  have hwa : ∀ c, w₀'.hom (b.hom c) = a.hom (w₀.hom c) := by
    intro c
    exact (congrArg (fun f : N ⟶ M' => f.hom c) h₀).symm
  have hwb : ∀ c, w₁'.hom (b.hom c) = a.hom (w₁.hom c) := by
    intro c
    exact (congrArg (fun f : N ⟶ M' => f.hom c) h₁).symm
  change a.hom z.1 - t'.hom (t'.hom (a.hom z.1)) - w₀'.hom (b.hom z.2) -
    t'.hom (w₁'.hom (b.hom z.2)) =
    a.hom (z.1 - t.hom (t.hom z.1) - w₀.hom z.2 - t.hom (w₁.hom z.2))
  rw [hta, hta, hwa, hwb, hta]
  simp only [map_sub]

/-- **Actual map between finite-relation kernels.** Under the same
structural commutation hypotheses, restrict the original pair map to the
actual relation submodules. The earned relation square supplies membership.

Source: derived here. -/
def kernelMap {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (w₀ w₁ : N ⟶ M) (w₀' w₁' : N' ⟶ M')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (h₀ : w₀ ≫ a = b ≫ w₀') (h₁ : w₁ ≫ a = b ≫ w₁') :
    kernelModule M N t w₀ w₁ ⟶ kernelModule M' N' t' w₀' w₁' :=
  ModuleCat.ofHom
    { toFun := fun z => ⟨(pairMap a b).hom z.val, by
        have he := congrArg
          (fun f : middle M N ⟶ M' => f.hom z.val)
          (relation_pairMap t t' w₀ w₁ w₀' w₁' a b ht h₀ h₁)
        change (relation M' N' t' w₀' w₁').hom ((pairMap a b).hom z.val) =
          a.hom ((relation M N t w₀ w₁).hom z.val) at he
        rw [z.property, map_zero] at he
        exact he⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact (pairMap a b).hom.map_add _ _
      map_smul' := by
        intro r x
        apply Subtype.ext
        exact (pairMap a b).hom.map_smul _ _ }

/-- **Kernel inclusion transport.** Including the actual target kernel
pair after its map equals inclusion of the source pair followed by the
original pair map, with all structural maps retained.

Source: derived here. -/
@[reassoc]
theorem kernelMap_even {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (w₀ w₁ : N ⟶ M) (w₀' w₁' : N' ⟶ M')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (h₀ : w₀ ≫ a = b ≫ w₀') (h₁ : w₁ ≫ a = b ≫ w₁') :
    kernelMap t t' w₀ w₁ w₀' w₁' a b ht h₀ h₁ ≫ evenComponent M' N' t' w₀' w₁' =
      evenComponent M N t w₀ w₁ ≫ pairMap a b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

/-- **Naturality of the actual forward limit model.** Under both actual
zero-left-limit hypotheses, the map on chosen limits followed by the target
kernel model equals the source kernel model followed by the earned kernel map.

Source: derived here. -/
theorem limitToKernel_naturality {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (w₀ w₁ : N ⟶ M) (w₀' w₁' : N' ⟶ M')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (h₀ : w₀ ≫ a = b ≫ w₀') (h₁ : w₁ ≫ a = b ≫ w₁')
    (hleft : IsZero (limit (leftTower M t)))
    (hleft' : IsZero (limit (leftTower M' t'))) :
    limMap (towerMap t t' w₀ w₁ w₀' w₁' a b ht h₀ h₁) ≫
      limitToKernel M' N' t' w₀' w₁' hleft' =
    limitToKernel M N t w₀ w₁ hleft ≫ kernelMap t t' w₀ w₁ w₀' w₁' a b ht h₀ h₁ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (limMap (towerMap t t' w₀ w₁ w₀' w₁' a b ht h₀ h₁) ≫
    limit.π (tower M' N' t' w₀' w₁') (op 0)).hom x =
      (limit.π (tower M N t w₀ w₁) (op 0) ≫ pairMap a b).hom x
  exact congrArg (fun f => f.hom x)
    (limit.map_π (towerMap t t' w₀ w₁ w₀' w₁' a b ht h₀ h₁) (op 0))

/-- **Naturality of the actual backward limit model.** Under the same
structural hypotheses, the actual kernel map followed by the backward target
model equals the backward source model followed by the original limit map.
The inverse-model laws prove this square.

Source: derived here. -/
theorem kernelToLimit_naturality {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (w₀ w₁ : N ⟶ M) (w₀' w₁' : N' ⟶ M')
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (h₀ : w₀ ≫ a = b ≫ w₀') (h₁ : w₁ ≫ a = b ≫ w₁')
    (hleft : IsZero (limit (leftTower M t)))
    (hleft' : IsZero (limit (leftTower M' t'))) :
    kernelMap t t' w₀ w₁ w₀' w₁' a b ht h₀ h₁ ≫ kernelToLimit M' N' t' w₀' w₁' =
      kernelToLimit M N t w₀ w₁ ≫ limMap (towerMap t t' w₀ w₁ w₀' w₁' a b ht h₀ h₁) := by
  letI : IsIso (limitToKernel M' N' t' w₀' w₁' hleft') := by
    change IsIso (limitKernelModuleIso M' N' t' w₀' w₁' hleft').hom
    infer_instance
  apply (cancel_mono (limitToKernel M' N' t' w₀' w₁' hleft')).mp
  rw [Category.assoc, kernelToLimit_limitToKernel, Category.comp_id,
    Category.assoc, limitToKernel_naturality, ← Category.assoc,
    kernelToLimit_limitToKernel, Category.id_comp]

end CategoryTheory.Limits.PeriodTwo
