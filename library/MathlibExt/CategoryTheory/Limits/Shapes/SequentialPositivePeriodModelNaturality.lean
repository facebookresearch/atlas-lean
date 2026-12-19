/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordPeriodModel
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoModelNaturality
public meta import Mathlib.Tactic

/-!
# Naturality of actual arbitrary-positive-period kernel models

Compatible endpoint maps intertwine the original endomorphisms and every
actual word map. Native forward powers and finite word sums therefore give
the actual finite-relation square. The pair map restricts to the concrete
kernel, and the initial chosen-limit leg makes the forward model natural.

Both left-zero hypotheses are explicit. No output-model or connecting-square
premise is imposed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral

variable {R : Type uR} [Ring R]

/-- **Actual power compatibility.** For \(ta=at'\), the native forward
power maps satisfy \(t^k a=a(t')^k\) at every finite exponent.

Source: derived here. -/
theorem power_naturality {M M' : ModuleCat.{vM} R} (t : M ⟶ M) (t' : M' ⟶ M')
    (a : M ⟶ M') (ht : t ≫ a = a ≫ t') (k : ℕ) :
    power t k ≫ a = a ≫ power t' k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [power_succ, power_succ, Category.assoc, ht, ← Category.assoc, ih, Category.assoc]

/-- **Actual finite weighted-word square.** Compatible original word
maps and endomorphisms give the square for the actual finite weighted sum,
with the original categorical order retained.

Source: derived here. -/
theorem wordSum_naturality {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (w : ℕ → (N ⟶ M)) (w' : ℕ → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ n, w n ≫ a = b ≫ w' n) (d : ℕ) :
    wordSum t w d 0 ≫ a = b ≫ wordSum t' w' d 0 := by
  rw [wordSum, wordSum, Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Category.assoc, power_naturality t t' a ht, ← Category.assoc,
    hw (0 + i), Category.assoc]

/-- **Actual arbitrary-word tower map.** For compatible endpoints,
endomorphisms and every original word map, the native constant pair maps
intertwine all successor bonds.

Source: derived here. -/
def towerMap {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (w : ℕ → (N ⟶ M)) (w' : ℕ → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ n, w n ≫ a = b ≫ w' n) : tower M N t w ⟶ tower M' N' t' w' :=
  NatTrans.ofOpSequence (fun _ => PeriodTwo.pairMap a b) (fun n => by
    rw [tower_step, tower_step]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · change a.hom (t.hom z.1 + (w n).hom z.2) =
        t'.hom (a.hom z.1) + (w' n).hom (b.hom z.2)
      have he := congrArg (fun f : M ⟶ M' => f.hom z.1) ht
      have hf := congrArg (fun f : N ⟶ M' => f.hom z.2) (hw n)
      change a.hom (t.hom z.1) = t'.hom (a.hom z.1) at he
      change a.hom ((w n).hom z.2) = (w' n).hom (b.hom z.2) at hf
      rw [map_add, he, hf]
    · rfl)

/-- **The actual finite-relation square.** The original pair map sends
the source relation to the target relation followed by \(a\), by the earned
power and weighted-word equations.

Source: derived here. -/
theorem relation_naturality {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (w : ℕ → (N ⟶ M)) (w' : ℕ → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ n, w n ≫ a = b ≫ w' n) (d : ℕ) :
    PeriodTwo.pairMap a b ≫ relation M' N' t' w' d = relation M N t w d ≫ a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hp := congrArg (fun f : M ⟶ M' => f.hom z.1) (power_naturality t t' a ht d)
  have hs := congrArg (fun f : N ⟶ M' => f.hom z.2) (wordSum_naturality t t' w w' a b ht hw d)
  change a.hom ((power t d).hom z.1) = (power t' d).hom (a.hom z.1) at hp
  change a.hom ((wordSum t w d 0).hom z.2) =
    (wordSum t' w' d 0).hom (b.hom z.2) at hs
  change (a.hom z.1 - (power t' d).hom (a.hom z.1)) -
    (wordSum t' w' d 0).hom (b.hom z.2) =
    a.hom ((z.1 - (power t d).hom z.1) - (wordSum t w d 0).hom z.2)
  rw [← hp, ← hs]
  simp only [map_sub]

/-- **The original compatible pair map restricts to the kernel.** The
actual finite-relation square supplies kernel membership, with the original
endpoint maps and module carriers retained.

Source: derived here. -/
def kernelMap {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (w : ℕ → (N ⟶ M)) (w' : ℕ → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ n, w n ≫ a = b ≫ w' n) (d : ℕ) :
    kernelModule M N t w d ⟶ kernelModule M' N' t' w' d :=
  ModuleCat.ofHom
    { toFun := fun z => ⟨(PeriodTwo.pairMap a b).hom z.val, by
        have he := congrArg (fun f : PeriodTwo.middle M N ⟶ M' => f.hom z.val)
          (relation_naturality t t' w w' a b ht hw d)
        change (relation M' N' t' w' d).hom ((PeriodTwo.pairMap a b).hom z.val) =
          a.hom ((relation M N t w d).hom z.val) at he
        rw [z.property, map_zero] at he
        exact he⟩
      map_add' := by intro x y; apply Subtype.ext; exact (PeriodTwo.pairMap a b).hom.map_add x y
      map_smul' := by intro r x; apply Subtype.ext; exact (PeriodTwo.pairMap a b).hom.map_smul r x }

/-- **The actual forward models are natural.** Under actual source and
target word periodicity and zero homogeneous left limits, the chosen limit
map followed by the target model equals the source model followed by the
original restricted pair map.

Source: derived here. -/
theorem limitToKernel_naturality {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (w : ℕ → (N ⟶ M)) (w' : ℕ → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ n, w n ≫ a = b ≫ w' n) (d : ℕ)
    (hp : ∀ n, w (n + d) = w n) (hp' : ∀ n, w' (n + d) = w' n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t)))
    (hleft' : IsZero (limit (PeriodTwo.leftTower M' t'))) :
    limMap (towerMap t t' w w' a b ht hw) ≫ limitToKernel M' N' t' w' d hp' hleft' =
      limitToKernel M N t w d hp hleft ≫ kernelMap t t' w w' a b ht hw d := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (limMap (towerMap t t' w w' a b ht hw) ≫
    limit.π (tower M' N' t' w') (op 0)).hom x =
    (limit.π (tower M N t w) (op 0) ≫ PeriodTwo.pairMap a b).hom x
  exact congrArg (fun f => f.hom x) (limit.map_π (towerMap t t' w w' a b ht hw) (op 0))

/-- **The backward actual models are natural.** For \(d>0\) and the same
actual structural hypotheses, the original kernel map followed by the target
backward model equals the source backward model followed by the limit map.

Source: derived here. -/
theorem kernelToLimit_naturality {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (w : ℕ → (N ⟶ M)) (w' : ℕ → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ n, w n ≫ a = b ≫ w' n) (d : ℕ) (hd : 0 < d)
    (hp : ∀ n, w (n + d) = w n) (hp' : ∀ n, w' (n + d) = w' n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t)))
    (hleft' : IsZero (limit (PeriodTwo.leftTower M' t'))) :
    kernelMap t t' w w' a b ht hw d ≫ kernelToLimit M' N' t' w' d hd hp' =
      kernelToLimit M N t w d hd hp ≫ limMap (towerMap t t' w w' a b ht hw) := by
  letI : IsIso (limitToKernel M' N' t' w' d hp' hleft') := by
    change IsIso (limitKernelModuleIso M' N' t' w' d hd hp' hleft').hom
    infer_instance
  apply (cancel_mono (limitToKernel M' N' t' w' d hp' hleft')).mp
  rw [Category.assoc, kernelToLimit_limitToKernel, Category.comp_id,
    Category.assoc, limitToKernel_naturality, ← Category.assoc,
    kernelToLimit_limitToKernel, Category.id_comp]

end CategoryTheory.Limits.PeriodicGeneral
