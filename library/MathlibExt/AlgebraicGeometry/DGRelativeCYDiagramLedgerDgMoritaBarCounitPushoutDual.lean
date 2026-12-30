/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGRelativeCYDiagramLedger
import MathlibExt.CategoryTheory.DGModuleBiproduct
import MathlibExt.AlgebraicGeometry.DGModuleBiproductMap
import MathlibExt.CategoryTheory.DGModuleAcyclicHom
import MathlibExt.CategoryTheory.DGModuleHomotopyEquivalence
import MathlibExt.CategoryTheory.DGSource.DGTensorProduct
import Mathlib.Algebra.DirectSum.Module

/-!
# The representable dual of the bar-counit comparison

Over a field, suppose a bar-counit square has a supplied homotopy pushout whose total-cofiber
comparison is an objectwise quasi-isomorphism. Its dual cotangent comparison is a homotopy
equivalence of cofibrant replacements. After augmentation it is precomposition with that same
comparison on the Hom complexes into the swapped representables.

## References

* [C. Brav and T. Dyckerhoff, *Relative Calabi–Yau structures* (arXiv:1606.00619v1,
  §6.1, Theorem 6.1)][bravdyckerhoff2016relative] establishes the bimodule pushout.
  Here the pushout comparison is supplied; the construction dualizes that map.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HomologicalComplex
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleAcyclicHom (moduleComponent_f_eq moduleCycle_comp
  moduleCycle_id dgDifferential_moduleCycle)
open MathlibExt.CategoryTheory.DGModuleHomotopyEquivalence
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGCalabiYauMapModels
open MathlibExt.CategoryTheory.DGInductionSplittingModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open MathlibExt.CategoryTheory.DGRelativeCYDiagramLedger
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

noncomputable section
universe u

namespace BarCounitDual

variable {k : Type u} [Field k]

/-! ### A free contractible cover

For a generator at `w` of degree `n`, the lower part in degree `i` consists of arrows of degree
`i - n` out of `w`. Use their formal differentials for the upper part, so the disk differential is
`(x, y) ↦ (0, x)`. In this basis the Leibniz rule puts the differential of the acting arrow in
the off-diagonal entry. A closed map out of the disk is determined by the generator values.
-/

open scoped DirectSum

section
variable {Z : DGCat k}
namespace DiskConstruction
structure Signature (Z : DGCat k) where
  I : Type u
  base : I → Zᵒᵖ
  deg : I → ℤ

namespace Signature
variable (A : Signature Z)
abbrev Gr (w : Zᵒᵖ) (i : ℤ) := ⨁ t : A.I, DGHom k (i - A.deg t) (A.base t) w

variable {x y z : Zᵒᵖ} {i j l p q n : ℤ}

def act (b : DGHom k p x y) (h : i + p = j) : A.Gr x i →ₗ[k] A.Gr y j :=
  DirectSum.lmap fun t => ((i - A.deg t) * p).negOnePow •
    (show DGHom k (i - A.deg t) (A.base t) x →ₗ[k] DGHom k (j - A.deg t) (A.base t) y from
      { toFun := fun a => dgComp k a b (by omega)
        map_add' := fun a c => add_dgComp k a c b _
        map_smul' := fun c a => smul_dgComp k c a b _ })

theorem act_at (b : DGHom k p x y) (h : i + p = j) (v : A.Gr x i) (t : A.I) :
    (A.act b h v) t = ((i - A.deg t) * p).negOnePow • dgComp k (v t) b (by omega) := rfl

theorem act_add (a b : DGHom k p x y) (h : i + p = j) (v : A.Gr x i) :
    A.act (a + b) h v = A.act a h v + A.act b h v := by
  ext t : 1
  change _ = (A.act a h v) t + (A.act b h v) t
  rw [act_at, act_at, act_at, dgComp_add, smul_add]

theorem act_smul (a : DGHom k p x y) (r : k) (h : i + p = j) (v : A.Gr x i) :
    A.act (r • a) h v = r • A.act a h v := by
  ext t : 1
  change _ = r • (A.act a h v) t
  rw [act_at, act_at, dgComp_smul, smul_comm]

theorem act_unit_smul (a : DGHom k p x y) (s : ℤˣ) (h : i + p = j) (v : A.Gr x i) :
    A.act (s • a) h v = s • A.act a h v := by
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul k, act_smul]

theorem act_zero (h : i + p = j) (v : A.Gr x i) : A.act (0 : DGHom k p x y) h v = 0 := by
  ext t : 1
  rw [act_at, dgComp_zero, smul_zero]
  rfl

theorem act_id (v : A.Gr x i) : A.act (dgId k x) (add_zero i) v = v := by
  ext t : 1
  rw [act_at, dgComp_dgId, mul_zero, Int.negOnePow_zero, one_smul]

theorem act_comp (a : DGHom k p x y) (b : DGHom k q y z) (e : p + q = n)
    (h : i + p = j) (g : j + q = l) (v : A.Gr x i) :
      A.act (dgComp k a b e) (show i + n = l by omega) v =
      (p * q).negOnePow • A.act b g (A.act a h v) := by
  ext t : 1
  change _ = (p * q).negOnePow • (A.act b g (A.act a h v)) t
  rw [act_at, act_at, act_at, units_smul_dgComp,
    dgComp_assoc k (v t) a b (by omega) e (by omega : i - A.deg t + p + q = l - A.deg t),
    smul_smul, smul_smul, ← Int.negOnePow_add,
    ← Int.negOnePow_add]
  congr 1
  rw [Int.negOnePow_eq_iff]
  subst j n
  exact ⟨-(p * q), by ring⟩

abbrev Prev (i : ℤ) := {j : ℤ // j + 1 = i}
abbrev Term (w : Zᵒᵖ) (i : ℤ) := A.Gr w i × ((j : Prev i) → A.Gr w j.val)

private theorem term_ext {v t : A.Term x i} (hl : l + 1 = i) (h₁ : v.1 = t.1)
    (h₂ : v.2 ⟨l, hl⟩ = t.2 ⟨l, hl⟩) : v = t := by
  apply Prod.ext h₁
  funext ⟨a, ha⟩
  obtain rfl : a = l := by omega
  exact h₂

private def derivative (x : Zᵒᵖ) (i : ℤ) : A.Term x i →ₗ[k] A.Term x (i + 1) where
  toFun v := (0, fun ⟨l, hl⟩ => by
    obtain rfl : l = i := by omega
    exact v.1)
  map_add' v t := A.term_ext rfl (zero_add _).symm rfl
  map_smul' r t := A.term_ext rfl (smul_zero _).symm rfl

private def diskComplex (w : Zᵒᵖ) : Cochains k :=
  CochainComplex.of (fun i => ModuleCat.of k (A.Term w i))
    (fun i => ModuleCat.ofHom (A.derivative w i)) (fun i => ModuleCat.hom_ext
      (LinearMap.ext fun _ => A.term_ext (l := i + 1) rfl rfl rfl))

private theorem disk_d (w : Zᵒᵖ) (i : ℤ) :
    (A.diskComplex w).d i (i + 1) = ModuleCat.ofHom (A.derivative w i) :=
  CochainComplex.of_d (fun i => ModuleCat.of k (A.Term w i))
    (fun i => ModuleCat.ofHom (A.derivative w i)) i

private def action (a : DGHom k p x y) (h : i + p = j) : A.Term x i →ₗ[k] A.Term y j where
  toFun t := (A.act a h t.1 - p.negOnePow • A.act (dgDifferential k p a)
      (show (i - 1) + (p + 1) = j by omega) (t.2 ⟨i - 1, by omega⟩),
    fun l => p.negOnePow • A.act a (show i - 1 + p = l.val by omega) (t.2 ⟨i - 1, by omega⟩))
  map_add' t s := by
    apply A.term_ext (l := j - 1) (by omega)
    · dsimp
      rw [map_add, map_add, smul_add]; abel
    · dsimp; rw [map_add, smul_add]
  map_smul' c t := by
    apply A.term_ext (l := j - 1) (by omega)
    · dsimp; rw [map_smul, map_smul, smul_sub, smul_comm]
    · dsimp; rw [map_smul, smul_comm]

private theorem action_fst (a : DGHom k p x y) (h : i + p = j) (t : A.Term x i) (hl : l + 1 = i) :
    (A.action a h t).1 = A.act a h t.1 - p.negOnePow •
      A.act (dgDifferential k p a) (show l + (p + 1) = j by omega) (t.2 ⟨l, hl⟩) := by
  obtain rfl : l = i - 1 := by omega
  rfl

private theorem action_snd (a : DGHom k p x y) (h : i + p = j) (t : A.Term x i) {m : ℤ}
    (hl : l + 1 = i) (hm : m + 1 = j) : (A.action a h t).2 ⟨m, hm⟩ =
      p.negOnePow • A.act a (show l + p = m by omega) (t.2 ⟨l, hl⟩) := by
  obtain rfl : l = i - 1 := by omega
  rfl

private def actionCochain (x y : Zᵒᵖ) (p : ℤ) : DGHom k p x y →ₗ[k]
    DGHom k p (A.diskComplex x) (A.diskComplex y) where
  toFun a := Cochain.mk fun _ _ h => ModuleCat.ofHom (A.action a h)
  map_add' a b := by
    apply Cochain.ext
    intro i j h
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
    change A.action (a + b) h t = A.action a h t + A.action b h t
    change A.Term x i at t
    apply A.term_ext (l := j - 1) (by omega)
    · simp [action, act_add, smul_add]; abel
    · simp [action, act_add, smul_add]
  map_smul' c a := by
    apply Cochain.ext
    intro i j h
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
    change A.action (c • a) h t = c • A.action a h t
    change A.Term x i at t
    apply A.term_ext (l := j - 1) (by omega)
    · simp [action, act_smul, smul_sub, smul_comm c]
    · simp [action, act_smul, smul_comm c]

private theorem action_d (a : DGHom k p x y) (h : i + p = j) (t : A.Term x i) :
    A.action (dgDifferential k p a) (show i + (p + 1) = j + 1 by omega) t =
      A.derivative y j (A.action a h t) +
      (p + 1).negOnePow • A.action a (show i + 1 + p = j + 1 by omega) (A.derivative x i t) := by
  apply A.term_ext (l := j) rfl
  · rw [action_fst _ _ _ _ (show i - 1 + 1 = i by omega), dgDifferential_dgDifferential,
      act_zero, smul_zero, sub_zero]
    change _ = 0 + (p + 1).negOnePow • (A.action a _ (A.derivative x i t)).1
    rw [action_fst _ _ _ _ (l := i) rfl]
    change _ = 0 + (p + 1).negOnePow •
      (A.act a _ 0 - p.negOnePow • A.act (dgDifferential k p a) _ t.1)
    simp [Int.negOnePow_succ, smul_smul]
  · rw [action_snd _ _ _ _ (show i - 1 + 1 = i by omega)]
    change _ = (A.action a h t).1 + (p + 1).negOnePow •
      (A.action a _ (A.derivative x i t)).2 ⟨j, rfl⟩
    rw [action_fst _ _ _ _ (show i - 1 + 1 = i by omega), action_snd _ _ _ _ (l := i) rfl]
    change _ = _ - _ + (p + 1).negOnePow • p.negOnePow • A.act a h t.1
    simp [Int.negOnePow_succ, smul_smul]; abel

private theorem action_comp (a : DGHom k p x y) (b : DGHom k q y z) (e : p + q = n)
    (h : i + p = j) (g : j + q = l) (t : A.Term x i) :
      A.action (dgComp k a b e) (show i + n = l by omega) t =
      (p * q).negOnePow • A.action b g (A.action a h t) := by
  have hi : i - 1 + 1 = i := by omega
  have hj : j - 1 + 1 = j := by omega
  have hl : l - 1 + 1 = l := by omega
  apply A.term_ext hl
  · rw [Prod.smul_fst, action_fst _ _ _ _ hi, action_fst _ _ _ _ hj, action_fst _ _ _ _ hi,
      action_snd _ _ _ _ hi, act_comp A a b e h g, dgDifferential_dgComp, act_add, act_unit_smul,
      act_comp A (dgDifferential k p a) b _ (show i - 1 + (p + 1) = j by omega) g,
      act_comp A a (dgDifferential k q b) _ (show i - 1 + p = j - 1 by omega)
        (show j - 1 + (q + 1) = l by omega),
      map_sub, map_zsmul_unit, map_zsmul_unit]
    subst n
    rcases Int.units_eq_one_or p.negOnePow with hp | hp <;>
      rcases Int.units_eq_one_or q.negOnePow with hq | hq <;>
      rcases Int.units_eq_one_or (p * q).negOnePow with ht | ht <;>
      simp [add_mul, mul_add, Int.negOnePow_add, hp, hq, ht] <;> abel
  · rw [Prod.smul_snd, Pi.smul_apply, action_snd _ _ _ _ hi, action_snd _ _ _ _ hj,
      action_snd _ _ _ _ hi,
      act_comp A a b e (show i - 1 + p = j - 1 by omega) (show j - 1 + q = l - 1 by omega),
      map_zsmul_unit]
    subst n
    simp only [Int.negOnePow_add, smul_smul, mul_comm, mul_assoc]

private def diskModule : RightModule k Z := by
  refine ⟨EnrichedFunctor.ofDGMap A.diskComplex (fun {x y} => A.actionCochain x y) ?_ ?_ ?_⟩
  · intro x y p a
    rw [dgDifferential_linearHomComplex]
    apply Cochain.ext
    intro i j h
    obtain rfl : j = i + p + 1 := by omega
    rw [δ_v _ _ rfl _ i (i + p + 1) h (i + p) (i + 1) (by omega) rfl, disk_d, disk_d]
    exact ModuleCat.hom_ext (LinearMap.ext (A.action_d a (i := i) rfl))
  · intro x
    rw [dgId_linearHomComplex]
    apply Cochain.ext₀
    intro i
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
    change A.Term x i at t
    change A.action (dgId k x) (add_zero i) t = t
    apply A.term_ext (l := i - 1) (by omega)
    · rw [action_fst _ _ _ _ (l := i - 1) (by omega), act_id, dgDifferential_dgId k x,
        act_zero, smul_zero, sub_zero]
    · simp [action, act_id]
  · intro x y z p q n a b e
    apply Cochain.ext
    intro i j h
    rw [dgComp_v k _ _ e i (i + p) j rfl (by omega)]
    exact ModuleCat.hom_ext (LinearMap.ext (A.action_comp a b e (i := i) rfl (l := j) (by omega)))

private abbrev atArrow (M : RightModule k Z) (a : DGHom k p x y) (h : i + p = j) :=
  ((M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j h).hom

private theorem disk_action (a : DGHom k p x y) (h : i + p = j) (t : A.Term x i) :
    atArrow A.diskModule a h t = A.action a h t := by
  unfold atArrow diskModule
  generalize_proofs
  rw [EnrichedFunctor.dgMap_ofDGMap] <;> first | assumption | rfl

private def lowerAt (x : Zᵒᵖ) : DGHom k (-1) (A.diskComplex x) (A.diskComplex x) :=
  Cochain.mk fun i j h => ModuleCat.ofHom {
    toFun := fun t : A.Term x i => (t.2 ⟨j, by omega⟩, 0)
    map_add' := fun _ _ => Prod.ext rfl (zero_add _).symm
    map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm }

private def lower : DGHom k (-1) A.diskModule A.diskModule := by
  refine (DGFunctor.dgHomEquiv k _ _ (-1)).symm ⟨A.lowerAt, DGFunctor.mem_natTransSubmodule.mpr ?_⟩
  apply (DGFunctor.isNatural_def (F := A.diskModule) (G := A.diskModule) (η := A.lowerAt)).mpr
  intro x y p m a h g
  apply Cochain.ext
  intro i j e
  erw [dgComp_v k _ _ h i (i + p) j rfl (by omega), Cochain.units_smul_v,
    dgComp_v k _ _ g i (i - 1) j (by omega) (by omega)]
  simp only [mul_neg, neg_mul, mul_one, one_mul, Int.negOnePow_neg, smul_smul,
    Int.units_mul_self, one_smul]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
  change A.Term x i at t
  change p.negOnePow • ((atArrow A.diskModule a rfl t : A.Term y (i + p)).2 ⟨j, by omega⟩,
    (0 : (l : Prev j) → A.Gr y l.val)) =
    atArrow A.diskModule a (show i - 1 + p = j by omega) (t.2 ⟨i - 1, by omega⟩, 0)
  rw [disk_action, disk_action, action_snd _ _ _ _ (l := i - 1) (by omega)]
  apply A.term_ext (i := j) (l := j - 1) (by omega)
  · simp [action, smul_smul]
  · simp [action]

private theorem lower_d : dgDifferential k (-1) A.lower = dgId k A.diskModule := by
  apply DGFunctor.dgHom_ext k
  intro w
  erw [DGFunctor.dgApp_dgDifferential, DGFunctor.dgApp_dgId, dgId_linearHomComplex]
  unfold lower
  generalize_proofs
  rw [DGFunctor.dgApp_dgHomEquiv_symm_apply, dgDifferential_linearHomComplex]
  apply Cochain.ext₀
  intro i
  rw [δ_v _ _ rfl _ i i (add_zero i) (i - 1) (i + 1) (by omega) rfl, Cochain.ofHom_v]
  simp only [show (-1 : ℤ) + 1 = 0 by rfl, Int.negOnePow_zero, one_smul]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
  change A.Term w i at t
  have aux (m l : ℤ) (hl : l + 1 = m) (t : A.Term w m) :
      (A.diskComplex w).d l m (t.2 ⟨l, hl⟩, (0 : (p : Prev l) → A.Gr w p.val)) =
        ((0, t.2) : A.Term w m) := by
    subst m
    rw [disk_d]
    exact A.term_ext rfl rfl rfl
  change @HAdd.hAdd (A.Term w i) (A.Term w i) (A.Term w i) _
    ((A.diskComplex w).d (i - 1) i (t.2 ⟨i - 1, by omega⟩, 0))
    (((A.diskComplex w).d i (i + 1) t : A.Term w (i + 1)).2 ⟨i, rfl⟩, 0) = t
  rw [aux _ _ (by omega) t, disk_d]
  exact Prod.ext (zero_add _) (add_zero _)

private abbrev Val (M : RightModule k Z) (x : Zᵒᵖ) (i : ℤ) := (M.toEnrichedFunctor.obj x).X i

private theorem at_comp (M : RightModule k Z) (a : DGHom k p x y) (b : DGHom k q y z)
    (e : p + q = n) (h : i + p = j) (g : j + q = l) (v : Val M x i) :
    atArrow M (dgComp k a b e) (show i + n = l by omega) v =
      (p * q).negOnePow • atArrow M b g (atArrow M a h v) := by
  unfold atArrow
  rw [EnrichedFunctor.dgMap_dgComp, dgComp_v k _ _ e i j l h g]
  rfl

private theorem at_diff (M : RightModule k Z) (a : DGHom k p x y) (h : i + p = j) (v : Val M x i) :
    atArrow M (dgDifferential k p a) (show i + (p + 1) = j + 1 by omega) v =
      (M.toEnrichedFunctor.obj y).d j (j + 1) (atArrow M a h v) + (p + 1).negOnePow •
        atArrow M a (show i + 1 + p = j + 1 by omega)
          ((M.toEnrichedFunctor.obj x).d i (i + 1) v) := by
  unfold atArrow
  rw [EnrichedFunctor.dgMap_dgDifferential, dgDifferential_linearHomComplex,
    δ_v _ _ rfl _ i (j + 1) _ j (i + 1) (by omega) rfl]
  rfl

private abbrev emb (x : Zᵒᵖ) (i : ℤ) (t : A.I) := by
  classical
  exact DirectSum.lof k A.I (fun t => DGHom k (i - A.deg t) (A.base t) x) t

private theorem act_emb (a : DGHom k p x y) (h : i + p = j) (t : A.I)
    (v : DGHom k (i - A.deg t) (A.base t) x) : A.act a h (A.emb x i t v) =
      A.emb y j t (((i - A.deg t) * p).negOnePow • dgComp k v a (by omega)) := by
  classical
  unfold act emb
  rw [DirectSum.lmap_lof]
  rfl

private abbrev Assign (M : RightModule k Z) := (t : A.I) → Val M (A.base t) (A.deg t)

variable {M : RightModule k Z}

private def realizeGr (v : A.Assign M) (x : Zᵒᵖ) (i : ℤ) : A.Gr x i →ₗ[k] Val M x i := by
  classical
  exact DirectSum.toModule k _ _ fun t => {
    toFun := fun b => atArrow M b (show A.deg t + (i - A.deg t) = i by omega) (v t)
    map_add' := by intro a b; unfold atArrow; rw [map_add]; rfl
    map_smul' := by intro c a; unfold atArrow; rw [map_smul]; rfl }

private theorem realize_emb (v : A.Assign M) (t : A.I) (a : DGHom k (i - A.deg t) (A.base t) x) :
    A.realizeGr v x i (A.emb x i t a) =
      atArrow M a (show A.deg t + (i - A.deg t) = i by omega) (v t) := by
  classical
  unfold realizeGr emb
  rw [DirectSum.toModule_lof]
  rfl

private theorem realize_act (v : A.Assign M) (a : DGHom k p x y) (h : i + p = j) (b : A.Gr x i) :
    A.realizeGr v y j (A.act a h b) = atArrow M a h (A.realizeGr v x i b) := by
  suffices e : (A.realizeGr v y j).comp (A.act a h) = (atArrow M a h).comp (A.realizeGr v x i) from
    LinearMap.congr_fun e b
  classical
  apply DirectSum.linearMap_ext k
  intro t
  apply LinearMap.ext; intro g
  change A.realizeGr v y j (A.act a h (A.emb x i t g)) =
      atArrow M a h (A.realizeGr v x i (A.emb x i t g))
  rw [act_emb, map_zsmul_unit, map_zsmul_unit, realize_emb, realize_emb,
    at_comp M g a _ (show A.deg t + (i - A.deg t) = i by omega) h, smul_smul,
    Int.units_mul_self, one_smul]

private def extendTerm (v : A.Assign M) (x : Zᵒᵖ) (i : ℤ) : A.Term x i →ₗ[k] Val M x i where
  toFun t := A.realizeGr v x i t.1 + (M.toEnrichedFunctor.obj x).d (i - 1) i
    (A.realizeGr v x (i - 1) (t.2 ⟨i - 1, by omega⟩))
  map_add' t s := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; abel
  map_smul' c t := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      map_smul, smul_add, RingHom.id_apply]

private theorem extendTerm_eq (v : A.Assign M) (t : A.Term x i) (hl : l + 1 = i) :
    A.extendTerm v x i t = A.realizeGr v x i t.1 +
      (M.toEnrichedFunctor.obj x).d l i (A.realizeGr v x l (t.2 ⟨l, hl⟩)) := by
  obtain rfl : l = i - 1 := by omega
  rfl

private def extendAt (v : A.Assign M) (x : Zᵒᵖ) : A.diskComplex x ⟶ M.toEnrichedFunctor.obj x :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom (A.extendTerm v x i)) (by
    intro i
    rw [disk_d]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
    change A.Term x i at t
    symm
    change A.extendTerm v x (i + 1) (A.derivative x i t) =
      (M.toEnrichedFunctor.obj x).d i (i + 1) (A.extendTerm v x i t)
    rw [extendTerm_eq _ _ _ (l := i) rfl, extendTerm_eq _ _ _ (l := i - 1) (by omega)]
    change A.realizeGr v x (i + 1) 0 + _ = _
    rw [map_zero, zero_add, map_add, ← ConcreteCategory.comp_apply, d_comp_d]; simp; rfl)

private theorem extend_act (v : A.Assign M) (a : DGHom k p x y) (h : i + p = j) (t : A.Term x i) :
    A.extendTerm v y j (A.action a h t) = atArrow M a h (A.extendTerm v x i t) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, i = m + 1 := ⟨i - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l : ℤ, j = l + 1 := ⟨j - 1, by omega⟩
  rw [extendTerm_eq _ _ _ (l := l) rfl, extendTerm_eq _ _ _ (l := m) rfl,
    action_fst _ _ _ _ (l := m) rfl, action_snd _ _ _ _ (l := m) rfl, map_sub, map_add,
    map_zsmul_unit, map_zsmul_unit, realize_act, realize_act, realize_act,
    at_diff _ a (show m + p = l by omega), map_zsmul_unit]
  rcases Int.units_eq_one_or p.negOnePow with hp | hp <;> simp [Int.negOnePow_succ, hp] <;> abel

private def extend (v : A.Assign M) : A.diskModule ⟶ M := by
  refine DGNatTrans.ofDGApp (fun w => Cochain.ofHom (A.extendAt v w)) ?_ ?_
  · intro w; exact (mem_dgCycles k).mpr ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _))
  · intro x y p a; apply Cochain.ext; intro i j h
    rw [dgComp_v k _ _ _ i j j h (add_zero j), dgComp_v k _ _ _ i i j (add_zero i) h]
    simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
    change A.extendTerm v y j (atArrow A.diskModule a h t) = atArrow M a h (A.extendTerm v x i t)
    exact (congrArg (A.extendTerm v y j) (A.disk_action a h t)).trans (A.extend_act v a h t)

private theorem component_extend (v : A.Assign M) (w : Zᵒᵖ) :
    moduleComponent (A.extend v) w = A.extendAt v w := by
  ext1 i
  change ((A.extend v).dgApp w : Cochain _ _ 0).v i i _ = _
  unfold extend
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp] <;> first | assumption | rfl

private def generator (t : A.I) : A.Term (A.base t) (A.deg t) :=
  (A.emb (A.base t) (A.deg t) t (castDeg k (show 0 = A.deg t - A.deg t by omega)
      (dgId k (A.base t))), 0)

private theorem action_generator (t : A.I) (a : DGHom k (i - A.deg t) (A.base t) x) :
    A.action a (show A.deg t + (i - A.deg t) = i by omega) (A.generator t) =
      (A.emb x i t a, 0) := by
  apply A.term_ext (l := i - 1) (by omega)
  · simp [action, generator, act_emb, castDeg_dgId_dgComp, castDeg_self]
  · simp [action, generator]

private theorem atCastId (w : Zᵒᵖ) {i n : ℤ} (e : 0 = n) (s : Val M w i) :
    atArrow M (castDeg k e (dgId k w)) (show i + n = i by omega) s = s := by
  subst n
  unfold atArrow
  rw [castDeg_self, EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex]; rfl

private theorem extend_generator (v : A.Assign M) (t : A.I) :
    (moduleComponent (A.extend v) (A.base t)).f (A.deg t) (A.generator t) = v t := by
  rw [component_extend]
  change A.extendTerm v _ _ (A.generator t) = _
  rw [extendTerm_eq _ _ _ (l := A.deg t - 1) (by omega)]
  simp only [generator, realize_emb, Pi.zero_apply, map_zero, add_zero]
  exact atCastId (M := M) (A.base t) _ (v t)

private abbrev lowerIncl (w : Zᵒᵖ) (i : ℤ) : A.Gr w i →ₗ[k] A.Term w i := LinearMap.inl k _ _

private theorem maps_ext {f g : A.diskModule ⟶ M}
    (e : ∀ t : A.I, (moduleComponent f (A.base t)).f (A.deg t) (A.generator t) =
      (moduleComponent g (A.base t)).f (A.deg t) (A.generator t)) : f = g := by
  have naturalComponent {w w' : Zᵒᵖ} (m : A.diskModule ⟶ M) (p : ℤ) (a : DGHom k p w w')
      (i j : ℤ) (h : i + p = j) :
      (A.diskModule.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j h ≫
          (moduleComponent m w').f j =
        (moduleComponent m w).f i ≫ (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j h := by
    have e' := Cochain.congr_v (m.dgComp_dgMap_dgApp a) i j h
    simpa only [dgComp_linearHomComplex, mul_zero, zero_mul, Int.negOnePow_zero, one_smul,
      Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v] using! e'
  have lo (w : Zᵒᵖ) (i : ℤ) (s : A.Gr w i) :
      (moduleComponent f w).f i (s, 0) = (moduleComponent g w).f i (s, 0) := by
    suffices he : ((moduleComponent f w).f i).hom.comp (A.lowerIncl w i) =
        ((moduleComponent g w).f i).hom.comp (A.lowerIncl w i) from LinearMap.congr_fun he s
    classical
    apply DirectSum.linearMap_ext k
    intro t; apply LinearMap.ext; intro a
    let h : A.deg t + (i - A.deg t) = i := by omega
    have ha : atArrow A.diskModule a h (A.generator t) = (A.emb w i t a, 0) :=
      (A.disk_action a h _).trans (A.action_generator t a)
    change (moduleComponent f w).f i (A.emb w i t a, 0) =
      (moduleComponent g w).f i (A.emb w i t a, 0)
    rw [← ha]
    have comm (m : A.diskModule ⟶ M) := ConcreteCategory.congr_hom
      (naturalComponent m _ a _ _ h) (A.generator t)
    exact (comm f).trans ((congrArg (atArrow M a h) (e t)).trans (comm g).symm)
  apply DGNatTrans.ext_dgApp; intro w; apply Cochain.ext₀; intro i
  change (moduleComponent f w).f i = (moduleComponent g w).f i
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, i = m + 1 := ⟨i - 1, by omega⟩
  change A.Term w (m + 1) at t
  let b : A.Term w m := (t.2 ⟨m, rfl⟩, 0)
  have split : t = @HAdd.hAdd (A.Term w (m + 1)) (A.Term w (m + 1)) (A.Term w (m + 1)) _
      (t.1, 0) ((A.diskComplex w).d m (m + 1) b) := by
    rw [disk_d]
    apply A.term_ext rfl
    · exact (add_zero _).symm
    · exact (zero_add _).symm
  have commute (f' : A.diskModule ⟶ M) :
      (moduleComponent f' w).f (m + 1) ((A.diskComplex w).d m (m + 1) b) =
      (M.toEnrichedFunctor.obj w).d m (m + 1) ((moduleComponent f' w).f m b) :=
    ConcreteCategory.congr_hom ((moduleComponent f' w).comm m (m + 1)).symm b
  rw [split]
  erw [map_add, map_add, commute, commute, lo]
  exact congrArg (fun z => (moduleComponent g w).f (m + 1) (t.1, 0) +
      (M.toEnrichedFunctor.obj w).d m (m + 1) z)
    (lo w m _)

private theorem disk_cofibrant : IsCofibrantModule A.diskModule := by
  intro M N q hq f
  let v (t : A.I) :=
    ((hq (A.base t)).2 (A.deg t) ((moduleComponent f (A.base t)).f _ (A.generator t))).choose
  refine ⟨A.extend (M := M) v, A.maps_ext (fun t => ?_)⟩
  rw [moduleComponent_comp, HomologicalComplex.comp_f]
  exact (congrArg ((moduleComponent q (A.base t)).f (A.deg t)) (A.extend_generator v t)).trans
    (((hq (A.base t)).2 (A.deg t) _).choose_spec)

end Signature

structure DiskCover (X : RightModule k Z) where
  object : DGDerivedModules k Z
  map : object.obj ⟶ X
  onto : ∀ w i, Function.Surjective ((moduleComponent map w).f i)
  homotopy : DGHom k (-1) object.obj object.obj
  contraction : dgDifferential k (-1) homotopy = dgId k object.obj

def cover (X : RightModule k Z) : DiskCover X := by
  let A : Signature Z :=
    { I := (w : Zᵒᵖ) × (i : ℤ) × (X.toEnrichedFunctor.obj w).X i
      base := fun t => t.1
      deg := fun t => t.2.1 }
  let values : A.Assign X := fun t => t.2.2
  refine ⟨⟨A.diskModule, A.disk_cofibrant⟩, A.extend values, ?_, A.lower, A.lower_d⟩
  intro w i z
  let t : A.I := ⟨w, i, z⟩
  exact ⟨A.generator t, A.extend_generator values t⟩

end DiskConstruction

end

/-! ### Adding contractible disks to a cofibrant module -/

section
variable {Z : DGCat k}

private theorem differentialWhisker {M N V W : RightModule k Z}
    (a : M ⟶ N) (h : DGHom k (-1) N V) (b : V ⟶ W) :
    dgDifferential k (-1) (dgComp k (moduleCycle a) (dgComp k h (moduleCycle b) (add_zero _))
      (zero_add _)) = dgComp k (moduleCycle a)
        (dgComp k (dgDifferential k (-1) h) (moduleCycle b) rfl) rfl := by
  simp only [dgDifferential_dgComp, dgDifferential_moduleCycle, zero_dgComp, dgComp_zero, smul_zero,
    add_zero, zero_add, Int.negOnePow_zero, one_smul]

variable {R C : RightModule k Z} (S : ModuleBiproductModel R C)

private theorem sumLeft : S.inl ≫ S.fst = 𝟙 R := by
  apply moduleMap_ext_of_components
  intro w
  rw [moduleComponent_comp, S.fst_eq, ← Category.assoc, S.inl_eq, biprod.inl_fst]
  exact ((moduleEvaluationFunctor w).map_id R).symm

private theorem sumTotal : moduleCycle (S.fst ≫ S.inl) + moduleCycle (S.snd ≫ S.inr) =
    dgId k S.module := by
  apply DGFunctor.dgHom_ext k
  intro w
  apply Cochain.ext₀
  intro r
  rw [map_add, Cochain.add_v, ← moduleComponent_f_eq, ← moduleComponent_f_eq, DGFunctor.dgApp_dgId,
    dgId_linearHomComplex, Cochain.ofHom_v]
  have e : moduleComponent (S.fst ≫ S.inl) w + moduleComponent (S.snd ≫ S.inr) w = 𝟙 _ := by
    apply (cancel_mono (S.valueIso w).hom).mp
    rw [Preadditive.add_comp, moduleComponent_comp, moduleComponent_comp, Category.assoc,
      Category.assoc, S.inl_eq, S.inr_eq, S.fst_eq, S.snd_eq, Category.assoc, Category.assoc,
      ← Preadditive.comp_add, biprod.total, Category.comp_id, Category.id_comp]
  exact congrArg (fun f => f.f r) e

private def inclusionEquivalence (h : DGHom k (-1) C C)
    (dh : dgDifferential k (-1) h = dgId k C) : ModuleHomotopyEquivalence S.inl where
  inverse := S.fst
  left := 0
  right := -(dgComp k (moduleCycle S.snd) (dgComp k h (moduleCycle S.inr) (add_zero _))
    (zero_add _))
  left_eq := by rw [map_zero, sumLeft, moduleCycle, DGFunctor.homEquivDGCycles_id, sub_self]
  right_eq := by
    rw [map_neg, differentialWhisker, dh, dgId_dgComp, ← moduleCycle_comp, ← sumTotal S]
    abel

private theorem cycleAppHom {M N : RightModule k Z} (a : M ⟶ N) (w : Zᵒᵖ) :
    DGFunctor.dgApp k 0 w (moduleCycle a) = Cochain.ofHom (moduleComponent a w) := by
  apply Cochain.ext₀
  intro r
  exact (moduleComponent_f_eq a w r).symm.trans (Cochain.ofHom_v _ r).symm

private def pointHomotopy {M N : RightModule k Z} (a b : M ⟶ N) (h : DGHom k (-1) M N)
    (dh : dgDifferential k (-1) h = moduleCycle a - moduleCycle b) (w : Zᵒᵖ) :
    Homotopy (moduleComponent a w) (moduleComponent b w) := by
  refine (Cochain.equivHomotopy _ _).symm ⟨DGFunctor.dgApp k (-1) w h, ?_⟩
  have hw := congrArg (DGFunctor.dgApp k 0 w) dh
  rw [map_sub, cycleAppHom, cycleAppHom] at hw
  exact (eq_sub_iff_add_eq.mp (((DGFunctor.dgApp_dgDifferential k h w).trans
    (dgDifferential_linearHomComplex k (-1) _)).symm.trans hw)).symm

private def pointEquivalence {M N : RightModule k Z} (f : M ⟶ N) (e : ModuleHomotopyEquivalence f)
    (w : Zᵒᵖ) : HomotopyEquiv (M.toEnrichedFunctor.obj w) (N.toEnrichedFunctor.obj w) where
  hom := moduleComponent f w
  inv := moduleComponent e.inverse w
  homotopyHomInvId := by
    have he := pointHomotopy (f ≫ e.inverse) (𝟙 M) e.left (by
      rw [moduleCycle_id]; exact e.left_eq) w
    simpa only [moduleComponent_comp, show moduleComponent (𝟙 M) w = 𝟙 _ from
      (moduleEvaluationFunctor w).map_id M] using he
  homotopyInvHomId := by
    have he := pointHomotopy (e.inverse ≫ f) (𝟙 N) e.right (by
      rw [moduleCycle_id]; exact e.right_eq) w
    simpa only [moduleComponent_comp, show moduleComponent (𝟙 N) w = 𝟙 _ from
      (moduleEvaluationFunctor w).map_id N] using he

variable {V : RightModule k Z}

private def pad (a : R ⟶ V) (b : C ⟶ V) : S.module ⟶ V :=
  moduleMapSum (S.fst ≫ a) (S.snd ≫ b)

private theorem padLeft (a : R ⟶ V) (b : C ⟶ V) : S.inl ≫ pad S a b = a := by
  apply moduleMap_ext_of_components
  intro x
  simp only [pad, moduleComponent_comp, moduleComponent_moduleMapSum, Preadditive.comp_add,
    S.fst_eq, S.snd_eq, ← Category.assoc, S.inl_eq, biprod.inl_fst, biprod.inl_snd,
    Category.id_comp, zero_comp, add_zero]

private theorem padRight (a : R ⟶ V) (b : C ⟶ V) : S.inr ≫ pad S a b = b := by
  apply moduleMap_ext_of_components
  intro x
  simp only [pad, moduleComponent_comp, moduleComponent_moduleMapSum, Preadditive.comp_add,
    S.fst_eq, S.snd_eq, ← Category.assoc, S.inr_eq, biprod.inr_fst, biprod.inr_snd,
    Category.id_comp, zero_comp, zero_add]

private theorem padded_trivial_iff (h : DGHom k (-1) C C) (dh : dgDifferential k (-1) h = dgId k C)
    {a : R ⟶ V} (b : C ⟶ V) (hb : ∀ w i, Function.Surjective ((moduleComponent b w).f i)) :
    IsModuleTrivialFibration (pad S a b) ↔ ∀ w, QuasiIso (moduleComponent a w) := by
  have eqv (w : Zᵒᵖ) :
      QuasiIso (moduleComponent (pad S a b) w) ↔ QuasiIso (moduleComponent a w) := by
    have hι : QuasiIso (moduleComponent S.inl w) :=
      (pointEquivalence S.inl (inclusionEquivalence S h dh) w).quasiIso_hom
    rw [← quasiIso_iff_comp_left (moduleComponent S.inl w), ← moduleComponent_comp, padLeft]
  refine ⟨fun h' w => (eqv w).mp (h' w).1, fun h' w => ⟨(eqv w).mpr (h' w), ?_⟩⟩
  intro i v
  obtain ⟨c, rfl⟩ := hb w i v
  refine ⟨(moduleComponent S.inr w).f i c, ?_⟩
  have e := congrArg (fun f => moduleComponent f w) (padRight S a b)
  rw [moduleComponent_comp] at e
  exact congrArg (fun f => f.f i c) e

end

/-! ### Swapping the two enveloping factors -/

section
variable {Z : DGCat k}

private abbrev pairSwap (v : Zᵒᵖ × Z) : Zᵒᵖ × Z := (op v.2, v.1.unop)

-- Native factor swap, written using the two coordinates of an enveloping object.
local notation "σ[" k ", " C "; " v ", " w "]" =>
  (inverseDualIndexHom C (unop (Prod.fst v)) (unop (Prod.fst w)) (op (Prod.snd v))
    (op (Prod.snd w)) : dgHomComplex k w v ⟶ dgHomComplex k (pairSwap v) (pairSwap w))

private theorem swapPure {v w : Zᵒᵖ × Z} {p q n : ℤ}
    (a : DGHom k p w.1 v.1) (b : DGHom k q w.2 v.2) (h : p + q = n) :
    σ[k, Z; v, w].f n (dgTensorHom k (X := w) (Y := v) a b h) =
      (p * q).negOnePow • dgTensorHom k (X := pairSwap v) (Y := pairSwap w) b a (by omega) := by
  let K := dgHomComplex k w.1 v.1
  let L := dgHomComplex k w.2 v.2
  have e := ι_koszulBraidingHom (ModuleCat.{u} k) K L p q n h
  rw [koszulBraidingSummand_def] at e
  have he := ConcreteCategory.congr_hom e (TensorProduct.tmul k a b)
  change _ = (p * q).negOnePow • ((HomologicalComplex.ιTensorObj L K q p n (by omega)).hom
    ((β_ (K.X p) (L.X q)).hom.hom (TensorProduct.tmul k a b))) at he
  rw [ModuleCat.MonoidalCategory.braiding_hom_apply] at he
  unfold inverseDualIndexHom
  rw [braiding_eq_koszulBraiding, koszulBraiding_hom, dgTensorHom_def, dgTensorHom_def]
  exact he

private theorem swId (w : Zᵒᵖ × Z) :
    σ[k, Z; w, w].f 0 (dgId k (op w)) = dgId k (pairSwap w) := by
  obtain ⟨⟨x⟩, y⟩ := w
  rw [dgId_op, dgId_tensor, swapPure, dgId_tensor]
  simp only [mul_zero, Int.negOnePow_zero, one_smul, dgId_op, pairSwap]
  rfl

private theorem tensorSmul₁ {A B : Zᵒᵖ × Z} (e : ℤˣ) {i j n : ℤ} (a : DGHom k i A.1 B.1)
    (b : DGHom k j A.2 B.2) (h : i + j = n) :
    dgTensorHom k (X := A) (Y := B) (e • a) b h = e • dgTensorHom k a b h := by
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul k, smul_dgTensorHom]

private theorem tensorSmul₂ {A B : Zᵒᵖ × Z} (e : ℤˣ) {i j n : ℤ} (a : DGHom k i A.1 B.1)
    (b : DGHom k j A.2 B.2) (h : i + j = n) :
    dgTensorHom k (X := A) (Y := B) a (e • b) h = e • dgTensorHom k a b h := by
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul k, dgTensorHom_smul]

private theorem swCompPure {v w t : Zᵒᵖ × Z} {i j i' j' r s n : ℤ}
    (a : DGHom k i w.1 v.1) (b : DGHom k j w.2 v.2)
    (c : DGHom k i' t.1 w.1) (d : DGHom k j' t.2 w.2)
    (hr : i + j = r) (hs : i' + j' = s) (hn : r + s = n) :
    σ[k, Z; v, t].f n (dgComp (C := (Zᵒᵖ × Z)ᵒᵖ) k (X := op v) (Y := op w) (Z := op t)
      (dgTensorHom k (X := w) (Y := v) a b hr) (dgTensorHom k (X := t) (Y := w) c d hs) hn) =
    dgComp k (σ[k, Z; v, w].f r (dgTensorHom k (X := w) (Y := v) a b hr))
      (σ[k, Z; w, t].f s (dgTensorHom k (X := t) (Y := w) c d hs)) hn := by
  obtain ⟨⟨x⟩, y⟩ := v
  obtain ⟨⟨x'⟩, y'⟩ := w
  obtain ⟨⟨x''⟩, y''⟩ := t
  subst r s
  rw [dgComp_op, dgComp_dgTensorHom]
  erw [map_zsmul_unit, map_zsmul_unit, swapPure,
    swapPure, swapPure, units_smul_dgComp, dgComp_units_smul, dgComp_dgTensorHom]
  erw [dgComp_op (C := Z.carrier) k (X := x'') (Y := x') (Z := x) c a rfl,
    dgComp_op (C := Z.carrier) k (X := y) (Y := y') (Z := y'') b d rfl]
  erw [tensorSmul₂, tensorSmul₁]
  have contract {G : Type u} [AddCommGroup G] (a b c d : ℤ) (u : G) :
      a.negOnePow • b.negOnePow • c.negOnePow • d.negOnePow • u =
        (a + (b + (c + d))).negOnePow • u := by simp only [smul_smul, ← Int.negOnePow_add]
  erw [contract, contract]
  have signs : ((i + j) * (i' + j') + (j' * i + ((i' + i) * (j' + j) + i' * i))).negOnePow =
      (i * j + (i' * j' + (i * j' + j * j'))).negOnePow := by
    rw [Int.negOnePow_eq_iff]
    exact ⟨i * i' + j * i' + i * j', by ring⟩
  rw [signs]
  apply congrArg (_ • ·)
  have aux {l m l' m' : ℤ} (hl : j' + j = l) (hm : i + i' = m)
      (hl' : j' + j = l') (hm' : i + i' = m') (e : l + m = n) (e' : l' + m' = n) :
      dgTensorHom k (X := (op y, x)) (Y := (op y'', x''))
        (dgComp (C := Z.carrier) k d b hl) (dgComp (C := Z.carrier) k a c hm) e =
      dgTensorHom k (X := (op y, x)) (Y := (op y'', x''))
        (dgComp (C := Z.carrier) k d b hl') (dgComp (C := Z.carrier) k a c hm') e' := by
    subst l m l' m'; rfl
  exact aux _ _ _ _ _ _

private theorem swComp {v w t : Zᵒᵖ × Z} {r s n : ℤ} (a : DGHom k r w v)
    (b : DGHom k s t w) (h : r + s = n) :
    σ[k, Z; v, t].f n (dgComp (C := (Zᵒᵖ × Z)ᵒᵖ) k (X := op v) (Y := op w) (Z := op t) a b h) =
    dgComp k (σ[k, Z; v, w].f r a) (σ[k, Z; w, t].f s b) h := by
  induction a using dgTensorHom_induction k with
  | tmul i j h₁ a b₁ =>
    induction b using dgTensorHom_induction k with
    | tmul i' j' h₂ c d => exact swCompPure a b₁ c d h₁ h₂ h
    | add a₁ a₂ h₁ h₂ =>
      rw [dgComp_add]
      erw [map_add, map_add, dgComp_add, h₁, h₂]
  | add a₁ a₂ h₁ h₂ =>
    rw [add_dgComp]
    erw [map_add, map_add, add_dgComp, h₁, h₂]

private def swap (Z : DGCat k) :
    EnrichedFunctor (Cochains k) (enveloping Z Z)ᵒᵖ (enveloping Z Z).carrier :=
  EnrichedFunctor.ofDGMap (fun v => pairSwap v.unop)
    (fun {v w} i => (σ[k, Z; v.unop, w.unop].f i).hom)
    (fun {v w} i a =>
      (ConcreteCategory.congr_hom (σ[k, Z; v.unop, w.unop].comm i (i + 1)) a).symm)
    (fun v => swId v.unop) (fun a b h => swComp a b h)

private noncomputable def rawDual (M : DGDerivedModules k (enveloping Z Z)) :
    RightModule k (enveloping Z Z) :=
  ⟨((swap Z).comp (Cochains k) (dgYoneda k)).comp (Cochains k) (cochainCorepresentable M.obj)⟩

private theorem swap_map (v w : (enveloping Z Z)ᵒᵖ) (p : ℤ) (a : DGHom k p v w) :
    (swap Z).dgMap p a = σ[k, Z; v.unop, w.unop].f p a := by
  exact EnrichedFunctor.dgMap_ofDGMap (fun v : (enveloping Z Z)ᵒᵖ => pairSwap v.unop)
    (fun {v w} i => (σ[k, Z; v.unop, w.unop].f i).hom)
    (fun {v w} i a =>
      (ConcreteCategory.congr_hom (σ[k, Z; v.unop, w.unop].comm i (i + 1)) a).symm)
    (fun v => swId v.unop) (fun a b h => swComp a b h) p a

private theorem raw_action (M : DGDerivedModules k (enveloping Z Z)) (x x' : Z) (y y' : Zᵒᵖ)
    (p : ℤ) (a : DGHom k p (moduleIndex Z Z x y) (moduleIndex Z Z x' y')) :
    (rawDual M).toEnrichedFunctor.dgMap p a = moduleDualAction Z M x x' y y' p a := by
  unfold rawDual
  rw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap, swap_map]
  rfl

end

/-! ### Representable precomposition and its homotopies -/

section
variable {C : DGCat k} {M N : RightModule k C}

private theorem pre_apply (f : M ⟶ N) (V : RightModule k C) (r : ℤ) (v : DGHom k r N V) :
    (homPrecompose f V).f r v = dgComp k (moduleCycle f) v (zero_add r) := by
  let g := dgClosedHomOf k (moduleCycle f) (DGFunctor.homEquivDGCycles k M N f).property
  exact (eHomWhiskerRight_f_apply k g _ r v).trans
    (congrArg (fun z : DGHom k 0 M N => dgComp k z v (zero_add r))
      (dgClosedHom_dgClosedHomOf k _ _))

end

private theorem action_apply {C : DGCat k} (M : DGDerivedModules k (enveloping C C))
    (x x' : C) (y y' : Cᵒᵖ) (p r s : ℤ) (h : r + p = s)
    (a : DGHom k p (moduleIndex C C x y) (moduleIndex C C x' y'))
    (v : (moduleDualValue C M x y).X r) :
    (moduleDualAction C M x x' y y' p a).v r s h v = (r * p).negOnePow •
      dgComp k v ((dgYoneda k (C := enveloping C C)).dgMap p
        ((inverseDualIndexHom C x x' y y').f p a)) h := by
  unfold moduleDualAction cochainCorepresentable
  erw [EnrichedFunctor.dgMap_ofDGMap]
  · exact dgPostcomp_v k M.obj _ r s h v
  · exact fun i g => dgPostcomp_dgDifferential k (op M.obj) g
  · exact fun g b t => dgPostcomp_dgComp k (op M.obj) g b t

private theorem interchanges {C : DGCat k} {M N : DGDerivedModules k (enveloping C C)}
    (f : M.obj ⟶ N.obj) (x x' : C) (y y' : Cᵒᵖ) (p r s : ℤ) (h : r + p = s)
    (a : DGHom k p (moduleIndex C C x y) (moduleIndex C C x' y'))
    (v : (moduleDualValue C N x y).X r) :
    (homPrecompose f _).f s ((moduleDualAction C N x x' y y' p a).v r s h v) =
      (moduleDualAction C M x x' y y' p a).v r s h ((homPrecompose f _).f r v) := by
  let V := (dgYoneda k (C := enveloping C C)).obj (op y.unop, x)
  let W := (dgYoneda k (C := enveloping C C)).obj (op y'.unop, x')
  let b : DGHom k p V W := (dgYoneda k).dgMap p ((inverseDualIndexHom C x x' y y').f p a)
  let z : DGHom k r M.obj V := (homPrecompose f V).f r v
  refine (congrArg ((homPrecompose f W).f s) (action_apply N x x' y y' p r s h a v)).trans ?_
  refine Eq.trans ?_ (action_apply M x x' y y' p r s h a z).symm
  change (homPrecompose f W).f s ((r * p).negOnePow • dgComp k v b h) =
    (r * p).negOnePow • dgComp k z b h
  rw [map_zsmul_unit]
  apply congrArg ((r * p).negOnePow • ·)
  refine (pre_apply f W s (dgComp k v b h)).trans ?_
  exact ((dgComp_assoc k (moduleCycle f) v b (zero_add r) h (by omega : 0 + r + p = s)).symm).trans
    (congrArg (fun t : DGHom k r M.obj V => dgComp k t b h) (pre_apply f V r v).symm)

section
variable {C : DGCat k} {M N : DGDerivedModules k (enveloping C C)}

private def preAt (f : M.obj ⟶ N.obj) (DN : ModuleLeftDualModel C N) (w : (enveloping C C)ᵒᵖ) :
    DN.module.toEnrichedFunctor.obj w ⟶ (rawDual M).toEnrichedFunctor.obj w :=
  (DN.valueIso w.unop.1.unop (op w.unop.2)).hom ≫
    homPrecompose f ((dgYoneda k).obj (pairSwap w.unop))

private def rawMap (f : M.obj ⟶ N.obj) (DN : ModuleLeftDualModel C N) : DN.module ⟶ rawDual M := by
  refine DGNatTrans.ofDGApp (fun w => Cochain.ofHom (preAt f DN w)) ?_ ?_
  · intro w
    exact (mem_dgCycles k).mpr ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _))
  · intro w w' p a
    obtain ⟨⟨⟨x⟩, y⟩⟩ := w
    obtain ⟨⟨⟨x'⟩, y'⟩⟩ := w'
    apply Cochain.ext
    intro r s h
    rw [dgComp_v k _ _ _ r s s h (add_zero s), dgComp_v k _ _ _ r r s (add_zero r) h]
    simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
    erw [raw_action M x x' (op y) (op y') p a]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
    exact (congrArg ((homPrecompose f _).f s) (DN.action_eq x x' (op y) (op y') p r s h a v)).trans
      (interchanges (M := M) (N := N) f x x' (op y) (op y') p r s h a _)

private theorem componentRaw (f : M.obj ⟶ N.obj) (DN : ModuleLeftDualModel C N)
    (w : (enveloping C C)ᵒᵖ) :
    moduleComponent (rawMap f DN) w = preAt f DN w := by
  ext1 i
  change ((rawMap f DN).dgApp w : Cochain _ _ 0).v i i _ = _
  unfold rawMap
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp] <;> first | assumption | rfl

end

private def buildComparison {P : Cospan (k := k)} {S : NegativeTraceSystem k} {n : ℤ}
    {D : ModuleData P S n} {K : InductionData D} {B : BarCounitSquare D K}
    (Q : ModuleHomotopyPushout B.square) : DualCotangentComparison B Q := by
  let M : DGDerivedModules k (enveloping P.Z P.Z) := ⟨Q.cone.module, Q.cone.cofibrant⟩
  let N : DGDerivedModules k (enveloping P.Z P.Z) := ⟨D.DZ.bar.module, D.DZ.bar.cofibrant⟩
  let DN := InverseDualModel.toModuleLeftDual D.DZ.inverse
  let f : M.obj ⟶ N.obj := Q.comparison.map
  let R : DGDerivedModules k (enveloping P.Z P.Z) :=
    ⟨DN.replacement.module, DN.replacement.cofibrant⟩
  let X := rawDual M
  let T := DiskConstruction.cover X
  let L := dg_module_biproduct k (enveloping P.Z P.Z) R T.object
  let b := DN.replacement.augmentation ≫ rawMap f DN
  let a := pad L.toModuleBiproductModel b T.map
  have hb (w : (enveloping P.Z P.Z)ᵒᵖ) : QuasiIso (moduleComponent b w) := by
    change QuasiIso (moduleComponent (DN.replacement.augmentation ≫ rawMap f DN) w)
    rw [moduleComponent_comp, componentRaw]
    have hε : QuasiIso (moduleComponent DN.replacement.augmentation w) :=
      (DN.replacement.trivialFibration w).1
    have hp : QuasiIso (homPrecompose f ((dgYoneda k).obj (pairSwap w.unop))) := by
      let V := (dgYoneda k (C := enveloping P.Z P.Z)).obj (pairSwap w.unop)
      exact quasiIso_eHomWhiskerRight_of_isIso_homOf k
        (DGFunctor.homEquivDGCycles k M.obj N.obj f).property
        (isIso_homOf_homEquivDGCycles M.property N.property f Q.universal) V
    let v := DN.valueIso w.unop.1.unop (op w.unop.2)
    have hiso : IsIso v.hom := v.isIso_hom
    have hv : QuasiIso v.hom := quasiIso_of_isIso v.hom
    exact quasiIso_comp _ _ (hφ := hε) (hφ' := quasiIso_comp _ _ (hφ := hv) (hφ' := hp))
  let DM : ModuleLeftDualModel P.Z M :=
    { module := X
      valueIso := fun _ _ => Iso.refl _
      action_eq := fun x x' y y' p r s hs g z =>
        congrArg (fun a : Cochain (moduleDualValue P.Z M x y) (moduleDualValue P.Z M x' y') p =>
          (a.v r s hs).hom z) (raw_action M x x' y y' p g)
      replacement := ⟨L.module, a, L.cofibrant,
        (padded_trivial_iff L.toModuleBiproductModel T.homotopy T.contraction
          (a := b) T.map T.onto).mpr hb⟩ }
  let cmp : ModuleDualMapModel M N f DM DN :=
    { map := L.inl
      normalized := by
        intro x y r
        let w := moduleIndex P.Z P.Z x y
        have eqn := congrArg (fun v => moduleComponent v w)
          (padLeft L.toModuleBiproductModel b T.map)
        change moduleComponent (L.inl ≫ a) w =
          moduleComponent (DN.replacement.augmentation ≫ rawMap f DN) w at eqn
        rw [moduleComponent_comp, moduleComponent_comp, componentRaw] at eqn
        change (moduleComponent L.inl w).f r ≫ (moduleComponent a w).f r ≫ 𝟙 _ = _
        rw [Category.comp_id]
        exact congrArg (fun v => v.f r) eqn }
  exact ⟨DM, cmp, inclusionEquivalence L.toModuleBiproductModel T.homotopy T.contraction⟩

end BarCounitDual

namespace WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted

public section

/-- The one source 6.1 comparison is dualized by its actual representable Hom precomposition. -/
@[nolint defsWithUnderscore]
def dg_morita_bar_counit_pushout_dual (k : Type u) [Field k]
    (P : Cospan (k := k)) (S : NegativeTraceSystem k) (n : ℤ)
    (D : ModuleData P S n) (K : InductionData D) (B : BarCounitSquare D K)
    (Q : ModuleHomotopyPushout B.square) : DualCotangentComparison B Q :=
  BarCounitDual.buildComparison Q

end

end WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted

end
