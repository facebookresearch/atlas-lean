/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import MathlibExt.GroupTheory.FreeGroup.AffineComparison
import MathlibExt.GroupTheory.FreeGroup.BiOrder
import MathlibExt.GroupTheory.FreeGroup.IndependentSequences
import MathlibExt.GroupTheory.FreeGroup.OrderCutCode
import MathlibExt.GroupTheory.FreeGroup.RealizedCodes
import MathlibExt.GroupTheory.FreeGroup.RelativeGenerator
import MathlibExt.GroupTheory.OrderedFreeGroupLocalTranslations
import MathlibExt.GroupTheory.OrderTypeAbelianRealizationKourovka3Problem19
import MathlibExt.GroupTheory.UltrafilterIntervalGame

/-!
# Tests for local formulas and independent sequences

The tests extract a witness from the refutation and check the free-group bi-order, generator
replacement, coordinate separation, and the ultrafilter game. They also check pullback values
for an injection and interval control for a translated rational cut code.
-/

open Filter Set
open MathlibExt.GroupTheory

-- Extract an ordered-group witness that rules out every abelian target, not just one group law.
open OrderTypeAbelianRealizationKourovka3Problem19Wanted in
example : ∃ (G : Type) (_g : Group G) (_o : LinearOrder G) (_l : MulLeftMono G)
    (_r : MulRightMono G), ∀ (A : Type) (_a : CommGroup A) (_b : LinearOrder A)
    (_h : IsOrderedMonoid A), ¬Nonempty (G ≃o A) := by
  simpa only [orderTypeRealizedByAbelianGroup, not_forall, not_exists] using
    orderTypeRealizedByAbelianGroup_refuted

-- Doubling the image of 3 under successor gives 8, whose unique preimage is 7.
open FreeGroupOrderCarrier in
example : pull Nat.succ (fun y ↦ some (2 * y)) 3 = some 7 :=
  (pull_spec Nat.succ_injective).mpr rfl

-- An output of zero has no preimage under successor.
open FreeGroupOrderCarrier in
example : pull Nat.succ (fun _ ↦ some 0) 3 = none := by
  cases he : pull Nat.succ (fun _ ↦ some 0) 3 with
  | none => rfl
  | some n =>
    have h : some 0 = some n.succ := (pull_spec Nat.succ_injective).mp he
    exact (Nat.succ_ne_zero n (Option.some_inj.mp h).symm).elim

-- For the rational translation z ↦ z + 1, trap all values near 0 inside (1/2, 3/2).
open OrderCutCode in
example (d : ℕ → ℚ) (hd : Function.Surjective d) :
    ∃ a b : ℚ, 0 ∈ Ioo a b ∧ ∀ z ∈ Ioo a b, z + 1 ∈ Ioo (1 / 2 : ℚ) (3 / 2) := by
  let f (i : ℕ) := d i + 1
  have hf (a b : ℚ) (hab : a < b) : ∃ i, f i ∈ Ioo a b := by
    obtain ⟨r, har, hrb⟩ := exists_between hab
    obtain ⟨i, hi⟩ := hd (r - 1)
    exact ⟨i, by simpa [f, hi] using And.intro har hrb⟩
  have graph (z : ℚ) : Rel d f z (z + 1) := fun i ↦
    ⟨(add_lt_add_iff_right (1 : ℚ)).symm, (add_lt_add_iff_right (1 : ℚ)).symm⟩
  obtain ⟨a, b, hab, htrap⟩ := trap hf (graph 0)
    (u := (1 / 2 : ℚ)) (v := (3 / 2 : ℚ)) (by norm_num) (by norm_num)
  exact ⟨a, b, hab, fun z hz ↦ htrap z hz (z + 1) (graph z)⟩

-- The coordinate orders supply the left and right monotonicity classes together.
example (n : ℕ) : ∃ o : LinearOrder (FreeGroup (Fin (n + 1))),
    let _ord := o
    MulLeftMono (FreeGroup (Fin (n + 1))) ∧ MulRightMono (FreeGroup (Fin (n + 1))) := by
  exact (isOrderable_iff_exists_mulLeftMono_mulRightMono _).mp
    (FreeGroupBiOrder.freeGroup_isOrderable _)

-- Squaring the distinguished letter does not generate it over the other basis letters.
example {X : Type*} {x : X} {s : Set X} (hx : x ∉ s) :
    FreeGroup.of x ∉ Subgroup.closure (FreeGroup.of '' s) ⊔
      Subgroup.zpowers (FreeGroup.of x ^ 2) := by
  classical
  intro h
  have hx' : FreeGroup.of x ∈ Subgroup.closure (FreeGroup.of '' insert x s) :=
    Subgroup.subset_closure (Set.mem_image_of_mem _ (mem_insert x s))
  have hmem := Subgroup.pow_mem (Subgroup.closure (FreeGroup.of '' insert x s)) hx' 2
  obtain ⟨a, ha, b, hb, he⟩ := RelativeGenerator.eq_mul_generator_mul_of_mem_sup hx hmem h
  let z := FreeGroup.lift fun i : X ↦ if i = x then Multiplicative.ofAdd (1 : ℤ) else 1
  have hz : EqOn z (1 : FreeGroup X →* Multiplicative ℤ)
      (Subgroup.closure (FreeGroup.of '' s)) := by
    apply MonoidHom.eqOn_closure
    rintro _ ⟨i, hi, rfl⟩
    simp [z, ne_of_mem_of_not_mem hi hx]
  rcases he with e | e <;> have hh := congrArg z e <;>
    simp only [map_pow, map_mul, map_inv, hz ha, hz hb, MonoidHom.one_apply,
      one_mul, mul_one] at hh <;>
    have k := congrArg Multiplicative.toAdd hh <;> simp [z] at k

-- A single signed translation cannot fix one basis letter and invert another.
example (A B : FreeGroup (Fin 2)) (m : ℤ) (hm : m = 1 ∨ m = -1)
    (h : A * FreeGroup.of 0 ^ m * B = FreeGroup.of 0) :
    A * FreeGroup.of 1 ^ m * B ≠ (FreeGroup.of 1)⁻¹ := by
  intro he
  have cmp := FreeGroupAffineComparison.eq_of_affine_at_two_letters
    (s := (∅ : Set (Fin 2))) (x := 0) (y := 1) (by decide) (by simp) (by simp)
    (a := 1) (b := 1) (c := 1) (d := 1) (i := 1) (j := -1) hm
    (one_mem _) (one_mem _) (one_mem _) (one_mem _) (by simpa using h) (by simpa using he)
  omega

-- Prescribing identity coordinates does not prevent two streams from separating eventually.
example (m : ℕ) : ∃ v : (ℕ → Fin 2) → (n : ℕ) → FreeGroup (Fin (n + 1)),
    (∀ r n, n < m → v r n = 1) ∧ ∀ r s, r ≠ s → ∀ᶠ n in atTop, v r n ≠ v s n := by
  obtain ⟨v, hv, _, hw⟩ := IndependentSequences.exists_independent_in_cylinder m (fun _ ↦ 1)
  refine ⟨v, hv, fun r s hrs ↦ ?_⟩
  have hdiv : FreeGroup.of r / FreeGroup.of s ≠ 1 :=
    fun h ↦ hrs (FreeGroup.of_injective (div_eq_one.mp h))
  filter_upwards [hw _ hdiv] with n hn he
  exact hn (by simpa only [map_div, FreeGroup.lift_apply_of, div_eq_one] using he)

-- With the strategy that claims the next integer, the reply sequence can avoid the ultrafilter.
example : ∃ m : ℕ → ℕ, StrictMono m ∧ range m ∉ hyperfilter ℕ := by
  let f (s : Finset ℕ) := s.sup id + 1
  obtain ⟨m, hm, _, _, hbad⟩ := UltrafilterIntervalGame.exists_play_not_mem
    (U := hyperfilter ℕ) hyperfilter_le_cofinite f
  refine ⟨m, hm, fun h ↦ hbad (mem_of_superset h ?_)⟩
  rintro _ ⟨n, rfl⟩
  right
  refine mem_iUnion.mpr ⟨n, ?_⟩
  change m n ≤ m n ∧ m n < f ((Finset.range (n + 1)).image m)
  refine ⟨le_rfl, ?_⟩
  have hmem : m n ∈ (Finset.range (n + 1)).image m := Finset.mem_image_of_mem m (by simp)
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem)

-- If an abelian realization exists, some increasing permutation lacks even one affine interval.
example {G : Type*} [Group G] [IsFreeGroup G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    [Uncountable G] (d : ℕ → G) (hd : ∀ u v : G, u < v → ∃ n, d n ∈ Ioo u v)
    {A : Type*} [CommGroup A] [LinearOrder A] [IsOrderedMonoid A] (e : G ≃o A) :
    ∃ t : G ≃o G, ∀ u v : G, u < v → ∀ a b : G, ∃ x ∈ Ioo u v, t x ≠ a * x * b := by
  by_contra! h
  exact LocalTranslations.not_orderIso_commGroup_of_affine_interval d hd h ⟨e⟩
