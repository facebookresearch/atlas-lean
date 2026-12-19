/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Linarith

/-!
# A simple group with unbounded commutator length

`simpleGroupUnboundedCommutatorLength_holds` constructs a simple direct limit using wreath
products with finite alternating groups. Averaging preserves the reduced-word quasimorphism
from the initial free product, giving witnesses of arbitrarily large commutator length.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SimpleGroupUnboundedCommutatorLengthKourovka14Problem13Wanted

/-- **Products of at most $n$ commutators.** An element $z$ of a group $G$ is a product of at most
$n$ commutators when $z = [x_1, y_1] \cdots [x_k, y_k]$ for some $k \le n$ and some
$x_1, y_1, \dots, x_k, y_k \in G$, where $[x, y] = x y x^{-1} y^{-1}$; for $k = 0$ the product is
the identity. -/
def IsProductOfCommutators {G : Type*} [Group G] (n : ℕ) (z : G) : Prop :=
  ∃ l : List (G × G), l.length ≤ n ∧ (l.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod = z

/-- **Unbounded commutator length.** A group $G$ has unbounded commutator length when for every
natural number $n$ some element of the derived subgroup $[G, G]$ is not a product of at most $n$
commutators $x y x^{-1} y^{-1}$ with $x, y \in G$. -/
def CommutatorLengthUnbounded (G : Type*) [Group G] : Prop :=
  ∀ n : ℕ, ∃ z ∈ commutator G, ¬ IsProductOfCommutators n z

/-- **Kourovka Problem 14.13(a) (Bardakov).** The statement that there is a simple group $G$ such
that for every natural number $n$ some element of the derived subgroup $[G, G]$ is not a product of
at most $n$ commutators $x y x^{-1} y^{-1}$ with $x, y \in G$. -/
def simpleGroupUnboundedCommutatorLength : Prop :=
  ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ CommutatorLengthUnbounded G

section Helpers

variable {G : Type*} [Group G]

private theorem commutator_bound (q : G → ℝ) (D : ℝ)
    (hInv : ∀ x, q x⁻¹ = -q x) (hMul : ∀ x y, |q (x * y) - q x - q y| ≤ D)
    (x y : G) : |q (x * y * x⁻¹ * y⁻¹)| ≤ 3 * D := by
  have h₁ := abs_le.mp (hMul x y)
  have h₂ := abs_le.mp (hMul (x * y) x⁻¹)
  have h₃ := abs_le.mp (hMul (x * y * x⁻¹) y⁻¹)
  rw [hInv] at h₂ h₃
  exact abs_le.mpr ⟨by linarith [h₁.1, h₂.1, h₃.1], by linarith [h₁.2, h₂.2, h₃.2]⟩

private theorem product_bound (q : G → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hInv : ∀ x, q x⁻¹ = -q x) (hMul : ∀ x y, |q (x * y) - q x - q y| ≤ D)
    {n : ℕ} {z : G} (hz : IsProductOfCommutators n z) : |q z| ≤ 4 * D * n := by
  obtain ⟨l, hl, rfl⟩ := hz
  suffices h : |q (l.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod| ≤ 4 * D * l.length by
    apply h.trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
  clear hl n
  induction l with
  | nil =>
    have hOne := hInv (1 : G)
    simp only [inv_one] at hOne
    have hZero : q 1 = 0 := by linarith
    simp [hZero]
  | cons p l ih =>
    let c := p.1 * p.2 * p.1⁻¹ * p.2⁻¹
    let w := (l.map fun a => a.1 * a.2 * a.1⁻¹ * a.2⁻¹).prod
    have hc := abs_le.mp (commutator_bound q D hInv hMul p.1 p.2)
    have hw := abs_le.mp ih
    have hm := abs_le.mp (hMul c w)
    change - (3 * D) ≤ q c ∧ q c ≤ 3 * D at hc
    change - (4 * D * l.length) ≤ q w ∧ q w ≤ 4 * D * l.length at hw
    change |q (c * w)| ≤ 4 * D * (↑(l.length + 1) : ℝ)
    push_cast
    exact abs_le.mpr ⟨by linarith [hc.1, hw.1, hm.1], by linarith [hc.2, hw.2, hm.2]⟩

private theorem unbounded_of_quasimorphism (q : G → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hInv : ∀ x, q x⁻¹ = -q x) (hMul : ∀ x y, |q (x * y) - q x - q y| ≤ D)
    (hUnbounded : ∀ r : ℝ, ∃ z ∈ commutator G, r < |q z|) :
    CommutatorLengthUnbounded G := by
  intro n
  obtain ⟨z, hz, hq⟩ := hUnbounded (4 * D * n)
  exact ⟨z, hz, fun h => hq.not_ge (product_bound q D hD hInv hMul h)⟩

private def limitOf {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {A : ι → Type*} [∀ i, Group (A i)]
    (f : ∀ i j, i ≤ j → A i →* A j) [DirectedSystem A (f · · ·)]
    (i : ι) : A i →* DirectLimit A f where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' x y := (DirectLimit.mul_def i x y).symm

private theorem simple_of_directLimit {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {A : ι → Type*} [∀ i, Group (A i)] [∀ i, Nontrivial (A i)]
    (f : ∀ i j, i ≤ j → A i →* A j) [DirectedSystem A (f · · ·)]
    (hInj : ∀ i j h, Function.Injective (f i j h))
    (hGen : ∀ i (x : A i), x ≠ 1 → ∃ j, ∃ h : i ≤ j,
      Subgroup.normalClosure {f i j h x} = ⊤) :
    IsSimpleGroup (DirectLimit A f) := by
  let i : ι := Classical.choice inferInstance
  let : Nontrivial (DirectLimit A f) := (DirectLimit.mk_injective f hInj i).nontrivial
  refine { eq_bot_or_eq_top_of_normal := ?_ }
  intro N hN
  by_cases hBot : N = ⊥
  · exact Or.inl hBot
  refine Or.inr (eq_top_iff.mpr fun b _ => ?_)
  obtain ⟨⟨a, haN⟩, haOne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hBot
  obtain ⟨j, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ f a b
  have hx : x ≠ 1 := by
    intro e
    apply haOne
    apply Subtype.ext
    change (⟦⟨j, x⟩⟧ : DirectLimit A f) = 1
    rw [e, ← DirectLimit.one_def j]
  obtain ⟨k, hjk, hk⟩ := hGen j x hx
  let M := N.comap (limitOf f k)
  let : M.Normal := hN.comap (limitOf f k)
  have hMx : f j k hjk x ∈ M := by
    change (⟦⟨k, f j k hjk x⟩⟧ : DirectLimit A f) ∈ N
    rwa [DirectLimit.mk_apply j k x hjk]
  have hTop : (⊤ : Subgroup (A k)) ≤ M := by
    rw [← hk]
    exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hMx)
  have hy : f j k hjk y ∈ M := hTop (by simp)
  change (⟦⟨k, f j k hjk y⟩⟧ : DirectLimit A f) ∈ N at hy
  rwa [DirectLimit.mk_apply j k y hjk] at hy

private theorem unbounded_of_directLimit {ι : Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {A : ι → Type*} [∀ i, Group (A i)]
    (f : ∀ i j, i ≤ j → A i →* A j) [DirectedSystem A (f · · ·)]
    (q : ∀ i, A i → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hCompat : ∀ i j h x, q j (f i j h x) = q i x)
    (hInv : ∀ i (x : A i), q i x⁻¹ = -q i x)
    (hMul : ∀ i (x y : A i), |q i (x * y) - q i x - q i y| ≤ D)
    (i : ι) (hUnbounded : ∀ r : ℝ, ∃ x ∈ commutator (A i), r < |q i x|) :
    CommutatorLengthUnbounded (DirectLimit A f) := by
  let Q := DirectLimit.lift f q (fun i j h x => (hCompat i j h x).symm)
  apply unbounded_of_quasimorphism Q D hD
  · intro x
    induction x using DirectLimit.induction with
    | _ j x =>
      rw [DirectLimit.inv_def]
      exact hInv j x
  · intro x y
    induction x, y using DirectLimit.induction₂ with
    | _ j x y =>
      rw [DirectLimit.mul_def]
      exact hMul j x y
  · intro r
    obtain ⟨x, hx, h⟩ := hUnbounded r
    refine ⟨limitOf f i x, ?_, h⟩
    have hmap : limitOf f i x ∈ (commutator (A i)).map (limitOf f i) := ⟨x, hx, rfl⟩
    rw [map_commutator_eq] at hmap
    exact Subgroup.commutator_mono le_top le_top hmap

private def wreathDiagonal {H : Type*} [Group H] (p : G →* H) :
    G →* RegularWreathProduct G H where
  toFun g := ⟨fun _ => g, p g⟩
  map_one' := by ext i <;> simp
  map_mul' x y := by ext i <;> simp [RegularWreathProduct.mul_left]

private theorem wreathDiagonal_injective {H : Type*} [Group H] (p : G →* H) :
    Function.Injective (wreathDiagonal p) := by
  intro x y h
  exact congrArg (fun a : RegularWreathProduct G H => a.left 1) h

open scoped BigOperators in
private noncomputable def wreathAverage {H : Type*} [Group H] [Fintype H]
    (q : G → ℝ) (x : RegularWreathProduct G H) : ℝ :=
  (∑ i : H, q (x.left i)) / Fintype.card H

open scoped BigOperators in
private theorem wreathAverage_diagonal {H : Type*} [Group H] [Fintype H]
    (p : G →* H) (q : G → ℝ) (x : G) : wreathAverage q (wreathDiagonal p x) = q x := by
  have hc : (Fintype.card H : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  simp [wreathAverage, wreathDiagonal, hc, mul_comm]

open scoped BigOperators in
private theorem wreathAverage_inv {H : Type*} [Group H] [Fintype H]
    (q : G → ℝ) (hInv : ∀ x, q x⁻¹ = -q x) (x : RegularWreathProduct G H) :
    wreathAverage q x⁻¹ = -wreathAverage q x := by
  unfold wreathAverage
  simp only [RegularWreathProduct.inv_left, Pi.inv_apply, hInv, Finset.sum_neg_distrib,
    neg_div]
  exact congrArg (fun t : ℝ => -(t / Fintype.card H))
    (Equiv.sum_comp (Equiv.mulLeft x.right : H ≃ H) (fun i => q (x.left i)))

open scoped BigOperators in
private theorem wreathAverage_mul {H : Type*} [Group H] [Fintype H] (q : G → ℝ) (D : ℝ)
    (hMul : ∀ x y, |q (x * y) - q x - q y| ≤ D) (x y : RegularWreathProduct G H) :
    |wreathAverage q (x * y) - wreathAverage q x - wreathAverage q y| ≤ D := by
  have hc : 0 < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hperm := Equiv.sum_comp (Equiv.mulLeft x.right⁻¹ : H ≃ H) (fun i => q (y.left i))
  change (∑ i : H, q (y.left (x.right⁻¹ * i))) = _ at hperm
  unfold wreathAverage
  rw [← hperm, ← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    abs_div, abs_of_pos hc, div_le_iff₀ hc]
  simp only [RegularWreathProduct.mul_left, Pi.mul_apply]
  calc
    _ ≤ ∑ i : H, |q (x.left i * y.left (x.right⁻¹ * i)) -
        q (x.left i) - q (y.left (x.right⁻¹ * i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : H, D := Finset.sum_le_sum fun i _ => hMul _ _
    _ = _ := by simp [mul_comm]

private def wreathBase {H : Type*} [Group H] : (H → G) →* RegularWreathProduct G H where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' f g := by ext i <;> simp [RegularWreathProduct.mul_left]

private def wreathSingle {H : Type*} [Group H] [DecidableEq H] (i : H) :
    G →* RegularWreathProduct G H :=
  wreathBase.comp (MonoidHom.mulSingle (fun _ : H => G) i)

private theorem wreathBase_mem {H : Type*} [Group H] [Finite H] [DecidableEq H]
    (N : Subgroup (RegularWreathProduct G H))
    (h : ∀ i g, wreathSingle i g ∈ N) (f : H → G) : wreathBase f ∈ N := by
  let finiteH : Fintype H := Fintype.ofFinite H
  have aux (s : Finset H) : wreathBase (fun i => if i ∈ s then f i else 1) ∈ N := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false]
      change wreathBase (1 : H → G) ∈ N
      rw [map_one]
      exact N.one_mem
    | @insert i s hi ih =>
      have heq : (fun j => if j ∈ insert i s then f j else 1) =
          Pi.mulSingle (M := fun _ : H => G) i (f i) * (fun j => if j ∈ s then f j else 1) := by
        funext j
        by_cases e : j = i
        · subst j
          simp [hi]
        · simp [e]
      rw [heq, map_mul]
      exact N.mul_mem (h i (f i)) ih
  simpa using aux Finset.univ

private theorem perfect_range_le_commutator {H : Type*} [Group H] [Group.IsPerfect G]
    (f : G →* H) (g : G) : f g ∈ commutator H := by
  have h : f g ∈ (commutator G).map f := ⟨g, Group.IsPerfect.mem_commutator, rfl⟩
  rw [map_commutator_eq] at h
  exact Subgroup.commutator_mono le_top le_top h

private theorem wreathPerfect {H : Type*} [Group H] [Finite H]
    [Group.IsPerfect G] [Group.IsPerfect H] : Group.IsPerfect (RegularWreathProduct G H) := by
  classical
  refine Group.isPerfect_def.mpr (eq_top_iff.mpr fun x _ => ?_)
  have he : wreathBase x.left * RegularWreathProduct.inl x.right = x := by
    ext i <;> simp [wreathBase, RegularWreathProduct.mul_left]
  rw [← he]
  exact Subgroup.mul_mem _ (wreathBase_mem _ (fun i => perfect_range_le_commutator
    (wreathSingle i)) _) (perfect_range_le_commutator RegularWreathProduct.inl _)

private theorem wreathResiduallyFinite {H : Type} [Group H] [Finite H]
    {G : Type} [Group G] [Group.ResiduallyFinite G] :
    Group.ResiduallyFinite (RegularWreathProduct G H) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro x hx
  by_cases hright : x.right = 1
  · have hleft : ∃ i, x.left i ≠ 1 := by
      by_contra! h
      apply hx
      exact RegularWreathProduct.ext (funext h) hright
    obtain ⟨i, hi⟩ := hleft
    obtain ⟨K, hNot⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (x.left i) hi
    let N := K.toSubgroup
    let π := QuotientGroup.mk' N
    let f : RegularWreathProduct G H →* RegularWreathProduct (G ⧸ N) H :=
      { toFun := fun y => ⟨π ∘ y.left, y.right⟩
        map_one' := by ext j <;> simp [π]
        map_mul' := fun a b => by ext j <;> simp [π, RegularWreathProduct.mul_left] }
    refine ⟨_, inferInstance, inferInstance, f, fun h => hNot ?_⟩
    exact (QuotientGroup.eq_one_iff _).mp
      (congrArg (fun z : RegularWreathProduct (G ⧸ N) H => z.left i) h)
  · exact ⟨H, inferInstance, inferInstance, RegularWreathProduct.rightHom, hright⟩

private theorem wreathSingle_left {H : Type*} [Group H] [DecidableEq H] (i : H) (g : G) :
    (wreathSingle i g : RegularWreathProduct G H).left =
      Pi.mulSingle (M := fun _ : H => G) i g := rfl

private theorem wreathSingle_right {H : Type*} [Group H] [DecidableEq H] (i : H) (g : G) :
    (wreathSingle i g : RegularWreathProduct G H).right = 1 := rfl

private theorem wreath_conj_single {H : Type*} [Group H] [DecidableEq H]
    (x : RegularWreathProduct G H) (i : H) (g : G) :
    x * wreathSingle i g =
      wreathSingle (x.right * i) (x.left (x.right * i) * g * (x.left (x.right * i))⁻¹) * x := by
  apply RegularWreathProduct.ext
  · funext j
    simp only [RegularWreathProduct.mul_left, Pi.mul_apply, wreathSingle_left,
      wreathSingle_right, inv_one, one_mul]
    by_cases h : j = x.right * i
    · subst j
      simp [mul_assoc]
    · have h' : x.right⁻¹ * j ≠ i := by
        intro e
        apply h
        rw [← e, mul_inv_cancel_left]
      simp [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h']
  · change x.right * 1 = 1 * x.right
    simp

private theorem wreathSingle_commute {H : Type*} [Group H] [DecidableEq H]
    {i j : H} (h : i ≠ j) (a b : G) :
    Commute (wreathSingle i a : RegularWreathProduct G H) (wreathSingle j b) := by
  apply RegularWreathProduct.ext
  · funext k
    simp only [RegularWreathProduct.mul_left, Pi.mul_apply, wreathSingle_left,
      wreathSingle_right, inv_one, one_mul]
    by_cases e : k = i
    · subst k
      simp [Pi.mulSingle_eq_of_ne h]
    · simp [Pi.mulSingle_eq_of_ne e]
  · rfl

private theorem wreath_normalClosure_eq_top {H : Type*} [Group H] [Finite H]
    [IsSimpleGroup H] [Group.IsPerfect G]
    (x : RegularWreathProduct G H) (hx : x.right ≠ 1) :
    Subgroup.normalClosure {x} = ⊤ := by
  classical
  let N := Subgroup.normalClosure {x}
  let π := QuotientGroup.mk' N
  have hxN : x ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton x)
  have hπx : π x = 1 := (QuotientGroup.eq_one_iff _).mpr hxN
  have hmove (i : H) (g : G) : π (wreathSingle i g) =
      π (wreathSingle (x.right * i)
        (x.left (x.right * i) * g * (x.left (x.right * i))⁻¹)) := by
    have he := congrArg π (wreath_conj_single x i g)
    simpa only [map_mul, hπx, one_mul, mul_one] using he
  have hOne : ∀ g : G, wreathSingle (1 : H) g ∈ N := by
    let φ := π.comp (wreathSingle (1 : H))
    have hker : commutator G ≤ φ.ker := by
      apply Subgroup.commutator_le.mpr
      intro a _ b _
      apply MonoidHom.mem_ker.mpr
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      change Commute (π (wreathSingle (1 : H) a)) (π (wreathSingle (1 : H) b))
      rw [hmove 1 b]
      exact (wreathSingle_commute (by simpa using hx.symm)
        a (x.left (x.right * 1) * b * (x.left (x.right * 1))⁻¹)).map π
    exact fun g => (QuotientGroup.eq_one_iff _).mp (hker Group.IsPerfect.mem_commutator)
  have hSingle (i : H) (g : G) : wreathSingle i g ∈ N := by
    have h := (show N.Normal from inferInstance).conj_mem _ (hOne g)
      (RegularWreathProduct.inl i)
    have he : RegularWreathProduct.inl i * wreathSingle (1 : H) g =
        wreathSingle i g * RegularWreathProduct.inl i := by
      simpa using wreath_conj_single (RegularWreathProduct.inl i) 1 g
    rwa [he, mul_inv_cancel_right] at h
  have hBase := wreathBase_mem N hSingle
  have hSplit (y : RegularWreathProduct G H) :
      wreathBase y.left * RegularWreathProduct.inl y.right = y := by
    ext i <;> simp [wreathBase, RegularWreathProduct.mul_left]
  have hTop : N.comap (RegularWreathProduct.inl : H →* RegularWreathProduct G H) = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
      (N.comap (RegularWreathProduct.inl : H →* RegularWreathProduct G H)) with h | h
    · have hIn : x.right ∈ N.comap (RegularWreathProduct.inl : H →* RegularWreathProduct G H) := by
        change RegularWreathProduct.inl x.right ∈ N
        rw [← inv_mul_cancel_left (wreathBase x.left) (RegularWreathProduct.inl x.right), hSplit]
        exact N.mul_mem (N.inv_mem (hBase _)) hxN
      exact (hx (by simpa [h] using hIn)).elim
    · exact h
  apply eq_top_iff.mpr
  intro y _
  rw [← hSplit y]
  exact N.mul_mem (hBase _) (by simp [← Subgroup.mem_comap, hTop])

open Monoid Monoid.CoprodI in
private def wordScore {I : Type*} {A : I → Type*} [∀ i, Group (A i)]
    (weight : ∀ i, A i → ℝ) (u : Word A) : ℝ :=
  (u.toList.map fun a => weight a.1 a.2).sum

open Monoid Monoid.CoprodI in
private def freeProductScore {I : Type*} [DecidableEq I] {A : I → Type*} [∀ i, Group (A i)]
    [∀ i, DecidableEq (A i)] (weight : ∀ i, A i → ℝ) (g : CoprodI A) : ℝ :=
  wordScore weight (Word.equiv g)

open Monoid Monoid.CoprodI

private theorem coproduct_score_prod {I : Type*} {A : I → Type*} [∀ i, Group (A i)]
    [DecidableEq I] [∀ i, DecidableEq (A i)] (weight : ∀ i, A i → ℝ) (u : Word A) :
    freeProductScore weight u.prod = wordScore weight u :=
  congrArg (wordScore weight) (Word.equiv.apply_symm_apply u)

private theorem coproduct_score_cons {I : Type*} {A : I → Type*} [∀ i, Group (A i)]
    (weight : ∀ i, A i → ℝ) (i : I) (a : A i) (u : Word A)
    (h : u.fstIdx ≠ some i) (h' : a ≠ 1) :
    wordScore weight (Word.cons a u h h') = weight i a + wordScore weight u := rfl

private theorem coproduct_score_rcons {I : Type*} {A : I → Type*} [∀ i, Group (A i)]
    [∀ i, DecidableEq (A i)] (weight : ∀ i, A i → ℝ)
    (hZero : ∀ i, weight i 1 = 0) (i : I) (p : Word.Pair A i) :
    wordScore weight (Word.rcons p) = weight i p.head + wordScore weight p.tail := by
  by_cases h : p.head = 1
  · simp [Word.rcons, h, hZero]
  · simp only [Word.rcons, dite_eq_right h, coproduct_score_cons]

-- In the product of the inverse of the first word and the second word, unequal
-- first syllable indices mean that the two factors meet without reduction.
private theorem coproduct_score_no_cancellation {I : Type*} {A : I → Type*} [∀ i, Group (A i)]
    [DecidableEq I] [∀ i, DecidableEq (A i)] (weight : ∀ i, A i → ℝ)
    (hInv : ∀ i (a : A i), weight i a⁻¹ = -weight i a)
    (u v : Word A) (h : ∀ i, u.fstIdx = some i → v.fstIdx ≠ some i) :
    freeProductScore weight (u.prod⁻¹ * v.prod) = wordScore weight v - wordScore weight u := by
  induction u using Word.consRecOn generalizing v with
  | empty => simp [coproduct_score_prod, wordScore]
  | cons i a u hIdx ha ih =>
    have hv := h i (Word.fstIdx_cons ..)
    let v' := Word.cons a⁻¹ v hv (by simpa using ha)
    have hs : (Word.cons a u hIdx ha).prod⁻¹ * v.prod = u.prod⁻¹ * v'.prod := by
      simp [v', mul_assoc]
    rw [hs, ih v' (fun j hj => by
      have hji : j ≠ i := fun e => hIdx (e ▸ hj)
      simpa [v'] using hji.symm), coproduct_score_cons]
    change weight i a⁻¹ + wordScore weight v - wordScore weight u =
      wordScore weight v - (weight i a + wordScore weight u)
    rw [hInv]
    ring

private theorem coproduct_score_inv {I : Type*} {A : I → Type*} [∀ i, Group (A i)]
    [DecidableEq I] [∀ i, DecidableEq (A i)] (weight : ∀ i, A i → ℝ)
    (hInv : ∀ i (a : A i), weight i a⁻¹ = -weight i a)
    (x : CoprodI A) : freeProductScore weight x⁻¹ = -freeProductScore weight x := by
  obtain ⟨u, rfl⟩ := Word.equiv.symm.surjective x
  change freeProductScore weight u.prod⁻¹ = -freeProductScore weight u.prod
  simpa [coproduct_score_prod, wordScore] using
    coproduct_score_no_cancellation weight hInv u Word.empty (by simp [Word.fstIdx])

private theorem coproduct_score_mul {I : Type*} {A : I → Type*} [∀ i, Group (A i)]
    [DecidableEq I] [∀ i, DecidableEq (A i)] (weight : ∀ i, A i → ℝ)
    (hInv : ∀ i (a : A i), weight i a⁻¹ = -weight i a)
    (hBound : ∀ i (a : A i), |weight i a| ≤ 1) (x y : CoprodI A) :
    |freeProductScore weight (x * y) - freeProductScore weight x -
      freeProductScore weight y| ≤ 3 := by
  have hZero (i : I) : weight i 1 = 0 := by
    have h := hInv i 1
    simp only [inv_one] at h
    linarith
  obtain ⟨u, hu⟩ := Word.equiv.symm.surjective x⁻¹
  obtain ⟨v, rfl⟩ := Word.equiv.symm.surjective y
  have hx : x = u.prod⁻¹ := by
    change u.prod = x⁻¹ at hu
    simp [hu]
  subst x
  clear hu
  change |freeProductScore weight (u.prod⁻¹ * v.prod) -
    freeProductScore weight u.prod⁻¹ - freeProductScore weight v.prod| ≤ 3
  simp only [coproduct_score_inv weight hInv, coproduct_score_prod]
  induction u using Word.consRecOn generalizing v with
  | empty => simp [coproduct_score_prod, wordScore]
  | cons i a u hIdx ha ih =>
    let p := Word.equivPair i v
    let c := a⁻¹ * p.head
    have hv : (Word.rcons p) = v := (Word.equivPair i).symm_apply_apply v
    have hp : (Word.cons a u hIdx ha).prod⁻¹ * v.prod = u.prod⁻¹ *
        (Word.rcons {p with head := c}).prod := by
      rw [← hv]
      simp [Word.prod_rcons, c, mul_assoc]
    rw [hp, coproduct_score_cons, ← hv, coproduct_score_rcons weight hZero]
    by_cases hc : c = 1
    · have he : a = p.head := by simpa [c, inv_mul_eq_one] using hc
      have hTail : (Word.rcons {p with head := c}) = p.tail := dite_eq_left hc
      rw [hTail, ← he]
      have hEq : freeProductScore weight (u.prod⁻¹ * p.tail.prod) -
          -(weight i a + wordScore weight u) - (weight i a + wordScore weight p.tail) =
          freeProductScore weight (u.prod⁻¹ * p.tail.prod) -
            -wordScore weight u - wordScore weight p.tail := by ring
      rw [hEq]
      exact ih p.tail
    · let w := Word.cons c p.tail p.fstIdx_ne hc
      have hw : (Word.rcons {p with head := c}) = w := dite_eq_right hc
      have hHead (j : I) (hj : u.fstIdx = some j) : w.fstIdx ≠ some j := by
        have hji : j ≠ i := fun e => hIdx (e ▸ hj)
        simpa [w] using hji.symm
      rw [hw, coproduct_score_no_cancellation weight hInv u w hHead]
      change |weight i c + wordScore weight p.tail - wordScore weight u -
        -(weight i a + wordScore weight u) - (weight i p.head + wordScore weight p.tail)| ≤ 3
      have h₁ := abs_le.mp (hBound i c)
      have h₂ := abs_le.mp (hBound i a)
      have h₃ := abs_le.mp (hBound i p.head)
      exact abs_le.mpr ⟨by linarith [h₁.1, h₂.1, h₃.2], by linarith [h₁.2, h₂.2, h₃.1]⟩


section FiniteWords

open Monoid Monoid.CoprodI

variable {I : Type} [DecidableEq I] {A : I → Type} [∀ i, Group (A i)]
  [∀ i, DecidableEq (A i)]

private abbrev BoundedWord (A : I → Type) [∀ i, Group (A i)] (n : ℕ) :=
  {w : Word A // w.toList.length ≤ n}

omit [DecidableEq I] in
private theorem rcons_length_le (i : I) (p : Word.Pair A i) :
    (Word.rcons p).toList.length ≤ p.tail.toList.length + 1 := by
  by_cases h : p.head = 1 <;> simp [Word.rcons, h]

-- The summand action changes only the head at its index. At the length
-- boundary, fix the words whose tail already occupies the entire word.
private def boundedAct (n : ℕ) (i : I) (a : A i) (u : BoundedWord A n) : BoundedWord A n :=
  if h : (Word.equivPair i u.val).tail.toList.length < n then
    ⟨of a • u.val, by
      rw [Word.of_smul_def]
      exact (rcons_length_le i _).trans h⟩
  else u

private theorem boundedAct_tail (n : ℕ) (i : I) (a : A i) (u : BoundedWord A n) :
    (Word.equivPair i (boundedAct n i a u).val).tail = (Word.equivPair i u.val).tail := by
  by_cases h : (Word.equivPair i u.val).tail.toList.length < n
  · simp [boundedAct, h, Word.equivPair_smul_same]
  · simp [boundedAct, h]

private theorem boundedAct_of_lt (n : ℕ) (i : I) (a : A i) (u : BoundedWord A n)
    (h : (Word.equivPair i u.val).tail.toList.length < n) :
    (boundedAct n i a u).val = of a • u.val := by
  rw [boundedAct, dite_eq_left h]

private def boundedFactor (n : ℕ) (i : I) : A i →* Equiv.Perm (BoundedWord A n) :=
  MonoidHom.toHomPerm
    { toFun := boundedAct n i
      map_one' := by
        funext u
        change boundedAct n i 1 u = u
        apply Subtype.ext
        by_cases h : (Word.equivPair i u.val).tail.toList.length < n <;> simp [boundedAct, h]
      map_mul' a b := by
        funext u
        change boundedAct n i (a * b) u = boundedAct n i a (boundedAct n i b u)
        apply Subtype.ext
        by_cases h : (Word.equivPair i u.val).tail.toList.length < n
        · have h' := h
          rw [← boundedAct_tail n i b u] at h'
          rw [boundedAct_of_lt _ _ _ _ h, boundedAct_of_lt _ _ _ _ h',
            boundedAct_of_lt _ _ _ _ h, map_mul, mul_smul]
        · have he : boundedAct n i b u = u := dite_eq_right h
          rw [he]
          simp [boundedAct, h] }

private theorem boundedFactor_apply (n : ℕ) (i : I) (a : A i) (u : BoundedWord A n)
    (h : (Word.equivPair i u.val).tail.toList.length < n) :
    ((boundedFactor n i a) u).val = of a • u.val :=
  boundedAct_of_lt n i a u h

private theorem boundedLift_apply (n : ℕ) (w : Word A) (hw : w.toList.length ≤ n) :
    ((lift (boundedFactor (A := A) n) w.prod) ⟨Word.empty, by simp⟩).val = w := by
  induction w using Word.consRecOn with
  | empty => simp
  | cons i a u hi ha ih =>
    have hn : u.toList.length < n := hw
    rw [Word.prod_cons, map_mul, lift_of]
    change ((boundedFactor n i a) ((lift (boundedFactor n) u.prod)
      ⟨Word.empty, by simp⟩)).val = _
    let v := (lift (boundedFactor n) u.prod) ⟨Word.empty, by simp⟩
    have he : v.val = u := ih hn.le
    change ((boundedFactor n i a) v).val = _
    rw [boundedFactor_apply, he, Word.cons_eq_smul]
    rwa [he, Word.equivPair_eq_of_fstIdx_ne hi]

omit [DecidableEq I] [∀ i, DecidableEq (A i)] in
private theorem finite_boundedWord [Finite I] [∀ i, Finite (A i)] (n : ℕ) :
    Finite (BoundedWord A n) := by
  let f : BoundedWord A n → {l : List (Σ i, A i) // l.length ≤ n} :=
    fun w => ⟨w.val.toList, w.property⟩
  let : Finite {l : List (Σ i, A i) // l.length ≤ n} := (List.finite_length_le _ n).to_subtype
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (Word.ext (congrArg Subtype.val e)))

omit [DecidableEq I] [∀ i, DecidableEq (A i)] in
private theorem freeProduct_residuallyFinite [Finite I] [∀ i, Finite (A i)] :
    Group.ResiduallyFinite (CoprodI A) := by
  classical
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro x hx
  obtain ⟨w, rfl⟩ := Word.equiv.symm.surjective x
  change w.prod ≠ 1 at hx
  let n := w.toList.length
  let finiteWords := finite_boundedWord (A := A) n
  refine ⟨_, inferInstance, inferInstance, lift (boundedFactor n), fun h => hx ?_⟩
  have he := boundedLift_apply n w le_rfl
  change lift (boundedFactor n) w.prod = 1 at h
  rw [h] at he
  have h' : w = Word.empty := he.symm
  simp [h']

end FiniteWords

private abbrev Padded (K : Type) := (K ⊕ K) ⊕ Fin 5

private theorem card_padded (K : Type) [Finite K] : 5 ≤ Nat.card (Padded K) := by
  let finiteK : Fintype K := Fintype.ofFinite K
  simp [Nat.card_eq_fintype_card, Padded]

private def intoAlternating {K : Type} [Group K] [Fintype K] [DecidableEq K] :
    K →* alternatingGroup (Padded K) where
  toFun k := ⟨Equiv.Perm.sumCongr
    (Equiv.Perm.sumCongr (Equiv.mulLeft k) (Equiv.mulLeft k)) 1, by
      rw [Equiv.Perm.mem_alternatingGroup]
      simp only [Equiv.Perm.sign_sumCongr, map_one, mul_one]
      apply Units.ext
      exact Int.isUnit_mul_self (Units.isUnit _)⟩
  map_one' := by
    apply Subtype.ext
    ext x
    rcases x with (x | x) | x <;> simp
  map_mul' k l := by
    apply Subtype.ext
    ext x
    rcases x with (x | x) | x <;> simp [mul_assoc]

private theorem intoAlternating_injective {K : Type} [Group K] [Fintype K] [DecidableEq K] :
    Function.Injective (intoAlternating : K →* alternatingGroup (Padded K)) := by
  intro a b h
  have he := Equiv.congr_fun (congrArg Subtype.val h) (Sum.inl (Sum.inl (1 : K)))
  exact (mul_one a).symm.trans <|
    (Sum.inl_injective (Sum.inl_injective he)).trans (mul_one b)

private theorem alternating_separates {G : Type} [Group G] [Group.ResiduallyFinite G]
    (g : G) (hg : g ≠ 1) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K), 5 ≤ Nat.card K ∧
      ∃ p : G →* alternatingGroup K, p g ≠ 1 := by
  classical
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hg
  let K := G ⧸ N.toSubgroup
  let : Fintype K := Fintype.ofFinite K
  refine ⟨Padded K, inferInstance, inferInstance, card_padded K,
    intoAlternating.comp (QuotientGroup.mk' N.toSubgroup), fun h => hN ?_⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' N.toSubgroup g = 1
  apply intoAlternating_injective (K := K)
  rw [map_one]
  exact h

private abbrev A5 := alternatingGroup (Fin 5)

private abbrev Seed := Monoid.CoprodI (fun _ : Bool => A5)

private def seedLetter : A5 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    decide⟩

private theorem seedLetter_ne_inv : seedLetter ≠ seedLetter⁻¹ := by
  intro h
  have h' := Equiv.congr_fun (congrArg Subtype.val h) (0 : Fin 5)
  have hl : (seedLetter.val (0 : Fin 5)) = 1 := by decide
  have hr : ((seedLetter⁻¹ : A5).val (0 : Fin 5)) = 2 := by decide
  rw [hl, hr] at h'
  exact (by decide : (1 : Fin 5) ≠ 2) h'

private theorem seedLetter_ne_one : seedLetter ≠ 1 := by
  intro h
  exact seedLetter_ne_inv (by simp [h])

private noncomputable def seedWeight (x : A5) : ℝ :=
  if x = seedLetter then 1 else if x = seedLetter⁻¹ then -1 else 0

private theorem seedWeight_inv (x : A5) : seedWeight x⁻¹ = -seedWeight x := by
  by_cases ha : x = seedLetter
  · subst x
    simp [seedWeight, seedLetter_ne_inv.symm]
  by_cases hb : x = seedLetter⁻¹
  · subst x
    simp [seedWeight, seedLetter_ne_inv.symm]
  have h₁ : x⁻¹ ≠ seedLetter := fun h => hb (inv_eq_iff_eq_inv.mp h)
  have h₂ : x⁻¹ ≠ seedLetter⁻¹ := fun h => ha (inv_injective h)
  simp [seedWeight, ha, hb, h₁, h₂]

private theorem seedWeight_bound (x : A5) : |seedWeight x| ≤ 1 := by
  unfold seedWeight
  split
  · simp
  · split <;> simp

private noncomputable def seedScore : Seed → ℝ := freeProductScore (fun _ => seedWeight)

private theorem seed_perfect : Group.IsPerfect Seed := by
  let : Group.IsPerfect A5 := Group.isPerfect_def.mpr
    (commutator_alternatingGroup_eq_top (by simp))
  apply Group.isPerfect_def.mpr
  have hx (x : Seed) : x ∈ commutator Seed := by
    induction x using Monoid.CoprodI.induction_on with
    | one => exact Subgroup.one_mem _
    | of i a =>
      exact perfect_range_le_commutator
        (Monoid.CoprodI.of (M := fun _ : Bool => A5) (i := i)) a
    | mul x y hx hy => exact Subgroup.mul_mem _ hx hy
  exact eq_top_iff.mpr fun x _ => hx x

private theorem seed_unbounded : ∀ r : ℝ, ∃ x ∈ commutator Seed, r < |seedScore x| := by
  let seedPerfect := seed_perfect
  have hw (n : ℕ) : ∃ w : Monoid.CoprodI.Word (fun _ : Bool => A5),
      w.fstIdx ≠ some true ∧ wordScore (fun _ => seedWeight) w = 2 * n := by
    induction n with
    | zero => exact ⟨.empty, by decide, by simp [wordScore]⟩
    | succ n ih =>
      obtain ⟨w, hi, hq⟩ := ih
      let w' := Monoid.CoprodI.Word.cons (i := true) seedLetter w hi seedLetter_ne_one
      have hj : w'.fstIdx ≠ some false := by simp [w']
      let w'' := Monoid.CoprodI.Word.cons (i := false) seedLetter w' hj seedLetter_ne_one
      refine ⟨w'', by simp [w''], ?_⟩
      change seedWeight seedLetter + (seedWeight seedLetter + wordScore (fun _ => seedWeight) w) =
        2 * ((n + 1 : ℕ) : ℝ)
      rw [hq, Nat.cast_succ]
      simp [seedWeight]
      ring
  intro r
  obtain ⟨n, hn⟩ := exists_nat_gt r
  obtain ⟨w, _, hq⟩ := hw n
  refine ⟨w.prod, Group.IsPerfect.mem_commutator, ?_⟩
  rw [seedScore, coproduct_score_prod, hq, abs_of_nonneg (by positivity)]
  have hn' : (0 : ℝ) ≤ n := by positivity
  linarith

private structure Stage where
  carrier : Type
  [group : Group carrier]
  [countable : Countable carrier]
  [nontrivial : Nontrivial carrier]
  [perfect : Group.IsPerfect carrier]
  [residuallyFinite : Group.ResiduallyFinite carrier]
  score : carrier → ℝ
  score_inv : ∀ x, score x⁻¹ = -score x
  score_mul : ∀ x y, |score (x * y) - score x - score y| ≤ 3

attribute [local instance] Stage.group Stage.countable Stage.nontrivial Stage.perfect
  Stage.residuallyFinite

private structure Extension (S : Stage) (x : S.carrier) where
  stage : Stage
  incl : S.carrier →* stage.carrier
  injective : Function.Injective incl
  score_incl : ∀ y, stage.score (incl y) = S.score y
  generates : x ≠ 1 → Subgroup.normalClosure {incl x} = ⊤

private noncomputable def extend (S : Stage) (x : S.carrier) : Extension S x := by
  classical
  by_cases hx : x = 1
  · exact ⟨S, MonoidHom.id _, Function.injective_id, fun _ => rfl, fun h => (h hx).elim⟩
  let K := (alternating_separates x hx).choose
  let F := (alternating_separates x hx).choose_spec.choose
  let E := (alternating_separates x hx).choose_spec.choose_spec.choose
  letI : Fintype K := F
  letI : DecidableEq K := E
  have hK := (alternating_separates x hx).choose_spec.choose_spec.choose_spec
  let p := hK.2.choose
  have hp : p x ≠ 1 := hK.2.choose_spec
  let H := alternatingGroup K
  letI : IsSimpleGroup H := alternatingGroup.isSimpleGroup hK.1
  letI : Group.IsPerfect H := Group.isPerfect_def.mpr (commutator_alternatingGroup_eq_top hK.1)
  letI : Fintype H := Fintype.ofFinite H
  let e := wreathDiagonal p
  let T : Stage := {
    carrier := RegularWreathProduct S.carrier H
    countable := (RegularWreathProduct.equivProd S.carrier H).injective.countable
    nontrivial := (wreathDiagonal_injective p).nontrivial
    perfect := wreathPerfect
    residuallyFinite := wreathResiduallyFinite
    score := wreathAverage S.score
    score_inv := wreathAverage_inv S.score S.score_inv
    score_mul := wreathAverage_mul S.score 3 S.score_mul }
  exact ⟨T, e, wreathDiagonal_injective p, wreathAverage_diagonal p S.score,
    fun _ => wreath_normalClosure_eq_top (e x) hp⟩

private noncomputable def initial : Stage where
  carrier := Seed
  countable := by
    let f (w : Monoid.CoprodI.Word (fun _ : Bool => A5)) := w.toList
    have hf : Function.Injective f := fun _ _ h => Monoid.CoprodI.Word.ext h
    exact (hf.comp Monoid.CoprodI.Word.equiv.injective).countable
  nontrivial := by
    have h : (Monoid.CoprodI.of (M := fun _ : Bool => A5) (i := false)) seedLetter ≠ 1 :=
      fun he => seedLetter_ne_one (Monoid.CoprodI.of_injective false (he.trans (map_one _).symm))
    exact ⟨⟨_, 1, h⟩⟩
  perfect := seed_perfect
  residuallyFinite := freeProduct_residuallyFinite
  score := seedScore
  score_inv := coproduct_score_inv _ (fun _ => seedWeight_inv)
  score_mul := coproduct_score_mul _ (fun _ => seedWeight_inv) (fun _ => seedWeight_bound)

private structure Schedule where
  stage : Stage
  elementAt : ℕ → stage.carrier

private noncomputable def enumerate (S : Stage) : ℕ → S.carrier :=
  (exists_surjective_nat _).choose

private noncomputable def next (n : ℕ) (s : Schedule) : Schedule :=
  let e := extend s.stage (s.elementAt n)
  ⟨e.stage, fun k => if k.unpair.1 = n + 1 then enumerate e.stage k.unpair.2
    else e.incl (s.elementAt k)⟩

-- At position Nat.pair i j, process element j of stage i after advancing it to that position.
private noncomputable def tower : ℕ → Schedule
  | 0 => ⟨initial, fun k => enumerate initial k.unpair.2⟩
  | n + 1 => next n (tower n)

private abbrev Carrier (n : ℕ) := (tower n).stage.carrier

private noncomputable instance carrierGroup (n : ℕ) : Group (Carrier n) := (tower n).stage.group

private instance carrierNontrivial (n : ℕ) : Nontrivial (Carrier n) := (tower n).stage.nontrivial

private noncomputable abbrev extensionAt (n : ℕ) :=
  extend (tower n).stage ((tower n).elementAt n)

private noncomputable def step (n : ℕ) : Carrier n →* Carrier (n + 1) :=
  (extensionAt n).incl

private noncomputable def transition (i j : ℕ) (h : i ≤ j) : Carrier i →* Carrier j :=
  Nat.leRecOn h (fun {k} f => (step k).comp f) (MonoidHom.id _)

private theorem transition_self (i : ℕ) : transition i i le_rfl = MonoidHom.id _ :=
  Nat.leRecOn_self _

private theorem transition_succ (i j : ℕ) (h : i ≤ j) :
    transition i (j + 1) (Nat.le_succ_of_le h) = (step j).comp (transition i j h) :=
  Nat.leRecOn_succ h _

private instance towerDirected : DirectedSystem Carrier (transition · · ·) where
  map_self i x := by rw [transition_self]; rfl
  map_map k j i hij hjk x := by
    induction k, hjk using Nat.le_induction with
    | base => rw [transition_self]; rfl
    | succ k hk ih =>
      rw [transition_succ _ _ hk, transition_succ _ _ (hij.trans hk)]
      exact congrArg (step k) ih

private theorem transition_injective (i j : ℕ) (h : i ≤ j) :
    Function.Injective (transition i j h) := by
  induction j, h using Nat.le_induction with
  | base => rw [transition_self]; exact Function.injective_id
  | succ j hj ih => rw [transition_succ _ _ hj]; exact (extensionAt j).injective.comp ih

private theorem transition_score (i j : ℕ) (h : i ≤ j) (x : Carrier i) :
    (tower j).stage.score (transition i j h x) = (tower i).stage.score x := by
  induction j, h using Nat.le_induction with
  | base => rw [transition_self]; rfl
  | succ j hj ih =>
    rw [transition_succ _ _ hj, MonoidHom.comp_apply]
    exact ((extensionAt j).score_incl _).trans ih

private theorem scheduled_element (i j n : ℕ) (h : i ≤ n) :
    (tower n).elementAt (Nat.pair i j) = transition i n h (enumerate (tower i).stage j) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [transition_self]
    cases i <;> simp [tower, next, Nat.unpair_pair] <;> rfl
  | succ n hn ih =>
    rw [transition_succ _ _ hn, MonoidHom.comp_apply, ← ih]
    simp [tower, next, Nat.unpair_pair, Nat.ne_of_lt (Nat.lt_succ_of_le hn), step, extensionAt]
    rfl

private theorem transition_generates (i : ℕ) (x : Carrier i) (hx : x ≠ 1) :
    ∃ j, ∃ h : i ≤ j, Subgroup.normalClosure {transition i j h x} = ⊤ := by
  obtain ⟨j, hj⟩ := (exists_surjective_nat (Carrier i)).choose_spec x
  let k := Nat.pair i j
  have hik : i ≤ k := Nat.left_le_pair i j
  have h : (tower k).elementAt k = transition i k hik x := by
    simpa only [enumerate, hj] using scheduled_element i j k hik
  have hk : (tower k).elementAt k ≠ 1 := by
    rw [h]
    exact fun he => hx (transition_injective i k hik (he.trans (map_one _).symm))
  refine ⟨k + 1, Nat.le_succ_of_le hik, ?_⟩
  rw [transition_succ _ _ hik, MonoidHom.comp_apply, ← h]
  exact (extensionAt k).generates hk

end Helpers

/-- **A simple group with unbounded commutator length.** There is a simple group $G$ such that for
every natural number $n$ some element of the derived subgroup $[G, G]$ is not a product of at most
$n$ commutators $x y x^{-1} y^{-1}$ with $x, y \in G$. This answers Kourovka Problem 14.13(a) in
the affirmative; the Kourovka Archive records examples constructed by Barge and Ghys, and finitely
generated ones by Muranov.

Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue
(2026) (not read; unverified), Archive of Solved Problems, Problem 14.13 (V. G. Bardakov); resolution:
(a) J. Barge and É. Ghys, Math. Ann. 294 (1992), 235-265, and A. Muranov, Int. J. Algebra Comput. 17
(2007), 607-659 (finitely generated examples); (b) P.-E. Caprace and K. Fujiwara, Geom. Funct. Anal.
19 (2010), 1296-1319, Kourovka Archive, Problem 14.13 (answers: a) constructed; b) Yes, there does).
-/
public theorem simpleGroupUnboundedCommutatorLength_holds :
    simpleGroupUnboundedCommutatorLength := by
  refine ⟨DirectLimit Carrier transition, inferInstance,
    simple_of_directLimit transition transition_injective transition_generates, ?_⟩
  exact unbounded_of_directLimit transition (fun i => (tower i).stage.score) 3 (by norm_num)
    transition_score (fun i => (tower i).stage.score_inv) (fun i => (tower i).stage.score_mul)
    0 (by exact seed_unbounded)

end MathlibExt.GroupTheory.SimpleGroupUnboundedCommutatorLengthKourovka14Problem13Wanted
