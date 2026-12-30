/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import MathlibExt.GroupTheory.LocallyNilpotentShared

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.FreeAlgebra.Cardinality
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Encodable
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.OreLocalization.NonZeroDivisors
import Mathlib.RingTheory.OreLocalization.OreSet
import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import MathlibExt.GroupTheory.VirtuallyNilpotentGrowth

/-!
# Nil-elements outside the locally nilpotent radical (Kourovka 2.64)

We give a counterexample in dimension one. The construction below uses four algebra
letters and does not require the orderability or embedding theorems mentioned in the
historical account of the problem.

* A dimension estimate in the free associative algebra allows us to impose one relation
  at each depth and still get an infinite-dimensional separated algebra. We use these
  relations to make the group of units of augmentation one Engel and unipotent.
* For a unipotent representation, finite subsets of the Hirsch–Plotkin radical generate
  subgroups with finite-dimensional linear span. Our four letters prevent that radical
  from being the whole group.
* The groups in the truncations are nilpotent with unique products. We embed them in
  division rings by Ore localization and combine the embeddings by an ultraproduct.
-/

namespace MathlibExt.GroupTheory.NilElementsLocallyNilpotentRadicalKourovka2Problem64Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.64 (B. I.
Plotkin) (not read; unverified). UnsolvedMath record UM-00700134 (`KOU-2.64`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A finite-dimensional linear group is a subgroup of `GLₙ(D) = (Mₙ(D))ˣ` over a skew field `D`, the
setting of the Archive's counterexample. A nil-element is a left Engel element: for every `x` some
iterated commutator `[x, g, …, g]` is `1`, with `[y, g] = y⁻¹ g⁻¹ y g`. The locally nilpotent
radical is the Hirsch-Plotkin radical `hirschPlotkinRadical`, the join of all locally nilpotent
normal subgroups (shared with the Kourovka 1.45 entry in
`MathlibExt.GroupTheory.LocallyNilpotentShared`).
-/

open MathlibExt.GroupTheory.LocallyNilpotentShared

@[expose] public section

/-- `g` is a nil-element of `G` (a left Engel element): for every `x ∈ G` some iterated commutator
`[x, g, …, g]` equals `1`, where `[y, g] = y⁻¹ g⁻¹ y g`. -/
def IsNilElement {G : Type} [Group G] (g : G) : Prop :=
  ∀ x : G, ∃ n : ℕ, (fun y => y⁻¹ * g⁻¹ * y * g)^[n] x = 1

/-- Kourovka 2.64 (B. I. Plotkin): in every finite-dimensional linear group `G ≤ GLₙ(D)` over a
skew field `D`, the set of nil-elements coincides with the locally nilpotent radical. -/
def nilElementsEqualLocallyNilpotentRadical : Prop :=
  ∀ (D : Type) [DivisionRing D] (n : ℕ) (G : Subgroup (Matrix (Fin n) (Fin n) D)ˣ),
    {g : G | IsNilElement g} = (hirschPlotkinRadical G : Set G)

end

noncomputable section

/-!
### Sparse relations in a free associative algebra

We estimate the dimensions of the quotients obtained by imposing one relation at each
positive depth, then truncating by powers of the augmentation ideal. Write `d n` for the
dimension after truncating at depth `n`. Splitting off the final letter gives a surjection
onto four copies of the truncation at depth `n`. The error in factoring this map through
the next truncation costs at most `∑ k ≤ n, d k` dimensions. Thus
`4 * d n ≤ d (n + 1) + ∑ k ≤ n, d k`, and induction gives at least doubling from depth one.
-/

namespace EngelAlgebra
open Module

private abbrev F := FreeAlgebra ℚ (Fin 4)
private abbrev X : Fin 4 → F := FreeAlgebra.ι ℚ
private def aug : F →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ 0
private abbrev A : Ideal F := RingHom.ker aug.toRingHom

@[simp] private lemma aug_X (i : Fin 4) : aug (X i) = 0 := by
  simp [aug, X]

private lemma in_A {a : F} : a ∈ A ↔ aug a = 0 := Iff.rfl

-- The lower-left entry of this triangular representation deletes a final letter `i`.
private def rep (i : Fin 4) : F →ₐ[ℚ] End ℚ (ℚ × F) :=
  FreeAlgebra.lift ℚ fun j =>
    (0 : (ℚ × F) →ₗ[ℚ] ℚ).prod
      (((LinearMap.fst ℚ ℚ F).smulRight (if i = j then 1 else 0)) +
       (LinearMap.mulLeft ℚ (X j)).comp (LinearMap.snd ℚ ℚ F))

private def tailMap (i : Fin 4) : F →ₗ[ℚ] F :=
  (LinearMap.snd ℚ ℚ F).comp ((LinearMap.applyₗ (R := ℚ) (M₂ := ℚ × F) (1, 0)).comp
    (rep i).toLinearMap)

private lemma tail_def (i : Fin 4) (a : F) : tailMap i a = (rep i a (1, 0)).2 := rfl

private lemma rep_fst (i : Fin 4) (a : F) (v : ℚ × F) : (rep i a v).1 = aug a * v.1 := by
  induction a using FreeAlgebra.induction generalizing v with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 j => simp [rep, X, aug]
  | add a b ha hb => simp [ha, hb, add_mul]
  | mul a b ha hb => simp [ha, hb, mul_assoc]

private lemma rep_snd (i : Fin 4) (a b : F) : (rep i a (0, b)).2 = a * b := by
  induction a using FreeAlgebra.induction generalizing b with
  | grade0 r => simp [Algebra.smul_def]
  | grade1 j => simp [rep, X]
  | add a b ha hb => simp [ha, hb, add_mul]
  | mul a c ha hc =>
    have he : rep i c (0, b) = (0, c * b) := Prod.ext (by simp [rep_fst]) (hc b)
    simp [he, ha, mul_assoc]

private lemma tail_mul (i : Fin 4) (a b : F) :
    tailMap i (a * b) = aug b • tailMap i a + a * tailMap i b := by
  have he : rep i b (1, 0) = aug b • ((1, 0) : ℚ × F) + (0, tailMap i b) := by
    ext <;> simp [rep_fst, tail_def]
  rw [tail_def, map_mul, mul_apply_eq_comp, he, map_add, map_smul, Prod.snd_add, rep_snd]
  rfl

@[simp] private lemma tail_X (i j : Fin 4) : tailMap i (X j) = if i = j then 1 else 0 := by
  simp [tail_def, X, rep]

private lemma recover (a : F) :
    algebraMap ℚ F (aug a) + ∑ i, tailMap i a * X i = a := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [tail_def, Algebra.algebraMap_eq_smul_one]
  | grade1 j => simp [ite_mul]
  | add a b ha hb =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [add_add_add_comm, ha, hb]
  | mul a b ha hb =>
    simp only [tail_mul, add_mul, smul_mul_assoc, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.smul_sum, map_mul]
    rw [Algebra.smul_def, ← Algebra.commutes, ← add_assoc, ← mul_add, ha,
      Algebra.commutes, ← mul_add, hb]

private lemma tail_depth (i : Fin 4) (n : ℕ) {a : F} (ha : a ∈ A ^ (n + 1)) :
    tailMap i a ∈ A ^ n := by
  rw [Submodule.pow_succ] at ha
  refine Submodule.mul_induction_on (C := fun z => tailMap i z ∈ A ^ n) ha ?_ ?_
  · intro x hx y hy
    rw [tail_mul, in_A.mp hy, zero_smul, zero_add]
    exact Ideal.mul_mem_right _ _ hx
  · intro a b h₁ h₂; rw [map_add]; exact add_mem h₁ h₂

-- A two-sided ideal generated by a sequence of relations, allowing right factors.
private structure Relations where
  r : ℕ → F
  depth : ∀ n, r n ∈ A ^ (n + 1)

namespace Relations
variable (s : Relations)

private def rel : Ideal F := Ideal.span {a | ∃ k b, a = s.r k * b}

private lemma rel_induction {p : F → Prop} {x : F} (hx : x ∈ s.rel)
    (term : ∀ a k b, p (a * (s.r k * b))) (add : ∀ x y, p x → p y → p (x + y)) :
    p x := by
  suffices ∀ a : F, p (a * x) by simpa using this 1
  change x ∈ Submodule.span F {a | ∃ k b, a = s.r k * b} at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨k, b, rfl⟩ := hx; exact fun a => term a k b
  | zero => intro a; simpa using term 0 0 0
  | add x y _ _ hx hy => intro a; rw [mul_add]; exact add _ _ (hx a) (hy a)
  | smul r x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _

private lemma rel_mem (k : ℕ) : s.r k ∈ s.rel :=
  Ideal.subset_span ⟨k, 1, (mul_one _).symm⟩

private instance relTwoSided : s.rel.IsTwoSided where
  mul_mem_of_left b ha := by
    refine s.rel_induction (p := fun x => x * b ∈ s.rel) ha ?_ ?_
    · intro a k c
      rw [mul_assoc, mul_assoc]
      exact s.rel.mul_mem_left _ (Ideal.subset_span ⟨k, c * b, rfl⟩)
    · intro x y hx hy; rw [add_mul]; exact add_mem hx hy

private lemma rel_le : s.rel ≤ A := by
  apply Ideal.span_le.mpr
  rintro _ ⟨k, b, rfl⟩
  exact A.mul_mem_right _ (Ideal.pow_le_self (Nat.succ_ne_zero k) (s.depth k))

private def cut (n : ℕ) : Ideal F := s.rel ⊔ A ^ n

private instance cutTwoSided (n : ℕ) : (s.cut n).IsTwoSided where
  mul_mem_of_left b ha := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    rw [add_mul]
    exact Submodule.mem_sup.mpr ⟨_, s.rel.mul_mem_right b hx, _, (A ^ n).mul_mem_right b hy, rfl⟩

private abbrev Q (n : ℕ) := F ⧸ s.cut n
private abbrev q (n : ℕ) : F →ₐ[ℚ] s.Q n := Ideal.Quotient.mkₐ ℚ (s.cut n)

private lemma q_zero (n : ℕ) {x : F} : s.q n x = 0 ↔ x ∈ s.cut n :=
  Ideal.Quotient.eq_zero_iff_mem

private lemma q_surj (n : ℕ) : Function.Surjective (s.q n) := Ideal.Quotient.mkₐ_surjective _ _

private def lift (n : ℕ) : s.Q n →ₗ[ℚ] F := Classical.choose
  ((s.q n).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (s.q_surj n)))

@[simp] private lemma q_lift (n : ℕ) (v : s.Q n) : s.q n (s.lift n v) = v :=
  DFunLike.congr_fun (Classical.choose_spec
    ((s.q n).toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (s.q_surj n)))) v

private lemma sub_lift (n : ℕ) (a : F) : a - s.lift n (s.q n a) ∈ s.cut n := by
  rw [← s.q_zero, map_sub, q_lift, sub_self]

private lemma lift_mul (n k : ℕ) (a b : F) (hb : b ∈ A ^ k) :
    s.q n (a * b) = s.q n (s.lift (n - k) (s.q (n - k) a) * b) := by
  rw [← sub_eq_zero, ← map_sub, ← sub_mul, q_zero]
  obtain ⟨x, hx, y, hy, h⟩ := Submodule.mem_sup.mp (s.sub_lift (n - k) a)
  rw [← h, add_mul]
  have hpow : y * b ∈ A ^ (n - k + k) := by
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hy hb
  exact Submodule.mem_sup.mpr ⟨_, s.rel.mul_mem_right _ hx, _,
    Ideal.pow_le_pow_right (by omega : n ≤ n - k + k) hpow, rfl⟩

private instance finiteQ (n : ℕ) : FiniteDimensional ℚ (s.Q n) := by
  induction n with
  | zero =>
    have : Subsingleton (s.Q 0) := by
      apply subsingleton_of_forall_eq 0
      intro x
      obtain ⟨a, rfl⟩ := s.q_surj 0 x
      rw [q_zero, cut, Submodule.pow_zero, Ideal.one_eq_top, sup_top_eq]
      exact Submodule.mem_top
    infer_instance
  | succ n ih =>
    let f : (ℚ × (Fin 4 → s.Q n)) →ₗ[ℚ] F :=
      (Algebra.linearMap ℚ F).comp (LinearMap.fst ..) +
        ∑ i, (LinearMap.mulRight ℚ (X i)).comp ((s.lift n).comp
          ((LinearMap.proj i).comp (LinearMap.snd ..)))
    apply Module.Finite.of_surjective ((s.q (n + 1)).toLinearMap.comp f)
    intro x
    obtain ⟨a, rfl⟩ := s.q_surj (n + 1) x
    refine ⟨(aug a, fun i => s.q n (tailMap i a)), ?_⟩
    simp only [LinearMap.comp_apply, f, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply, Algebra.linearMap_apply,
      LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, map_add, map_sum]
    refine Eq.trans ?_ (congrArg (s.q (n + 1)) (recover a))
    rw [map_add, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (s.lift_mul (n + 1) 1 (tailMap i a) (X i) (by
      rw [Submodule.pow_one]; exact in_A.mpr (aug_X i))).symm

private def tails (n : ℕ) : F →ₗ[ℚ] (Fin 4 → s.Q n) :=
  LinearMap.pi fun i => (s.q n).toLinearMap.comp (tailMap i)

private lemma tails_surj (n : ℕ) : Function.Surjective (s.tails n) := by
  intro x
  refine ⟨∑ i, s.lift n (x i) * X i, ?_⟩
  funext i
  change s.q n (tailMap i _) = _
  simp [map_sum, tail_mul, mul_ite]

-- After deleting the final letter, the k-th relation consumes at most dim Q(n - k)
-- dimensions: only its left multiples matter, and its tails still have depth k.
private def contribution (n k : ℕ) : s.Q (n - k) →ₗ[ℚ] (Fin 4 → s.Q n) :=
  LinearMap.pi fun i => (s.q n).toLinearMap.comp
    ((LinearMap.mulRight ℚ (tailMap i (s.r k))).comp (s.lift (n - k)))

private def costs (n : ℕ) : ℕ → Submodule ℚ (Fin 4 → s.Q n)
  | 0 => ⊥
  | k + 1 => costs n k ⊔ (s.contribution n k).range

private lemma contribution_le (n k m : ℕ) (h : k < m) :
    (s.contribution n k).range ≤ s.costs n m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [costs]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · exact le_sup_of_le_left (ih h)
    · exact le_sup_right

private lemma tails_deep (n : ℕ) {x : F} (hx : x ∈ A ^ (n + 1)) : s.tails n x = 0 := by
  funext i
  exact (s.q_zero n).mpr ((show A ^ n ≤ s.cut n from le_sup_right) (tail_depth i n hx))

private lemma tails_cut (n : ℕ) {x : F} (hx : x ∈ s.cut (n + 1)) :
    s.tails n x ∈ s.costs n (n + 1) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, s.tails_deep n hb, add_zero]
  refine s.rel_induction (p := fun a => s.tails n a ∈ s.costs n (n + 1)) ha ?_ ?_
  · intro u k v
    by_cases h : k < n + 1
    · have eq : s.tails n (u * (s.r k * v)) =
          aug v • s.contribution n k (s.q (n - k) u) := by
        funext i
        change s.q n (tailMap i _) = aug v • s.q n (s.lift (n - k) _ * tailMap i (s.r k))
        have hz : s.q n (s.r k) = 0 :=
          (s.q_zero n).mpr ((show s.rel ≤ s.cut n from le_sup_left) (s.rel_mem k))
        rw [← mul_assoc, tail_mul, tail_mul, in_A.mp (s.rel_le (s.rel_mem k)), zero_smul,
          zero_add, map_add, map_smul, s.lift_mul n k u _ (tail_depth i k (s.depth k)),
          map_mul _ (u * s.r k), map_mul _ u, hz, mul_zero, zero_mul, add_zero]
      rw [eq]
      exact Submodule.smul_mem _ _ (s.contribution_le n k (n + 1) h (LinearMap.mem_range_self _ _))
    · have hr : s.r k ∈ A ^ (n + 1) := Ideal.pow_le_pow_right (by omega : n + 1 ≤ k + 1) (s.depth k)
      rw [s.tails_deep n ((A ^ (n + 1)).mul_mem_left u ((A ^ (n + 1)).mul_mem_right v hr))]
      exact zero_mem _
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb

private abbrev d (n : ℕ) := finrank ℚ (s.Q n)

private lemma costs_le (n m : ℕ) :
    finrank ℚ (s.costs n m) ≤ ∑ k ∈ Finset.range m, s.d (n - k) := by
  induction m with
  | zero =>
    rw [costs, Finset.range_zero, Finset.sum_empty]
    exact Module.finrank_zero_of_subsingleton.le
  | succ m ih =>
    rw [costs, Finset.sum_range_succ]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add ih (LinearMap.finrank_range_le _))

private lemma recurrence (n : ℕ) :
    4 * s.d n ≤ s.d (n + 1) + ∑ k ∈ Finset.range (n + 1), s.d k := by
  let f := (s.tails n).comp (s.lift (n + 1))
  have hall : f.range ⊔ s.costs n (n + 1) = ⊤ := by
    refine top_unique fun z _ => ?_
    obtain ⟨a, rfl⟩ := s.tails_surj n z
    exact Submodule.mem_sup.mpr ⟨_, LinearMap.mem_range_self f (s.q (n + 1) a), _,
      s.tails_cut n (s.sub_lift (n + 1) a), by rw [map_sub]; exact add_sub_cancel _ _⟩
  have hd := (Submodule.finrank_add_le_finrank_add_finrank f.range (s.costs n (n + 1))).trans
    (Nat.add_le_add f.finrank_range_le (s.costs_le n (n + 1)))
  rw [hall, finrank_top, finrank_pi_fintype] at hd
  rw [← Finset.sum_range_reflect s.d (n + 1)]
  simpa [d] using hd

private lemma growth (n : ℕ) : (∑ k ∈ Finset.range (n + 1), s.d k) ≤ 2 * s.d n := by
  induction n with
  | zero => simp; omega
  | succ n ih => rw [Finset.sum_range_succ]; have := s.recurrence n; omega

private lemma cut_le (n : ℕ) : s.cut (n + 1) ≤ A :=
  sup_le s.rel_le (Ideal.pow_le_self (Nat.succ_ne_zero n))

private lemma dim_lower (n : ℕ) : n + 1 ≤ s.d (n + 1) := by
  induction n with
  | zero =>
    have h : s.q 1 1 ≠ 0 := fun he =>
      one_ne_zero ((map_one aug).symm.trans (in_A.mp (s.cut_le 0 ((s.q_zero 1).mp he))))
    have : Nontrivial (s.Q 1) := ⟨_, _, h⟩
    exact finrank_pos
  | succ n ih =>
    have := s.recurrence (n + 1)
    have := s.growth (n + 1)
    omega

private abbrev sep := ⨅ n, s.cut n
private abbrev R := F ⧸ s.sep
private abbrev π : F →ₐ[ℚ] s.R := Ideal.Quotient.mkₐ ℚ s.sep

private lemma sep_le (n : ℕ) : s.sep ≤ s.cut n := iInf_le _ n

private def proj (n : ℕ) : s.R →ₐ[ℚ] s.Q n :=
  Ideal.Quotient.liftₐ _ (s.q n) fun _ ha => (s.q_zero n).mpr (s.sep_le n ha)

private lemma infinite : ¬ FiniteDimensional ℚ s.R := by
  intro h
  let n := finrank ℚ s.R
  have hs : Function.Surjective (s.proj (n + 1)).toLinearMap := by
    intro x
    obtain ⟨a, rfl⟩ := s.q_surj (n + 1) x
    exact ⟨s.π a, rfl⟩
  exact Nat.not_succ_le_self n ((s.dim_lower n).trans
    (LinearMap.finrank_le_finrank_of_surjective hs))

private def ε : s.R →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ _ aug fun _ ha => in_A.mp (s.cut_le 0 (s.sep_le 1 ha))

private def group : Subgroup s.Rˣ := (Units.map s.ε.toMonoidHom).ker

private lemma aug_one (u : s.group) : s.ε (u.val : s.R) = 1 :=
  congrArg Units.val (show Units.map s.ε.toMonoidHom u.val = 1 from u.property)

private lemma form (u : s.group) : ∃ a : A, (u.val : s.R) = 1 + s.π a := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective ℚ s.sep ((u.val : s.R) - 1)
  change s.π a = _ at ha
  have ha' : a ∈ A := by
    change s.ε (s.π a) = 0
    rw [ha, map_sub, s.aug_one, map_one, sub_self]
  exact ⟨⟨a, ha'⟩, by change _ = 1 + s.π a; rw [ha, add_sub_cancel]⟩

private lemma kill (k : ℕ) : s.π (s.r k) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    ((show s.rel ≤ s.sep from le_iInf fun _ => le_sup_left) (s.rel_mem k))

end Relations

/-! ### Imposing the Engel relations

We enumerate both elements and pairs in the augmentation ideal. At the index of an element
we kill a power, making geometric sums into inverses. At the index of a pair we kill an
iterated commutator minus one. The identity
`[1 + a, 1 + b] - 1 = (1 + a)⁻¹ (1 + b)⁻¹ (ab - ba)` lets us raise depth already
in the free algebra, before the geometric sums become inverses.
-/

private abbrev Entry := A ⊕ (A × A)

private lemma exists_enum : ∃ e : ℕ → Entry, Function.Surjective e := by
  have : Countable F := Cardinal.mk_le_aleph0_iff.mp <| by
    apply (FreeAlgebra.cardinalMk_le_max ℚ (Fin 4)).trans
    exact sup_le (sup_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
      (Cardinal.mk_le_aleph0_iff.mpr inferInstance)) le_rfl
  exact exists_surjective_nat _

private def enum : ℕ → Entry := exists_enum.choose
private def index (x : Entry) : ℕ := (exists_enum.choose_spec x).choose

@[simp] private lemma enum_index (x : Entry) : enum (index x) = x :=
  (exists_enum.choose_spec x).choose_spec

private def inversePoly (a : A) : F :=
  ∑ j ∈ Finset.range (index (.inl a) + 1), (-(a : F)) ^ j

private def step (b a : A) : A :=
  ⟨inversePoly a * inversePoly b * ((a : F) * b - (b : F) * a),
    A.mul_mem_left _ (A.sub_mem (A.mul_mem_left _ b.property) (A.mul_mem_left _ a.property))⟩

private lemma step_depth (a b : A) (n : ℕ) : ((step b)^[n] a : F) ∈ A ^ (n + 1) := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, Submodule.pow_one]; exact a.property
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply Ideal.mul_mem_left
    apply sub_mem
    · rw [Submodule.pow_succ]
      exact Ideal.mul_mem_mul ih b.property
    · rw [Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul b.property ih

private def relation (n : ℕ) : Entry → F
  | .inl a => (-(a : F)) ^ (n + 1)
  | .inr (a, b) => (step b)^[n] a

private def system : Relations where
  r n := relation n (enum n)
  depth n := by
    cases enum n with
    | inl a => exact Ideal.pow_mem_pow (A.neg_mem a.property) _
    | inr p => exact step_depth p.1 p.2 n

private lemma imposes (x : Entry) : system.π (relation (index x) x) = 0 := by
  have h := system.kill (index x)
  change system.π (relation (index x) (enum (index x))) = 0 at h
  rwa [enum_index] at h

private lemma nil (a : A) : IsNilpotent (system.π a) := by
  have hn : IsNilpotent (-(system.π a)) := by
    refine ⟨index (.inl a) + 1, ?_⟩
    rw [← map_neg, ← map_pow]
    exact imposes (.inl a)
  simpa using hn.neg

private lemma unipotent (u : system.group) : IsNilpotent ((u.val : system.R) - 1) := by
  obtain ⟨a, ha⟩ := system.form u
  rw [ha, add_sub_cancel_left]; exact nil a

private lemma inverse_eq (u : system.group) (a : A) (ha : (u.val : system.R) = 1 + system.π a) :
    system.π (inversePoly a) = ((u⁻¹).val : system.R) := by
  have hi : system.π (inversePoly a) * (u.val : system.R) = 1 := by
    rw [ha, ← sub_neg_eq_add, ← map_neg, ← map_one system.π, ← map_sub, ← map_mul,
      inversePoly, geom_sum_mul_neg, map_sub, sub_eq_self]
    exact imposes (.inl a)
  exact left_inv_eq_right_inv hi (Units.mul_inv u.val)

private lemma step_eq (x g : system.group) (a b : A)
    (ha : (x.val : system.R) = 1 + system.π a) (hb : (g.val : system.R) = 1 + system.π b) :
    ((x⁻¹ * g⁻¹ * x * g).val : system.R) = 1 + system.π (step b a) := by
  have hc : system.π ((a : F) * b - (b : F) * a) =
      (x.val : system.R) * g.val - (g.val : system.R) * x.val := by
    rw [map_sub, map_mul, map_mul, ha, hb]; noncomm_ring
  change _ = 1 + system.π (inversePoly a * inversePoly b * _)
  rw [map_mul, hc, map_mul, inverse_eq x a ha, inverse_eq g b hb]
  simp [mul_sub, mul_assoc]

private lemma engel (g x : system.group) :
    ∃ n : ℕ, (fun y => y⁻¹ * g⁻¹ * y * g)^[n] x = 1 := by
  obtain ⟨a, ha⟩ := system.form x
  obtain ⟨b, hb⟩ := system.form g
  let f := fun y : system.group => y⁻¹ * g⁻¹ * y * g
  have h (n : ℕ) : ((f^[n] x).val : system.R) = 1 + system.π ((step b)^[n] a) := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact step_eq _ g _ b ih hb
  let k := index (.inr (a, b))
  have hk : system.π ((step b)^[k] a) = 0 := imposes (.inr (a, b))
  refine ⟨k, Subtype.ext (Units.ext ?_)⟩
  change ((f^[k] x).val : system.R) = 1
  rw [h, hk, add_zero]

end EngelAlgebra

/-! ### Finite spans in unipotent representations

A finite set in a locally nilpotent normal subgroup spans only a finite-dimensional
algebra. We need this also for a finite set in their join. Rather than identify the join
as locally nilpotent, we prove the finite-span property itself is stable under joins of
normal subgroups. Conjugation by a subgroup of finite-dimensional span takes a finite
set into another finite-dimensional space.
-/

namespace FiniteSpans
open Subgroup Submodule
open MathlibExt.GroupTheory.LocallyNilpotentShared
open scoped commutatorElement
variable {G R : Type} [Group G] [Ring R] [Algebra ℚ R] (ρ : G →* R)

private def Good (H : Subgroup G) : Prop :=
  ∀ s : Set G, s.Finite → s ⊆ H → (span ℚ (ρ '' (closure s : Set G))).FG

private lemma mul_span {H : Subgroup G} {x y : R} (hx : x ∈ span ℚ (ρ '' (H : Set G)))
    (hy : y ∈ span ℚ (ρ '' (H : Set G))) : x * y ∈ span ℚ (ρ '' (H : Set G)) := by
  have h : span ℚ (ρ '' (H : Set G)) * span ℚ (ρ '' (H : Set G)) ≤
      span ℚ (ρ '' (H : Set G)) := by
    rw [span_mul_span]
    apply span_mono
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, H.mul_mem ha hb, map_mul ρ _ _⟩
  exact h (mul_mem_mul hx hy)

private lemma span_mem {H : Subgroup G} {x : G} (hx : x ∈ H) :
    ρ x ∈ span ℚ (ρ '' (H : Set G)) := subset_span (Set.mem_image_of_mem ρ hx)

private lemma good_bot : Good ρ ⊥ := by
  intro s _ hs
  apply Submodule.FG.of_le (fg_span ((Set.finite_singleton (1 : G)).image ρ))
  exact span_mono (Set.image_mono (show (closure s : Set G) ⊆ {1} from
    fun _ h => Subgroup.mem_bot.mp (closure_le _ |>.mpr hs <| h)))

private lemma good_join {H K : Subgroup G} [H.Normal] (hH : Good ρ H) (hK : Good ρ K) :
    Good ρ (H ⊔ K) := by
  classical
  intro s hs hsub
  let S := s ∪ Inv.inv '' s
  have hS : S.Finite := hs.union (hs.image _)
  have hle : S ⊆ (H ⊔ K : Subgroup G) := by
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact hsub hx
    · exact inv_mem (hsub ha)
  choose a ha b hb hab using fun x : S => mem_sup_of_normal_left.mp (hle x.property)
  have : Finite S := hS.fintype.finite
  let L := closure (Set.range b)
  have hL : (span ℚ (ρ '' (L : Set G))).FG :=
    hK _ (Set.finite_range _) (Set.range_subset_iff.mpr hb)
  let U := {u | ∃ x : S, ∃ v ∈ L, u = v * a x * v⁻¹}
  have hU : U ⊆ H := by
    rintro _ ⟨x, v, _, rfl⟩
    exact Normal.conj_mem _ (ha x) _
  have hfin : (span ℚ (ρ '' U)).FG := by
    apply ((hL.mul (fg_span ((Set.finite_range a).image ρ))).mul hL).of_le
    apply span_le.mpr
    rintro _ ⟨_, ⟨x, v, hv, rfl⟩, rfl⟩
    rw [map_mul, map_mul]
    exact mul_mem_mul (mul_mem_mul (span_mem ρ hv)
      (subset_span (Set.mem_image_of_mem ρ (Set.mem_range_self _)))) (span_mem ρ (L.inv_mem hv))
  obtain ⟨t, ht, heq⟩ := (fg_span_iff_fg_span_finset_subset _).mp hfin
  obtain ⟨u, hu, huf, hut⟩ := t.finite_toSet.exists_subset_finite_image_eq ht
  let W := span ℚ (ρ '' (closure u : Set G))
  have hW : W.FG := hH u huf (hu.trans hU)
  have horb : span ℚ (ρ '' U) ≤ W := by
    rw [heq, ← hut]
    exact span_mono (Set.image_mono subset_closure)
  let P := fun g : G => ∃ w ∈ W, ∃ v ∈ L, ρ g = w * ρ v
  have next (g : G) (hg : P g) (x : G) (hx : x ∈ S) : P (g * x) := by
    obtain ⟨w, hw, v, hv, eq⟩ := hg
    let i : S := ⟨x, hx⟩
    have hc : v * a i * v⁻¹ ∈ U := ⟨i, v, hv, rfl⟩
    refine ⟨_, mul_span ρ hw (horb (subset_span (Set.mem_image_of_mem ρ hc))),
      v * b i, L.mul_mem hv (subset_closure (Set.mem_range_self i)), ?_⟩
    have hxi : x = a i * b i := (hab i).symm
    rw [map_mul, eq, hxi, mul_assoc w, ← map_mul, mul_assoc w, ← map_mul]
    congr 2
    group
  apply (hW.mul hL).of_le
  apply span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hpx : P x := by
    refine closure_induction_right (p := fun g _ => P g) ?_ ?_ ?_ hx
    · exact ⟨ρ 1, span_mem ρ (one_mem _), 1, one_mem _, by simp⟩
    · exact fun y _ z hz hy => next y hy z (Or.inl hz)
    · exact fun y _ z hz hy => next y hy _ (Or.inr ⟨z, hz, rfl⟩)
  obtain ⟨w, hw, v, hv, h⟩ := hpx
  rw [h]
  exact mul_mem_mul hw (span_mem ρ hv)

private lemma good_of_cover (H : Subgroup G)
    (h : ∀ x ∈ H, ∃ K : Subgroup G, K.Normal ∧ Good ρ K ∧ x ∈ K) : Good ρ H := by
  intro s hs hsub
  suffices ∃ K : Subgroup G, K.Normal ∧ Good ρ K ∧ s ⊆ K by
    obtain ⟨K, _, hK, hsK⟩ := this
    exact hK s hs hsK
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨⊥, inferInstance, good_bot ρ, Set.empty_subset _⟩
  | @insert x s _ hs ih =>
    obtain ⟨K, hn, hk, hsK⟩ := ih ((Set.subset_insert _ _).trans hsub)
    obtain ⟨L, hm, hl, hxL⟩ := h x (hsub (Set.mem_insert _ _))
    exact ⟨K ⊔ L, inferInstance, good_join ρ hk hl, Set.insert_subset
      ((show L ≤ K ⊔ L from le_sup_right) hxL) (hsK.trans (show (K : Set G) ⊆ ↑(K ⊔ L) from
        (show K ≤ K ⊔ L from le_sup_left)))⟩

private lemma good_cyclic (h : ∀ x, IsNilpotent (ρ x - 1)) (x : G) : Good ρ (zpowers x) := by
  let B (g : G) := Algebra.adjoin ℚ {ρ g - 1}
  have hb (g : G) : (B g).toSubmodule.FG := by
    obtain ⟨n, hn⟩ := h g
    have hi : IsIntegral ℚ (ρ g - 1) := by
      apply IsIntegral.of_pow (Nat.succ_pos n)
      rw [pow_succ, hn, zero_mul]
      exact isIntegral_zero
    exact hi.fg_adjoin_singleton
  have hm (g : G) : ρ g ∈ B g := by
    have hu : ρ g - 1 ∈ B g := Algebra.subset_adjoin (Set.mem_singleton _)
    simpa using (B g).add_mem hu (B g).one_mem
  intro s _ hs
  apply ((hb x).sup (hb x⁻¹)).of_le
  apply span_le.mpr
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp ((closure_le _).mpr hs hg)
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, map_pow]
    exact Submodule.mem_sup_left ((B x).pow_mem (hm _) _)
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, map_pow]
    exact Submodule.mem_sup_right ((B x⁻¹).pow_mem (hm _) _)

private lemma good_nilpotent [Group.IsNilpotent G] (h : ∀ x, IsNilpotent (ρ x - 1)) :
    Good ρ ⊤ := by
  obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent G
  rw [← hn]
  clear hn
  induction n with
  | zero => simpa using good_bot ρ
  | succ n ih =>
    apply good_of_cover
    intro x hx
    let H := upperCentralSeries G n
    let K := H ⊔ zpowers x
    have hHK : H ≤ K := le_sup_left
    have hxK : x ∈ K := (show zpowers x ≤ K from le_sup_right) (mem_zpowers _)
    refine ⟨K, ⟨?_⟩, good_join ρ ih (good_cyclic ρ h x), hxK⟩
    intro y hy g
    obtain ⟨a, ha, z, hz, rfl⟩ := mem_sup_of_normal_left.mp hy
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hz
    have hconj : g * x * g⁻¹ ∈ K := by
      have hc := K.mul_mem (K.inv_mem (hHK (mem_upperCentralSeries_succ_iff.mp hx g))) hxK
      simpa [commutatorElement_def, mul_assoc] using hc
    have hmem := K.mul_mem (hHK (Normal.conj_mem _ ha g)) (K.zpow_mem hconj k)
    rw [conj_zpow] at hmem
    simpa [mul_assoc] using hmem

private lemma good_radical (h : ∀ x, IsNilpotent (ρ x - 1)) :
    Good ρ (hirschPlotkinRadical G) := by
  let S := {H : Subgroup G | H.Normal ∧ Good ρ H}
  have hdir : DirectedOn (· ≤ ·) S := by
    rintro K ⟨hn, hk⟩ L ⟨hm, hl⟩
    exact ⟨K ⊔ L, ⟨inferInstance, good_join ρ hk hl⟩, le_sup_left, le_sup_right⟩
  have hle : hirschPlotkinRadical G ≤ sSup S := by
    apply sSup_le
    rintro H ⟨hn, hH⟩
    apply le_sSup
    refine ⟨hn, ?_⟩
    intro s hs hsub
    obtain ⟨t, ht⟩ := hs.exists_finset_coe
    have : Group.IsNilpotent (closure s) := ht ▸ hH t (ht ▸ hsub)
    have hb := good_nilpotent (ρ.comp (closure s).subtype) (fun x => h x)
      ((closure s).subtype ⁻¹' s) (hs.preimage (Subtype.val_injective.injOn)) (Set.subset_univ _)
    rw [closure_preimage_eq_top] at hb
    apply hb.of_le
    apply span_mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, mem_top _, rfl⟩
  apply good_of_cover
  intro x hx
  obtain ⟨K, ⟨hK, hg⟩, hm⟩ := (mem_sSup_of_directedOn
    (show S.Nonempty from ⟨⊥, inferInstance, good_bot ρ⟩) hdir).mp (hle hx)
  exact ⟨K, hK, hg, hm⟩

end FiniteSpans

/-! ### The groups in the truncations

In a rational algebra with a nilpotent two-sided ideal `I`, a group of units congruent
to one modulo `I` is nilpotent and has unique products. For unique products, refine the
two finite sets successively in the quotients by `I ^ k`. On each pair of fibres, equality
of products implies equality of sums in the next quotient.
-/

namespace Unipotent
open Subgroup
open scoped commutatorElement
variable {G R : Type} [Group G] [Ring R] (I : Ideal R) [I.IsTwoSided]
  (f : G →* R) (hf : Function.Injective f) (hu : ∀ x, f x - 1 ∈ I)
  {n : ℕ} (hn : I ^ n = ⊥)

include hf hu hn in
private lemma nilpotent : Group.IsNilpotent G := by
  have aux (k m : ℕ) (h : n ≤ m + k) (x : G) (hx : f x - 1 ∈ I ^ m) :
      x ∈ upperCentralSeries G k := by
    induction k generalizing m x with
    | zero =>
      have hz : f x - 1 ∈ I ^ n := Ideal.pow_le_pow_right (by omega : n ≤ m) hx
      rw [hn, Ideal.mem_bot, sub_eq_zero] at hz
      rw [upperCentralSeries_zero, mem_bot]
      exact hf (hz.trans (map_one f).symm)
    | succ k ih =>
      rw [mem_upperCentralSeries_succ_iff]
      intro y
      apply ih (m + 1) (by omega)
      have eq : f ⁅x, y⁆ - 1 =
          ((f x - 1) * (f y - 1) - (f y - 1) * (f x - 1)) * f x⁻¹ * f y⁻¹ := by
        have he : (f x - 1) * (f y - 1) - (f y - 1) * (f x - 1) = f x * f y - f y * f x := by
          noncomm_ring
        rw [he, sub_mul, sub_mul, commutatorElement_def, ← map_mul, ← map_mul, ← map_mul,
          ← map_mul, ← map_mul, ← map_mul]
        simp [mul_assoc]
      rw [eq]
      apply Ideal.mul_mem_right
      apply Ideal.mul_mem_right
      apply sub_mem
      · rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hx (hu y)
      · rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul (hu y) hx
  exact ⟨n, top_unique fun x _ => aux n 1 (by omega) x (by rw [Submodule.pow_one]; exact hu x)⟩

include hu in
private lemma sum_mod {k : ℕ} {x y a b : G}
    (hx : f x - f a ∈ I ^ k) (hy : f y - f b ∈ I ^ k) (he : x * y = a * b) :
    let p := Ideal.Quotient.mk (I ^ (k + 1))
    p (f x) + p (f y) = p (f a) + p (f b) := by
  have hxy : f x * f y = f a * f b := by rw [← map_mul, ← map_mul, he]
  have h₁ : (f x - f a) * (f y - 1) ∈ I ^ (k + 1) := by
    rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hx (hu _)
  have h₂ : (f a - 1) * (f y - f b) ∈ I ^ (k + 1) := by
    rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul (hu _) hy
  dsimp only
  rw [← map_add (Ideal.Quotient.mk _), ← map_add (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  convert neg_mem (add_mem h₁ h₂) using 1
  rw [sub_mul, mul_sub, hxy]
  noncomm_ring

include hf hu hn in
private lemma unique [Algebra ℚ R] : UniqueProds G := by
  classical
  have aux (m k : ℕ) (h : n ≤ k + m) (s t : Finset G) (hs : s.Nonempty) (ht : t.Nonempty)
      (hs' : ∀ a ∈ s, ∀ b ∈ s, f a - f b ∈ I ^ k)
      (ht' : ∀ a ∈ t, ∀ b ∈ t, f a - f b ∈ I ^ k) :
      ∃ a ∈ s, ∃ b ∈ t, UniqueMul s t a b := by
    induction m generalizing k s t with
    | zero =>
      have eq (a b : G) (hab : f a - f b ∈ I ^ k) : a = b := by
        have hu : f a - f b ∈ I ^ n := Ideal.pow_le_pow_right (by omega : n ≤ k) hab
        rw [hn, Ideal.mem_bot, sub_eq_zero] at hu
        exact hf hu
      obtain ⟨a, ha⟩ := hs
      obtain ⟨b, hb⟩ := ht
      exact ⟨a, ha, b, hb, fun _ _ hx hy _ => ⟨eq _ _ (hs' _ hx _ ha), eq _ _ (ht' _ hy _ hb)⟩⟩
    | succ m ih =>
      let p := fun x => Ideal.Quotient.mk (I ^ (k + 1)) (f x)
      obtain ⟨u, hu', v, hv', huniq⟩ := UniqueSums.uniqueAdd_of_nonempty
        (hs.image p) (ht.image p)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv'
      have fibre (r : Finset G) (z : G) :
          ∀ a ∈ r.filter (fun w => p w = p z), ∀ b ∈ r.filter (fun w => p w = p z),
            f a - f b ∈ I ^ (k + 1) := by
        intro a ha b hb
        exact Ideal.Quotient.eq.mp ((Finset.mem_filter.mp ha).2.trans
          (Finset.mem_filter.mp hb).2.symm)
      obtain ⟨a, ha, b, hb, hab⟩ := ih (k + 1) (by omega)
        (s.filter fun w => p w = p x) (t.filter fun w => p w = p y)
        ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩ ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
        (fibre s x) (fibre t y)
      obtain ⟨ha', ea⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb', eb⟩ := Finset.mem_filter.mp hb
      refine ⟨a, ha', b, hb', ?_⟩
      intro c d hc hd he
      have hsums : p c + p d = p a + p b := sum_mod I f hu (hs' _ hc _ ha') (ht' _ hd _ hb') he
      rw [ea, eb] at hsums
      obtain ⟨ec, ed⟩ := huniq (Finset.mem_image_of_mem p hc) (Finset.mem_image_of_mem p hd) hsums
      exact hab (Finset.mem_filter.mpr ⟨hc, ec⟩) (Finset.mem_filter.mpr ⟨hd, ed⟩) he
  refine ⟨fun {s t} hs ht => aux n 0 (by omega) s t hs ht ?_ ?_⟩ <;>
    simp [Submodule.pow_zero, Ideal.one_eq_top]

end Unipotent

/-! ### Embedding each truncation in a division ring

The group ring is a domain by unique products. If two elements had no common left
multiple, the dimension of the span of the successive word balls would at least double,
contradicting polynomial growth of the nilpotent group generated by their supports.
-/

namespace GroupFractions
open Submodule Module OreLocalization
open MathlibExt.GroupTheory.PolynomialGrowthWanted
open scoped nonZeroDivisors

private lemma beats_polynomial (C d : ℕ) : ∃ n : ℕ, C * (n + 1) ^ d < 2 ^ n := by
  have hs (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ 2 n]; nlinarith
  let k := C + d + 4
  have hk : 4 ≤ k := by unfold k; omega
  refine ⟨2 ^ k, ?_⟩
  have hle : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
    rw [pow_succ 2 k]; have := Nat.two_pow_pos k; omega
  calc
    _ ≤ 2 ^ C * (2 ^ (k + 1)) ^ d :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hle d)
    _ = 2 ^ (C + (k + 1) * d) := by rw [pow_add 2 C, pow_mul]
    _ < 2 ^ (2 ^ k) := by
      apply Nat.pow_lt_pow_right (by decide : 1 < 2)
      exact lt_of_lt_of_le (by unfold k; nlinarith : C + (k + 1) * d < k ^ 2) (hs k hk)

variable {G : Type} [Group G] [Group.IsNilpotent G]

private lemma spaces (a b : MonoidAlgebra ℚ G) :
    ∃ (V : ℕ → Submodule ℚ (MonoidAlgebra ℚ G)) (C d : ℕ),
      (∀ n, (V n).FG) ∧ 1 ∈ V 0 ∧ a ∈ V 1 ∧ b ∈ V 1 ∧
      (∀ n, V n * V 1 ≤ V (n + 1)) ∧ (∀ n, finrank ℚ (V n) ≤ C * (n + 1) ^ d) := by
  classical
  let S : Set G := ↑(a.coeff.support ∪ b.coeff.support)
  let H := Subgroup.closure S
  let T := H.subtype ⁻¹' S
  have hs : S.Finite := Finset.finite_toSet _
  have : Finite T := Set.finite_coe_iff.mpr (hs.preimage Subtype.val_injective.injOn)
  let P : Group.Generators H T := Group.Generators.ofSet (Subgroup.closure_preimage_eq_top S)
  obtain ⟨hfin, C, d, hbound⟩ := hasPolynomialGrowth_of_virtuallyNilpotent P ⊤
    inferInstance inferInstance
  let f := (MonoidAlgebra.of ℚ G).comp H.subtype
  let B (n : ℕ) := {x : H | P.wordLength x ≤ n}
  let V (n : ℕ) := span ℚ (f '' B n)
  have hB (n : ℕ) : (B n).Finite := Set.finite_coe_iff.mp (hfin n)
  have mem (x : MonoidAlgebra ℚ G) (hx : (x.coeff.support : Set G) ⊆ S) : x ∈ V 1 := by
    rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum]
    apply Submodule.sum_mem
    intro g hg
    rw [← MonoidAlgebra.smul_of]
    apply Submodule.smul_mem
    let i : T := ⟨⟨g, Subgroup.subset_closure (hx hg)⟩, hx hg⟩
    apply subset_span
    refine ⟨P.val i, (P.wordLength_le_iff _).mpr ⟨[(i, true)], le_rfl, ?_⟩, rfl⟩
    simp [Group.Generators.wordProd_cons]
  refine ⟨V, C, d, fun n => fg_span ((hB n).image f), ?_, mem a ?_, mem b ?_, ?_, ?_⟩
  · exact subset_span ⟨1, by simp [B], map_one _⟩
  · intro g hg; exact Finset.mem_union_left _ hg
  · intro g hg; exact Finset.mem_union_right _ hg
  · intro n
    unfold V
    rw [span_mul_span]
    apply span_mono
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x * y, (P.wordLength_mul_le _ _).trans (Nat.add_le_add hx hy), map_mul f x y⟩
  · intro n
    let := ((hB n).image f).fintype
    have hd : finrank ℚ (V n) ≤ Nat.card (f '' B n) := by
      rw [Nat.card_eq_fintype_card]
      simpa using (finrank_span_le_card (R := ℚ) (f '' B n))
    exact hd.trans ((Nat.card_image_le (hB n)).trans (hbound n))

variable [UniqueProds G]

private lemma ore : Nonempty (OreSet (MonoidAlgebra ℚ G)⁰) := by
  apply nonempty_oreSet_iff_of_noZeroDivisors.mpr
  intro a b
  by_contra h
  obtain ⟨V, C, d, hfg, h₁, ha, hb, hmul, hdim⟩ := spaces a b.val
  have hf (n : ℕ) : Module.Finite ℚ (V n) := Module.Finite.iff_fg.mpr (hfg n)
  have lower (n : ℕ) : 2 ^ n ≤ finrank ℚ (V n) := by
    induction n with
    | zero =>
      have : Nontrivial (V 0) := Submodule.nontrivial_iff_ne_bot.mpr
        ((V 0).ne_bot_iff.mpr ⟨1, h₁, one_ne_zero⟩)
      exact finrank_pos
    | succ n ih =>
      let m (x : V 1) : V n →ₗ[ℚ] V (n + 1) :=
        (((LinearMap.mulRight ℚ x.val).comp (V n).subtype).codRestrict _ fun u =>
          hmul n (mul_mem_mul u.property x.property))
      let f := (m ⟨a, ha⟩).coprod (-m ⟨b.val, hb⟩)
      have hinj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        rintro ⟨x, y⟩ he
        have he' : x.val * a + -(y.val * b.val) = 0 := congrArg Subtype.val he
        rw [← sub_eq_add_neg] at he'
        have heq := sub_eq_zero.mp he'
        have hx : x.val = 0 := by
          by_contra hx
          exact h ⟨y.val, ⟨x.val, mem_nonZeroDivisors_iff_ne_zero.mpr hx⟩, heq⟩
        rw [hx, zero_mul] at heq
        have hy := (mul_eq_zero.mp heq.symm).resolve_right
          (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
        exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
      have hd := LinearMap.finrank_le_finrank_of_injective hinj
      rw [finrank_prod] at hd
      rw [pow_succ]; omega
  obtain ⟨n, hn⟩ := beats_polynomial C d
  exact (not_le.mpr hn) ((lower n).trans (hdim n))

private lemma embed (G : Type) [Group G] [Group.IsNilpotent G] [UniqueProds G] :
    ∃ (D : Type) (_ : DivisionRing D) (f : G →* Dˣ), Function.Injective f := by
  let := Classical.choice (ore (G := G))
  let f := numeratorHom (S := (MonoidAlgebra ℚ G)⁰)
  have hf : Function.Injective f := numeratorHom_inj fun _ hx => hx.1
  refine ⟨_, inferInstance, (f.comp (MonoidAlgebra.of ℚ G)).toHomUnits, ?_⟩
  exact fun _ _ h => MonoidAlgebra.of_injective (hf (congrArg Units.val h))

end GroupFractions

/-! ### One division ring for the whole group

For each pair of distinct elements all sufficiently deep truncations distinguish them.
Taking a nonprincipal ultraproduct preserves this separation.
-/

namespace SkewProduct
open Filter
variable (D : ℕ → Type) [∀ n, DivisionRing (D n)]

private noncomputable abbrev U := hyperfilter ℕ

private def vanishing : Ideal (∀ n, D n) where
  carrier := {x | ∀ᶠ n in U, x n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' hx hy := (Eventually.and hx hy).mono fun n h => by simp [h.1, h.2]
  smul_mem' a _ hx := Eventually.mono hx fun n h => by simp [smul_eq_mul, h]

private instance vanishingTwoSided : (vanishing D).IsTwoSided where
  mul_mem_of_left a hx := Eventually.mono hx fun n h => by simp [h]

private abbrev Skew := (∀ n, D n) ⧸ vanishing D
private abbrev q := Ideal.Quotient.mk (vanishing D)

private lemma eq {x y : ∀ n, D n} : q D x = q D y ↔ ∀ᶠ n in U, x n = y n := by
  rw [Ideal.Quotient.eq]
  change (∀ᶠ n in U, (x - y) n = 0) ↔ _
  simp [sub_eq_zero]

@[instance_reducible]
private noncomputable def skewDivision : DivisionRing (Skew D) := by
  have : Nontrivial (Skew D) := by
    refine ⟨q D 1, q D 0, ?_⟩
    intro h
    obtain ⟨n, hn⟩ := ((eq D).mp h).exists
    exact one_ne_zero hn
  apply DivisionRing.ofIsUnitOrEqZero
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rcases U.em (fun n => x n = 0) with hx | hx
  · right; exact ((eq D (x := x) (y := 0)).mpr hx).trans (map_zero _)
  · left
    refine ⟨⟨q D x, q D x⁻¹, ?_, ?_⟩, rfl⟩
    · rw [← map_mul, ← map_one (q D), eq]
      exact hx.mono fun n hn => mul_inv_cancel₀ hn
    · rw [← map_mul, ← map_one (q D), eq]
      exact hx.mono fun n hn => inv_mul_cancel₀ hn

private lemma combine {G : Type} [Group G] (f : ∀ n, G →* (D n)ˣ)
    (sep : ∀ x y, x ≠ y → ∀ᶠ n in atTop, f n x ≠ f n y) :
    ∃ (K : Type) (_ : DivisionRing K) (g : G →* Kˣ), Function.Injective g := by
  let g : G →* (∀ n, D n) := MonoidHom.pi fun i => (Units.coeHom (D i)).comp (f i)
  refine ⟨Skew D, skewDivision D, ((q D).toMonoidHom.comp g).toHomUnits, ?_⟩
  intro x y h
  have he : q D (g x) = q D (g y) := congrArg Units.val h
  by_contra hne
  obtain ⟨n, hn, heq⟩ := (((sep x y hne).filter_mono Nat.hyperfilter_le_atTop).and
    ((eq D).mp he)).exists
  exact hn (Units.ext heq)

private lemma as_matrices {G K : Type} [Group G] [DivisionRing K] (f : G →* Kˣ)
    (hf : Function.Injective f) :
    ∃ H : Subgroup (Matrix (Fin 1) (Fin 1) K)ˣ, Nonempty (H ≃* G) := by
  let j := (Units.map (Matrix.scalar (Fin 1) (α := K)).toMonoidHom).comp f
  have hj : Function.Injective j := by
    intro x y h
    apply hf
    apply Units.ext
    have he : Matrix.scalar (Fin 1) (f x : K) = Matrix.scalar (Fin 1) (f y : K) :=
      congrArg Units.val h
    simpa [Matrix.scalar_apply] using congrArg (fun a => a 0 0) he
  exact ⟨j.range, ⟨(MonoidHom.ofInjective hj).symm⟩⟩

end SkewProduct

/-! ### Passing from the algebra to the counterexample -/

namespace EngelAlgebra
namespace Relations
variable (s : Relations)

private def truncate (n : ℕ) : s.group →* (s.Q n)ˣ :=
  (Units.map (s.proj n).toMonoidHom).comp s.group.subtype

private lemma separate (x y : s.group) (h : x ≠ y) :
    ∀ᶠ n in Filter.atTop, s.truncate n x ≠ s.truncate n y := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective ℚ s.sep (x.val : s.R)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mkₐ_surjective ℚ s.sep (y.val : s.R)
  have hsep : a - b ∉ s.sep := by
    intro hn
    apply h
    exact Subtype.ext (Units.ext (ha.symm.trans ((Ideal.Quotient.eq.mpr hn).trans hb)))
  rw [sep, Submodule.mem_iInf] at hsep
  obtain ⟨k, hk⟩ := not_forall.mp hsep
  apply Filter.eventually_atTop.mpr
  refine ⟨k, fun n hn he => hk ?_⟩
  have het : s.proj n (x.val : s.R) = s.proj n (y.val : s.R) := congrArg Units.val he
  rw [← ha, ← hb] at het
  have hle : s.cut n ≤ s.cut k := sup_le_sup_left (Ideal.pow_le_pow_right hn) _
  exact hle (Ideal.Quotient.eq.mp (show s.q n a = s.q n b from het))

private abbrev J (n : ℕ) := A.map (s.q n)

private instance jTwoSided (n : ℕ) : (s.J n).IsTwoSided where
  mul_mem_of_left b ha := by
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (s.q_surj n)).mp ha
    obtain ⟨y, rfl⟩ := s.q_surj n b
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (A.mul_mem_right _ hx)

private lemma nil_J (n : ℕ) : s.J n ^ n = ⊥ := by
  have aux (k : ℕ) : s.J n ^ k ≤ (A ^ k).map (s.q n) := by
    induction k with
    | zero => rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top,
        Ideal.one_eq_top, Ideal.map_top]
    | succ k ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      apply Ideal.mul_le.mpr
      intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (s.q_surj n)).mp (ih hx)
      obtain ⟨v, hv, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (s.q_surj n)).mp hy
      rw [← map_mul]
      exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul hu hv)
  exact bot_unique ((aux n).trans_eq (Ideal.map_mk_eq_bot_of_le
    (show A ^ n ≤ s.cut n from le_sup_right)))

private lemma truncate_embed (n : ℕ) :
    ∃ (D : Type) (_ : DivisionRing D) (f : (s.truncate n).range →* Dˣ), Function.Injective f := by
  let H := (s.truncate n).range
  let f := (Units.coeHom (s.Q n)).comp H.subtype
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Units.ext h)
  have hu (x : H) : f x - 1 ∈ s.J n := by
    obtain ⟨_, x, rfl⟩ := x
    obtain ⟨a, ha⟩ := s.form x
    change s.proj n (x.val : s.R) - 1 ∈ s.J n
    rw [ha, map_add, map_one, add_sub_cancel_left]
    exact Ideal.mem_map_of_mem (s.q n) a.property
  have := Unipotent.nilpotent (s.J n) f hf hu (s.nil_J n)
  have := Unipotent.unique (s.J n) f hf hu (s.nil_J n)
  exact GroupFractions.embed H

private lemma linear :
    ∃ (D : Type) (_ : DivisionRing D) (H : Subgroup (Matrix (Fin 1) (Fin 1) D)ˣ),
      Nonempty (H ≃* s.group) := by
  choose D inst f hf using s.truncate_embed
  let g (n : ℕ) := (f n).comp (s.truncate n).rangeRestrict
  have hg (x y : s.group) (h : x ≠ y) : ∀ᶠ n in Filter.atTop, g n x ≠ g n y :=
    (s.separate x y h).mono fun n hn he => hn (congrArg Subtype.val (hf n he))
  obtain ⟨K, instK, j, hj⟩ := SkewProduct.combine D g hg
  exact ⟨K, instK, SkewProduct.as_matrices j hj⟩

end Relations

open FiniteSpans Subgroup Submodule
open MathlibExt.GroupTheory.LocallyNilpotentShared

private lemma radical_proper {G : Type} [Group G] (e : G ≃* system.group) :
    hirschPlotkinRadical G ≠ ⊤ := by
  let ρ := ((Units.coeHom system.R).comp system.group.subtype).comp e.toMonoidHom
  have hex (i : Fin 4) : ∃ g : G, ρ g = 1 + system.π (X i) := by
    have hunit := (nil ⟨X i, in_A.mpr (aug_X i)⟩).isUnit_one_add
    have hmem : hunit.unit ∈ system.group := by
      apply Units.ext
      change system.ε (1 + system.π (X i)) = 1
      rw [map_add, map_one]
      change 1 + aug (X i) = 1
      rw [aug_X, add_zero]
    obtain ⟨g, hg⟩ := e.surjective ⟨hunit.unit, hmem⟩
    exact ⟨g, congrArg (fun u : system.group => (u.val : system.R)) hg⟩
  choose g hg using hex
  intro htop
  have h := good_radical ρ (fun x => unipotent (e x))
  rw [htop] at h
  have hfg := h (Set.range g) (Set.finite_range _) (Set.subset_univ _)
  let H := closure (Set.range g)
  let W := span ℚ (ρ '' (H : Set G))
  have h₁ : (1 : system.R) ∈ W := (map_one ρ) ▸ span_mem ρ (H.one_mem)
  have hall (a : F) : system.π a ∈ W := by
    induction a using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; exact W.smul_mem r h₁
    | grade1 i =>
      have hu : ρ (g i) ∈ W := span_mem ρ (H := H) (subset_closure (Set.mem_range_self _))
      rw [hg] at hu
      simpa only [add_sub_cancel_left] using W.sub_mem hu h₁
    | add a b ha hb => rw [map_add]; exact W.add_mem ha hb
    | mul a b ha hb => rw [map_mul]; exact mul_span ρ ha hb
  apply system.infinite
  have : Module.Finite ℚ W := Module.Finite.iff_fg.mpr hfg
  apply Module.Finite.of_surjective W.subtype
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℚ system.sep x
  exact ⟨⟨_, hall a⟩, rfl⟩

private lemma all_nil {G : Type} [Group G] (e : G ≃* system.group) (g : G) :
    IsNilElement g := by
  intro x
  obtain ⟨n, hn⟩ := engel (e g) (e x)
  refine ⟨n, e.injective ?_⟩
  have hc : Function.Semiconj e (fun y => y⁻¹ * g⁻¹ * y * g)
      (fun y => y⁻¹ * (e g)⁻¹ * y * e g) := fun y => by simp
  rw [hc.iterate_right n x, hn, map_one]

end EngelAlgebra

end

/--
**Nil-elements of a linear group need not form its locally nilpotent radical.**
For some division ring $D$, natural number $n$ and subgroup $G$ of $\mathrm{GL}_n(D)$, the
nil-elements of $G$ do not coincide with the subgroup generated by its locally nilpotent
normal subgroups. Here $g$ is a nil-element if, for every $x$ in $G$, starting at $x$ and
iterating $y \mapsto y^{-1}g^{-1}yg$ eventually gives the identity. Local nilpotence means
that every finitely generated subgroup is nilpotent. This negates the proposition in
[Kourovka Problem 2.64](nil-elements-equal-locally-nilpotent-rad.md).

Source claims: The example attributed to V. A. Roman'kov (1978) in the archive entry for
Problem 2.64 uses a group constructed by E. S. Golod from a rational algebra. Every element
is a nil-element, yet the group has three generators and is not nilpotent, so its locally
nilpotent radical is proper. Torsion-free nilpotent quotients separate the elements. This
makes the group orderable, and Mal'cev's embedding theorem then realizes it inside the
multiplicative group of a division ring (not read; unverified).

Source: *Unsolved Problems in Group Theory: The Kourovka Notebook*, Problem 2.64
(not read; unverified).
-/
public theorem nilElementsEqualLocallyNilpotentRadical_refuted :
    ¬ nilElementsEqualLocallyNilpotentRadical := by
  intro h
  obtain ⟨D, inst, H, ⟨e⟩⟩ := EngelAlgebra.system.linear
  apply EngelAlgebra.radical_proper e
  apply top_unique
  intro g _
  change g ∈ (hirschPlotkinRadical H : Set H)
  rw [← h D 1 H]
  exact EngelAlgebra.all_nil e g

end MathlibExt.GroupTheory.NilElementsLocallyNilpotentRadicalKourovka2Problem64Wanted
