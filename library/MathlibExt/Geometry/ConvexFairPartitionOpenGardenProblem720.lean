/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import MathlibExt.Analysis.InnerProductSpace.ConvexProjection
import MathlibExt.MeasureTheory.Measure.Hausdorff.Circle


/-!
# Convex fair partitions of convex polygons

For every positive integer `n`, every convex polygon in the Euclidean plane is a union of `n` closed
convex pieces with nonempty, pairwise disjoint interiors, all of the same area and all of the same
perimeter.

## Main definitions

* `MathlibExt.Geometry.ConvexFairPartitionOpenGardenProblem720Wanted.IsConvexPolygon`: the convex
  hull of finitely many points, with nonempty interior.
* `MathlibExt.Geometry.ConvexFairPartitionOpenGardenProblem720Wanted.IsConvexFairPartition`: a
  partition into convex pieces of equal area and equal perimeter.
* `MathlibExt.Geometry.ConvexFairPartitionOpenGardenProblem720Wanted.convexFairPartitionExists`:
  every convex polygon has a convex fair partition into `n` pieces, for every positive `n`.

## Main results

`MathlibExt.Geometry.ConvexFairPartitionOpenGardenProblem720Wanted.convexFairPartitionExists_holds`
proves the last statement.

## Proof outline

The proof is an induction on the prime factors of `n`, carried out for all compact convex sets with
nonempty interior at once. The induction hypothesis provides a set `C` of pairs (convex set, real
number) that contains every pair with nonpositive second entry, contains no pair whose second entry
exceeds the perimeter, and has only common perimeters of fair partitions on its frontier.

To pass from `n` to `p * n` with `p` prime, a convex set is cut into `p` cells of equal area by the
power diagram of `p` distinct sites. The cells depend continuously on the set and on the sites. A
degree with values in the integers modulo `p`, computed on a chain of configurations of `p` distinct
points in the plane, produces the set `C` for `p * n`. The degree is locally constant wherever no
configuration is on all `p` frontiers, because the binomial-type boundary terms cancel under the
cyclic shift of the indices. It is nonzero when every cell belongs to `C` and zero when none does.

Source: Open Problem Garden, Convex 'Fair' Partitions Of Convex Polygons (node 720; R. Nandakumar
and N. Ramana Rao) (not read; unverified); A. Akopyan, S. Avvakumov and R. Karasev, Convex fair
partitions into an arbitrary number of pieces, Adv. Math. 493 (2026), 110927 (not read; unverified),
arXiv:1804.03057, Theorem 1.1 (not read; unverified). UnsolvedMath record UM-00003076 (`OPG-720`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.Geometry.ConvexFairPartitionOpenGardenProblem720Wanted

@[expose] public section

open MeasureTheory

/-- A convex polygon in the Euclidean plane: the convex hull of finitely many points with nonempty
interior. -/
def IsConvexPolygon (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), P = convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (interior P).Nonempty

/-- `Q` is a convex fair partition of `P` into `n` pieces: closed convex pieces with nonempty
interiors and pairwise disjoint interiors, whose union is `P`, all of the same area (Lebesgue
measure) and the same perimeter (one-dimensional Hausdorff measure of the boundary). -/
def IsConvexFairPartition (P : Set (EuclideanSpace ℝ (Fin 2))) {n : ℕ}
    (Q : Fin n → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ i, Convex ℝ (Q i) ∧ IsClosed (Q i) ∧ (interior (Q i)).Nonempty) ∧ (⋃ i, Q i) = P ∧
    (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
    (∀ i j, volume (Q i) = volume (Q j)) ∧
    ∀ i j, μH[1] (frontier (Q i)) = μH[1] (frontier (Q j))

/-- The basic question of Nandakumar and Ramana Rao, answered affirmatively: for every positive
integer `n`, every convex polygon has a convex fair partition into `n` pieces. -/
def convexFairPartitionExists : Prop :=
  ∀ n : ℕ, 0 < n → ∀ P : Set (EuclideanSpace ℝ (Fin 2)), IsConvexPolygon P →
    ∃ Q : Fin n → Set (EuclideanSpace ℝ (Fin 2)), IsConvexFairPartition P Q

end

private abbrev E := EuclideanSpace ℝ (Fin 2)

/-! ### Oriented chains and prisms -/

section Chains
variable (R : Type*) [CommRing R] {X Y Z : Type*}

private noncomputable def cns (x : X) : (List X →₀ R) →ₗ[R] (List X →₀ R) :=
  Finsupp.lmapDomain R R (List.cons x)

private noncomputable def bdL : List X → (List X →₀ R)
  | [] => 0
  | x :: l => Finsupp.single l 1 - cns R x (bdL l)

private noncomputable def bd : (List X →₀ R) →ₗ[R] (List X →₀ R) :=
  Finsupp.linearCombination R (bdL R)

private noncomputable def mp (f : X → Y) : (List X →₀ R) →ₗ[R] (List Y →₀ R) :=
  Finsupp.lmapDomain R R (List.map f)

private noncomputable def prL (f g : X → Y) : List X → (List Y →₀ R)
  | [] => 0
  | x :: l => Finsupp.single (f x :: g x :: l.map g) 1 - cns R (f x) (prL f g l)

private noncomputable def pr (f g : X → Y) : (List X →₀ R) →ₗ[R] (List Y →₀ R) :=
  Finsupp.linearCombination R (prL R f g)

@[simp] private lemma cns_single (x : X) (l : List X) (r : R) :
    cns R x (Finsupp.single l r) = Finsupp.single (x :: l) r := by
  simp [cns]

@[simp] private lemma mp_single (f : X → Y) (l : List X) (r : R) :
    mp R f (Finsupp.single l r) = Finsupp.single (l.map f) r := by
  simp [mp]

@[simp] private lemma bd_single (l : List X) (r : R) : bd R (Finsupp.single l r) = r • bdL R l := by
  simp [bd]

@[simp] private lemma pr_single (f g : X → Y) (l : List X) (r : R) :
    pr R f g (Finsupp.single l r) = r • prL R f g l := by
  simp [pr]

private lemma chain_ext {M : Type*} [AddCommGroup M] [Module R M] {S T : (List X →₀ R) →ₗ[R] M}
    (h : ∀ l, S (Finsupp.single l 1) = T (Finsupp.single l 1)) (z : List X →₀ R) :
    S z = T z := by
  have : S = T := by
    ext l
    simpa using h l
  rw [this]

private lemma bd_cns (x : X) (z : List X →₀ R) : bd R (cns R x z) = z - cns R x (bd R z) := by
  refine chain_ext R (S := (bd R).comp (cns R x))
    (T := LinearMap.id - (cns R x).comp (bd R)) (fun l => ?_) z
  simp [bdL]

private lemma mp_cns (f : X → Y) (x : X) (z : List X →₀ R) :
    mp R f (cns R x z) = cns R (f x) (mp R f z) := by
  refine chain_ext R (S := (mp R f).comp (cns R x))
    (T := (cns R (f x)).comp (mp R f)) (fun l => ?_) z
  simp

private lemma bd_mp (f : X → Y) (z : List X →₀ R) : bd R (mp R f z) = mp R f (bd R z) := by
  refine chain_ext R (S := (bd R).comp (mp R f)) (T := (mp R f).comp (bd R)) (fun l => ?_) z
  induction l with
  | nil => simp [bdL]
  | cons x l ih =>
    simp only [LinearMap.comp_apply, mp_single, bd_single, one_smul, List.map_cons, bdL] at ih ⊢
    rw [ih, map_sub, mp_cns, mp_single]

private lemma mp_mp (f : X → Y) (g : Y → Z) (z : List X →₀ R) :
    mp R g (mp R f z) = mp R (g ∘ f) z := by
  refine chain_ext R (S := (mp R g).comp (mp R f)) (T := mp R (g ∘ f)) (fun l => ?_) z
  simp

private lemma pr_cns (f g : X → Y) (x : X) (z : List X →₀ R) :
    pr R f g (cns R x z) = cns R (f x) (cns R (g x) (mp R g z)) - cns R (f x) (pr R f g z) := by
  refine chain_ext R (S := (pr R f g).comp (cns R x))
    (T := (cns R (f x)).comp ((cns R (g x)).comp (mp R g)) - (cns R (f x)).comp (pr R f g))
    (fun l => ?_) z
  simp [prL]

private lemma bd_pr (f g : X → Y) (z : List X →₀ R) :
    bd R (pr R f g z) = mp R g z - mp R f z - pr R f g (bd R z) := by
  refine chain_ext R (S := (bd R).comp (pr R f g))
    (T := mp R g - mp R f - (pr R f g).comp (bd R)) (fun l => ?_) z
  induction l with
  | nil => simp [bdL, prL]
  | cons x l ih =>
    have h2 := bd_mp R g (Finsupp.single l 1)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, mp_single, bd_single, pr_single,
      one_smul, List.map_cons, bdL, prL, map_sub, bd_cns, pr_cns] at ih h2 ⊢
    rw [ih, h2]
    simp only [map_sub, cns_single]
    abel

private lemma mp_pr (f g : X → Y) (h : Y → Z) (z : List X →₀ R) :
    mp R h (pr R f g z) = pr R (h ∘ f) (h ∘ g) z := by
  refine chain_ext R (S := (mp R h).comp (pr R f g)) (T := pr R (h ∘ f) (h ∘ g)) (fun l => ?_) z
  induction l with
  | nil => simp [prL]
  | cons x l ih =>
    simp only [LinearMap.comp_apply, pr_single, one_smul, prL, map_sub, mp_cns, mp_single] at ih ⊢
    rw [ih]
    simp

private lemma pr_mp (h : X → Y) (f g : Y → Z) (z : List X →₀ R) :
    pr R f g (mp R h z) = pr R (f ∘ h) (g ∘ h) z := by
  refine chain_ext R (S := (pr R f g).comp (mp R h)) (T := pr R (f ∘ h) (g ∘ h)) (fun l => ?_) z
  induction l with
  | nil => simp [prL]
  | cons x l ih =>
    simp only [LinearMap.comp_apply, pr_single, one_smul, prL, mp_single, List.map_cons] at ih ⊢
    rw [ih]
    simp

/-- A filling of a cycle along the homotopy `h`, coned off at `a`. -/
private noncomputable def fill (h : ℕ → X → X) (a : X) (N : ℕ) :
    (List X →₀ R) →ₗ[R] (List X →₀ R) :=
  (cns R a).comp (mp R (h N)) - ∑ j ∈ Finset.range N, pr R (h j) (h (j + 1))

private lemma mp_id' {f : X → X} (hf : ∀ x, f x = x) (z : List X →₀ R) : mp R f z = z := by
  refine chain_ext R (S := mp R f) (T := LinearMap.id) (fun l => ?_) z
  have : f = id := funext hf
  simp [this]

private lemma bd_fill (h : ℕ → X → X) (h0 : ∀ x, h 0 x = x) (a : X) (N : ℕ) {z : List X →₀ R}
    (hz : bd R z = 0) : bd R (fill R h a N z) = z := by
  have h1 : bd R (∑ j ∈ Finset.range N, pr R (h j) (h (j + 1)) z) = mp R (h N) z - z := by
    rw [map_sum]
    simp only [bd_pr, hz, map_zero, sub_zero]
    rw [Finset.sum_range_sub (fun j => mp R (h j) z), mp_id' R h0]
  simp only [fill, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sub, h1,
    bd_cns, bd_mp, hz, map_zero]
  abel

private lemma mp_fill (h h' : ℕ → X → X) (a : X) (N : ℕ) (r : X → X)
    (hr : ∀ j x, r (h j x) = h' j (r x)) (z : List X →₀ R) :
    mp R r (fill R h a N z) = fill R h' (r a) N (mp R r z) := by
  have hc : ∀ j, r ∘ h j = h' j ∘ r := fun j => funext (hr j)
  simp only [fill, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sub,
    map_sum, mp_pr, pr_mp, mp_cns, mp_mp, hc]

/-- Let `S` be a set of lists and `N` a submodule of `M`. If the linear map `F` sends the chain of
every list of `S` into `N`, then it sends every chain `z` supported in `S` into `N`. -/
private lemma lin_mem {M : Type*} [AddCommGroup M] [Module R M] (F : (List X →₀ R) →ₗ[R] M)
    {N : Submodule R M} {S : Set (List X)} (h : ∀ l ∈ S, F (Finsupp.single l 1) ∈ N)
    {z : List X →₀ R} (hz : z ∈ Finsupp.supported R R S) : F z ∈ N := by
  rw [Finsupp.supported_eq_span_single] at hz
  exact (Submodule.span_le (p := N.comap F)).2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl) hz

private lemma cns_mem {S S' : Set (List X)} (x : X) (h : ∀ l ∈ S, x :: l ∈ S') {z : List X →₀ R}
    (hz : z ∈ Finsupp.supported R R S) : cns R x z ∈ Finsupp.supported R R S' :=
  Finsupp.supported_comap_lmapDomain R R _ S' (Finsupp.supported_mono (fun l hl => h l hl) hz)

private lemma mp_mem {S : Set (List X)} {S' : Set (List Y)} (f : X → Y) (h : ∀ l ∈ S, l.map f ∈ S')
    {z : List X →₀ R} (hz : z ∈ Finsupp.supported R R S) :
    mp R f z ∈ Finsupp.supported R R S' :=
  Finsupp.supported_comap_lmapDomain R R _ S' (Finsupp.supported_mono (fun l hl => h l hl) hz)

private lemma prL_mem (f g : X → Y) (l : List X) : prL R f g l ∈ Finsupp.supported R R
    {l' | l'.length = l.length + 1 ∧ ∀ y ∈ l', ∃ x ∈ l, y = f x ∨ y = g x} := by
  induction l with
  | nil => simp [prL]
  | cons x l ih =>
    rw [prL]
    refine Submodule.sub_mem _ (Finsupp.single_mem_supported R _ ⟨by simp, by grind⟩)
      (cns_mem R _ ?_ ih)
    rintro l' ⟨h1, h2⟩
    exact ⟨by simp [h1], by grind⟩

private lemma pr_mem {S : Set (List X)} {S' : Set (List Y)} (f g : X → Y)
    (h : ∀ l ∈ S, ∀ l' : List Y, l'.length = l.length + 1 →
      (∀ y ∈ l', ∃ x ∈ l, y = f x ∨ y = g x) → l' ∈ S')
    {z : List X →₀ R} (hz : z ∈ Finsupp.supported R R S) :
    pr R f g z ∈ Finsupp.supported R R S' := by
  refine lin_mem R (pr R f g) (fun l hl => ?_) hz
  rw [pr_single, one_smul]
  refine Finsupp.supported_mono ?_ (prL_mem R f g l)
  exact fun l' hl' => h l hl l' hl'.1 hl'.2

private lemma fill_mem {S S' : Set (List X)} (h : ℕ → X → X) (a : X) (N : ℕ)
    (h1 : ∀ l ∈ S, a :: l.map (h N) ∈ S')
    (h2 : ∀ j < N, ∀ l ∈ S, ∀ l' : List X, l'.length = l.length + 1 →
      (∀ y ∈ l', ∃ x ∈ l, y = h j x ∨ y = h (j + 1) x) → l' ∈ S')
    {z : List X →₀ R} (hz : z ∈ Finsupp.supported R R S) :
    fill R h a N z ∈ Finsupp.supported R R S' := by
  simp only [fill, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply]
  refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun j hj => ?_)
  · exact cns_mem R (S := {l | a :: l ∈ S'}) a (fun l hl => hl) (mp_mem R _ h1 hz)
  · exact pr_mem R _ _ (h2 j (Finset.mem_range.1 hj)) hz

end Chains

section Ext
open ExteriorAlgebra
variable (R : Type*) [CommRing R] {X Y : Type*} {V W : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- Evaluation of ordered chains in the exterior algebra through the labels `e`. -/
private noncomputable def evl (e : X → V) : (List X →₀ R) →ₗ[R] ExteriorAlgebra R V :=
  Finsupp.linearCombination R (fun l => (l.map fun x => ι R (e x)).prod)

@[simp] private lemma evl_single (e : X → V) (l : List X) (r : R) :
    evl R e (Finsupp.single l r) = r • (l.map fun x => ι R (e x)).prod := by
  simp [evl]

private lemma evl_mp (e : Y → V) (f : X → Y) (z : List X →₀ R) :
    evl R e (mp R f z) = evl R (e ∘ f) z := by
  refine chain_ext R (S := (evl R e).comp (mp R f)) (T := evl R (e ∘ f)) (fun l => ?_) z
  simp [Function.comp_def]

private lemma map_evl (e : X → V) (f : V →ₗ[R] W) (z : List X →₀ R) :
    ExteriorAlgebra.map f (evl R e z) = evl R (f ∘ e) z := by
  refine chain_ext R (S := (ExteriorAlgebra.map f).toLinearMap.comp (evl R e))
    (T := evl R (f ∘ e)) (fun l => ?_) z
  simp only [LinearMap.comp_apply, evl_single, one_smul, AlgHom.toLinearMap_apply, map_list_prod,
    List.map_map, Function.comp_def, map_apply_ι]

private lemma evl_ofFn (e : X → V) {n : ℕ} (v : Fin n → X) :
    evl R e (Finsupp.single (List.ofFn v) 1) = ιMulti R n (e ∘ v) := by
  rw [evl_single, one_smul, ιMulti_apply, List.map_ofFn]
  rfl

private lemma exists_ofFn {α : Type*} {n : ℕ} (l : List α) (h : l.length = n) :
    ∃ v : Fin n → α, l = List.ofFn v := by
  subst h
  exact ⟨l.get, (List.ofFn_get l).symm⟩

end Ext

/-! ### Cells indexed by ordered partitions -/

section Tower
variable (R : Type*) [CommRing R] {p : ℕ}

/-- Surjections onto `{0, …, m - 1}`: ordered partitions of the indices into `m` blocks. -/
private def Sf (p m : ℕ) : Finset (Fin p → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range m).filter fun f => ∀ j < m, ∃ i, f i = j

private lemma mem_Sf {m : ℕ} {f : Fin p → ℕ} : f ∈ Sf p m ↔
    (∀ i, f i < m) ∧ ∀ j < m, ∃ i, f i = j := by
  simp [Sf]

/-- The degeneracy map that merges the blocks `j` and `j + 1`. -/
private def sg (j k : ℕ) : ℕ := if k ≤ j then k else k - 1

private lemma sg_mem {m j : ℕ} (hj : j < m) {h : Fin p → ℕ} (hh : h ∈ Sf p (m + 1)) :
    (fun i => sg j (h i)) ∈ Sf p m := by
  rw [mem_Sf] at hh ⊢
  refine ⟨fun i => ?_, fun k hk => ?_⟩
  · have := hh.1 i
    simp only [sg]; split_ifs <;> omega
  · by_cases hkj : k ≤ j
    · obtain ⟨i, hi⟩ := hh.2 k (by omega)
      exact ⟨i, by simp only [sg, hi]; split_ifs; rfl⟩
    · obtain ⟨i, hi⟩ := hh.2 (k + 1) (by omega)
      exact ⟨i, by simp only [sg, hi]; split_ifs <;> omega⟩

/-- The signed sum of `F` over all ways to split one of the `m` blocks of `f` in two. -/
private noncomputable def Zs {M : Type*} [AddCommGroup M] [Module R M] (F : (Fin p → ℕ) → M) (m : ℕ)
    (f : Fin p → ℕ) : M :=
  ∑ j ∈ Finset.range m, (-1 : R) ^ j • ∑ g ∈ (Sf p (m + 1)).filter
    (fun g => (fun i => sg j (g i)) = f), F g

private lemma Zs_Zs {M : Type*} [AddCommGroup M] [Module R M] (F : (Fin p → ℕ) → M) (m : ℕ)
    (f : Fin p → ℕ) : Zs R (Zs R F (m + 1)) m f = 0 := by
  have h1 : ∀ j ∈ Finset.range m, ∑ g ∈ (Sf p (m + 1)).filter
      (fun g => (fun i => sg j (g i)) = f), Zs R F (m + 1) g
      = ∑ j' ∈ Finset.range (m + 1), (-1 : R) ^ j' • ∑ h ∈ (Sf p (m + 2)).filter
        (fun h => (fun i => sg j (sg j' (h i))) = f), F h := by
    intro j _
    simp only [Zs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' hj' => ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Sf p (m + 2)).filter (fun h => (fun i => sg j (sg j' (h i))) = f))
      (t := (Sf p (m + 1)).filter (fun g => (fun i => sg j (g i)) = f))
      (g := fun h i => sg j' (h i))]
    · refine Finset.sum_congr rfl fun g hg => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext h
      simp only [Finset.mem_filter] at hg ⊢
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, by rw [← hg.2, ← h2]⟩, h2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    · intro h hh
      simp only [Finset.mem_filter] at hh ⊢
      exact ⟨sg_mem (Finset.mem_range.1 hj') hh.1, hh.2⟩
  rw [Zs, Finset.sum_congr rfl fun j hj => by rw [h1 j hj]]
  simp only [Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Finset.sum_product' (Finset.range m) (Finset.range (m + 1)) (fun j j' =>
    ∑ h ∈ (Sf p (m + 2)).filter (fun h => (fun i => sg j (sg j' (h i))) = f),
      (-1 : R) ^ (j + j') • F h)]
  refine Finset.sum_involution
    (fun x _ => if x.1 < x.2 then (x.2 - 1, x.1) else (x.2, x.1 + 1)) ?_ ?_ ?_ ?_
  · rintro ⟨j, j'⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    dsimp only
    split_ifs with hlt
    · have hs : ∀ k, sg (j' - 1) (sg j k) = sg j (sg j' k) := by
        intro k; simp only [sg]; split_ifs <;> omega
      have he : (-1 : R) ^ (j + j') = - (-1 : R) ^ (j' - 1 + j) := by
        obtain ⟨t, rfl⟩ : ∃ t, j' = t + 1 := ⟨j' - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      simp only [hs, he, neg_smul, Finset.sum_neg_distrib, neg_add_cancel]
    · have hs : ∀ k, sg j' (sg (j + 1) k) = sg j (sg j' k) := by
        intro k; simp only [sg]; split_ifs <;> omega
      have he : (-1 : R) ^ (j' + (j + 1)) = - (-1 : R) ^ (j + j') := by ring
      simp only [hs, he, neg_smul, Finset.sum_neg_distrib, add_neg_cancel]
  · rintro ⟨j, j'⟩ hx _ h
    dsimp only at h
    split_ifs at h with hlt <;> simp only [Prod.mk.injEq] at h <;> omega
  · rintro ⟨j, j'⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    split_ifs with hlt <;> dsimp only <;> omega
  · rintro ⟨j, j'⟩ hx
    by_cases h1 : j < j'
    · have h2 : ¬ (j' - 1 < j) := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [Nat.sub_add_cancel (by omega)]
    · have h2 : j' < j + 1 := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]

/-- The sign of `f` when it is a permutation, written as a determinant. -/
private noncomputable def dt (f : Fin p → ℕ) : R :=
  Matrix.det (Matrix.of fun i j : Fin p => if f i = j.val then (1 : R) else 0)

private lemma dt_perm (f : Fin p → ℕ) (ρ : Equiv.Perm (Fin p)) :
    dt R (fun i => f (ρ.symm i)) = ((Equiv.Perm.sign ρ : ℤ) : R) * dt R f := by
  have h := Matrix.det_permute ρ.symm
    (Matrix.of fun i j : Fin p => if f i = j.val then (1 : R) else 0)
  rw [Equiv.Perm.sign_symm] at h
  rw [dt, dt, ← h]
  rfl

private lemma dt_swap (f : Fin p → ℕ) {j : ℕ} (hj : j + 1 < p) :
    dt R (fun i => Equiv.swap j (j + 1) (f i)) = - dt R f := by
  let τ : Equiv.Perm (Fin p) := Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩
  have h := Matrix.det_permute' τ
    (Matrix.of fun i j : Fin p => if f i = j.val then (1 : R) else 0)
  have hs : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
  rw [hs] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
  rw [dt, dt, ← h]
  congr 1
  ext i k
  simp only [Matrix.of_apply, Matrix.submatrix_apply, id]
  have h2 : ((τ k : Fin p) : ℕ) = Equiv.swap j (j + 1) k.val := by
    simp only [τ, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> rfl
  rw [h2]
  congr 1
  rw [eq_iff_iff, Equiv.swap_apply_eq_iff]

private lemma Zs_dt {m : ℕ} (hm : m + 1 = p) (f : Fin p → ℕ) : Zs R (dt R) m f = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  have : ∑ g ∈ (Sf p (m + 1)).filter (fun g => (fun i => sg j (g i)) = f), dt R g = 0 := by
    have hsw : ∀ k, sg j (Equiv.swap j (j + 1) k) = sg j k := by
      intro k
      simp only [sg, Equiv.swap_apply_def]
      split_ifs <;> omega
    refine Finset.sum_involution (fun g _ i => Equiv.swap j (j + 1) (g i)) ?_ ?_ ?_ ?_
    · intro g _
      rw [dt_swap R g (by omega), add_neg_cancel]
    · intro g hg _ h
      obtain ⟨i, hi⟩ := (mem_Sf.1 (Finset.mem_filter.1 hg).1).2 j (by omega)
      have := congrFun h i
      simp only [hi, Equiv.swap_apply_left] at this
      omega
    · intro g hg
      rw [Finset.mem_filter, mem_Sf] at hg ⊢
      refine ⟨⟨fun i => ?_, fun k hk => ?_⟩, ?_⟩
      · have := hg.1.1 i
        rw [Equiv.swap_apply_def]; split_ifs <;> omega
      · obtain ⟨i, hi⟩ := hg.1.2 (Equiv.swap j (j + 1) k) (by
          rw [Equiv.swap_apply_def]; split_ifs <;> omega)
        exact ⟨i, by simp only [hi, Equiv.swap_apply_self]⟩
      · simp only [hsw]; exact hg.2
    · intro g _
      funext i
      exact Equiv.swap_apply_self _ _ _
  rw [this, smul_zero]

/-- The base configuration of the cell of `f`: block number, then rank within the block. -/
private noncomputable def apx (f : Fin p → ℕ) : Fin p → E := fun i =>
  !₂[(f i : ℝ), ((Finset.univ.filter fun i' => i' < i ∧ f i' = f i).card : ℝ)]

private noncomputable def hh (a : Fin p → E) (N : ℕ) (j : ℕ) (x : Fin p → E) : Fin p → E :=
  x + ((j : ℝ) / N) • (a - x)

/-- The chain of the cell of `f`: the cone, in `N` steps, over the chain of its boundary. -/
private noncomputable def cc (N : ℕ) : ℕ → (Fin p → ℕ) → (List (Fin p → E) →₀ R)
  | 0, f => Finsupp.single [apx f] (dt R f)
  | d + 1, f => fill R (hh (apx f) N) (apx f) N (Zs R (cc N d) (p - d - 1) f)

private lemma bd_Zs {F : (Fin p → ℕ) → (List (Fin p → E) →₀ R)} (m : ℕ) (f : Fin p → ℕ) :
    bd R (Zs R F m f) = Zs R (fun g => bd R (F g)) m f := by
  simp only [Zs, map_sum, map_smul]

private lemma cycle (N d : ℕ) (hd : d + 1 < p) (f : Fin p → ℕ) :
    bd R (Zs R (cc R N d) (p - d - 1) f) = 0 := by
  induction d generalizing f with
  | zero =>
    rw [bd_Zs]
    have h1 : ∀ g : Fin p → ℕ, bd R (cc R N 0 g) = dt R g • Finsupp.single [] 1 := by
      intro g
      simp [cc, bdL]
    simp only [h1]
    have h2 : Zs R (fun g : Fin p → ℕ => dt R g • (Finsupp.single [] 1 : List (Fin p → E) →₀ R))
        (p - 0 - 1) f = Zs R (dt R) (p - 0 - 1) f • Finsupp.single [] 1 := by
      simp only [Zs, Finset.sum_smul, Finset.smul_sum, smul_eq_mul, mul_smul]
    rw [h2, Zs_dt R (by omega), zero_smul]
  | succ d ih =>
    rw [bd_Zs]
    have h1 : ∀ g : Fin p → ℕ, bd R (cc R N (d + 1) g) = Zs R (cc R N d) (p - d - 1) g := by
      intro g
      rw [cc]
      refine bd_fill R _ (fun x => ?_) _ _ (ih (by omega) g)
      simp [hh]
    simp only [h1]
    have h3 : p - d - 1 = (p - (d + 1) - 1) + 1 := by omega
    rw [h3]
    exact Zs_Zs R _ _ _

private lemma bd_cc (N d : ℕ) (hd : d + 1 < p) (f : Fin p → ℕ) :
    bd R (cc R N (d + 1) f) = Zs R (cc R N d) (p - d - 1) f := by
  rw [cc]
  refine bd_fill R _ (fun x => ?_) _ _ (cycle R N d hd f)
  simp [hh]

/-- permutation action on configurations -/
private def act (ρ : Equiv.Perm (Fin p)) (x : Fin p → E) : Fin p → E := fun i => x (ρ.symm i)

private def OnBl (ρ : Equiv.Perm (Fin p)) (f : Fin p → ℕ) : Prop :=
  ∀ i i', i < i' → f i = f i' → ρ i < ρ i'

private lemma act_apx {ρ : Equiv.Perm (Fin p)} {f : Fin p → ℕ} (h : OnBl ρ f) :
    act ρ (apx f) = apx (fun i => f (ρ.symm i)) := by
  have hlt : ∀ i i', f i = f i' → (i < i' ↔ ρ i < ρ i') := fun i i' hf =>
    ⟨fun hl => h i i' hl hf, fun hl => lt_of_not_ge fun hge => hge.lt_or_eq.elim
      (fun h1 => lt_asymm hl (h i' i h1 hf.symm)) fun h1 => hl.ne (by rw [h1])⟩
  funext i
  simp only [act, apx]
  rw [Finset.card_equiv ρ (t := Finset.univ.filter fun i' => i' < i ∧ f (ρ.symm i') = f (ρ.symm i))
    fun a => ?_]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  exact and_congr_left fun he => by simpa using hlt _ _ he

private lemma cc_perm (N d : ℕ) {ρ : Equiv.Perm (Fin p)} {f : Fin p → ℕ} (h : OnBl ρ f) :
    mp R (act ρ) (cc R N d f)
      = ((Equiv.Perm.sign ρ : ℤ) : R) • cc R N d (fun i => f (ρ.symm i)) := by
  induction d generalizing f with
  | zero =>
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with hs | hs <;>
      simp [cc, act_apx h, dt_perm, hs]
  | succ d ih =>
    rw [cc, mp_fill R _ (hh (act ρ (apx f)) N) _ _ _ (fun j x => rfl), act_apx h, cc, ← map_smul]
    congr 1
    simp only [Zs, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_equiv (Equiv.arrowCongr ρ (Equiv.refl ℕ)) ?_ ?_
    · intro g
      simp only [Finset.mem_filter, mem_Sf, Equiv.arrowCongr_apply, Equiv.coe_refl,
        Function.comp_apply, id]
      refine and_congr (and_congr ?_ ?_) ?_
      · exact ⟨fun h i => h _, fun h i => by simpa using h (ρ i)⟩
      · refine forall₂_congr fun k _ => ?_
        exact ⟨fun ⟨i, hi⟩ => ⟨ρ i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨_, hi⟩⟩
      · constructor
        · rintro rfl; rfl
        · intro h
          funext i
          simpa using congrFun h (ρ i)
    · intro g hg
      have hg2 := (Finset.mem_filter.1 hg).2
      have hO : OnBl ρ g := fun i i' hl he => h i i' hl (by rw [← hg2]; simp only [he])
      rw [ih hO, smul_comm]
      rfl
end Tower

/-! ### Degree modulo a prime -/

section Alg
open ExteriorAlgebra
variable (R : Type*) [CommRing R] {X Y : Type*} {p : ℕ}

private lemma lin_zero {M : Type*} [AddCommGroup M] [Module R M] (F : (List X →₀ R) →ₗ[R] M)
    {S : Set (List X)} (h : ∀ l ∈ S, F (Finsupp.single l 1) = 0) {z : List X →₀ R}
    (hz : z ∈ Finsupp.supported R R S) : F z = 0 :=
  (Submodule.mem_bot R).1 (lin_mem R F (fun l hl => (Submodule.mem_bot R).2 (h l hl)) hz)

private lemma bdL_mem (l : List X) : bdL R l ∈ Finsupp.supported R R
    {l' | l'.length + 1 = l.length ∧ ∀ y ∈ l', y ∈ l} := by
  induction l with
  | nil => simp [bdL]
  | cons x l ih =>
    rw [bdL]
    refine Submodule.sub_mem _ (Finsupp.single_mem_supported R _
      ⟨by simp, fun y hy => List.mem_cons_of_mem _ hy⟩) (cns_mem R _ ?_ ih)
    rintro l' ⟨h1, h2⟩
    exact ⟨by simp [h1], by grind⟩

private lemma evl_bdL {V : Type*} [AddCommGroup V] [Module R V] (e : X → V) (θ : Module.Dual R V)
    (l : List X) (hθ : ∀ x ∈ l, θ (e x) = 1) :
    evl R e (bdL R l) = CliffordAlgebra.contractLeft θ (evl R e (Finsupp.single l 1)) := by
  have hc : ∀ (x : X) (z : List X →₀ R), evl R e (cns R x z) = ι R (e x) * evl R e z := by
    intro x z
    refine chain_ext R (S := (evl R e).comp (cns R x))
      (T := (LinearMap.mulLeft R (ι R (e x))).comp (evl R e)) (fun l => ?_) z
    simp
  induction l with
  | nil =>
    simp only [bdL, map_zero, evl_single, List.map_nil, List.prod_nil, one_smul]
    exact (CliffordAlgebra.contractLeft_one _ _).symm
  | cons x l ih =>
    have ih' := ih fun y hy => hθ y (List.mem_cons_of_mem _ hy)
    simp only [bdL, map_sub, evl_single, one_smul, List.map_cons, List.prod_cons, hc] at ih' ⊢
    rw [ih']
    have := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm R V)) (d := θ) (e x)
      (l.map fun x => ι R (e x)).prod
    rw [hθ x List.mem_cons_self, one_smul] at this
    exact this.symm

private lemma evl_bd_mem {V : Type*} [AddCommGroup V] [Module R V] (e : X → V) (θ : Module.Dual R V)
    {S : Set (List X)} (hθ : ∀ l ∈ S, ∀ x ∈ l, θ (e x) = 1) {z : List X →₀ R}
    (hz : z ∈ Finsupp.supported R R S) :
    evl R e (bd R z) = CliffordAlgebra.contractLeft θ (evl R e z) := by
  rw [← sub_eq_zero]
  refine lin_zero R ((evl R e).comp (bd R) - (CliffordAlgebra.contractLeft θ).comp (evl R e))
    (fun l hl => ?_) hz
  rw [LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply, bd_single,
    one_smul]
  exact evl_bdL R e θ l (hθ l hl)

private lemma evl_congr {V : Type*} [AddCommGroup V] [Module R V] {e e' : X → V} {S : Set (List X)}
    (h : ∀ l ∈ S, ∀ x ∈ l, e x = e' x) {z : List X →₀ R} (hz : z ∈ Finsupp.supported R R S) :
    evl R e z = evl R e' z := by
  rw [← sub_eq_zero]
  refine lin_zero R (evl R e - evl R e') (fun l hl => ?_) hz
  rw [LinearMap.sub_apply, sub_eq_zero, evl_single, evl_single]
  congr 2
  exact List.map_congr_left fun x hx => by rw [h l hl x hx]

private lemma evl_zero_of_labels (e : X → Fin p → R) (S : Finset (Fin p)) (l : List X)
    (h : ∀ x ∈ l, e x = 0 ∨ ∃ i ∈ S, e x = Pi.single i 1) (hc : S.card < l.length) :
    evl R e (Finsupp.single l 1) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, l.length = n := ⟨_, rfl⟩
  obtain ⟨v, rfl⟩ := exists_ofFn l hn
  have h' : ∀ i, e (v i) = 0 ∨ ∃ s ∈ S, e (v i) = Pi.single s 1 := fun i =>
    h _ (by rw [List.mem_ofFn]; exact ⟨i, rfl⟩)
  rw [evl_ofFn]
  by_cases h0 : ∃ i, e (v i) = 0
  · obtain ⟨i, hi⟩ := h0
    exact AlternatingMap.map_coord_zero _ i hi
  · have h1 : ∀ i, ∃ s ∈ S, e (v i) = Pi.single s 1 := fun i =>
      (h' i).resolve_left fun h => h0 ⟨i, h⟩
    choose s hs1 hs2 using h1
    refine AlternatingMap.map_eq_zero_of_not_injective _ _ fun hinj => ?_
    have h2 := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S) s (fun i _ => hs1 i)
      (fun i _ j _ hij => hinj (by simp only [Function.comp_apply, hs2, hij]))
    simp at h2 hc
    omega

private lemma map_perm_ιMulti (ρ : Equiv.Perm (Fin p)) (w : Fin p → Fin p → R) :
    ιMulti R p (fun i => LinearMap.funLeft R R ρ.symm (w i))
      = ((Equiv.Perm.sign ρ : ℤ) : R) • ιMulti R p w := by
  have h : (ιMulti R p).compLinearMap (LinearMap.funLeft R R ρ.symm)
      = ((Equiv.Perm.sign ρ : ℤ) : R) • (ιMulti R p : (Fin p → R) [⋀^Fin p]→ₗ[R] _) := by
    refine Module.Basis.ext_alternating (Pi.basisFun R (Fin p)) fun v hv => ?_
    let τ : Equiv.Perm (Fin p) := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
    have h1 : (fun i => LinearMap.funLeft R R ρ.symm (Pi.basisFun R (Fin p) (v i)))
        = (fun i => Pi.basisFun R (Fin p) (v i)) ∘ (τ⁻¹ * ρ * τ : Equiv.Perm (Fin p)) := by
      funext i
      ext k
      have h2 : v ((τ⁻¹ * ρ * τ : Equiv.Perm (Fin p)) i) = ρ (v i) :=
        τ.apply_symm_apply (ρ (v i))
      simp only [Function.comp_apply, h2, LinearMap.funLeft_apply, Pi.basisFun_apply,
        Pi.single_apply, Equiv.symm_apply_eq]
    have h3 : Equiv.Perm.sign (τ⁻¹ * ρ * τ) = Equiv.Perm.sign ρ := by
      rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
    change ιMulti R p (fun i => LinearMap.funLeft R R ρ.symm (Pi.basisFun R (Fin p) (v i)))
      = ((Equiv.Perm.sign ρ : ℤ) : R) • ιMulti R p (fun i => Pi.basisFun R (Fin p) (v i))
    rw [h1, AlternatingMap.map_perm, h3, Units.smul_def, Int.cast_smul_eq_zsmul]
  exact congrArg (fun f => f w) h

private lemma evl_perm (e : X → Fin p → R) (ρ : Equiv.Perm (Fin p)) {z : List X →₀ R}
    (hz : z ∈ Finsupp.supported R R {l : List X | l.length = p}) :
    evl R (fun x => LinearMap.funLeft R R ρ.symm (e x)) z
      = ((Equiv.Perm.sign ρ : ℤ) : R) • evl R e z := by
  rw [← sub_eq_zero]
  refine lin_zero R (evl R (fun x => LinearMap.funLeft R R ρ.symm (e x))
    - ((Equiv.Perm.sign ρ : ℤ) : R) • evl R e) (fun l hl => ?_) hz
  obtain ⟨v, rfl⟩ := exists_ofFn l hl
  rw [LinearMap.sub_apply, LinearMap.smul_apply, evl_ofFn, evl_ofFn, sub_eq_zero]
  exact map_perm_ιMulti R ρ (e ∘ v)

/-- prism functional -/
private noncomputable def phi (e : Bool → X → Fin p → R) :
    (List X →₀ R) →ₗ[R] ExteriorAlgebra R (Fin p → R) :=
  (evl R (fun y : X × Bool => e y.2 y.1)).comp
    (pr R (fun x => (x, false)) (fun x => (x, true)))

private lemma phi_act (e : Bool → (Fin p → E) → Fin p → R)
    (he : ∀ b ρ x, e b (act ρ x) = LinearMap.funLeft R R ρ.symm (e b x))
    (ρ : Equiv.Perm (Fin p)) {z : List (Fin p → E) →₀ R}
    (hz : z ∈ Finsupp.supported R R {l : List (Fin p → E) | l.length + 1 = p}) :
    phi R e (mp R (act ρ) z) = ((Equiv.Perm.sign ρ : ℤ) : R) • phi R e z := by
  have h1 : pr R (fun x => (x, false)) (fun x => (x, true)) (mp R (act ρ) z)
      = mp R (fun y : (Fin p → E) × Bool => (act ρ y.1, y.2))
        (pr R (fun x => (x, false)) (fun x => (x, true)) z) := by
    rw [pr_mp, mp_pr]; rfl
  have h2 : ((fun y : (Fin p → E) × Bool => e y.2 y.1) ∘
      fun y : (Fin p → E) × Bool => (act ρ y.1, y.2))
      = fun y => LinearMap.funLeft R R ρ.symm (e y.2 y.1) := funext fun y => he _ _ _
  rw [phi, LinearMap.comp_apply, LinearMap.comp_apply, h1, evl_mp, h2]
  refine evl_perm R _ ρ (pr_mem R _ _ (fun l hl l' h1 _ => ?_) hz)
  exact h1.trans hl

private lemma sum_zero [Fact p.Prime] {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (Φ : (Fin p → ℕ) → W) (hΦ : ∀ g (τ : Equiv.Perm (Fin p)), Φ (g ∘ τ) = Φ g) :
    ∑ g ∈ Sf p 2, Φ g = 0 := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : NeZero p := ⟨by omega⟩
  rw [Finset.sum_comp (s := Sf p 2) (fun v : W => v) Φ]
  refine Finset.sum_eq_zero fun v _ => ?_
  let T := (Sf p 2).filter fun g => Φ g = v
  let r : Equiv.Perm (Fin p) := Equiv.addRight 1
  have hr : ∀ g ∈ T, g ∘ r ∈ T := by
    intro g hg
    rw [Finset.mem_filter, mem_Sf] at hg ⊢
    refine ⟨⟨fun i => hg.1.1 _, fun j hj => ?_⟩, by rw [hΦ]; exact hg.2⟩
    obtain ⟨i, hi⟩ := hg.1.2 j hj
    exact ⟨r.symm i, by simpa using hi⟩
  let f : T → T := fun g => ⟨g.1 ∘ r, hr _ g.2⟩
  have hit : ∀ (k : ℕ) (g : T) (i : Fin p), (f^[k] g).1 i = g.1 (i + k • 1) := by
    intro k
    induction k with
    | zero => intro g i; simp
    | succ k ih =>
      intro g i
      rw [Function.iterate_succ_apply, ih, succ_nsmul, ← add_assoc]
      rfl
  have hf : f^[p ^ 1] = id := by
    funext g
    refine Subtype.ext (funext fun i => ?_)
    have h0 : p • (1 : Fin p) = 0 := by simpa using card_nsmul_eq_zero (x := (1 : Fin p))
    rw [hit, pow_one, h0, add_zero]
    rfl
  have h2 := Equiv.Perm.card_fixedPoints_modEq hf
  have h3 : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨g, hg⟩ => ?_⟩
    have hc : ∀ i, g.1 i = g.1 0 := fun i => by
      have h4 := hit i.val g 0
      rw [Function.iterate_fixed hg] at h4
      rw [h4]
      open Fin.NatCast in simp
    obtain ⟨i, hi⟩ := (mem_Sf.1 (Finset.mem_filter.1 g.2).1).2 0 (by omega)
    obtain ⟨j, hj⟩ := (mem_Sf.1 (Finset.mem_filter.1 g.2).1).2 1 (by omega)
    rw [hc] at hi hj
    omega
  rw [h3, Fintype.card_coe] at h2
  have h5 : ((T.card : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 ((Nat.modEq_zero_iff_dvd).1 h2)
  change T.card • v = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), h5, zero_smul]

private lemma phi_bd [Fact p.Prime] (e : Bool → (Fin p → E) → Fin p → ZMod p)
    (he : ∀ b ρ x, e b (act ρ x) = LinearMap.funLeft (ZMod p) (ZMod p) ρ.symm (e b x)) (N : ℕ)
    (hl : ∀ g ∈ Sf p 2, cc (ZMod p) N (p - 2) g ∈
      Finsupp.supported (ZMod p) (ZMod p) {l : List (Fin p → E) | l.length + 1 = p}) :
    phi (ZMod p) e (bd (ZMod p) (cc (ZMod p) N (p - 1) (fun _ => 0))) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have h1 : p - 1 = (p - 2) + 1 := by omega
  have h2 : p - (p - 2) - 1 = 1 := by omega
  have h3 : (Sf p (1 + 1)).filter (fun g => (fun i => sg 0 (g i)) = fun _ => 0) = Sf p 2 := by
    refine Finset.filter_true_of_mem fun g hg => ?_
    funext i
    have := (mem_Sf.1 hg).1 i
    simp only [sg]; split_ifs <;> omega
  rw [h1, bd_cc _ N (p - 2) (by omega), h2]
  simp only [Zs, Finset.sum_range_one, pow_zero, one_smul, map_sum, h3]
  have key : ∀ g ∈ Sf p 2, phi (ZMod p) e (cc (ZMod p) N (p - 2) g)
      = phi (ZMod p) e (cc (ZMod p) N (p - 2) (g ∘ Tuple.sort g)) := by
    intro g hg
    set σ := Tuple.sort g with hσ
    have hO : OnBl σ (g ∘ σ) := fun i i' hi he =>
      lt_of_le_of_ne (Tuple.isStable_sort g hi.le he) fun h => hi.ne (σ.injective h)
    have hmem : g ∘ σ ∈ Sf p 2 := by
      rw [mem_Sf] at hg ⊢
      refine ⟨fun i => hg.1 _, fun j hj => ?_⟩
      obtain ⟨i, hi⟩ := hg.2 j hj
      exact ⟨σ.symm i, by simpa using hi⟩
    have h4 := phi_act (ZMod p) e he σ (hl _ hmem)
    have h5 : (fun i => (g ∘ σ) (σ.symm i)) = g := by funext i; simp
    rw [cc_perm _ N _ hO, map_smul, h5] at h4
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using h4
  rw [Finset.sum_congr rfl key]
  exact sum_zero (fun g => phi (ZMod p) e (cc (ZMod p) N (p - 2) (g ∘ Tuple.sort g)))
    fun g τ => by simp only [Tuple.comp_perm_comp_sort_eq_comp_sort]

/-- coordinate sum -/
private noncomputable def tht : Module.Dual R (Fin p → R) := ∑ i, LinearMap.proj i

private lemma tht_single (i : Fin p) : tht R (Pi.single i (1 : R)) = 1 := by
  simp [tht, LinearMap.sum_apply]

private lemma inv_lab [Fact p.Prime] (e : Bool → (Fin p → E) → Fin p → ZMod p)
    (he : ∀ b ρ x, e b (act ρ x) = LinearMap.funLeft (ZMod p) (ZMod p) ρ.symm (e b x)) (N : ℕ)
    (hl : ∀ g ∈ Sf p 2, cc (ZMod p) N (p - 2) g ∈
      Finsupp.supported (ZMod p) (ZMod p) {l : List (Fin p → E) | l.length + 1 = p})
    {S : Set (List (Fin p → E))}
    (hc : cc (ZMod p) N (p - 1) (fun _ => 0) ∈ Finsupp.supported (ZMod p) (ZMod p) S)
    (hS : ∀ l ∈ S, l.length = p ∧ ((∀ b, ∀ x ∈ l, ∃ i, e b x = Pi.single i 1) ∨
      ∃ i₀, ∀ b, ∀ x ∈ l, e b x = 0 ∨ ∃ i ∈ Finset.univ.erase i₀, e b x = Pi.single i 1)) :
    evl (ZMod p) (e true) (cc (ZMod p) N (p - 1) (fun _ => 0))
      = evl (ZMod p) (e false) (cc (ZMod p) N (p - 1) (fun _ => 0)) := by
  have hp := (Fact.out : p.Prime).two_le
  have h3 := phi_bd e he N hl
  set c := cc (ZMod p) N (p - 1) (fun _ => 0)
  let et : (Fin p → E) × Bool → Fin p → ZMod p := fun y => e y.2 y.1
  have h1 := bd_pr (ZMod p) (fun x : Fin p → E => (x, false)) (fun x => (x, true)) c
  have h2 : evl (ZMod p) et (bd (ZMod p)
      (pr (ZMod p) (fun x : Fin p → E => (x, false)) (fun x => (x, true)) c)) = 0 := by
    have hw : pr (ZMod p) (fun x : Fin p → E => (x, false)) (fun x => (x, true)) c ∈
        Finsupp.supported (ZMod p) (ZMod p) {l' : List ((Fin p → E) × Bool) |
          ∃ l ∈ S, l'.length = l.length + 1 ∧
            ∀ y ∈ l', ∃ x ∈ l, y = (x, false) ∨ y = (x, true)} :=
      pr_mem _ _ _ (fun l hl l' h1 h2 => by exact ⟨l, hl, h1, h2⟩) hc
    refine lin_zero _ ((evl (ZMod p) et).comp (bd (ZMod p))) ?_ hw
    rintro l' ⟨l, hl, hlen, hy⟩
    rw [LinearMap.comp_apply, bd_single, one_smul]
    obtain ⟨hlp, h | ⟨i₀, h⟩⟩ := hS l hl
    · have h5 : ∀ y ∈ l', ∃ i, et y = Pi.single i 1 := by
        intro y hy'
        obtain ⟨x, hx, rfl | rfl⟩ := hy y hy'
        exacts [h false x hx, h true x hx]
      rw [evl_bdL _ et (tht (ZMod p)) l' ?_, evl_zero_of_labels _ et Finset.univ l'
        (fun y hy => Or.inr (by simpa using h5 y hy)) (by simp; omega), map_zero]
      intro y hy
      obtain ⟨i, hi⟩ := h5 y hy
      rw [hi, tht_single]
    · refine lin_zero _ (evl (ZMod p) et) (fun l'' hl'' => ?_) (bdL_mem _ l')
      refine evl_zero_of_labels _ et (Finset.univ.erase i₀) l'' (fun y hy'' => ?_) ?_
      · obtain ⟨x, hx, rfl | rfl⟩ := hy y (hl''.2 y hy'')
        exacts [h false x hx, h true x hx]
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have := hl''.1
        omega
  have h4 := congrArg (evl (ZMod p) et) h1
  rw [h2, map_sub, map_sub, evl_mp, evl_mp] at h4
  change 0 = evl (ZMod p) (e true) c - evl (ZMod p) (e false) c
    - phi (ZMod p) e (bd (ZMod p) c) at h4
  rw [h3, sub_zero] at h4
  exact sub_eq_zero.1 h4.symm

end Alg

/-! ### Compact carriers -/

section Carrier
variable {p : ℕ}

/-- compact carriers of the cells -/
private noncomputable def Kc : ℕ → (Fin p → ℕ) → Set (Fin p → E)
  | 0, f => {apx f}
  | d + 1, f => {apx f} ∪ ⋃ g ∈ {g | g ∈ Sf p (p - d) ∧ ∃ j, (fun i => sg j (g i)) = f},
      (fun q : ℝ × (Fin p → E) => q.2 + q.1 • (apx f - q.2)) '' (Set.Icc 0 1 ×ˢ Kc d g)

private lemma isCompact_Kc (d : ℕ) (f : Fin p → ℕ) : IsCompact (Kc d f) := by
  induction d generalizing f with
  | zero => exact isCompact_singleton
  | succ d ih =>
    refine isCompact_singleton.union (Set.Finite.isCompact_biUnion ?_ fun g _ => ?_)
    · exact (Sf p (p - d)).finite_toSet.subset fun g hg => hg.1
    · exact (isCompact_Icc.prod (ih g)).image (by fun_prop)

private lemma apx_mem_Kc (d : ℕ) (f : Fin p → ℕ) : apx f ∈ Kc d f := by
  cases d with
  | zero => exact Set.mem_singleton _
  | succ d => exact Or.inl (Set.mem_singleton _)

/-- order pattern of a configuration -/
private def PP (f : Fin p → ℕ) (x : Fin p → E) : Prop :=
  (∀ i i', f i < f i' → x i 0 < x i' 0) ∧
    ∀ i i', i < i' → f i = f i' → x i 0 = x i' 0 → x i 1 < x i' 1

private lemma apx_zero (f : Fin p → ℕ) (i : Fin p) : apx f i 0 = f i := by simp [apx]

private lemma apx_one (f : Fin p → ℕ) (i : Fin p) :
    apx f i 1 = ((Finset.univ.filter fun i' => i' < i ∧ f i' = f i).card : ℝ) := by simp [apx]

private lemma PP_apx (f : Fin p → ℕ) : PP f (apx f) := by
  refine ⟨fun i i' h => ?_, fun i i' h he _ => ?_⟩
  · rw [apx_zero, apx_zero]
    exact_mod_cast h
  · rw [apx_one, apx_one]
    have h1 : (Finset.univ.filter fun k => k < i ∧ f k = f i).card
        < (Finset.univ.filter fun k => k < i' ∧ f k = f i').card := by
      refine Finset.card_lt_card ⟨fun k hk => ?_, fun hs => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hk.1.trans h, hk.2.trans he⟩
      · have := hs (x := i) (by simp [h, he])
        simp at this
    exact_mod_cast h1

private lemma comb_lt {t a b c d : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hab : a < b) (hcd : c < d) :
    (1 - t) * a + t * c < (1 - t) * b + t * d := by
  rcases h1.lt_or_eq with h | h
  · have h2 := mul_lt_mul_of_pos_left hab (sub_pos.2 h)
    have h3 := mul_le_mul_of_nonneg_left hcd.le h0
    linarith
  · subst h
    linarith

private lemma PP_Kc (d : ℕ) (f : Fin p → ℕ) (x : Fin p → E) (hx : x ∈ Kc d f) : PP f x := by
  induction d generalizing f x with
  | zero =>
    rw [Kc, Set.mem_singleton_iff] at hx
    rw [hx]; exact PP_apx f
  | succ d ih =>
    rw [Kc] at hx
    rcases hx with hx | hx
    · rw [Set.mem_singleton_iff.1 hx]; exact PP_apx f
    · simp only [Set.mem_iUnion] at hx
      obtain ⟨g, ⟨hg, j, hj⟩, ⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ := hx
      obtain ⟨h1, h2⟩ := ih g y hy
      obtain ⟨a1, a2⟩ := PP_apx f
      change t ∈ Set.Icc (0 : ℝ) 1 at ht
      have hmono : ∀ i i', f i < f i' → g i < g i' := by
        intro i i' h
        rw [← hj] at h
        simp only [sg] at h
        split_ifs at h <;> omega
      have hval : ∀ (i : Fin p) (k : Fin 2), (y + t • (apx f - y)) i k
          = (1 - t) * y i k + t * apx f i k := by
        intro i k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        ring
      refine ⟨fun i i' h => ?_, fun i i' h he he0 => ?_⟩
      · dsimp only
        rw [hval, hval]
        exact comb_lt ht.1 ht.2 (h1 i i' (hmono i i' h)) (a1 i i' h)
      · dsimp only at he0 ⊢
        have ha0 : apx f i 0 = apx f i' 0 := by rw [apx_zero, apx_zero, he]
        rw [hval, hval, ha0] at he0
        rw [hval, hval]
        have ha1 := a2 i i' h he ha0
        rcases ht.2.lt_or_eq with h3 | h3
        · have hy0 : y i 0 = y i' 0 := by
            have h4 : (1 - t) * y i 0 = (1 - t) * y i' 0 := by linarith
            exact mul_left_cancel₀ (sub_pos.2 h3).ne' h4
          have hg0 : g i = g i' := by
            rcases lt_trichotomy (g i) (g i') with h5 | h5 | h5
            · exact absurd hy0 (h1 _ _ h5).ne
            · exact h5
            · exact absurd hy0 (h1 _ _ h5).ne'
          exact comb_lt ht.1 ht.2 (h2 i i' h hg0 hy0) ha1
        · rw [h3]; linarith

private lemma PP_inj {f : Fin p → ℕ} {x : Fin p → E} (h : PP f x) : Function.Injective x := by
  have key : ∀ i i', i < i' → x i ≠ x i' := by
    intro i i' hi he
    rcases lt_trichotomy (f i) (f i') with h5 | h5 | h5
    · exact (h.1 _ _ h5).ne (by rw [he])
    · exact (h.2 _ _ hi h5 (by rw [he])).ne (by rw [he])
    · exact (h.1 _ _ h5).ne (by rw [he])
  exact Function.Injective.of_lt_imp_ne key

private lemma hh_last (a : Fin p → E) {N : ℕ} (hN : 0 < N) (x : Fin p → E) : hh a N N x = a := by
  have : (N : ℝ) / N = 1 := div_self (by exact_mod_cast hN.ne')
  rw [hh, this, one_smul]; abel

private lemma hh_dist {a x y : Fin p → E} {B : ℝ} (ha : ‖a‖ ≤ B) (hy : ‖y‖ ≤ B) {N j j' : ℕ}
    (hN : 0 < N) (hj : j ≤ N) (hjj : |(j : ℝ) - j'| ≤ 1) :
    dist (hh a N j x) (hh a N j' y) ≤ dist x y + 2 * B / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : hh a N j x - hh a N j' y
      = (1 - (j : ℝ) / N) • (x - y) + ((j : ℝ) / N - (j' : ℝ) / N) • (a - y) := by
    simp only [hh]; module
  have hs0 : 0 ≤ (j : ℝ) / N := by positivity
  have hs1 : (j : ℝ) / N ≤ 1 := by
    rw [div_le_one hN']; exact_mod_cast hj
  rw [dist_eq_norm, h1, dist_eq_norm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · rw [norm_smul, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hN']
    have h2 : ‖a - y‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith)
    have h3 : |(j : ℝ) - j'| * ‖a - y‖ ≤ 1 * (2 * B) :=
      mul_le_mul hjj h2 (norm_nonneg _) zero_le_one
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hN'.le

private lemma supp (R : Type*) [CommRing R] {B : ℝ}
    (hB : ∀ d < p, ∀ f ∈ Sf p (p - d), ∀ x ∈ Kc d f, ‖x‖ ≤ B) {N : ℕ} (hN : 0 < N) (d : ℕ)
    (hd : d < p) (f : Fin p → ℕ) (hf : f ∈ Sf p (p - d)) :
    cc R N d f ∈ Finsupp.supported R R {l : List (Fin p → E) | l.length = d + 1 ∧
      (∀ x ∈ l, x ∈ Kc d f) ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ d * (2 * B / N)} := by
  induction d generalizing f with
  | zero =>
    refine Finsupp.single_mem_supported R _ ⟨rfl, ?_, ?_⟩
    · simp [Kc]
    · simp
  | succ d ih =>
    have hBa : ‖apx f‖ ≤ B := hB _ hd f hf _ (apx_mem_Kc _ _)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hBa
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [cc]
    refine fill_mem R (S := {l : List (Fin p → E) | l.length = d + 1 ∧
      (∃ g, (g ∈ Sf p (p - d) ∧ ∃ j, (fun i => sg j (g i)) = f) ∧ ∀ x ∈ l, x ∈ Kc d g) ∧
      ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ d * (2 * B / N)}) _ _ _ ?_ ?_ ?_
    · rintro l ⟨h1, _, _⟩
      have hall : ∀ x ∈ apx f :: l.map (hh (apx f) N N), x = apx f := by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
          exact hh_last _ hN _
      refine ⟨by simp [h1], fun x hx => ?_, fun x hx y hy => ?_⟩
      · rw [hall x hx]; exact apx_mem_Kc _ _
      · rw [hall x hx, hall y hy, dist_self]; positivity
    · rintro j hj l ⟨h1, ⟨g, hg, hK⟩, h3⟩ l' h4 h5
      have h6 : ∀ y ∈ l', ∃ x ∈ l, ∃ k : ℕ, k ≤ N ∧ (k = j ∨ k = j + 1) ∧
          y = hh (apx f) N k x := by
        intro y hy
        obtain ⟨x, hx, h | h⟩ := h5 y hy
        · exact ⟨x, hx, j, hj.le, Or.inl rfl, h⟩
        · exact ⟨x, hx, j + 1, hj, Or.inr rfl, h⟩
      refine ⟨h4.trans (by rw [h1]), fun y hy => ?_, fun y hy z hz => ?_⟩
      · obtain ⟨x, hx, k, hk, _, rfl⟩ := h6 y hy
        refine Or.inr (Set.mem_iUnion₂.2 ⟨g, hg, ((k : ℝ) / N, x), ⟨⟨?_, ?_⟩, hK x hx⟩, rfl⟩)
        · change 0 ≤ (k : ℝ) / N
          positivity
        · change (k : ℝ) / N ≤ 1
          rw [div_le_one hN']; exact_mod_cast hk
      · obtain ⟨x, hx, k, hk, hkj, rfl⟩ := h6 y hy
        obtain ⟨x', hx', k', hk', hkj', rfl⟩ := h6 z hz
        have h7 : |(k : ℝ) - k'| ≤ 1 := by
          rcases hkj with rfl | rfl <;> rcases hkj' with rfl | rfl <;> simp
        have h8 := hh_dist (x := x) hBa (hB d (by omega) g hg.1 x' (hK x' hx')) hN hk h7
        have h9 := h3 x hx x' hx'
        push_cast
        linarith
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun g hg => ?_)
      rw [Finset.mem_filter] at hg
      have h1 : p - d - 1 + 1 = p - d := by omega
      rw [h1] at hg
      refine Finsupp.supported_mono ?_ (ih (by omega) g hg.1)
      rintro l ⟨h2, h3, h4⟩
      exact ⟨h2, ⟨g, ⟨hg.1, j, hg.2⟩, h3⟩, h4⟩

private lemma exists_bd : ∃ B, ∀ d < p, ∀ f ∈ Sf p (p - d), ∀ x ∈ Kc d f, ‖x‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((Finset.range p).isCompact_biUnion fun d _ =>
    (Sf p (p - d)).isCompact_biUnion fun f _ => isCompact_Kc d f).isBounded.exists_norm_le
  exact ⟨B, fun d hd f hf x hx => hB x (Set.mem_iUnion₂.2 ⟨d, Finset.mem_range.2 hd,
    Set.mem_iUnion₂.2 ⟨f, hf, hx⟩⟩)⟩

end Carrier

/-! ### Nonvanishing of the degree -/

section Total
open ExteriorAlgebra
variable {p : ℕ}

/-- lexicographic order -/
private def lx (u v : E) : Prop := u 0 < v 0 ∨ (u 0 = v 0 ∧ u 1 < v 1)

private lemma lx_iff (u v : E) : lx u v ↔ toLex (u 0, u 1) < toLex (v 0, v 1) := by
  rw [Prod.Lex.toLex_lt_toLex]; rfl

open scoped Classical in
/-- Label: indicator of the unique admissible site maximal in `lx` (zero if none). -/
private noncomputable def lab (R : Type*) [CommRing R] (A : Fin p → Prop)
    (x : Fin p → E) : Fin p → R :=
  fun i => if A i ∧ ∀ k, A k → k ≠ i → lx (x k) (x i) then 1 else 0

private lemma lab_perm (R : Type*) [CommRing R] (A : Fin p → Prop) (ρ : Equiv.Perm (Fin p))
    (x : Fin p → E) :
    lab R (fun i => A (ρ.symm i)) (act ρ x) = LinearMap.funLeft R R ρ.symm (lab R A x) := by
  classical
  funext i
  rw [LinearMap.funLeft_apply]
  simp only [lab, act]
  refine if_congr (and_congr_right fun _ => ?_) rfl rfl
  constructor
  · intro h k hk hki
    have := h (ρ k) (by simpa using hk) (fun h' => hki (by rw [← h']; simp))
    simpa using this
  · intro h k hk hki
    exact h _ hk fun h' => hki (ρ.symm.injective h')

private lemma lab_zero (R : Type*) [CommRing R] {A : Fin p → Prop} (h : ∀ i, ¬ A i)
    (x : Fin p → E) :
    lab R A x = 0 := by
  classical
  funext i
  simp [lab, h i]

private lemma lab_single (R : Type*) [CommRing R] {A : Fin p → Prop} {x : Fin p → E}
    (hx : Function.Injective x) (hA : ∃ i, A i) :
    ∃ i, A i ∧ (∀ k, A k → k ≠ i → lx (x k) (x i)) ∧ lab R A x = Pi.single i 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hA
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter A)
    (fun i => toLex (x i 0, x i 1)) ⟨i₀, by simp [hi₀]⟩
  have hAi : A i := (Finset.mem_filter.1 hi).2
  have hm : ∀ k, A k → k ≠ i → lx (x k) (x i) := by
    intro k hk hki
    rw [lx_iff]
    refine lt_of_le_of_ne (hmax k (by simp [hk])) fun h => hki (hx ?_)
    have h' := toLex.injective h
    rw [Prod.mk.injEq] at h'
    ext j
    fin_cases j
    · exact h'.1
    · exact h'.2
  refine ⟨i, hAi, hm, ?_⟩
  funext k
  simp only [lab, Pi.single_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · by_contra hne
    have h1 := (lx_iff _ _).1 (hm k h.1 hne)
    have h2 := (lx_iff _ _).1 (h.2 i hAi (Ne.symm hne))
    exact lt_asymm h1 h2
  · rw [h]; exact ⟨hAi, hm⟩

/-- the flag of standard cells -/
private def fm (m : ℕ) : Fin p → ℕ := fun i => min i.val (m - 1)

private lemma fm_mem {m : ℕ} (h1 : 0 < m) (h2 : m ≤ p) : (fm m : Fin p → ℕ) ∈ Sf p m := by
  rw [mem_Sf]
  refine ⟨fun i => ?_, fun j hj => ⟨⟨j, by omega⟩, ?_⟩⟩
  · simp only [fm]; omega
  · simp only [fm]; omega

private lemma comb_unique {m j : ℕ} (hmp : m < p) (hj : j < m) {g : Fin p → ℕ}
    (hg : g ∈ Sf p (m + 1)) (h : (fun i => sg j (g i)) = fm m)
    (hcard : p - m ≤ (Finset.univ.filter fun i : Fin p => g i = m ∧ i.val ≠ m - 1).card) :
    j = m - 1 ∧ g = fm (m + 1) := by
  have hh : ∀ i, sg j (g i) = min i.val (m - 1) := fun i => congrFun h i
  have hsub : (Finset.univ.filter fun i : Fin p => g i = m ∧ i.val ≠ m - 1)
      ⊆ Finset.Ici (⟨m, hmp⟩ : Fin p) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have := hh i
    rw [Finset.mem_Ici, Fin.le_def]
    simp only [sg, hi.1] at this
    split_ifs at this <;> dsimp only <;> omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Fin.card_Ici]; exact hcard)
  have hbig : ∀ i : Fin p, m ≤ i.val → g i = m := by
    intro i hi
    have : i ∈ Finset.Ici (⟨m, hmp⟩ : Fin p) := by rw [Finset.mem_Ici, Fin.le_def]; exact hi
    rw [← heq, Finset.mem_filter] at this
    exact this.2.1
  rw [mem_Sf] at hg
  obtain ⟨i1, hi1⟩ := hg.2 j (by omega)
  obtain ⟨i2, hi2⟩ := hg.2 (j + 1) (by omega)
  have e1 := hh i1
  have e2 := hh i2
  simp only [sg, hi1, hi2] at e1 e2
  have hjm : j = m - 1 := by
    by_contra hne
    have h3 : i1.val = i2.val := by split_ifs at e1 e2 <;> omega
    rw [Fin.ext h3] at hi1
    omega
  refine ⟨hjm, funext fun i => ?_⟩
  have hi1' : i1.val = m - 1 := by
    by_contra hne
    have := hbig i1 (by split_ifs at e1 <;> omega)
    omega
  have e3 := hh i
  have e4 := hg.1 i
  simp only [fm]
  by_cases hi : m ≤ i.val
  · rw [hbig i hi]; omega
  · by_cases his : i.val = m - 1
    · rw [Fin.ext (his.trans hi1'.symm), hi1]; omega
    · simp only [sg] at e3
      split_ifs at e3 <;> omega

/-- kill one coordinate -/
private noncomputable def kil (R : Type*) [CommRing R] (s : Fin p) :
    (Fin p → R) →ₗ[R] (Fin p → R) :=
  LinearMap.pi fun i => if i = s then 0 else LinearMap.proj i

private lemma kil_single (R : Type*) [CommRing R] (s : Fin p) :
    kil R s (Pi.single s 1) = 0 := by
  funext i
  by_cases h : i = s <;> simp [kil, h]

private lemma kil_single_ne (R : Type*) [CommRing R] {s i : Fin p} (hi : i ≠ s) :
    kil R s (Pi.single i 1) = Pi.single i 1 := by
  funext k
  by_cases h : k = s
  · subst h; simp [kil, hi.symm]
  · simp [kil, h]

private lemma tot (R : Type*) [CommRing R] [Nontrivial R] (e : (Fin p → E) → Fin p → R) {N : ℕ}
    (hsupp : ∀ d < p, ∀ f ∈ Sf p (p - d), cc R N d f ∈ Finsupp.supported R R
      {l : List (Fin p → E) | l.length = d + 1 ∧ ∀ x ∈ l, x ∈ Kc d f})
    (he : ∀ d < p, ∀ f ∈ Sf p (p - d), ∀ x ∈ Kc d f, ∃ i, f i = p - d - 1 ∧ e x = Pi.single i 1)
    (d : ℕ) (hd : d < p) : evl R e (cc R N d (fm (p - d))) ≠ 0 := by
  induction d with
  | zero =>
    have hdt : dt R (fm (p - 0) : Fin p → ℕ) = 1 := by
      have : (Matrix.of fun i j : Fin p =>
          if (fm (p - 0) : Fin p → ℕ) i = j.val then (1 : R) else 0)
          = 1 := by
        ext i j
        rw [Matrix.of_apply, Matrix.one_apply]
        refine if_congr ?_ rfl rfl
        rw [Fin.ext_iff]
        simp only [fm]
        omega
      rw [dt, this, Matrix.det_one]
    obtain ⟨i, _, hi⟩ := he 0 hd (fm (p - 0)) (fm_mem (by omega) (by omega)) _ (apx_mem_Kc _ _)
    rw [cc, hdt, evl_single, one_smul, List.map_singleton, List.prod_singleton, hi]
    intro h0
    rw [ExteriorAlgebra.ι_eq_zero_iff] at h0
    have := congrFun h0 i
    simp at this
  | succ d ih =>
    intro h0
    have hd' : d < p := by omega
    obtain ⟨m, hm⟩ : ∃ m, m = p - (d + 1) := ⟨_, rfl⟩
    have hm1 : p - d = m + 1 := by omega
    have hm2 : p - d - 1 = m := by omega
    let s : Fin p := ⟨m - 1, by omega⟩
    have hfm : (fm m : Fin p → ℕ) ∈ Sf p (p - (d + 1)) := hm ▸ fm_mem (by omega) (by omega)
    rw [← hm] at h0
    have h1 := evl_bd_mem R e (tht R) (S := {l : List (Fin p → E) | l.length = d + 1 + 1 ∧
      ∀ x ∈ l, x ∈ Kc (d + 1) (fm m)}) (fun l hl x hx => by
        obtain ⟨i, _, hi⟩ := he (d + 1) hd _ hfm x (hl.2 x hx)
        rw [hi, tht_single]) (hsupp (d + 1) hd _ hfm)
    rw [h0, map_zero, bd_cc R N d hd, hm2] at h1
    have h2 := congrArg (ExteriorAlgebra.map (kil R s)) h1
    rw [map_zero, map_evl] at h2
    simp only [Zs, map_sum, map_smul] at h2
    have key : ∀ j ∈ Finset.range m, ∀ g ∈ (Sf p (m + 1)).filter
        (fun g => (fun i => sg j (g i)) = fm m), ¬ (j = m - 1 ∧ g = fm (m + 1)) →
        evl R (kil R s ∘ e) (cc R N d g) = 0 := by
      intro j hj g hg hne
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter] at hg
      have hg' : g ∈ Sf p (p - d) := by rw [hm1]; exact hg.1
      refine lin_zero R _ (fun l hl => ?_) (hsupp d hd' g hg')
      refine evl_zero_of_labels R _
        (Finset.univ.filter fun i : Fin p => g i = m ∧ i.val ≠ m - 1) l (fun x hx => ?_) ?_
      · obtain ⟨i, hi1, hi2⟩ := he d hd' g hg' x (hl.2 x hx)
        rw [Function.comp_apply, hi2]
        by_cases his : i = s
        · left; rw [his, kil_single]
        · right
          refine ⟨i, ?_, kil_single_ne R his⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hi1.trans hm2, fun h => his (Fin.ext h)⟩
      · rw [hl.1]
        by_contra hc
        exact hne (comb_unique (by omega) hj hg.1 hg.2 (by omega))
    have hmem : (fm (m + 1) : Fin p → ℕ) ∈ (Sf p (m + 1)).filter
        (fun g => (fun i => sg (m - 1) (g i)) = fm m) := by
      rw [Finset.mem_filter]
      refine ⟨fm_mem (by omega) (by omega), funext fun i => ?_⟩
      change sg (m - 1) (min i.val (m + 1 - 1)) = min i.val (m - 1)
      unfold sg
      by_cases hc : min i.val (m + 1 - 1) ≤ m - 1
      · rw [ite_eq_left hc]; omega
      · rw [ite_eq_right hc]; omega
    rw [Finset.sum_eq_single_of_mem (m - 1) (Finset.mem_range.2 (by omega)) (fun j hj hne => by
      rw [Finset.sum_eq_zero fun g hg => key j hj g hg fun h => hne h.1, smul_zero]),
      Finset.sum_eq_single_of_mem (fm (m + 1)) hmem (fun g hg hne =>
        key _ (Finset.mem_range.2 (by omega)) g hg fun h => hne h.2)] at h2
    have h3 := (isUnit_one.neg.pow (m - 1)).smul_eq_zero.1 h2
    have hf' : (fm (m + 1) : Fin p → ℕ) ∈ Sf p (p - d) := by
      rw [hm1]; exact fm_mem (by omega) (by omega)
    refine ih hd' ?_
    rw [hm1, ← h3]
    refine evl_congr R (fun l hl x hx => ?_) (hsupp d hd' _ hf')
    obtain ⟨i, hi1, hi2⟩ := he d hd' _ hf' x (hl.2 x hx)
    rw [Function.comp_apply, hi2, kil_single_ne]
    intro h
    rw [h] at hi1
    simp only [fm, s] at hi1
    omega

end Total

/-! ### The separation theorem -/

section TopMain
open Filter Topology

private lemma local_const {p : ℕ} {M : Type*} [TopologicalSpace M]
    (D : Fin p → Set (M × (Fin p → E)))
    {q : M} {C : Set (Fin p → E)} (hC : IsCompact C)
    (h : ∀ a ∈ C, ∃ i, (q, a) ∉ frontier (D i)) :
    ∃ U ∈ 𝓝 q, ∃ δ > 0, ∀ a ∈ C, ∃ i, (∀ q' ∈ U, ∀ x ∈ Metric.ball a δ, (q', x) ∈ D i) ∨
      (∀ q' ∈ U, ∀ x ∈ Metric.ball a δ, (q', x) ∉ D i) := by
  let P : Set M → ℝ → (Fin p → E) → Prop := fun U δ a => ∃ i,
    (∀ q' ∈ U, ∀ x ∈ Metric.ball a δ, (q', x) ∈ D i) ∨
      ∀ q' ∈ U, ∀ x ∈ Metric.ball a δ, (q', x) ∉ D i
  have mono : ∀ {U U' : Set M} {δ δ' : ℝ} {a}, U' ⊆ U → δ' ≤ δ → P U δ a → P U' δ' a :=
    fun hU hδ ⟨i, h⟩ => ⟨i, h.imp
      (fun h q' hq x hx => h q' (hU hq) x (Metric.ball_subset_ball hδ hx))
      fun h q' hq x hx => h q' (hU hq) x (Metric.ball_subset_ball hδ hx)⟩
  refine hC.induction_on (p := fun C => ∃ U ∈ 𝓝 q, ∃ δ > 0, ∀ a ∈ C, P U δ a) ?_ ?_ ?_ ?_
  · exact ⟨Set.univ, univ_mem, 1, one_pos, by simp⟩
  · rintro s t hst ⟨U, hU, δ, hδ, h1⟩
    exact ⟨U, hU, δ, hδ, fun a ha => h1 a (hst ha)⟩
  · rintro s t ⟨U, hU, δ, hδ, h1⟩ ⟨U', hU', δ', hδ', h2⟩
    exact ⟨U ∩ U', inter_mem hU hU', min δ δ', lt_min hδ hδ', fun a ha => ha.elim
      (fun ha => mono Set.inter_subset_left (min_le_left _ _) (h1 a ha))
      fun ha => mono Set.inter_subset_right (min_le_right _ _) (h2 a ha)⟩
  · intro a ha
    obtain ⟨i, hi⟩ := h a ha
    obtain ⟨S, hS, hSD⟩ : ∃ S ∈ 𝓝 (q, a), S ⊆ D i ∨ S ⊆ (D i)ᶜ := by
      by_cases h1 : D i ∈ 𝓝 (q, a)
      · exact ⟨_, h1, Or.inl subset_rfl⟩
      · refine ⟨_, ?_, Or.inr subset_rfl⟩
        rw [← mem_interior_iff_mem_nhds, interior_compl]
        exact fun h2 => hi ⟨h2, fun h3 => h1 (mem_interior_iff_mem_nhds.1 h3)⟩
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hS
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hV
    have h2 : ∀ a' ∈ Metric.ball a (δ / 2), ∀ q' ∈ U, ∀ x ∈ Metric.ball a' (δ / 2), (q', x) ∈ S :=
      fun a' ha' q' hq' x hx => hUV ⟨hq', hb (by
        rw [Metric.mem_ball] at *; linarith [dist_triangle x a' a])⟩
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a (half_pos hδ)), U, hU, _,
      half_pos hδ, fun a' ha' => ⟨i, hSD.imp (fun h q' hq x hx => h (h2 a' ha' q' hq x hx))
        fun h q' hq x hx => h (h2 a' ha' q' hq x hx)⟩⟩

private theorem top_main (p : ℕ) [Fact p.Prime] {M : Type*} [TopologicalSpace M]
    (D : Fin p → Set (M × (Fin p → E)))
    (hD : ∀ (ρ : Equiv.Perm (Fin p)) i q a, (q, fun j => a (ρ.symm j)) ∈ D (ρ i) ↔ (q, a) ∈ D i) :
    ∃ C : Set M, (∀ q, (∀ i a, Function.Injective a → (q, a) ∈ D i) → q ∈ C) ∧
      (∀ q, (∀ i a, Function.Injective a → (q, a) ∉ D i) → q ∉ C) ∧
      ∀ q ∈ frontier C, ∃ a, Function.Injective a ∧ ∀ i, (q, a) ∈ frontier (D i) := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨B, hB⟩ := exists_bd (p := p)
  let L : M → (Fin p → E) → Fin p → ZMod p := fun q x => lab (ZMod p) (fun i => (q, x) ∈ D i) x
  have hL : ∀ q ρ x, L q (act ρ x)
      = LinearMap.funLeft (ZMod p) (ZMod p) ρ.symm (L q x) := by
    intro q ρ x
    rw [← lab_perm]
    refine congrArg (lab (ZMod p) · _) (funext fun i => propext ?_)
    have := hD ρ (ρ.symm i) q x
    rwa [Equiv.apply_symm_apply] at this
  let c : ℕ → List (Fin p → E) →₀ ZMod p := fun N => cc (ZMod p) N (p - 1) (fun _ => 0)
  let W : ℕ → M → ExteriorAlgebra (ZMod p) (Fin p → ZMod p) := fun N q => evl (ZMod p) (L q) (c N)
  have h1p : p - (p - 1) = 1 := by omega
  have hf0 : (fun _ => 0 : Fin p → ℕ) ∈ Sf p (p - (p - 1)) := by
    rw [h1p, mem_Sf]
    exact ⟨fun _ => one_pos, fun j hj => ⟨⟨0, by omega⟩, by omega⟩⟩
  have hsupp : ∀ N, 0 < N → ∀ d < p, ∀ f ∈ Sf p (p - d), cc (ZMod p) N d f ∈
      Finsupp.supported (ZMod p) (ZMod p)
        {l : List (Fin p → E) | l.length = d + 1 ∧ ∀ x ∈ l, x ∈ Kc d f} :=
    fun N hN d hd f hf => Finsupp.supported_mono (fun l hl => by exact ⟨hl.1, hl.2.1⟩)
      (supp (ZMod p) hB hN d hd f hf)
  refine ⟨{q | ∀ᶠ N in atTop, W N q ≠ 0}, fun q hq => ?_, fun q hq hqC => ?_, fun q hq => ?_⟩
  · refine (eventually_gt_atTop 0).mono fun N hN => ?_
    have h2 := tot (ZMod p) (L q) (hsupp N hN) (fun d hd f hf x hx => ?_) (p - 1) (by omega)
    · have h3 : (fm (p - (p - 1)) : Fin p → ℕ) = fun _ => 0 := by
        rw [h1p]; funext i; simp [fm]
      rw [h3] at h2
      exact h2
    · have hP := PP_Kc d f x hx
      obtain ⟨i, _, hm, hi⟩ := lab_single (ZMod p) (A := fun i => (q, x) ∈ D i) (PP_inj hP)
        ⟨⟨0, by omega⟩, hq _ x (PP_inj hP)⟩
      refine ⟨i, ?_, hi⟩
      rw [mem_Sf] at hf
      obtain ⟨k, hk⟩ := hf.2 (p - d - 1) (by omega)
      by_contra hne
      have h4 : f i < f k := by have := hf.1 i; omega
      have h5 := hP.1 i k h4
      rcases hm k (hq k x (PP_inj hP)) (fun h => by rw [h] at h4; exact lt_irrefl _ h4) with h | h
      · exact lt_asymm h h5
      · exact h5.ne' h.1
  · obtain ⟨N, hN1, hN2⟩ := (Filter.Eventually.and hqC (eventually_gt_atTop 0)).exists
    refine hN1 (lin_zero (ZMod p) (evl (ZMod p) (L q)) (fun l hl => ?_)
      (hsupp N hN2 (p - 1) (by omega) _ hf0))
    refine evl_zero_of_labels (ZMod p) (L q) ∅ l (fun x hx => Or.inl ?_) (by simp [hl.1])
    exact lab_zero (ZMod p) (fun i => hq i x (PP_inj (PP_Kc _ _ x (hl.2 x hx)))) x
  · by_contra hcon
    push Not at hcon
    obtain ⟨U, hU, δ, hδ, hloc⟩ := local_const D (q := q) (isCompact_Kc (p - 1) (fun _ => 0))
      fun a ha => hcon a (PP_inj (PP_Kc _ _ a ha))
    have hmesh : ∀ᶠ N : ℕ in atTop, ((p - 1 : ℕ) : ℝ) * (2 * B / N) < δ := by
      have h2 : Tendsto (fun N : ℕ => ((p - 1 : ℕ) : ℝ) * (2 * B / N)) atTop (𝓝 0) := by
        simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * B)).const_mul ((p - 1 : ℕ) : ℝ)
      exact h2.eventually (gt_mem_nhds hδ)
    have hW : ∀ᶠ N in atTop, ∀ q' ∈ U, W N q' = W N q := by
      refine (hmesh.and (eventually_gt_atTop 0)).mono fun N ⟨hN1, hN2⟩ q' hq' => ?_
      let s : Bool → M := fun b => if b then q' else q
      have hs : ∀ b, s b ∈ U := by rintro (_ | _); exacts [mem_of_mem_nhds hU, hq']
      refine inv_lab (fun b => L (s b)) (fun b => hL (s b)) N (fun g hg => ?_)
        (supp (ZMod p) hB hN2 (p - 1) (by omega) _ hf0) (fun l hl => ⟨by have := hl.1; omega, ?_⟩)
      · have h2 : p - (p - 2) = 2 := by omega
        refine Finsupp.supported_mono (fun l hl => ?_)
          (hsupp N hN2 (p - 2) (by omega) g (by rw [h2]; exact hg))
        have := hl.1
        change l.length + 1 = p
        omega
      · obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ l := List.exists_mem_of_length_pos (by rw [hl.1]; omega)
        obtain ⟨i, hi⟩ := hloc x₀ (hl.2.1 x₀ hx₀)
        have hball : ∀ x ∈ l, x ∈ Metric.ball x₀ δ := fun x hx =>
          (hl.2.2 x hx x₀ hx₀).trans_lt hN1
        have hinj : ∀ x ∈ l, Function.Injective x := fun x hx => PP_inj (PP_Kc _ _ x (hl.2.1 x hx))
        rcases hi with hi | hi
        · refine Or.inl fun b x hx => ?_
          obtain ⟨k, _, _, hk⟩ := lab_single (ZMod p) (A := fun i => (s b, x) ∈ D i) (hinj x hx)
            ⟨i, hi _ (hs b) x (hball x hx)⟩
          exact ⟨k, hk⟩
        · refine Or.inr ⟨i, fun b x hx => ?_⟩
          by_cases hA : ∃ k, (s b, x) ∈ D k
          · obtain ⟨k, hk1, _, hk⟩ := lab_single (ZMod p) (A := fun i => (s b, x) ∈ D i)
              (hinj x hx) hA
            refine Or.inr ⟨k, Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩, hk⟩
            exact hi _ (hs b) x (hball x hx) (h ▸ hk1)
          · exact Or.inl (lab_zero (ZMod p) (not_exists.1 hA) x)
    have hiff : ∀ q' ∈ U, ((∀ᶠ N in atTop, W N q' ≠ 0) ↔ ∀ᶠ N in atTop, W N q ≠ 0) := by
      intro q' hq'
      refine eventually_congr (hW.mono fun N hN => ?_)
      rw [hN q' hq']
    by_cases hqC : ∀ᶠ N in atTop, W N q ≠ 0
    · refine hq.2 (mem_interior_iff_mem_nhds.2 (mem_of_superset hU fun q' hq' => ?_))
      exact (hiff q' hq').2 hqC
    · obtain ⟨q', hq'1, hq'2⟩ := mem_closure_iff_nhds.1 hq.1 U hU
      exact hqC ((hiff q' hq'1).1 hq'2)

end TopMain

/-! ### Compact convex sets, perimeters and power diagrams -/

section Geometry
open MeasureTheory Set Topology

/-- Compact convex subsets of the plane. -/
private structure CC where
  s : Set E
  cv : Convex ℝ s
  cp : IsCompact s

/-- The topology generated by `z ∈ interior K` and by `K ⊆ V` with `V` open. -/
private instance instTopCC : TopologicalSpace CC :=
  TopologicalSpace.generateFrom
    ({U | ∃ z : E, U = {K : CC | z ∈ interior K.s}} ∪
      {U | ∃ V : Set E, IsOpen V ∧ U = {K : CC | K.s ⊆ V}})

private lemma isOpen_mem_int (z : E) : IsOpen {K : CC | z ∈ interior K.s} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨z, rfl⟩)

private lemma isOpen_subset {V : Set E} (hV : IsOpen V) : IsOpen {K : CC | K.s ⊆ V} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨V, hV, rfl⟩)

private lemma continuousAt_CC {Y : Type*} [TopologicalSpace Y] {f : Y → CC} {y : Y}
    (h1 : ∀ z ∈ interior (f y).s, ∀ᶠ x in 𝓝 y, z ∈ interior (f x).s)
    (h2 : ∀ V, IsOpen V → (f y).s ⊆ V → ∀ᶠ x in 𝓝 y, (f x).s ⊆ V) : ContinuousAt f y := by
  rw [ContinuousAt, TopologicalSpace.nhds_generateFrom]
  refine Filter.tendsto_iInf.2 fun U => Filter.tendsto_iInf.2 fun hU => ?_
  rw [Filter.tendsto_principal]
  obtain ⟨hy, ⟨z, rfl⟩ | ⟨V, hV, rfl⟩⟩ := hU
  · exact h1 z hy
  · exact h2 V hV hy

/-- compact subsets of the interior stay inside -/
private lemma eventually_compact_subset {K : CC} {C : Set E} (hC : IsCompact C)
    (h : C ⊆ interior K.s) : ∀ᶠ L in 𝓝 K, C ⊆ interior L.s := by
  refine hC.induction_on (p := fun C => ∀ᶠ L in 𝓝 K, C ⊆ interior L.s) (by simp) ?_ ?_ ?_
  · intro s t hst ht
    exact ht.mono fun L hL => hst.trans hL
  · intro s t hs ht
    exact (hs.and ht).mono fun L hL => union_subset hL.1 hL.2
  · intro x hx
    have hx' : interior K.s ∈ 𝓝 x := isOpen_interior.mem_nhds (h hx)
    obtain ⟨T, hT1, hT2⟩ := exists_mem_interior_convexHull_affineBasis hx'
    refine ⟨interior (convexHull ℝ (range T)),
      mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hT1), ?_⟩
    have h3 : ∀ᶠ L in 𝓝 K, ∀ i, T i ∈ interior L.s := by
      rw [Filter.eventually_all]
      intro i
      exact (isOpen_mem_int (T i)).mem_nhds (hT2 (subset_convexHull ℝ _ (mem_range_self i)))
    refine h3.mono fun L hL => ?_
    refine interior_subset.trans ?_
    exact convexHull_min (range_subset_iff.2 hL) L.cv.interior

private noncomputable def ar (K : CC) : ℝ := (volume K.s).toReal

private lemma vol_lt_top (K : CC) : volume K.s < ⊤ := K.cp.measure_lt_top

private lemma vol_int (K : CC) : volume (interior K.s) = volume K.s :=
  measure_congr (interior_ae_eq_of_null_frontier (K.cv.addHaar_frontier volume))

private lemma continuous_ar : Continuous ar := by
  rw [continuous_iff_continuousAt]
  intro K
  have hfin : volume K.s ≠ ⊤ := (vol_lt_top K).ne
  have hv : ContinuousAt (fun K : CC => volume K.s) K := by
    refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    · have hr' : r < volume (interior K.s) := by rwa [vol_int]
      obtain ⟨C, hC1, hC2, hC3⟩ := isOpen_interior.exists_lt_isCompact hr'
      refine (eventually_compact_subset hC2 hC1).mono fun L hL => ?_
      exact hC3.trans_le (measure_mono (hL.trans interior_subset))
    · obtain ⟨V, hV1, hV2, hV3⟩ := K.s.exists_isOpen_lt_of_lt r hr
      have h1 : ∀ᶠ L : CC in 𝓝 K, L.s ⊆ V := (isOpen_subset hV2).mem_nhds hV1
      exact h1.mono fun L hL => (measure_mono hL).trans_lt hV3
  exact (ENNReal.tendsto_toReal hfin).comp hv

private lemma int_nonempty_iff (K : CC) : (interior K.s).Nonempty ↔ 0 < ar K := by
  rw [ar, ENNReal.toReal_pos_iff, and_iff_left (vol_lt_top K), ← vol_int,
    isOpen_interior.measure_pos_iff volume]

section Perim
open scoped RealInnerProductSpace NNReal ENNReal Pointwise
open MathlibExt.Analysis.InnerProductSpace.ConvexProjection

/-- monotonicity of perimeter -/
private lemma per_mono {K L : Set E} (hK : Convex ℝ K) (hKc : IsClosed K)
    (hL : IsCompact L) (h : K ⊆ L) :
    μH[1] (frontier K) ≤ μH[1] (frontier L) := by
  rcases K.eq_empty_or_nonempty with rfl | hKn
  · simp
  have hcomp : IsComplete K := hKc.isComplete
  have hlip := lipschitzWith_convexProjection hKn hcomp hK
  have hout : convexProjection K '' Kᶜ ⊆ convexProjection K '' frontier L := by
    rintro _ ⟨x, hx, rfl⟩
    have hzK := convexProjection_mem hKn hcomp hK x
    have hv := convexProjection_variational hKn hcomp hK x
    set z := convexProjection K x
    have hu : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hx (h ▸ hzK))
    -- the ray from `z` through `x` starts in `L` and leaves it
    let g : ℝ → E := fun t => z + |t| • (x - z)
    have hg : Continuous g := by fun_prop
    obtain ⟨M, hM⟩ := hL.isBounded.exists_norm_le
    obtain ⟨t, ht⟩ : (frontier (g ⁻¹' L)).Nonempty := by
      refine nonempty_frontier_iff.2 ⟨⟨0, by simpa [g] using h hzK⟩, fun hall => ?_⟩
      have h1 := hM _ (hall ▸ mem_univ ((M + ‖z‖ + 1) / ‖x - z‖) : _ ∈ g ⁻¹' L)
      have h2 := norm_sub_le (g ((M + ‖z‖ + 1) / ‖x - z‖)) z
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_abs] at h2
      have h3 := mul_le_mul_of_nonneg_right (le_abs_self ((M + ‖z‖ + 1) / ‖x - z‖)) hu.le
      rw [div_mul_cancel₀ _ hu.ne'] at h3
      linarith
    refine ⟨g t, hg.frontier_preimage_subset L ht, convexProjection_eq_of_isNearestPoint hKn hcomp
      hK hzK ((norm_eq_iInf_iff_real_inner_le_zero hK hzK).2 fun w hw => ?_)⟩
    rw [add_sub_cancel_left, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg t) (hv w hw)
  have hcl : IsClosed (convexProjection K '' frontier L) := ((hL.of_isClosed_subset
    isClosed_frontier hL.isClosed.frontier_subset).image hlip.continuous).isClosed
  have hsub : frontier K ⊆ convexProjection K '' frontier L := fun z hz => by
    rw [← convexProjection_eq_self_of_mem hKn hcomp hK (hKc.frontier_subset hz)]
    rw [frontier_eq_closure_inter_closure] at hz
    exact closure_minimal hout hcl
      (image_closure_subset_closure_image hlip.continuous (mem_image_of_mem _ hz.2))
  calc μH[1] (frontier K) ≤ μH[1] (convexProjection K '' (frontier L)) := measure_mono hsub
    _ ≤ (1 : ℝ≥0) ^ (1 : ℝ) * μH[1] (frontier L) :=
      hlip.lipschitzOnWith.hausdorffMeasure_image_le zero_le_one
    _ = μH[1] (frontier L) := by simp

private lemma per_lt_top {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) :
    μH[1] (frontier K) < ⊤ := by
  obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall 0
  refine (per_mono hK hKc.isClosed (isCompact_closedBall 0 M) hM).trans_lt ?_
  refine (measure_mono Metric.frontier_closedBall_subset_sphere).trans_lt ?_
  rw [hausdorffMeasure_sphere_of_finrank_eq_two (V := E) (by simp)]
  exact ENNReal.ofReal_lt_top

end Perim

open scoped RealInnerProductSpace
section Power
variable {ι : Type*}

private lemma CC.ext' {K L : CC} (h : K.s = L.s) : K = L := by
  cases K; cases L; cases h; rfl

private noncomputable def cell (K : CC) (a : ι → E) (b : ι → ℝ) (i : ι) : CC where
  s := K.s ∩ {z | ∀ j, ⟪a j, z⟫ + b j ≤ ⟪a i, z⟫ + b i}
  cv := by
    refine K.cv.inter ?_
    intro x hx y hy s t hs ht hst j
    simp only [inner_add_right, real_inner_smul_right]
    linear_combination s * hx j + t * hy j + (b i - b j) * hst
  cp := by
    refine K.cp.inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)

private lemma mem_cell {K : CC} {a : ι → E} {b : ι → ℝ} {i : ι} {z : E} :
    z ∈ (cell K a b i).s ↔ z ∈ K.s ∧ ∀ j, ⟪a j, z⟫ + b j ≤ ⟪a i, z⟫ + b i := Iff.rfl

private lemma mem_int_cell_of [Finite ι] {K : CC} {a : ι → E} {b : ι → ℝ} {i : ι}
    {z : E} (hz : z ∈ interior K.s)
    (h : ∀ j, j ≠ i → ⟪a j, z⟫ + b j < ⟪a i, z⟫ + b i) : z ∈ interior (cell K a b i).s := by
  have h1 : ∀ᶠ w in 𝓝 z, ∀ j, j ≠ i → ⟪a j, w⟫ + b j < ⟪a i, w⟫ + b i :=
    Filter.eventually_all.2 fun j => Filter.eventually_imp_distrib_left.2 fun hj =>
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (h j hj)
  rw [mem_interior_iff_mem_nhds] at hz ⊢
  filter_upwards [hz, h1] with w hw1 hw2
  refine ⟨hw1, fun j => ?_⟩
  by_cases hj : j = i
  · rw [hj]
  · exact (hw2 j hj).le

private lemma lt_of_mem_int_cell {K : CC} {a : ι → E} (ha : Function.Injective a)
    {b : ι → ℝ} {i : ι}
    {z : E} (hz : z ∈ interior (cell K a b i).s) (j : ι) (hj : j ≠ i) :
    ⟪a j, z⟫ + b j < ⟪a i, z⟫ + b i := by
  have hv : a j - a i ≠ 0 := sub_ne_zero.2 fun h => hj (ha h)
  have hc : Continuous fun t : ℝ => z + t • (a j - a i) := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, z + t • (a j - a i) ∈ (cell K a b i).s := by
    refine hc.continuousAt.eventually ?_
    simpa using mem_interior_iff_mem_nhds.1 hz
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 := (hb (y := ε / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).2 j
  have h3 : 0 < ⟪a j - a i, a j - a i⟫ := real_inner_self_pos.2 hv
  have h4 : 0 < ε / 2 * ⟪a j - a i, a j - a i⟫ := by positivity
  simp only [inner_add_right, real_inner_smul_right] at h2
  rw [inner_sub_left, mul_sub] at h4
  linarith

private lemma continuousAt_cell [Finite ι] (K : CC) {a : ι → E} (ha : Function.Injective a)
    (b : ι → ℝ) (i : ι) :
    ContinuousAt (fun q : (CC × (ι → E)) × (ι → ℝ) => cell q.1.1 q.1.2 q.2 i) ((K, a), b) := by
  have hc : ContinuousAt (fun q : (CC × (ι → E)) × (ι → ℝ) => q.1.1) ((K, a), b) := by fun_prop
  refine continuousAt_CC (fun z hz => ?_) (fun V hV hKV => ?_)
  · have h1 := hc.eventually
      ((isOpen_mem_int z).mem_nhds (interior_mono inter_subset_left hz))
    have h2 : ∀ᶠ q : (CC × (ι → E)) × (ι → ℝ) in 𝓝 ((K, a), b), ∀ j, j ≠ i →
        ⟪q.1.2 j, z⟫ + q.2 j < ⟪q.1.2 i, z⟫ + q.2 i :=
      Filter.eventually_all.2 fun j => Filter.eventually_imp_distrib_left.2 fun hj =>
        (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (lt_of_mem_int_cell ha hz j hj)
    exact (h1.and h2).mono fun q hq => mem_int_cell_of hq.1 hq.2
  · have hC : IsCompact (K.s \ V) := K.cp.diff hV
    let n : Set (E × ((ι → E) × (ι → ℝ))) :=
      ⋃ j, {q | ⟪q.2.1 i, q.1⟫ + q.2.2 i < ⟪q.2.1 j, q.1⟫ + q.2.2 j}
    have hn : IsOpen n := isOpen_iUnion fun j => isOpen_lt (by fun_prop) (by fun_prop)
    have hsub : (K.s \ V) ×ˢ {(a, b)} ⊆ n := by
      rintro ⟨z, q⟩ ⟨hz, hq⟩
      rw [mem_singleton_iff] at hq
      change q = (a, b) at hq
      subst hq
      have : z ∉ (cell K a b i).s := fun h => hz.2 (hKV h)
      rw [mem_cell, not_and, not_forall] at this
      obtain ⟨j, hj⟩ := this hz.1
      exact mem_iUnion.2 ⟨j, not_le.1 hj⟩
    obtain ⟨u, v, hu, hv, hCu, hbv, huv⟩ := generalized_tube_lemma hC isCompact_singleton hn hsub
    have h1 : ∀ᶠ q : (CC × (ι → E)) × (ι → ℝ) in 𝓝 ((K, a), b), q.1.1.s ⊆ V ∪ u := by
      refine hc.eventually ((isOpen_subset (hV.union hu)).mem_nhds ?_)
      intro z hz
      by_cases hzV : z ∈ V
      · exact Or.inl hzV
      · exact Or.inr (hCu ⟨hz, hzV⟩)
    have h2 : ∀ᶠ q : (CC × (ι → E)) × (ι → ℝ) in 𝓝 ((K, a), b), (q.1.2, q.2) ∈ v := by
      have hc : Continuous fun q : (CC × (ι → E)) × (ι → ℝ) => (q.1.2, q.2) := by fun_prop
      exact hc.continuousAt.eventually (hv.mem_nhds (hbv rfl))
    refine (h1.and h2).mono fun q hq z hz => ?_
    rcases hq.1 hz.1 with h | h
    · exact h
    · exfalso
      have := huv (mk_mem_prod h hq.2)
      obtain ⟨j, hj⟩ := mem_iUnion.1 this
      exact absurd (hz.2 j) (not_le.2 hj)

private lemma iUnion_cell [Finite ι] [Nonempty ι] (K : CC) (a : ι → E) (b : ι → ℝ) :
    ⋃ i, (cell K a b i).s = K.s := by
  refine Subset.antisymm (iUnion_subset fun i => inter_subset_left) fun z hz => ?_
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ⟪a j, z⟫ + b j
  exact mem_iUnion.2 ⟨i, hz, hi⟩

private lemma disjoint_int_cell (K : CC) {a : ι → E} (ha : Function.Injective a)
    (b : ι → ℝ) {i j : ι}
    (hij : i ≠ j) : Disjoint (interior (cell K a b i).s) (interior (cell K a b j).s) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  exact lt_asymm (lt_of_mem_int_cell ha h1 j hij.symm) (lt_of_mem_int_cell ha h2 i hij)

private lemma sum_ar_cell [Fintype ι] [Nonempty ι] (K : CC) {a : ι → E} (ha : Function.Injective a)
    (b : ι → ℝ) :
    ∑ i, ar (cell K a b i) = ar K := by
  have h1 : volume K.s = ∑ i, volume (cell K a b i).s := by
    rw [← iUnion_cell K a b, measure_iUnion₀, tsum_fintype]
    · intro i j hij
      let L : CC := ⟨(cell K a b i).s ∩ (cell K a b j).s, (cell K a b i).cv.inter (cell K a b j).cv,
        (cell K a b i).cp.inter (cell K a b j).cp⟩
      change volume L.s = 0
      rw [← vol_int L]
      have : interior L.s = ∅ := by
        rw [interior_inter]
        exact (disjoint_int_cell K ha b hij).inter_eq
      rw [this, measure_empty]
    · exact fun i => (cell K a b i).cp.isClosed.measurableSet.nullMeasurableSet
  rw [ar, h1, ENNReal.toReal_sum fun i _ => (vol_lt_top _).ne]
  rfl

private lemma ar_mono {K L : CC} (h : K.s ⊆ L.s) : ar K ≤ ar L :=
  ENNReal.toReal_mono (vol_lt_top L).ne (measure_mono h)

private lemma nonempty_of_ar_pos {K : CC} (h : 0 < ar K) : K.s.Nonempty :=
  ((int_nonempty_iff K).2 h).mono interior_subset

/-- equal area weights -/
private def IsSol [Fintype ι] (K : CC) (a : ι → E) (b : ι → ℝ) : Prop :=
  ∀ i, ar (cell K a b i) = ar K / Fintype.card ι

private lemma inner_bound {K : CC} {a : ι → E} {A M : ℝ} (hA : ∀ i, ‖a i‖ ≤ A)
    (hM : ∀ z ∈ K.s, ‖z‖ ≤ M) (i j : ι) {z : E} (hz : z ∈ K.s) :
    ⟪a i, z⟫ - ⟪a j, z⟫ ≤ 2 * A * M := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA i)
  have h1 : ⟪a i, z⟫ ≤ A * M := (real_inner_le_norm _ _).trans
    (mul_le_mul (hA i) (hM z hz) (norm_nonneg _) hA0)
  have h2 : -⟪a j, z⟫ ≤ A * M := by
    rw [← inner_neg_left]
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_neg]
    exact mul_le_mul (hA j) (hM z hz) (norm_nonneg _) hA0
  linarith

private lemma sol_bound [Fintype ι] [Nonempty ι] {K : CC} (hK : 0 < ar K) {a : ι → E}
    {b : ι → ℝ} {A M : ℝ}
    (hA : ∀ i, ‖a i‖ ≤ A) (hM : ∀ z ∈ K.s, ‖z‖ ≤ M) (hb : IsSol K a b) (i j : ι) :
    b i - b j ≤ 2 * A * M := by
  have h1 : 0 < ar (cell K a b j) := by
    rw [hb j]
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    positivity
  obtain ⟨z, hz⟩ := nonempty_of_ar_pos h1
  have h2 := hz.2 i
  have h3 := inner_bound hA hM j i hz.1
  linarith

private lemma continuous_ar_cell [Finite ι] (K : CC) {a : ι → E} (ha : Function.Injective a)
    (i : ι) :
    Continuous fun b : ι → ℝ => ar (cell K a b i) := by
  rw [continuous_iff_continuousAt]
  intro b
  have h1 := continuousAt_cell K ha b i
  have h2 : ContinuousAt (fun b : ι → ℝ => (((K, a), b) : (CC × (ι → E)) × (ι → ℝ))) b := by
    fun_prop
  exact (continuous_ar.continuousAt.comp h1).comp h2

private lemma exists_sol [Fintype ι] [Nonempty ι] {K : CC} (hK : 0 < ar K)
    {a : ι → E} (ha : Function.Injective a)
    (i₀ : ι) : ∃ b : ι → ℝ, b i₀ = 0 ∧ IsSol K a b := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨M, hM⟩ := K.cp.isBounded.exists_norm_le
  have hA : ∀ i, ‖a i‖ ≤ ‖a‖ := norm_le_pi_norm a
  set Q := 2 * ‖a‖ * M with hQ
  have hQ0 : 0 ≤ Q := by
    obtain ⟨z, hz⟩ := nonempty_of_ar_pos hK
    simpa using inner_bound hA hM i₀ i₀ hz
  set v := ar K / Fintype.card ι with hv
  have hv0 : 0 < v := by positivity
  let S : Set (ι → ℝ) := {b | b ∈ Icc (fun _ => -(Q + 1)) (fun _ => Q + 1) ∧ b i₀ = 0 ∧
    ∀ i, i ≠ i₀ → ar (cell K a b i) ≤ v}
  have hSc : IsCompact S := by
    refine isCompact_Icc.of_isClosed_subset ?_ (fun b hb => hb.1)
    have h1 : IsClosed {b : ι → ℝ | b i₀ = 0} := isClosed_eq (by fun_prop) (by fun_prop)
    have h2 : IsClosed {b : ι → ℝ | ∀ i, i ≠ i₀ → ar (cell K a b i) ≤ v} := ?_
    · exact isClosed_Icc.inter (h1.inter h2)
    have : {b : ι → ℝ | ∀ i, i ≠ i₀ → ar (cell K a b i) ≤ v}
        = ⋂ i, ⋂ _ : i ≠ i₀, {b | ar (cell K a b i) ≤ v} := by ext; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (continuous_ar_cell K ha i) continuous_const
  have hSn : S.Nonempty := by
    refine ⟨fun i => if i = i₀ then 0 else -(Q + 1), ⟨fun i => ?_, fun i => ?_⟩, by simp, ?_⟩
    · dsimp only; split_ifs <;> linarith
    · dsimp only; split_ifs <;> linarith
    · intro i hi
      have : (cell K a (fun i => if i = i₀ then 0 else -(Q + 1)) i).s = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro z ⟨hz1, hz2⟩
        have h1 := hz2 i₀
        simp only [ite_true, ite_eq_right hi] at h1
        have h2 := inner_bound hA hM i i₀ hz1
        linarith
      rw [ar, this]
      simpa using hv0.le
  obtain ⟨b, hbS, hbm⟩ := hSc.exists_isMaxOn hSn
    (f := fun b : ι → ℝ => ∑ i, b i) (by fun_prop)
  have hsum := sum_ar_cell K ha b
  have hsv : ∑ _i : ι, v = ar K := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hv]
    field_simp
  have h0 : v ≤ ar (cell K a b i₀) := by
    by_contra hlt
    push Not at hlt
    have : ∑ i, ar (cell K a b i) < ∑ _i : ι, v := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, hlt⟩
      by_cases hi : i = i₀
      · rw [hi]; exact hlt.le
      · exact hbS.2.2 i hi
    linarith
  have hbQ : ∀ i, b i ≤ Q := by
    intro i
    obtain ⟨z, hz⟩ := nonempty_of_ar_pos (hv0.trans_le h0)
    have h1 := hz.2 i
    have h2 := inner_bound hA hM i₀ i hz.1
    rw [hbS.2.1] at h1
    linarith
  have hne : ∀ i, i ≠ i₀ → ar (cell K a b i) = v := by
    intro i hi
    refine le_antisymm (hbS.2.2 i hi) ?_
    by_contra hlt
    push Not at hlt
    have hc : Continuous fun t : ℝ => ar (cell K a (Function.update b i (b i + t)) i) :=
      (continuous_ar_cell K ha i).comp (by fun_prop)
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ar (cell K a (Function.update b i (b i + t)) i) < v := by
      refine hc.continuousAt.eventually (gt_mem_nhds ?_)
      simpa using hlt
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
    set t := min (ε / 2) 1 with ht
    have ht0 : 0 < t := lt_min (by linarith) one_pos
    have ht1 : t ≤ 1 := min_le_right _ _
    have h2 := hb (y := t) (by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith
      · linarith [min_le_left (ε / 2) 1])
    have hmem : Function.update b i (b i + t) ∈ S := by
      have hl := hbS.1.1 i
      have hu := hbQ i
      dsimp only at hl
      refine ⟨⟨le_update_iff.2 ⟨by linarith, fun j _ => hbS.1.1 j⟩,
        update_le_iff.2 ⟨by linarith, fun j _ => hbS.1.2 j⟩⟩, ?_, fun j hj => ?_⟩
      · rw [Function.update_of_ne hi.symm]; exact hbS.2.1
      · by_cases hji : j = i
        · subst hji; exact h2.le
        · refine (ar_mono ?_).trans (hbS.2.2 j hj)
          rintro z ⟨hz1, hz2⟩
          refine ⟨hz1, fun k => ?_⟩
          have h3 := hz2 k
          rw [Function.update_of_ne hji] at h3
          by_cases hki : k = i
          · subst hki; rw [Function.update_self] at h3; linarith
          · rwa [Function.update_of_ne hki] at h3
    have h4 := hbm hmem
    change ∑ j, Function.update b i (b i + t) j ≤ ∑ j, b j at h4
    rw [Finset.sum_update_of_mem (Finset.mem_univ i)] at h4
    have h5 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
    rw [← Finset.erase_eq] at h4
    linarith
  refine ⟨b, hbS.2.1, fun i => ?_⟩
  by_cases hi : i = i₀
  · subst hi
    have h1 := Fintype.sum_eq_single i fun j hj => sub_eq_zero.2 (hne j hj)
    rw [Finset.sum_sub_distrib] at h1
    linarith
  · exact hne i hi

/-- Let `K` and `L` be compact convex subsets of the plane. If `K` is contained in `L`, the area of
`L` is positive and `K` has the same area as `L`, then `L` is contained in `K`. -/
private lemma subset_of_ar_eq {K L : CC} (h : K.s ⊆ L.s) (hL : 0 < ar L) (he : ar K = ar L) :
    L.s ⊆ K.s := by
  have hK := K.cp.isClosed
  have h0 : interior L.s \ K.s = ∅ := by
    rw [← (isOpen_interior.sdiff hK).measure_eq_zero_iff volume]
    refine measure_mono_null (sdiff_subset_sdiff_left interior_subset) ?_
    rw [measure_sdiff h hK.measurableSet.nullMeasurableSet (vol_lt_top _).ne,
      (ENNReal.toReal_eq_toReal_iff' (vol_lt_top _).ne (vol_lt_top _).ne).1 he, tsub_self]
  refine subset_closure.trans ?_
  rw [← L.cv.closure_interior_eq_closure_of_nonempty_interior ((int_nonempty_iff L).2 hL)]
  exact closure_minimal (sdiff_eq_empty.1 h0) hK

private lemma sol_unique [Fintype ι] [Nonempty ι] {K : CC} (hK : 0 < ar K)
    {a : ι → E} (ha : Function.Injective a)
    {b b' : ι → ℝ} (hb : IsSol K a b) (hb' : IsSol K a b') : ∃ c, ∀ i, b' i = b i + c := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hv0 : 0 < ar K / Fintype.card ι := by positivity
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => b' i - b i
  set M := b' i₀ - b i₀ with hM
  refine ⟨M, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨j₀, hj₀⟩ := hcon
  let I : Set ι := {i | b' i - b i = M}
  let A : Set E := ⋃ i ∈ I, (cell K a b i).s
  have hAcl : IsClosed A := (toFinite I).isClosed_biUnion fun i _ => (cell K a b i).cp.isClosed
  have hsub : ∀ i ∈ I, (cell K a b' i).s ⊆ (cell K a b i).s := by
    intro i hi
    refine subset_of_ar_eq ?_ (by rw [hb' i]; exact hv0) (by rw [hb i, hb' i])
    rintro z ⟨hz1, hz2⟩
    refine ⟨hz1, fun j => ?_⟩
    have h2 : b' i - b i = M := hi
    linarith [hz2 j, hi₀ j]
  have hopen : ∀ z ∈ A, z ∈ interior K.s → z ∈ interior A := by
    intro z hz hzK
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz
    have h1 : ∀ᶠ w in 𝓝 z, ∀ j, j ∉ I → ⟪a j, w⟫ + b' j < ⟪a i, w⟫ + b' i :=
      Filter.eventually_all.2 fun j => Filter.eventually_imp_distrib_left.2 fun hj =>
        (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (show _ + _ < _ + _ by
          have h2 : b' i - b i = M := hi
          have h3 : b' j - b j < M := lt_of_le_of_ne (hi₀ j) hj
          linarith [hzi.2 j])
    rw [mem_interior_iff_mem_nhds] at hzK ⊢
    filter_upwards [hzK, h1] with w hw1 hw2
    obtain ⟨k, hk⟩ := Finite.exists_max fun j => ⟪a j, w⟫ + b' j
    have hkI : k ∈ I := by_contra fun hkI => absurd (hk i) (not_le.2 (hw2 k hkI))
    exact mem_iUnion₂.2 ⟨k, hkI, hsub k hkI ⟨hw1, hk⟩⟩
  have hint : ∀ i, (interior (cell K a b i).s).Nonempty := fun i =>
    (int_nonempty_iff _).2 (by rw [hb i]; exact hv0)
  have hcover : interior K.s ⊆ interior A ∪ Aᶜ := by
    intro z hz
    by_cases hzA : z ∈ A
    · exact Or.inl (hopen z hzA hz)
    · exact Or.inr hzA
  have hKA : interior K.s ⊆ interior A := by
    refine K.cv.interior.isPreconnected.subset_left_of_subset_union isOpen_interior
      hAcl.isOpen_compl ?_ hcover ?_
    · exact disjoint_compl_right.mono_left interior_subset
    · obtain ⟨z, hz⟩ := hint i₀
      have hzK : z ∈ interior K.s := interior_mono inter_subset_left hz
      exact ⟨z, hzK, hopen z (mem_iUnion₂.2 ⟨i₀, rfl, interior_subset hz⟩) hzK⟩
  obtain ⟨z, hz⟩ := hint j₀
  have hzK : z ∈ interior K.s := interior_mono inter_subset_left hz
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (interior_subset (hKA hzK))
  have hij : i ≠ j₀ := by
    rintro rfl
    have h2 : b' i - b i = M := hi
    exact hj₀ (by linarith)
  exact absurd (hzi.2 j₀) (not_le.2 (lt_of_mem_int_cell ha hz i hij))
private lemma cell_add_const (K : CC) (a : ι → E) {b b' : ι → ℝ} {c : ℝ} (h : ∀ i, b' i = b i + c)
    (i : ι) : cell K a b' i = cell K a b i := by
  refine CC.ext' ?_
  ext z
  simp only [mem_cell, h]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  constructor <;> intro h <;> linarith

end Power

section Part

private lemma eventually_good {ι : Type*} [Finite ι] {K : CC} {a : ι → E}
    (h : 0 < ar K ∧ Function.Injective a) :
    ∀ᶠ q : CC × (ι → E) in 𝓝 (K, a), 0 < ar q.1 ∧ Function.Injective q.2 := by
  have h1 : ∀ᶠ q : CC × (ι → E) in 𝓝 (K, a), 0 < ar q.1 :=
    (isOpen_lt continuous_const (continuous_ar.comp continuous_fst)).mem_nhds h.1
  have h2 : ∀ᶠ q : CC × (ι → E) in 𝓝 (K, a), ∀ i j, i ≠ j → q.2 i ≠ q.2 j :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      Filter.eventually_imp_distrib_left.2 fun hij =>
        (isOpen_ne_fun (by fun_prop) (by fun_prop)).mem_nhds (h.2.ne hij)
  exact (h1.and h2).mono fun q hq => ⟨hq.1, fun i j hij => by_contra fun hne => hq.2 i j hne hij⟩

variable {ι : Type*} [Fintype ι] [Nonempty ι]

open scoped Classical in
private noncomputable def wt (K : CC) (a : ι → E) : ι → ℝ :=
  if h : 0 < ar K ∧ Function.Injective a then
    (exists_sol h.1 h.2 (Classical.arbitrary ι)).choose else 0

open scoped Classical in
private noncomputable def part (K : CC) (a : ι → E) (i : ι) : CC :=
  if 0 < ar K ∧ Function.Injective a then cell K a (wt K a) i else K

private lemma wt_spec {K : CC} {a : ι → E} (h : 0 < ar K ∧ Function.Injective a) :
    wt K a (Classical.arbitrary ι) = 0 ∧ IsSol K a (wt K a) := by
  rw [wt, dite_eq_left h]
  exact (exists_sol h.1 h.2 (Classical.arbitrary ι)).choose_spec

private lemma part_eq_cell {K : CC} {a : ι → E} (h : 0 < ar K ∧ Function.Injective a) {b : ι → ℝ}
    (hb : IsSol K a b) (i : ι) : part K a i = cell K a b i := by
  rw [part, ite_eq_left h]
  obtain ⟨c, hc⟩ := sol_unique h.1 h.2 hb (wt_spec h).2
  exact cell_add_const K a hc i

private lemma part_subset (K : CC) (a : ι → E) (i : ι) : (part K a i).s ⊆ K.s := by
  rw [part]
  split_ifs
  · exact inter_subset_left
  · exact Subset.rfl

private lemma part_perm (K : CC) (a : ι → E) (ρ : Equiv.Perm ι) (i : ι) :
    part K (fun j => a (ρ.symm j)) (ρ i) = part K a i := by
  by_cases h : 0 < ar K ∧ Function.Injective a
  · have h' : 0 < ar K ∧ Function.Injective (fun j => a (ρ.symm j)) :=
      ⟨h.1, h.2.comp ρ.symm.injective⟩
    have hs := (wt_spec h').2
    set b := wt K (fun j => a (ρ.symm j))
    have hcell : ∀ i, cell K (fun j => a (ρ.symm j)) b (ρ i) = cell K a (fun j => b (ρ j)) i := by
      intro i
      refine CC.ext' ?_
      ext z
      simp only [mem_cell, Equiv.symm_apply_apply]
      refine and_congr_right fun _ => ?_
      exact ρ.forall_congr_right.symm.trans (by simp)
    have hs2 : IsSol K a (fun j => b (ρ j)) := fun i => by rw [← hcell i]; exact hs (ρ i)
    rw [part_eq_cell h hs2, part_eq_cell h' hs, hcell]
  · rw [part, part, ite_eq_right h, ite_eq_right fun h' =>
      h ⟨h'.1, (ρ.symm.injective_comp a).1 h'.2⟩]

private lemma continuousAt_wt {K : CC} {a : ι → E} (h : 0 < ar K ∧ Function.Injective a) :
    ContinuousAt (fun q : CC × (ι → E) => wt q.1 q.2) (K, a) := by
  obtain ⟨M, hM⟩ := K.cp.isBounded.exists_norm_le
  have hA : ∀ i, ‖a i‖ ≤ ‖a‖ := norm_le_pi_norm a
  set Q := 2 * (‖a‖ + 1) * (M + 1) with hQ
  set i₀ : ι := Classical.arbitrary ι with hi₀
  have h1 : ∀ᶠ q : CC × (ι → E) in 𝓝 (K, a), q.1.s ⊆ Metric.ball 0 (M + 1) := by
    refine (continuous_fst.continuousAt (x := (K, a))).eventually
      ((isOpen_subset Metric.isOpen_ball).mem_nhds fun z hz => ?_)
    rw [mem_ball_zero_iff]
    linarith [hM z hz]
  have h2 : ∀ᶠ q : CC × (ι → E) in 𝓝 (K, a), ∀ i, ‖q.2 i‖ < ‖a‖ + 1 :=
    Filter.eventually_all.2 fun i => (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds
      ((hA i).trans_lt (lt_add_one _))
  have hbox : ∀ᶠ q : CC × (ι → E) in 𝓝 (K, a),
      wt q.1 q.2 ∈ Icc (fun _ : ι => -Q) (fun _ => Q) := by
    refine ((h1.and h2).and (eventually_good h)).mono fun q ⟨⟨hq1, hq2⟩, hq3⟩ => ?_
    have hb := wt_spec hq3
    have hM' : ∀ z ∈ q.1.s, ‖z‖ ≤ M + 1 := fun z hz => (mem_ball_zero_iff.1 (hq1 hz)).le
    have hs := sol_bound hq3.1 (fun i => (hq2 i).le) hM' hb.2
    constructor <;> intro i <;> dsimp only <;> linarith [hs i₀ i, hs i i₀, hb.1]
  rw [ContinuousAt, tendsto_nhds]
  intro O hO hbO
  have hC : IsCompact (Icc (fun _ : ι => -Q) (fun _ => Q) \ O) := isCompact_Icc.diff hO
  have h3 : ∀ᶠ q : CC × (ι → E) in 𝓝 (K, a), ∀ b ∈ Icc (fun _ : ι => -Q) (fun _ => Q) \ O,
      ¬ (b i₀ = 0 ∧ IsSol q.1 q.2 b) := by
    refine hC.eventually_forall_of_forall_eventually
      (P := fun (q : CC × (ι → E)) b => ¬ (b i₀ = 0 ∧ IsSol q.1 q.2 b)) fun b hb => ?_
    have hnot : ¬ (b i₀ = 0 ∧ IsSol K a b) := by
      rintro ⟨hb1, hb2⟩
      obtain ⟨c, hc⟩ := sol_unique h.1 h.2 hb2 (wt_spec h).2
      have h4 := hc i₀
      rw [(wt_spec h).1, hb1] at h4
      have h5 : b = wt K a := funext fun i => by rw [hc i]; linarith
      exact hb.2 (h5 ▸ hbO)
    by_cases hb0 : b i₀ = 0
    · have hns : ¬ IsSol K a b := fun h => hnot ⟨hb0, h⟩
      rw [IsSol, not_forall] at hns
      obtain ⟨i, hi⟩ := hns
      have hc1 := (continuous_ar.continuousAt.comp (continuousAt_cell K h.2 b i))
      have hc2 : ContinuousAt (fun q : (CC × (ι → E)) × (ι → ℝ) => ar q.1.1 / Fintype.card ι)
          ((K, a), b) := by
        refine ContinuousAt.div_const ?_ _
        exact (continuous_ar.comp (continuous_fst.comp continuous_fst)).continuousAt
      have hc3 := (hc1.prodMk hc2).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hi)
      exact hc3.mono fun q hq hq' => hq (hq'.2 i)
    · have ho : IsOpen {q : (CC × (ι → E)) × (ι → ℝ) | q.2 i₀ ≠ 0} :=
        isOpen_ne_fun (by fun_prop) (by fun_prop)
      have h6 : ∀ᶠ q : (CC × (ι → E)) × (ι → ℝ) in 𝓝 ((K, a), b), q.2 i₀ ≠ 0 := ho.mem_nhds hb0
      exact h6.mono fun q hq hq' => hq hq'.1
  refine ((h3.and hbox).and (eventually_good h)).mono fun q ⟨⟨hq1, hq2⟩, hq3⟩ => ?_
  by_contra hq4
  exact hq1 _ ⟨hq2, hq4⟩ (wt_spec hq3)

private lemma continuousAt_part {K : CC} {a : ι → E} (h : 0 < ar K ∧ Function.Injective a) (i : ι) :
    ContinuousAt (fun q : CC × (ι → E) => part q.1 q.2 i) (K, a) := by
  have h1 : ContinuousAt (fun q : CC × (ι → E) => (q, wt q.1 q.2)) (K, a) :=
    continuousAt_id.prodMk (continuousAt_wt h)
  have h2 : ContinuousAt (fun q : CC × (ι → E) => cell q.1 q.2 (wt q.1 q.2) i) (K, a) :=
    ContinuousAt.comp (f := fun q : CC × (ι → E) => (q, wt q.1 q.2))
      (g := fun q : (CC × (ι → E)) × (ι → ℝ) => cell q.1.1 q.1.2 q.2 i)
      (continuousAt_cell K h.2 (wt K a) i) h1
  refine h2.congr ((eventually_good h).mono fun q hq => ?_)
  exact (ite_eq_left (c := 0 < ar q.1 ∧ Function.Injective q.2) hq).symm

end Part

section Per

private noncomputable def per (K : CC) : ℝ := (μH[1] (frontier K.s)).toReal

private lemma per_le {K L : CC} (h : K.s ⊆ L.s) : per K ≤ per L :=
  ENNReal.toReal_mono (per_lt_top L.cv L.cp).ne (per_mono K.cv K.cp.isClosed L.cp h)

private lemma per_nonneg (K : CC) : 0 ≤ per K := ENNReal.toReal_nonneg

/-- The image of the compact convex set `K` under the homothety with centre `z` and ratio `c`. -/
private noncomputable def dil (z : E) (c : ℝ) (K : CC) : CC where
  s := AffineMap.homothety z c '' K.s
  cv := K.cv.affine_image _
  cp := K.cp.image (AffineMap.homothety_continuous z c)

private lemma per_dil (z : E) {c : ℝ} (hc : 0 < c) (K : CC) : per (dil z c K) = c * per K := by
  have h : AffineMap.homothety z c '' frontier K.s = frontier (AffineMap.homothety z c '' K.s) :=
    (AffineEquiv.homothetyUnitsMulHom z
      (Units.mk0 c hc.ne')).toContinuousAffineEquiv.toHomeomorph.image_frontier K.s
  rw [per, dil, ← h, hausdorffMeasure_homothety_image zero_le_one z hc.ne', per]
  simp [ENNReal.smul_def, abs_of_pos hc]

private lemma continuousAt_per {K : CC} (hK : (interior K.s).Nonempty) : ContinuousAt per K := by
  obtain ⟨z, hz⟩ := hK
  have hcont : Continuous fun c : ℝ => c * per K := by fun_prop
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have h1 : ∀ᶠ c : ℝ in 𝓝[<] 1, r < c * per K :=
      (hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hr))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨c, hc1, hc2⟩ := (h1.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    have hsub : (dil z c K).s ⊆ interior K.s := by
      rintro _ ⟨x, hx, rfl⟩
      convert K.cv.add_smul_sub_mem_interior hx hz
        (t := 1 - c) ⟨by linarith [hc2.2], by linarith [hc2.1]⟩ using 1
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      module
    refine (eventually_compact_subset (dil z c K).cp hsub).mono fun L hL => ?_
    refine hc1.trans_le ?_
    rw [← per_dil z hc2.1]
    exact per_le (hL.trans interior_subset)
  · have h1 : ∀ᶠ c : ℝ in 𝓝[>] 1, c * per K < r :=
      (hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hr))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨c, hc1, hc2⟩ := (h1.and self_mem_nhdsWithin).exists
    have hc2' : 1 < c := hc2
    have hc0 : 0 < c := by linarith
    have hsub := K.cv.subset_interior_image_homothety_of_one_lt hz c hc2'
    have h2 : ∀ᶠ L : CC in 𝓝 K, L.s ⊆ interior (dil z c K).s :=
      (isOpen_subset isOpen_interior).mem_nhds hsub
    refine h2.mono fun L hL => ?_
    refine lt_of_le_of_lt ?_ hc1
    rw [← per_dil z hc0]
    exact per_le (hL.trans interior_subset)

end Per

section Induction

private def Good (n : ℕ) (K : CC) (y : ℝ) : Prop :=
  ∃ Q : Fin n → Set E, (∀ i, Convex ℝ (Q i) ∧ IsClosed (Q i) ∧ (interior (Q i)).Nonempty) ∧
    (⋃ i, Q i) = K.s ∧ (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
    (∀ i, volume (Q i) = volume K.s / n) ∧ ∀ i, μH[1] (frontier (Q i)) = ENNReal.ofReal y

private def Sep (n : ℕ) : Prop :=
  ∃ C : Set (CC × ℝ), (∀ K y, y ≤ 0 → (K, y) ∈ C) ∧ (∀ K y, per K < y → (K, y) ∉ C) ∧
    ∀ q ∈ frontier C, (interior q.1.s).Nonempty → Good n q.1 q.2

private lemma frontier_of_continuousAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} (hf : ContinuousAt f x) {C : Set Y} (hx : x ∈ frontier (f ⁻¹' C)) :
    f x ∈ frontier C := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently,
    mem_closure_iff_frequently] at hx ⊢
  exact ⟨hf.frequently hx.1, hf.frequently hx.2⟩

private lemma sep_one : Sep 1 := by
  refine ⟨{q | q.2 ≤ per q.1}, fun K y hy => hy.trans (per_nonneg K),
    fun K y hy h => absurd hy (not_lt.2 h), ?_⟩
  rintro ⟨K, y⟩ hq hK
  have hc : ContinuousAt (fun q : CC × ℝ => per q.1) (K, y) :=
    ContinuousAt.comp (f := Prod.fst) (g := per) (x := (K, y)) (continuousAt_per hK)
      continuousAt_fst
  have hy : y = per K := by
    have h := frontier_of_continuousAt (f := fun q : CC × ℝ => q.2 - per q.1) (C := Iic 0)
      (continuousAt_snd.sub hc) (by simpa [preimage] using hq)
    rwa [frontier_Iic, mem_singleton_iff, sub_eq_zero] at h
  refine ⟨fun _ => K.s, fun _ => ⟨K.cv, K.cp.isClosed, hK⟩, iUnion_const _,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by simp, fun _ => ?_⟩
  change _ = ENNReal.ofReal y
  rw [hy, per, ENNReal.ofReal_toReal (per_lt_top K.cv K.cp).ne]

private lemma sep_mul (p : ℕ) (hp : p.Prime) {n : ℕ} (hS : Sep n) : Sep (p * n) := by
  have : Fact p.Prime := ⟨hp⟩
  have instLocalAuto1 : Nonempty (Fin p) := ⟨⟨0, hp.pos⟩⟩
  obtain ⟨C, hC1, hC2, hC3⟩ := hS
  let Ψ : Fin p → (CC × ℝ) × (Fin p → E) → CC × ℝ := fun i q => (part q.1.1 q.2 i, q.1.2)
  obtain ⟨C', h1, h2, h3⟩ := top_main p (M := CC × ℝ) (fun i => Ψ i ⁻¹' C) (by
    intro ρ i q a
    simp only [mem_preimage, Ψ, part_perm])
  refine ⟨C', fun K y hy => h1 _ fun i a _ => hC1 _ _ hy, fun K y hy => h2 _ fun i a _ =>
    hC2 _ _ ((per_le (part_subset K a i)).trans_lt hy), ?_⟩
  rintro ⟨K, y⟩ hq hK
  obtain ⟨a, ha, hfr⟩ := h3 _ hq
  have hgood : 0 < ar K ∧ Function.Injective a := ⟨(int_nonempty_iff K).1 hK, ha⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have harea : ∀ i, ar (part K a i) = ar K / p := by
    intro i
    rw [part_eq_cell hgood (wt_spec hgood).2, (wt_spec hgood).2 i, Fintype.card_fin]
  have hvol : ∀ i, volume (part K a i).s = volume K.s / p := by
    intro i
    have h4 := congrArg ENNReal.ofReal (harea i)
    rw [ENNReal.ofReal_div_of_pos hp0, ar, ar, ENNReal.ofReal_toReal (vol_lt_top _).ne,
      ENNReal.ofReal_toReal (vol_lt_top _).ne, ENNReal.ofReal_natCast] at h4
    exact h4
  have hG : ∀ i, Good n (part K a i) y := by
    intro i
    have hc : ContinuousAt (Ψ i) ((K, y), a) := by
      have h5 : ContinuousAt (fun q : (CC × ℝ) × (Fin p → E) => (q.1.1, q.2)) ((K, y), a) := by
        fun_prop
      have h6 : ContinuousAt (fun q : (CC × ℝ) × (Fin p → E) => part q.1.1 q.2 i) ((K, y), a) :=
        ContinuousAt.comp (f := fun q : (CC × ℝ) × (Fin p → E) => (q.1.1, q.2))
          (g := fun q : CC × (Fin p → E) => part q.1 q.2 i) (continuousAt_part hgood i) h5
      exact h6.prodMk (by fun_prop)
    refine hC3 _ (frontier_of_continuousAt hc (hfr i)) ((int_nonempty_iff _).2 ?_)
    change 0 < ar (part K a i)
    rw [harea i]
    exact div_pos hgood.1 hp0
  choose Q hQ1 hQ2 hQ3 hQ4 hQ5 using hG
  refine ⟨fun k => Q (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, fun k => hQ1 _ _, ?_,
    fun k l hkl => ?_, fun k => ?_, fun k => hQ5 _ _⟩
  · rw [finProdFinEquiv.symm.surjective.iUnion_comp (fun x : Fin p × Fin n => Q x.1 x.2),
      iUnion_prod']
    simp only [hQ2]
    simp only [part_eq_cell hgood (wt_spec hgood).2]
    exact iUnion_cell K a _
  · by_cases h7 : (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm l).1
    · dsimp only
      rw [h7]
      refine hQ3 _ _ _ fun h8 => hkl ?_
      exact finProdFinEquiv.symm.injective (Prod.ext h7 h8)
    · have hsub : ∀ i j, interior (Q i j) ⊆ interior (cell K a (wt K a) i).s := by
        intro i j
        refine interior_mono ?_
        rw [← part_eq_cell hgood (wt_spec hgood).2, ← hQ2 i]
        exact subset_iUnion _ j
      exact (disjoint_int_cell K ha _ h7).mono (hsub _ _) (hsub _ _)
  · rw [hQ4, hvol, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_assoc]

private lemma sep_all (n : ℕ) : 0 < n → Sep n := by
  induction n using induction_on_primes with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; exact sep_one
  | prime_mul p n hp ih => intro h; exact sep_mul p hp (ih (Nat.pos_of_mul_pos_left h))

private lemma good_all {n : ℕ} (hn : 0 < n) (K : CC) (hK : (interior K.s).Nonempty) :
    ∃ y, Good n K y := by
  obtain ⟨C, h1, h2, h3⟩ := sep_all n hn
  have hc : Continuous fun y : ℝ => (K, y) := by fun_prop
  obtain ⟨y, hy⟩ : (frontier ((fun y : ℝ => (K, y)) ⁻¹' C)).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨⟨0, h1 K 0 le_rfl⟩, fun h => ?_⟩
    have : per K + 1 ∈ (fun y : ℝ => (K, y)) ⁻¹' C := h ▸ mem_univ _
    exact h2 K _ (by linarith) this
  exact ⟨y, h3 _ (frontier_of_continuousAt hc.continuousAt hy) hK⟩

end Induction

end Geometry

/--
Resolved true: Akopyan, Avvakumov and Karasev proved that every convex body in the plane, in
particular every convex polygon, can be partitioned into `m` convex parts of equal areas and equal
perimeters for every `m ≥ 2` (`m = 1` is trivial). Source: Open Problem Garden, Convex 'Fair'
Partitions Of Convex Polygons (node 720; R. Nandakumar and N. Ramana Rao),
http://www.openproblemgarden.org/op/textbf_convex_fair_partitions_of_convex_polygons; resolution: A.
Akopyan, S. Avvakumov and R. Karasev, Convex fair partitions into an arbitrary number of pieces,
Adv. Math. 493 (2026), 110927, doi:10.1016/j.aim.2026.110927; arXiv:1804.03057, abstract and Theorem
1.1: any convex body in the plane can be partitioned into m convex parts of equal areas and
perimeters for any integer m ≥ 2 (previously known for prime powers),
https://doi.org/10.1016/j.aim.2026.110927.
-/
public theorem convexFairPartitionExists_holds : convexFairPartitionExists
    := by
  intro n hn P hP
  obtain ⟨S, rfl, hne⟩ := hP
  obtain ⟨y, Q, h1, h2, h3, h4, h5⟩ := good_all hn
    ⟨convexHull ℝ (S : Set E), convex_convexHull ℝ _, S.finite_toSet.isCompact_convexHull ℝ⟩ hne
  exact ⟨Q, h1, h2, h3, fun i j => (h4 i).trans (h4 j).symm, fun i j => (h5 i).trans (h5 j).symm⟩

end MathlibExt.Geometry.ConvexFairPartitionOpenGardenProblem720Wanted
