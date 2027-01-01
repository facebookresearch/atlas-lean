/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.IntegralProjective.Tail
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Disjoint blocks of coordinates

Over a left Noetherian ring, a stable tail gives a sequence of functionals with
locally finite support. Their joint image contains the direct sum of countably
many copies of that ideal, even if they must vanish at a prescribed vector.
-/

noncomputable section

namespace IntegralProjective

open LinearMap

variable {R P : Type*} [Ring R] [AddCommGroup P] [Module R P]

private theorem bounded_lifts {M N ι : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [IsNoetherian R N]
    (c : M →ₗ[R] ι →₀ R) (g : M →ₗ[R] N) :
    ∃ W : Finset ι, ∀ z ∈ range g, ∃ y, g y = z ∧ (c y).support ⊆ W := by
  classical
  obtain ⟨m, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (range g))
  have h : ∀ j, a j ∈ range g := fun j => ha ▸ Submodule.subset_span (Set.mem_range_self j)
  choose w hw using fun j => mem_range.mp (h j)
  refine ⟨Finset.univ.biUnion fun j => (c (w j)).support, fun z hz => ?_⟩
  rw [← ha, Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨b, rfl⟩ := hz
  refine ⟨∑ j, b j • w j, by simp [map_sum, hw], ?_⟩
  intro i hi
  by_contra hn
  apply Finsupp.mem_support_iff.mp hi
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hz : c (w j) i = 0 := Finsupp.notMem_support_iff.mp fun hm =>
    hn (Finset.mem_biUnion.mpr ⟨j, hj, hm⟩)
  rw [map_smul, Finsupp.smul_apply, hz, smul_zero]

variable (s : P →ₗ[R] P →₀ R)

private def project (T : Finset P) : P →ₗ[R] T → R :=
  LinearMap.pi fun j => (Finsupp.lapply j.val).comp s

private def depends (T E : Finset P) (f : P →ₗ[R] R) : Prop :=
  ∀ x, (∀ i ∈ E, i ∉ T → s x i = 0) → f x = 0

variable [IsNoetherianRing R] {F : Finset P}
  (hF : ∀ H, F ⊆ H → tail s H = tail s F)

include hF in
private theorem block (T : Finset P) :
    ∃ (U : Finset P) (f : P →ₗ[R] R), T ⊆ U ∧ depends s T U f ∧
      ∀ a ∈ tail s F, ∃ y, f y = a ∧ (∀ i ∈ T, s y i = 0) ∧ (s y).support ⊆ U := by
  classical
  let K := ker (project s T)
  let image (f : P →ₗ[R] R) := range (f.domRestrict K)
  have := IsNoetherian.wellFoundedGT (R := R) (M := R)
  obtain ⟨f, ⟨E, hTE, hf⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (fun f => ∃ E, T ⊆ E ∧ depends s T E f) image
    ⟨0, T, Finset.Subset.refl T, fun _ _ => rfl⟩
  obtain ⟨W, hw⟩ := bounded_lifts (s.domRestrict K) (f.domRestrict K)
  refine ⟨E ∪ W, f, Finset.Subset.trans hTE Finset.subset_union_left,
    fun x hx => hf x fun i hi => hx i (Finset.mem_union_left _ hi), ?_⟩
  suffices tail s F ≤ image f by
    intro a ha
    obtain ⟨y, hy, hyW⟩ := hw a (this ha)
    exact ⟨y, hy, fun i hi => congrFun (mem_ker.mp y.property) ⟨i, hi⟩,
      Finset.Subset.trans hyW Finset.subset_union_right⟩
  obtain ⟨V, hv⟩ := bounded_lifts s (project s E)
  rw [← hF (F ∪ (E ∪ W ∪ V)) Finset.subset_union_left]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, hi, x, r, rfl⟩
  simp only [Finset.mem_union, not_or] at hi
  let g := f + ((Finsupp.lapply i).comp s).smulRight r
  have hg : ∀ y, g y = f y + s y i * r := fun _ => rfl
  have hfg : image f ≤ image g := by
    intro a ha
    obtain ⟨y, hy, hyW⟩ := hw a ha
    have hz : s y i = 0 := Finsupp.notMem_support_iff.mp fun h => hi.2.1.2 (hyW h)
    refine ⟨y, ?_⟩
    change g y = a
    change f y = a at hy
    rw [hg, hz, zero_mul, add_zero, hy]
  have hdep : depends s T (insert i E) g := by
    intro y h
    rw [hg, hf y (fun j hj => h j (Finset.mem_insert_of_mem hj)),
      h i (Finset.mem_insert_self ..) (fun hm => hi.2.1.1 (hTE hm)), zero_mul, zero_add]
  apply hmax (show ∃ E', T ⊆ E' ∧ depends s T E' g from
    ⟨_, fun _ hj => Finset.mem_insert_of_mem (hTE hj), hdep⟩) hfg
  obtain ⟨y, hy, hyV⟩ := hv _ (mem_range_self (project s E) x)
  have hzero : ∀ j ∈ E, s (x - y) j = 0 := by
    intro j hj
    have he : s y j = s x j := congrFun hy ⟨j, hj⟩
    rw [map_sub, Finsupp.sub_apply, he, sub_self]
  have hk : x - y ∈ K := mem_ker.mpr (funext fun j => hzero _ (hTE j.property))
  have hz : s y i = 0 := Finsupp.notMem_support_iff.mp fun h => hi.2.2 (hyV h)
  refine ⟨⟨x - y, hk⟩, ?_⟩
  change g (x - y) = _
  rw [hg, hf _ (fun j hj _ => hzero j hj), zero_add, map_sub, Finsupp.sub_apply, hz, sub_zero]

include hF in
private theorem sequence (v : P) :
    ∃ b : P →ₗ[R] ℕ →₀ R, b v = 0 ∧
      ∀ n, ∀ a ∈ tail s F, Finsupp.single n a ∈ range b := by
  classical
  choose next f hsub hdep hit using block s hF
  let T : ℕ → Finset P := Nat.rec (s v).support fun _ => next
  have hmono : Monotone T := monotone_nat_of_le_succ fun n => hsub (T n)
  have hsep {n m : ℕ} (h : n < m) : T (n + 1) ⊆ T m := hmono h
  let times (i : P) := {n | i ∈ T (n + 1) ∧ i ∉ T n}
  have ht (i : P) : (times i).Finite := by
    apply Set.Subsingleton.finite
    intro n hn m hm
    exact le_antisymm (le_of_not_gt fun h => hn.2 (hsep h hm.1))
      (le_of_not_gt fun h => hm.2 (hsep h hn.1))
  have hfin (x : P) : (Function.support fun n => f (T n) x).Finite := by
    apply ((s x).support.finite_toSet.biUnion (t := times) (fun i _ => ht i)).subset
    intro n hn
    by_contra h
    apply hn
    apply hdep
    intro i hi hni
    exact Finsupp.notMem_support_iff.mp fun hx => h (Set.mem_iUnion₂.mpr ⟨i, hx, hi, hni⟩)
  let b : P →ₗ[R] ℕ →₀ R :=
    { toFun := fun x => Finsupp.ofSupportFinite _ (hfin x)
      map_add' := fun x y => Finsupp.ext fun n => map_add (f (T n)) x y
      map_smul' := fun r x => Finsupp.ext fun n => map_smul (f (T n)) r x }
  refine ⟨b, Finsupp.ext fun n => ?_, fun n a ha => ?_⟩
  · exact hdep (T n) v fun i _ hi => Finsupp.notMem_support_iff.mp fun h =>
      hi (hmono (Nat.zero_le n) h)
  · obtain ⟨y, hy, hyT, hyU⟩ := hit (T n) a ha
    refine ⟨y, Finsupp.ext fun m => ?_⟩
    change f (T m) y = Finsupp.single n a m
    by_cases h : m = n
    · subst m
      rw [Finsupp.single_eq_same, hy]
    rw [Finsupp.single_eq_of_ne h]
    apply hdep
    intro i hi hni
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact hyT i (hsep hlt hi)
    · exact Finsupp.notMem_support_iff.mp fun h' => hni (hsep hgt (hyU h'))

include hF in
/-- If the tail stabilizes at `F` over a left Noetherian ring, there is a map to a
countable free module killing `v` whose image contains every vector with one
nonzero coordinate in that tail. We index coordinates by pairs of naturals. -/
public theorem exists_pairing (v : P) :
    ∃ b : P →ₗ[R] ℕ →₀ ℕ →₀ R, b v = 0 ∧
      ∀ n k, ∀ a ∈ tail s F, Finsupp.single n (Finsupp.single k a) ∈ range b := by
  obtain ⟨b, hb, hit⟩ := sequence s hF v
  let e : (ℕ →₀ R) ≃ₗ[R] ℕ →₀ ℕ →₀ R :=
    (Finsupp.domLCongr Nat.pairEquiv.symm).trans (Finsupp.curryLinearEquiv R)
  refine ⟨e.toLinearMap.comp b, by simp [hb], fun n k a ha => ?_⟩
  obtain ⟨x, hx⟩ := hit (Nat.pairEquiv (n, k)) a ha
  refine ⟨x, ?_⟩
  change ((Finsupp.domLCongr Nat.pairEquiv.symm) (b x)).curry = _
  rw [hx, Finsupp.domLCongr_single, Equiv.symm_apply_apply, Finsupp.curry_single]

end IntegralProjective
