/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.IntervalFusion
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Free

/-!
# A free family meeting every large coded tree

For a nonprincipal ultrafilter on the natural numbers, there is a family of sequences, each
consisting of basis letters on an ultrafilter-large set of coordinates. The sequences are
pairwise distinct modulo the ultrafilter and meet every rich tree at continuum many visits.
A tree is rich if it meets every ultrafilter class of generator sequences. Countably many
visited points suffice to meet every finite-prefix cylinder.

## References

* [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
  (§2, pp. 389–394, independent classes and separating trees)][hollandMeklerShelah1985].
-/

open Filter Set Cardinal
namespace MathlibExt.GroupTheory.FreeGroupOrderCarrier

open PiNat (cylinder)

/-- **Index of a tree visit.** A visit specifies a sequence of levels with finite fronts,
together with a binary stream distinguishing the visits to that tree. -/
public abbrev Visit := (ℕ → ℕ × Finset Carrier) × (ℕ → Fin 2)

/-- **A tree meeting every generator class.** For each sequence of basis letters the tree
contains a point agreeing with that sequence on a set belonging to the given ultrafilter. -/
@[expose] public def Rich (U : Ultrafilter ℕ) (T : ℕ → ℕ × Finset Carrier) : Prop :=
  ∀ r : (n : ℕ) → Fin (n+1), ∃ b ∈ treeSet T, ∀ᶠ j in (U : Filter ℕ), b j = FreeGroup.of (r j)

open IndependentSequences (mk_binary_stream)

private theorem encode_carrier : ∃ f : Carrier → (ℕ → ℕ), Function.Injective f := by
  choose e he using fun n ↦ exists_injective_nat (FreeGroup (Fin (n+1)))
  exact ⟨fun x n ↦ e n (x n), fun x y h ↦ funext fun n ↦ he n (congrFun h n)⟩

private theorem mk_visit_le : #Visit ≤ 𝔠 := by
  obtain ⟨f,hf⟩ := encode_carrier
  have hh := mk_le_of_injective (Finset.map_injective (⟨f,hf⟩ : Carrier ↪ (ℕ → ℕ)))
  rw [mk_finset_of_infinite (ℕ → ℕ), mk_arrow] at hh
  simp only [mk_nat, lift_id, aleph0_power_aleph0] at hh
  have hfront : #(ℕ × Finset Carrier) ≤ 𝔠 := by
    simpa only [mk_prod, lift_id, mk_nat, aleph0_mul_continuum] using
      (mul_le_mul_right hh ℵ₀ : ℵ₀ * #(Finset Carrier) ≤ ℵ₀ * 𝔠)
  have ht : #(ℕ → ℕ × Finset Carrier) ≤ 𝔠 := by
    simpa only [mk_arrow, lift_id, mk_nat, continuum_power_aleph0] using
      (power_le_power_right (c := ℵ₀) hfront)
  change #((ℕ → ℕ × Finset Carrier) × (ℕ → Fin 2)) ≤ 𝔠
  rw [mk_prod, lift_id, lift_id, mk_binary_stream]
  exact (mul_le_mul_left ht 𝔠).trans_eq continuum_mul_self

private theorem independent_letters : ∃ l : (ℕ → Fin 2) → (n : ℕ) → Fin (n+1),
    ∀ r s, r ≠ s → ∀ᶠ n in atTop, l r n ≠ l s n := by
  obtain ⟨v, _, hv, hw⟩ := IndependentSequences.exists_independent_in_cylinder 0 1
  choose l hl using fun r n ↦ hv r n (Nat.zero_le _)
  refine ⟨l, fun r s hrs ↦ ?_⟩
  have hdiv : FreeGroup.of r / FreeGroup.of s ≠ 1 :=
    fun h ↦ hrs (FreeGroup.of_injective (div_eq_one.mp h))
  filter_upwards [hw _ hdiv] with n hn he
  have hh : v r n = v s n := (hl r n).symm.trans ((congrArg FreeGroup.of he).trans (hl s n))
  exact hn (by simpa only [map_div, FreeGroup.lift_apply_of, div_eq_one] using hh)

private theorem pick_point {J : Type} (hJ : #J < 𝔠) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (T : ℕ → ℕ × Finset Carrier) (hr : Rich U T)
    (old : J → Carrier) : ∃ y ∈ treeSet T,
      (∀ᶠ n in (U : Filter ℕ), y n ∈ range FreeGroup.of) ∧
      ∀ j, ∀ᶠ n in (U : Filter ℕ), y n ≠ old j n := by
  classical
  obtain ⟨l, hl⟩ := independent_letters
  choose y htree hy using fun r ↦ hr (l r)
  have hsep (r s : ℕ → Fin 2) (hrs : r ≠ s) : ∀ᶠ n in (U : Filter ℕ), y r n ≠ y s n := by
    have htop : (U : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hU
    have h₁ := (hl r s hrs).filter_mono htop
    filter_upwards [h₁,hy r,hy s] with n hn ha hb
    rw [ha,hb]; exact FreeGroup.of_injective.ne hn
  by_contra h
  have bad (r : ℕ → Fin 2) : ∃ j, ∀ᶠ n in (U : Filter ℕ), y r n = old j n := by
    have hg : ∀ᶠ n in (U : Filter ℕ), y r n ∈ range FreeGroup.of :=
      (hy r).mono fun n hn ↦ ⟨l r n, hn.symm⟩
    by_contra! hn
    exact h ⟨y r, htree r, hg, hn⟩
  choose j hj using bad
  have hi : Function.Injective j := by
    intro r s he
    by_contra hne
    obtain ⟨n,hn,hr',hs'⟩ := ((hsep r s hne).and ((hj r).and (hj s))).exists
    exact hn (hr'.trans (he ▸ hs'.symm))
  exact hJ.not_ge (mk_binary_stream ▸ mk_le_of_injective hi)

/-- **A cylinder as a tree.** Every front repeats the same finite prefix. -/
@[expose] public def cylinderTree (k : ℕ) (p : Carrier) : ℕ → ℕ × Finset Carrier :=
  fun _ ↦ (k, {p})

/-- **The branches of a cylinder tree** are exactly the points with its prescribed prefix. -/
public theorem mem_cylinderTree {k : ℕ} {p x : Carrier} :
    x ∈ treeSet (cylinderTree k p) ↔ x ∈ cylinder p k := by simp [treeSet, cylinderTree]

/-- **Every finite-prefix cylinder meets every generator class** for a nonprincipal ultrafilter. -/
public theorem rich_cylinderTree {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (k : ℕ)
    (p : Carrier) : Rich U (cylinderTree k p) := by
  intro r
  let b (n : ℕ) := if n < k then p n else FreeGroup.of (r n)
  refine ⟨b, mem_cylinderTree.mpr (fun n hn ↦ by simp [b, hn]), ?_⟩
  have hk : ∀ᶠ n in (U : Filter ℕ), k ≤ n := hU (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop _)
  exact hk.mono fun n hn ↦ by simp [b, hn.not_gt]

/-- **Simultaneous selection of independent branches.** For a nonprincipal ultrafilter on the
natural numbers, there is a family of sequences which are basis letters on ultrafilter-large
sets, are pairwise distinct modulo the ultrafilter, and supply a branch for every binary-stream
visit to every rich tree. -/
public theorem exists_branch_basis {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) :
    ∃ v : Visit → Carrier, (∀ i, ∀ᶠ n in (U : Filter ℕ), v i n ∈ range FreeGroup.of) ∧
      (∀ i j, i ≠ j → ∀ᶠ n in (U : Filter ℕ), v i n ≠ v j n) ∧
      ∀ T, Rich U T → ∀ r, v (T, r) ∈ treeSet T := by
  classical
  obtain ⟨rel, ho, he⟩ := exists_ord_eq Visit
  have hsmall (i : Visit) : #({j : Visit // rel j i}) < 𝔠 := by
    rw [← Ordinal.card_typein (r := rel) i]
    exact (card_typein_lt i he).trans_le mk_visit_le
  let T (i : Visit) := if Rich U i.1 then i.1 else cylinderTree 0 1
  have ht (i : Visit) : Rich U (T i) := by
    by_cases h : Rich U i.1
    · simp [T, h]
    · simpa [T, h] using rich_cylinderTree hU 0 1
  let pick (i : Visit) (prev : ∀ j : Visit, rel j i → Carrier) :=
    (pick_point (hsmall i) U hU (T i) (ht i) (fun j ↦ prev j.val j.property)).choose
  let v : Visit → Carrier := ho.wf.fix pick
  have heq (i) : v i = pick i (fun j _ ↦ v j) := WellFounded.fix_eq _ _ _
  have spec (i : Visit) : v i ∈ treeSet (T i) ∧
      (∀ᶠ n in (U : Filter ℕ), v i n ∈ range FreeGroup.of) ∧
      ∀ j, rel j i → ∀ᶠ n in (U : Filter ℕ), v i n ≠ v j n := by
    have hs := (pick_point (hsmall i) U hU (T i) (ht i) (fun j ↦ v j.val)).choose_spec
    refine ⟨?_, ?_, fun j hj ↦ ?_⟩
    · rw [heq i]; exact hs.1
    · rw [heq i]; exact hs.2.1
    · rw [heq i]; exact hs.2.2 ⟨j,hj⟩
  refine ⟨v, fun i ↦ (spec i).2.1, ?_, ?_⟩
  · intro i j hij
    by_cases hr : rel i j
    · exact ((spec j).2.2 i hr).mono fun _ hne ↦ hne.symm
    · have hji : rel j i := by
        by_contra hn
        exact hij (Std.Trichotomous.trichotomous i j hr hn)
      exact (spec i).2.2 j hji
  · intro t h r
    simpa [T,h] using (spec (t,r)).1

/-- **Cardinal bounds for tree visits and dense-sequence codes.** There are at least continuum
many visits, while the set of sequences of ambient points has cardinality at most continuum. -/
public theorem code_cardinalities : 𝔠 ≤ #Visit ∧ #(ℕ → Carrier) ≤ 𝔠 := by
  have hi : Function.Injective (fun r : ℕ → Fin 2 ↦ (cylinderTree 0 1,r)) :=
    fun _ _ h ↦ congrArg Prod.snd h
  refine ⟨mk_binary_stream ▸ mk_le_of_injective hi, ?_⟩
  obtain ⟨f,hf⟩ := encode_carrier
  have hc := mk_le_of_injective hf
  rw [mk_arrow] at hc
  simp only [mk_nat, lift_id, aleph0_power_aleph0] at hc
  simpa only [mk_arrow,mk_nat,lift_id,continuum_power_aleph0] using
    (power_le_power_right (c := ℵ₀) hc)

/-- **A countable set of visits meeting all cylinders.** Fix a nonprincipal ultrafilter on the
natural numbers. If each visit to a rich tree lies in that tree, countably many visited points
suffice to meet every finite-prefix cylinder. -/
public theorem exists_dense_visits {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    (v : Visit → Carrier) (hit : ∀ T, Rich U T → ∀ r, v (T, r) ∈ treeSet T) :
    ∃ s : ℕ → Visit, ∀ m p, ∃ n, v (s n) ∈ cylinder p m := by
  obtain ⟨y,d,hD,_⟩ := IndependentSequences.exists_independent_dense_family
  obtain ⟨e,he⟩ := (countable_iff_exists_surjective (α := ℕ × ℕ)).mp inferInstance
  let s (n : ℕ) : Visit := (cylinderTree (e n).1 (y (d (e n).2)),fun _ ↦ 0)
  refine ⟨s,fun m p ↦ ?_⟩
  obtain ⟨k,hk⟩ := hD m (fun j ↦ p j.val)
  obtain ⟨n,hn⟩ := he (m,k)
  have h := mem_cylinderTree.mp (hit _ (rich_cylinderTree hU m (y (d k))) (fun _ ↦ 0))
  refine ⟨n, fun j hj ↦ ?_⟩
  have hv : v (s n) j = y (d k) j := by simpa [s, hn] using h j hj
  exact hv.trans (hk ⟨j, hj⟩)

end MathlibExt.GroupTheory.FreeGroupOrderCarrier
