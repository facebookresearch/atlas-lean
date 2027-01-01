/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Finset.Sym
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Standard basis vectors in the flats of `ι → K`

Let `K` be a division ring, `ι` a finite type and `V` a subspace of `ι → K`. The flat `γ + V`
contains at most `finrank V + 1` of the standard basis vectors `e_k`, since the differences
`e_k - e_{k₀}` with one of them are linearly independent vectors of `V`. For a linear order of
`ι`, at most `C(finrank V + 1, 2)` pairs `k < a` have `e_k - e_a ∈ V`: the relation
`e_k - e_a ∈ V` is an equivalence on the coordinates, at most `finrank V` coordinates are not
the least of their class, and the larger coordinate of each such pair is one of them.

## Main results

* `AffineFlat.card_single_sub_mem_le`: the flat `γ + V` contains at most `finrank V + 1`
  standard basis vectors.
* `AffineFlat.card_pairs_sub_mem_le`: at most `C(finrank V + 1, 2)` pairs `k < a` have
  `e_k - e_a ∈ V`.
-/

@[expose] public section

namespace AffineFlat

open Finset Module

section BasisVectors

variable {K ι : Type*} [DivisionRing K] [Fintype ι] [DecidableEq ι]

/-- The flat `γ + V` of `ι → K` contains at most `finrank V + 1` standard basis vectors. -/
theorem card_single_sub_mem_le (V : Submodule K (ι → K)) [DecidablePred (· ∈ V)] (γ : ι → K) :
    (univ.filter fun k => Pi.single k (1 : K) - γ ∈ V).card ≤ finrank K V + 1 := by
  set A := univ.filter fun k => Pi.single k (1 : K) - γ ∈ V
  rcases A.eq_empty_or_nonempty with h | ⟨k₀, hk₀⟩
  · rw [h, Finset.card_empty]
    exact Nat.zero_le _
  have hmem : ∀ k ∈ A, Pi.single k (1 : K) - γ ∈ V := fun k hk => (Finset.mem_filter.1 hk).2
  let v : A.erase k₀ → V := fun k => ⟨Pi.single (k : ι) 1 - Pi.single k₀ 1, by
    have h := V.sub_mem (hmem k (Finset.mem_of_mem_erase k.2)) (hmem k₀ hk₀)
    rwa [sub_sub_sub_cancel_right] at h⟩
  have hli : LinearIndependent K v := by
    refine LinearIndependent.of_comp V.subtype ?_
    rw [linearIndependent_iff']
    intro t g hg k hk
    have h := congr_fun hg (k : ι)
    have hk0 : (k : ι) ≠ k₀ := Finset.ne_of_mem_erase k.2
    simp only [v, Function.comp_apply, Submodule.subtype_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.single_apply, hk0, ite_false, sub_zero, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Pi.zero_apply, Subtype.coe_inj] at h
    rwa [Finset.sum_ite_eq, ite_eq_left hk] at h
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at hcard
  rw [← Finset.card_erase_add_one hk₀]
  omega

end BasisVectors

section Pairs

variable {K ι : Type*} [DivisionRing K] [Fintype ι] [LinearOrder ι]

namespace Internal

/-- Two coordinates are related when `e_k - e_a ∈ V`. -/
private def Rel (V : Submodule K (ι → K)) (k a : ι) : Prop :=
  Pi.single k (1 : K) - Pi.single a 1 ∈ V

omit [Fintype ι] in
/-- The relation is reflexive. -/
private theorem rel_refl (V : Submodule K (ι → K)) (k : ι) : Rel V k k := by
  simp [Rel]

omit [Fintype ι] in
/-- The relation is symmetric. -/
private theorem rel_symm {V : Submodule K (ι → K)} {k a : ι} (h : Rel V k a) : Rel V a k := by
  have := V.neg_mem h
  rwa [neg_sub] at this

omit [Fintype ι] in
/-- The relation is transitive. -/
private theorem rel_trans {V : Submodule K (ι → K)} {k a b : ι} (h₁ : Rel V k a)
    (h₂ : Rel V a b) : Rel V k b := by
  have := V.add_mem h₁ h₂
  rwa [sub_add_sub_cancel] at this

open scoped Classical in
/-- The least coordinate related to `k`. -/
private noncomputable def rep (V : Submodule K (ι → K)) (k : ι) : ι :=
  (univ.filter fun a => Rel V a k).min' ⟨k, Finset.mem_filter.2 ⟨mem_univ _, rel_refl V k⟩⟩

/-- `rep k` is related to `k`. -/
private theorem rel_rep (V : Submodule K (ι → K)) (k : ι) : Rel V (rep V k) k := by
  classical
  unfold rep
  exact (Finset.mem_filter.1 (Finset.min'_mem (univ.filter fun a => Rel V a k) _)).2

/-- `rep k` is at most every coordinate related to `k`. -/
private theorem rep_le {V : Submodule K (ι → K)} {k a : ι} (h : Rel V a k) : rep V k ≤ a := by
  classical
  unfold rep
  exact Finset.min'_le (univ.filter fun b => Rel V b k) a (Finset.mem_filter.2 ⟨mem_univ _, h⟩)

/-- Related coordinates have the same `rep`. -/
private theorem rep_eq {V : Submodule K (ι → K)} {k a : ι} (h : Rel V k a) :
    rep V k = rep V a :=
  le_antisymm (rep_le (rel_trans (rel_rep V a) (rel_symm h)))
    (rep_le (rel_trans (rel_rep V k) h))

open scoped Classical in
/-- At most `finrank V` coordinates differ from their `rep`. -/
private theorem card_nonrep_le (V : Submodule K (ι → K)) :
    (univ.filter fun k => rep V k ≠ k).card ≤ finrank K V := by
  set N := univ.filter fun k => rep V k ≠ k
  have hN : ∀ k ∈ N, rep V k ≠ k := fun k hk => (Finset.mem_filter.1 hk).2
  -- no coordinate of `N` is the `rep` of another one
  have hrep : ∀ k ∈ N, ∀ a : ι, rep V a ≠ k := fun k hk a ha => by
    have h1 : rep V (rep V a) = rep V a := rep_eq (rel_rep V a)
    rw [ha] at h1
    exact hN k hk h1
  let v : N → V := fun k => ⟨Pi.single (k : ι) 1 - Pi.single (rep V k) 1,
    rel_symm (rel_rep V k)⟩
  have hli : LinearIndependent K v := by
    refine LinearIndependent.of_comp V.subtype ?_
    rw [linearIndependent_iff']
    intro t g hg k hk
    have h := congr_fun hg (k : ι)
    simp only [v, Function.comp_apply, Submodule.subtype_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub, mul_ite, mul_one,
      mul_zero, Pi.zero_apply, Subtype.coe_inj, Finset.sum_sub_distrib] at h
    have h0 : ∑ x ∈ t, (if (k : ι) = rep V x then g x else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => hrep k k.2 x hx.symm
    rwa [h0, sub_zero, Finset.sum_ite_eq, ite_eq_left hk] at h
  have hcard := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe] at hcard

end Internal

/-- At most `C(finrank V + 1, 2)` pairs `k < a` of coordinates have `e_k - e_a ∈ V`. -/
theorem card_pairs_sub_mem_le (V : Submodule K (ι → K)) [DecidablePred (· ∈ V)] :
    (univ.filter fun p : ι × ι => p.1 < p.2 ∧ Pi.single p.1 (1 : K) - Pi.single p.2 1 ∈ V).card
      ≤ (finrank K V + 1).choose 2 := by
  set N := univ.filter fun k => Internal.rep V k ≠ k
  set P := univ.filter fun p : ι × ι => p.1 < p.2 ∧ Pi.single p.1 (1 : K) - Pi.single p.2 1 ∈ V
  -- the larger coordinate of a pair is never a `rep`
  have hsnd : ∀ p ∈ P, p.2 ∈ N := fun p hp => by
    obtain ⟨-, hlt, hrel⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨mem_univ _, fun h => ?_⟩
    have := Internal.rep_le (V := V) hrel
    rw [h] at this
    exact absurd hlt (not_lt.2 this)
  let f : ι × ι → Sym2 ι := fun p => if p.1 ∈ N then s(p.1, p.2) else s(p.2, p.2)
  have hmaps : Set.MapsTo f P N.sym2 := fun p hp => by
    simp only [f]
    split_ifs with h
    · exact Finset.mk_mem_sym2_iff.2 ⟨h, hsnd p hp⟩
    · exact Finset.mk_mem_sym2_iff.2 ⟨hsnd p hp, hsnd p hp⟩
  have hinj : Set.InjOn f P := fun p hp p' hp' hpp => by
    obtain ⟨-, hlt, hrel⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, hlt', hrel'⟩ := Finset.mem_filter.1 hp'
    simp only [f] at hpp
    split_ifs at hpp with h h' h'
    · rcases Sym2.eq_iff.1 hpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact absurd (h1 ▸ h2 ▸ hlt) (not_lt.2 hlt'.le)
    · rcases Sym2.eq_iff.1 hpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hlt.ne
      · exact absurd (h1.trans h2.symm) hlt.ne
    · rcases Sym2.eq_iff.1 hpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h1.symm.trans h2) hlt'.ne
      · exact absurd (h2.symm.trans h1) hlt'.ne
    · have e1 : Internal.rep V p.1 = p.1 := by simpa [N] using h
      have e2 : Internal.rep V p'.1 = p'.1 := by simpa [N] using h'
      have hq : p.2 = p'.2 := by
        rcases Sym2.eq_iff.1 hpp with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1
      have hp1 : p.1 = p'.1 := by
        rw [← e1, ← e2, Internal.rep_eq hrel, Internal.rep_eq hrel', hq]
      exact Prod.ext hp1 hq
  calc P.card ≤ N.sym2.card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = (N.card + 1).choose 2 := Finset.card_sym2 N
    _ ≤ (finrank K V + 1).choose 2 :=
        Nat.choose_le_choose 2 (Nat.add_le_add_right (Internal.card_nonrep_le V) 1)

end Pairs

end AffineFlat
