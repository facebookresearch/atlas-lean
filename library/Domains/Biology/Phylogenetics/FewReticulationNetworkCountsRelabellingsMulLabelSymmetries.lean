/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup

/-!
# Labellings against label symmetries

The theorem `relabellings_mul_labelSymmetries` gives the orbit–stabilizer identity for leaf
relabellings of a binary phylogenetic network and proves that the number of label symmetries
is a power of two.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Digraph.SecondNeighborhood (outDegree)

section Helpers

variable {m ℓ : ℕ} (p : LeafLabelled m ℓ)

/-- The label permutations that can be undone by a rooted graph automorphism. -/
private def labelSymmetrySubgroup : Subgroup (Equiv.Perm (Fin ℓ)) where
  carrier := {π | ∃ e : Equiv.Perm (Fin m), e p.val.2.1 = p.val.2.1 ∧
    (∀ i, e (p.val.2.2 (π i)) = p.val.2.2 i) ∧
    ∀ u v, p.val.1.Adj u v ↔ p.val.1.Adj (e u) (e v)}
  one_mem' := ⟨1, rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩
  mul_mem' := by
    rintro π σ ⟨e, her, heL, he⟩ ⟨f, hfr, hfL, hf⟩
    refine ⟨f * e, ?_, ?_, fun u v => (he u v).trans (hf (e u) (e v))⟩
    · simp only [Equiv.Perm.mul_apply, her, hfr]
    · intro i
      simp only [Equiv.Perm.mul_apply, heL, hfL]
  inv_mem' := by
    rintro π ⟨e, hr, hL, he⟩
    refine ⟨e.symm, e.symm_apply_eq.mpr hr.symm, ?_, ?_⟩
    · intro i
      exact e.symm_apply_eq.mpr (by simpa using (hL (π.symm i)).symm)
    · intro u v
      simpa using (he (e.symm u) (e.symm v)).symm

/-- Inverting the relabelling permutations identifies their classes with left cosets. -/
private theorem relabellings_eq_index : relabellings p = (labelSymmetrySubgroup p).index := by
  unfold relabellings Subgroup.index
  apply Nat.card_congr
  refine Quot.congr (Equiv.inv _) (fun π σ => ?_)
  change _ ↔ QuotientGroup.leftRel (labelSymmetrySubgroup p) π⁻¹ σ⁻¹
  rw [QuotientGroup.leftRel_apply, inv_inv]
  constructor
  · rintro ⟨e, hr, hL, he⟩
    refine ⟨e, hr, fun i => ?_, he⟩
    have h := hL (σ.symm i)
    change e (p.val.2.2 (π (σ.symm i))) = p.val.2.2 (σ (σ.symm i)) at h
    rwa [σ.apply_symm_apply] at h
  · rintro ⟨e, hr, hL, he⟩
    refine ⟨e, hr, fun i => ?_, he⟩
    have h := hL (σ i)
    change e (p.val.2.2 (π (σ.symm (σ i)))) = p.val.2.2 (σ i) at h
    rwa [σ.symm_apply_apply] at h

/-- The square of a permutation preserving adjacency and fixing a vertex of out-degree
at most two fixes each of its children. -/
private theorem sq_apply_of_adj {V : Type*} [Finite V] {G : Digraph V} {e : Equiv.Perm V}
    (he : ∀ u v, G.Adj u v ↔ G.Adj (e u) (e v)) {u v : V}
    (hu : e u = u) (hdegree : outDegree G u ≤ 2) (huv : G.Adj u v) :
    (e ^ 2) v = v := by
  let childrenPerm : Equiv.Perm {w // G.Adj u w} :=
    e.subtypeEquiv fun w => by simpa only [hu] using he u w
  have hcard : Nat.card (Equiv.Perm {w // G.Adj u w}) ∣ 2 := by
    rw [Nat.card_perm]
    exact Nat.factorial_dvd_factorial hdegree
  have hsq : childrenPerm ^ 2 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard childrenPerm).trans hcard)
  have h := congrArg (fun f : Equiv.Perm {w // G.Adj u w} => (f ⟨v, huv⟩).val) hsq
  simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.subtypeEquiv_apply,
    childrenPerm] using h

/-- A root-fixing automorphism of a finite rooted digraph of out-degree at most two has
order dividing a power of two. -/
private theorem exists_pow_pow_eq_one {V : Type*} [Finite V] {G : Digraph V} {r : V}
    (hreach : ∀ v, Relation.ReflTransGen G.Adj r v) (hdegree : ∀ u, outDegree G u ≤ 2)
    {e : Equiv.Perm V} (hr : e r = r) (he : ∀ u v, G.Adj u v ↔ G.Adj (e u) (e v)) :
    ∃ n : ℕ, e ^ (2 ^ n) = 1 := by
  let := Fintype.ofFinite V
  have hpow (k : ℕ) (u v : V) : G.Adj u v ↔ G.Adj ((e ^ k) u) ((e ^ k) v) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', Equiv.Perm.mul_apply, ← he, ← ih]
  have hfix (v : V) : ∃ n : ℕ, (e ^ (2 ^ n)) v = v := by
    induction hreach v with
    | refl => exact ⟨0, by simpa using hr⟩
    | @tail u v _ huv ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [pow_succ (2 : ℕ), pow_mul]
      exact sq_apply_of_adj (hpow _) hn (hdegree u) huv
  -- The largest exponent needed for any vertex works for all vertices.
  choose depth hdepth using hfix
  refine ⟨Finset.univ.sup depth, Equiv.ext fun v => ?_⟩
  change (e ^ (2 ^ Finset.univ.sup depth)) v = v
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := depth) (Finset.mem_univ v))
  rw [hk, pow_add (2 : ℕ), pow_mul, Equiv.Perm.coe_pow]
  exact Function.iterate_fixed (hdepth v) (2 ^ k)

/-- Every label symmetry has power-of-two order because a witnessing automorphism does. -/
private theorem labelSymmetrySubgroup_isPGroup (hp : IsNetwork p.val.1 p.val.2.1) :
    IsPGroup 2 (labelSymmetrySubgroup p) := by
  intro π
  obtain ⟨e, hr, hL, he⟩ := π.property
  have hdegree (u : Fin m) : outDegree p.val.1 u ≤ 2 := by
    by_cases hu : u = p.val.2.1
    · simp [hu, hp.2.2.2.1]
    · rcases hp.2.2.2.2 u hu with ⟨_, h | h⟩ | ⟨_, h⟩ <;> simp [h]
  obtain ⟨n, hn⟩ := exists_pow_pow_eq_one hp.2.1 hdegree hr he
  have hiter (k : ℕ) (i : Fin ℓ) :
      (e ^ k) (p.val.2.2 ((π.val ^ k) i)) = p.val.2.2 i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ e, pow_succ' π.val, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hL, ih]
  refine ⟨n, Subtype.ext (Equiv.ext fun i => p.2.1 ?_)⟩
  simpa only [Subgroup.coe_pow, Subgroup.coe_one, hn, Equiv.Perm.one_apply] using hiter (2 ^ n) i

end Helpers

/-- **Labellings against label symmetries** (Fuchs, Gittenberger and Mansouri, Appendix, the
Burnside step). For a network with $\ell$ labelled leaves, the number of leaf-labelled networks
its relabellings give, times the number of permutations of the labels that leave it unchanged,
is $\ell!$; that second number, the order of the stabilizer, is a power of two. The first
conjunct holds of any leaf-labelled digraph; the second needs the network, whose vertices have
at most two children. This is not the source's theorem, which identifies the exponent with the
number $f$ of independent vertices and independent pairs of vertices.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Appendix, the Burnside identity $|P(N)| = \ell!/|F(\tilde N)|$ and the Theorem's
$|F(\tilde N)| = 2^f$, of which the two-power order alone is stated here; the source does not
state these two steps separately. -/
public theorem relabellings_mul_labelSymmetries {m ℓ : ℕ} (p : LeafLabelled m ℓ)
    (hp : IsNetwork p.val.1 p.val.2.1) :
    relabellings p * labelSymmetries p = ℓ.factorial ∧
      ∃ f : ℕ, labelSymmetries p = 2 ^ f
    := by
  change relabellings p * Nat.card (labelSymmetrySubgroup p) = ℓ.factorial ∧
    ∃ f : ℕ, Nat.card (labelSymmetrySubgroup p) = 2 ^ f
  constructor
  · rw [relabellings_eq_index, Subgroup.index_mul_card, Nat.card_perm, Nat.card_fin]
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact IsPGroup.iff_card.mp (labelSymmetrySubgroup_isPGroup p hp)

end WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted
