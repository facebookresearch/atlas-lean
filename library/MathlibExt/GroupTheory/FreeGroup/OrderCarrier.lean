/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.IndependentSequences
public import MathlibExt.GroupTheory.FreeGroup.BiOrder
public import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Finite-prefix neighborhoods in the ordered product of free groups

The product of free groups of ranks $1,2,3,\ldots$ has a bi-invariant linear order whose open
intervals and finite-prefix cylinders give neighborhood bases at every point.

## References

* [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
  (§2, p. 389)][hollandMeklerShelah1985].
-/

namespace MathlibExt.GroupTheory.FreeGroupOrderCarrier

open PiNat (cylinder)

/-- **Ambient carrier.** The $n$th coordinate is the free group on $n+1$ letters, for
$n=0,1,\dots$. Group operations on the product are coordinatewise.

Source: [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
(§2, p. 389)][hollandMeklerShelah1985]. -/
public abbrev Carrier := (n : ℕ) → FreeGroup (Fin (n + 1))

/-- **A bi-order with a finite-prefix basis.** The product of free groups has a bi-invariant
linear order in which every open interval between distinct endpoints contains a finite-prefix
cylinder and every point in a cylinder has an open interval about it contained in that cylinder.

Source: [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
(§2, p. 389)][hollandMeklerShelah1985]. -/
public theorem exists_prefix_order : ∃ o : LinearOrder Carrier, IsBiInvariantOrder o ∧
    (∀ a b, o.lt a b → ∃ m p, ∀ q, q ∈ cylinder p m → o.lt a q ∧ o.lt q b) ∧
    (∀ m p, ∃ a b, o.lt a p ∧ o.lt p b ∧ ∀ q, o.lt a q → o.lt q b → q ∈ cylinder p m) ∧
    ∀ a p b, o.lt a p → o.lt p b → ∃ m, ∀ q, q ∈ cylinder p m → o.lt a q ∧ o.lt q b := by
  classical
  let F (n : ℕ) := FreeGroup (Fin (n + 1))
  have ho (n : ℕ) := FreeGroupBiOrder.freeGroup_isOrderable (Fin (n+1))
  let ord (n : ℕ) : LinearOrder (F n) := (ho n).choose
  have hb (n : ℕ) : IsBiInvariantOrder (ord n) := (ho n).choose_spec
  have hl (n : ℕ) : MulLeftMono (F n) :=
    ((isBiInvariantOrder_iff_mulLeftMono_mulRightMono (ord n)).mp (hb n)).1
  have hr (n : ℕ) : MulRightMono (F n) :=
    ((isBiInvariantOrder_iff_mulLeftMono_mulRightMono (ord n)).mp (hb n)).2
  have pos (n : ℕ) : ∃ v : F n, 1 < v := by
    rcases lt_or_gt_of_ne (α := F n) (FreeGroup.of_ne_one (0 : Fin (n+1))) with h | h
    · exact ⟨(FreeGroup.of (0 : Fin (n+1)))⁻¹, by simpa only [inv_one] using inv_lt_inv_iff.mpr h⟩
    · exact ⟨_, h⟩
  have upper (n : ℕ) (u : F n) : ∃ v : F n, u < v := by
    obtain ⟨a, ha⟩ := pos n
    exact ⟨u*a, by simpa using (mul_lt_mul_right ha u)⟩
  have lower (n : ℕ) (u : F n) : ∃ v : F n, v < u := by
    obtain ⟨a, ha⟩ := pos n
    have h : a⁻¹ < 1 := by simpa using (inv_lt_inv_iff.mpr ha)
    exact ⟨u*a⁻¹, by simpa using (mul_lt_mul_right h u)⟩
  let o : LinearOrder Carrier := (inferInstance : LinearOrder (Lex ((n : ℕ) → F n)))
  have lex (a b : Carrier) : o.lt a b ↔ ∃ i, a ∈ cylinder b i ∧ (ord i).lt (a i) (b i) := Iff.rfl
  refine ⟨o, ?_, ?_, ?_, ?_⟩
  · intro a b hab c
    rcases lt_or_eq_of_le (α := Lex ((n : ℕ) → F n)) hab with hlt | rfl
    · obtain ⟨i,hi,h⟩ := (lex a b).mp hlt
      exact ⟨@le_of_lt Carrier o.toPreorder _ _ ((lex _ _).mpr ⟨i,
          fun n hn ↦ congrArg (c n * ·) (hi n hn), mul_lt_mul_right h _⟩),
        @le_of_lt Carrier o.toPreorder _ _ ((lex _ _).mpr ⟨i,
          fun n hn ↦ congrArg (· * c n) (hi n hn), mul_lt_mul_left h _⟩)⟩
    · exact ⟨o.le_refl _, o.le_refl _⟩
  · intro a b h
    obtain ⟨k, hk, hlt⟩ := (lex _ _).mp h
    obtain ⟨v, hv⟩ := upper (k+1) (a (k+1))
    let p := Function.update a (k+1) v
    have hpa : p ∈ cylinder a (k+1) := PiNat.update_mem_cylinder a _ v
    refine ⟨k+2, p, fun q hq ↦ ⟨(lex _ _).mpr ⟨k+1, ?_, ?_⟩, (lex _ _).mpr ⟨k, ?_, ?_⟩⟩⟩
    · exact fun j hj ↦ (hpa j hj).symm.trans (hq j (by omega)).symm
    · have he := (hq (k+1) (by omega)).symm
      simpa [p, Function.update_self] using (hv.trans_eq (by simpa [p] using he))
    · exact fun j hj ↦ (hq j (by omega)).trans ((hpa j (by omega)).trans (hk j hj))
    · exact (hq k (by omega)).trans_lt ((hpa k (by omega)).trans_lt hlt)
  · intro m p
    obtain ⟨v, hv⟩ := lower m (p m)
    obtain ⟨w, hw⟩ := upper m (p m)
    let a := Function.update p m v
    let b := Function.update p m w
    have ha : a ∈ cylinder p m := PiNat.update_mem_cylinder p m v
    have hb : b ∈ cylinder p m := PiNat.update_mem_cylinder p m w
    refine ⟨a, b, (lex _ _).mpr ⟨m, ha, by simpa [a]⟩,
      (lex _ _).mpr ⟨m, (PiNat.mem_cylinder_comm p b m).mp hb, by simpa [b]⟩, ?_⟩
    intro q haq hqb j hj
    obtain ⟨i, hi, hil⟩ := (lex _ _).mp haq
    obtain ⟨k, hk, hkl⟩ := (lex _ _).mp hqb
    have pre (n : ℕ) (hn : n < m) : a n = b n :=
      (ha n hn).trans (hb n hn).symm
    have hm : m ≤ i := by
      by_contra! him
      rcases lt_trichotomy i k with h | rfl | h
      · exact hil.ne ((pre _ him).trans (hk i h).symm)
      · exact (hil.trans hkl).ne (pre _ him)
      · exact hkl.ne ((hi k h).symm.trans (pre k (h.trans him)))
    exact (hi j (hj.trans_le hm)).symm.trans (ha j hj)
  · intro a p b ha hb
    obtain ⟨i,hi,hl⟩ := (lex _ _).mp ha
    obtain ⟨j,hj,hr'⟩ := (lex _ _).mp hb
    refine ⟨max i j + 1, fun q hq ↦ ⟨(lex a q).mpr ⟨i,?_,?_⟩, (lex q b).mpr ⟨j,?_,?_⟩⟩⟩
    · exact fun t ht ↦ (hi t ht).trans (hq t (by omega)).symm
    · exact hl.trans_eq (hq i (by omega)).symm
    · exact fun t ht ↦ (hq t (by omega)).trans (hj t ht)
    · exact (hq j (by omega)).trans_lt hr'

end MathlibExt.GroupTheory.FreeGroupOrderCarrier
