/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Irreducibility from degree plus five prime values

## References

* M. Filaseta, [*The Theory of Irreducible Polynomials*](https://people.math.sc.edu/filaseta/gradcourses/Math788F/Math788FDescription.pdf),
  MATH 788F, Fall 2009 course description, item 2.
-/

namespace Polynomial

private theorem level_bound {g : ℤ[X]} (hg : ¬IsUnit g) {a : ℤ} (ha : IsUnit a)
    (s : Finset ℤ) (hs : ∀ x ∈ s, g.eval x = a) : s.card ≤ g.natDegree := by
  have hne : g - C a ≠ 0 := fun e ↦ hg (sub_eq_zero.mp e ▸ ha.map C)
  have h : s.val ⊆ (g - C a).roots := by
    intro x hx; apply (mem_roots hne).mpr; simp [IsRoot, hs x hx]
  simpa only [natDegree_sub_C] using card_le_degree_of_subset_roots h

private theorem unit_bound {g : ℤ[X]} (hg : ¬IsUnit g) (s : Finset ℤ)
    (hs : ∀ x ∈ s, IsUnit (g.eval x)) : s.card ≤ g.natDegree + 2 := by
  let pos := s.filter fun x ↦ g.eval x = 1
  let neg := s.filter fun x ↦ ¬g.eval x = 1
  have hpos := level_bound hg isUnit_one pos fun x hx ↦ (Finset.mem_filter.mp hx).2
  have neg_one (x) (hx : x ∈ neg) : g.eval x = -1 :=
    (Int.isUnit_iff.mp (hs x (Finset.mem_filter.mp hx).1)).resolve_left (Finset.mem_filter.mp hx).2
  have hneg := level_bound hg (isUnit_one.neg) neg neg_one
  have hcard : pos.card + neg.card = s.card := s.card_filter_add_card_filter_not _
  by_cases d : g.natDegree ≤ 2
  · omega
  by_cases ep : pos.Nonempty
  · by_cases en : neg.Nonempty
    · obtain ⟨u, hu⟩ := ep; obtain ⟨v, hv⟩ := en
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := neg_one v hv
      have gap {x y : ℤ} (hx : g.eval x = 1) (hy : g.eval y = -1) :
          x ≤ y + 2 ∧ y ≤ x + 2 := by
        have hd := sub_dvd_eval_sub x y g
        rw [hx, hy] at hd
        have h := Nat.le_of_dvd (by decide : 0 < 2) (Int.natAbs_dvd_natAbs.mpr hd)
        omega
      have diam {x y : ℤ} (hx : x ∈ s) (hy : y ∈ s) : x ≤ y + 4 := by
        rcases Int.isUnit_iff.mp (hs x hx) with hx | hx <;>
          rcases Int.isUnit_iff.mp (hs y hy) with hy | hy
        · have := gap hx hv'; have := gap hy hv'; omega
        · have := gap hx hy; omega
        · have := gap hy hx; omega
        · have := gap hu' hx; have := gap hu' hy; omega
      have sn : s.Nonempty := ⟨u, (Finset.mem_filter.mp hu).1⟩
      let m := s.min' sn
      have hsub : s ⊆ Finset.Icc m (m + 4) := fun x hx ↦
        Finset.mem_Icc.mpr ⟨s.min'_le x hx, diam hx (s.min'_mem sn)⟩
      have lim := Finset.card_le_card hsub; rw [Int.card_Icc] at lim; omega
    · have := Finset.not_nonempty_iff_eq_empty.mp en; simp_all; omega
  · have := Finset.not_nonempty_iff_eq_empty.mp ep; simp_all; omega

/-- **Irreducibility from $n+5$ prime values.** An integer polynomial of degree $n$ that takes
prime values at $n+5$ distinct integers is irreducible in $\mathbb Z[X]$.

Source: M. Filaseta, [*The Theory of Irreducible
Polynomials*](https://people.math.sc.edu/filaseta/gradcourses/Math788F/Math788FDescription.pdf),
Fall 2009 course description, item 2. Allowing prime values up to sign is derived here. The
criterion is stated there without proof; the argument here is derived. -/
public theorem irreducible_of_degree_add_five_prime_values (f : ℤ[X]) (s : Finset ℤ)
    (hc : f.natDegree + 5 ≤ s.card) (hp : ∀ x ∈ s, Prime (f.eval x)) : Irreducible f := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h0 : f ≠ 0 := by rintro rfl; simpa using (hp u hu).ne_zero
  refine irreducible_iff.mpr ⟨fun h ↦ (hp u hu).not_isUnit (h.map (evalRingHom u)), ?_⟩
  intro g h he
  by_contra! H
  have hsplit (x : ℤ) (hx : x ∈ s) : IsUnit (g.eval x) ∨ IsUnit (h.eval x) :=
    (hp x hx).irreducible.isUnit_or_isUnit (by rw [he, eval_mul])
  classical
  have hg := unit_bound H.1 (s.filter fun x ↦ IsUnit (g.eval x))
    fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hh := unit_bound H.2 (s.filter fun x ↦ ¬IsUnit (g.eval x)) fun x hx ↦
    (hsplit x (Finset.mem_filter.mp hx).1).resolve_left (Finset.mem_filter.mp hx).2
  have sum := s.card_filter_add_card_filter_not (fun x ↦ IsUnit (g.eval x))
  have hgh : g * h ≠ 0 := he ▸ h0
  rw [he, natDegree_mul (left_ne_zero_of_mul hgh) (right_ne_zero_of_mul hgh)] at hc
  omega

end Polynomial
