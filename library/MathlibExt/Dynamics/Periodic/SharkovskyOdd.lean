/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Periodic.SharkovskyOrbit

/-!
# Odd periods and a two-cycle

The lower point of a two-cycle lies to the left of a fixed point.
For a larger odd target n,
take the leftmost point of the segment with any odd return time at most n.
If its minimal period were shorter, two extra iterates would force another
such return strictly to its left. This excludes every proper divisor at once.

## References

* B.-S. Du, [A Simple Proof of Sharkovsky's Theorem Revisited](https://arxiv.org/abs/math/0606280)
  (2006), Lemma 1 and Theorems 2–4.
-/

open Set Function
namespace MathlibExt.Dynamics.Sharkovsky

variable {I : Set ℝ} [I.OrdConnected] {f g : I → I}
variable {a b c d x y z : I} {m n : ℕ}

/-- A left-hand segment on which the square moves strictly to the left except at its
two-periodic endpoint. Its other endpoint maps into the original orbit. -/
public lemma descending_segment (hf : Continuous f) (hp : HasPeriod f m) (hm : 2 < m) :
    ∃ y v : I, y < v ∧ f^[2] y = y ∧ y < f y ∧
      (∀ t ∈ Ioc y v, f^[2] t < t) ∧ minimalPeriod f (f v) = m := by
  obtain ⟨l, v, z, hl, hvz, hz, hzv, hv, hpv, hl'⟩ := orbit_seed hf hp hm
  obtain ⟨y, hy, hfix, hs⟩ := last_crossing (hf.iterate 2) continuous_id hl hl' hv
  change f^[2] y = y at hfix
  have hyv := hy.2
  refine ⟨y, v, hyv, hfix, ?_, hs, hpv⟩
  by_contra! h
  obtain ⟨t, ht, he⟩ := crossing (continuous_const (y := z)) hf hyv.le
    (h.trans (hyv.trans hvz).le) hzv.le
  change z = f t at he
  have ht' : f^[2] t ≤ t := by
    rcases ht.1.eq_or_lt with rfl | hyt
    · exact hfix.le
    · exact (hs t ⟨hyt, ht.2⟩).le
  change f (f t) ≤ t at ht'
  rw [← he, hz] at ht'
  exact (ht.2.trans_lt hvz).not_ge ht'

/-- Every period greater than one forces a two-cycle. -/
public lemma period_two (hf : Continuous f) (hp : HasPeriod f m) (hm : 1 < m) :
    HasPeriod f 2 := by
  by_cases h : m = 2
  · rwa [← h]
  obtain ⟨y, _, _, hy, hy', _⟩ := descending_segment hf hp (by omega)
  have hper : IsPeriodicPt f 2 y := hy
  have hne : minimalPeriod f y ≠ 1 := fun e =>
    hy'.ne' (minimalPeriod_eq_one_iff_isFixedPt.mp e)
  have hpos := hper.minimalPeriod_pos zero_lt_two
  have hle := hper.minimalPeriod_le zero_lt_two
  exact ⟨y, by omega⟩

omit [I.OrdConnected] in
/-- A point on the lower side of a two-cycle moves up after every odd number of steps. -/
private lemma odd_step (hy : f^[2] y = y) (hy' : y < f y) (ho : m % 2 = 1) :
    y < f^[m] y := by
  have h := (show IsPeriodicPt f 2 y from hy).iterate_mod_apply m
  rw [ho] at h
  rw [← h]
  exact hy'

/-- Realize every larger odd period without assuming that the initial odd period was least
among the odd periods of the map. -/
public lemma larger_odd (hf : Continuous f) (hp : HasPeriod f m) (hm : 1 < m)
    (hmo : m % 2 = 1) (hn : m < n) (hno : n % 2 = 1) : HasPeriod f n := by
  obtain ⟨y, v, hyv, hy, hy', hs, hpv⟩ := descending_segment hf hp (by omega)
  let A := Iic n ∩ {j : ℕ | j % 2 = 1}
  let S := ⋃ j ∈ A, {x : I | f^[j] x = x}
  have hA : A.Finite := (finite_Iic n).inter_of_left _
  have hc : IsClosed S := hA.isClosed_biUnion fun j _ =>
    isClosed_eq (hf.iterate j) continuous_id
  have hv : f^[m + 2] v < v := by
    have hper : f^[m] (f v) = f v := hpv ▸ iterate_minimalPeriod
    rw [iterate_succ_apply', iterate_succ_apply, hper]
    exact hs v ⟨hyv, le_rfl⟩
  have ha : m + 2 ∈ A := ⟨show m + 2 ≤ n by omega, show (m + 2) % 2 = 1 by omega⟩
  obtain ⟨w, hw, hw'⟩ := crossing (hf.iterate (m + 2)) continuous_id hyv.le
    (odd_step hy hy' ha.2).le hv.le
  have hne : (Icc y v ∩ S).Nonempty := ⟨w, hw, mem_iUnion₂.mpr ⟨_, ha, hw'⟩⟩
  obtain ⟨x, hx, hmin⟩ := ((compact_segment y v).inter_right hc).exists_isLeast hne
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx.2
  have hko : k % 2 = 1 := hk.2
  have hper : IsPeriodicPt f k x := hxk
  have hyx : y < x := lt_of_le_of_ne hx.1.1 (by
    rintro rfl
    exact (odd_step hy hy' hko).ne' hper.eq)
  have hd : minimalPeriod f x % 2 = 1 := by
    by_contra h
    have hdvd : 2 ∣ minimalPeriod f x := by omega
    have := hdvd.trans hper.minimalPeriod_dvd
    omega
  have hdle : minimalPeriod f x ≤ n :=
    (hper.minimalPeriod_le (by omega)).trans hk.1
  refine ⟨x, hdle.antisymm ?_⟩
  by_contra! hshort
  let j := minimalPeriod f x + 2
  have hj : j ∈ A := ⟨show j ≤ n by unfold j; omega, show j % 2 = 1 by unfold j; omega⟩
  have hx' : f^[j] x < x := by
    unfold j
    rw [Nat.add_comm, iterate_add_apply, iterate_minimalPeriod]
    exact hs x ⟨hyx, hx.1.2⟩
  obtain ⟨u, hu, hu'⟩ := crossing (hf.iterate j) continuous_id hyx.le
    (odd_step hy hy' hj.2).le hx'.le
  have hxu : x ≤ u := hmin ⟨⟨hu.1, hu.2.trans hx.1.2⟩, mem_iUnion₂.mpr ⟨_, hj, hu'⟩⟩
  have he := hu.2.antisymm hxu
  subst u
  exact hx'.ne hu'

end MathlibExt.Dynamics.Sharkovsky
