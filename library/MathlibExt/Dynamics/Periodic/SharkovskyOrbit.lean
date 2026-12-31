/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Periodic.SharkovskyCrossing

/-!
# A crossing in a finite periodic orbit

For a nontrivial orbit, take the rightmost point moving to the right and its
successor in spatial order. Their images cross in the reverse order. The left
endpoint needed in the subsequent intermediate-value arguments comes from
the finite orbit itself. The ambient interval need not have a least element.

## References

* B.-S. Du, [A Simple Proof of Sharkovsky's Theorem Revisited](https://arxiv.org/abs/math/0606280)
  (2006), Lemma 1 and Theorems 2–4.
-/

open Set Function
namespace MathlibExt.Dynamics.Sharkovsky

variable {I : Set ℝ} {f g : I → I}
variable {a b c d x y z : I} {m n : ℕ}

/-- Adjacent orbit points moving across each other, with the leftmost orbit point. -/
public lemma orbit_crossing (hp : HasPeriod f m) (hm : 1 < m) :
    ∃ l a b : I, l ≤ a ∧ a < b ∧ b ≤ f a ∧ f b ≤ a ∧
      minimalPeriod f b = m ∧ l ≤ f^[2] l := by
  obtain ⟨x, hx⟩ := hp
  have hpos := Nat.zero_lt_of_lt hm
  have hper : IsPeriodicPt f m x := hx ▸ isPeriodicPt_minimalPeriod f x
  let P := Set.range (fun n : ℕ => f^[n] x)
  have hP : P.Finite := by
    refine ((Set.finite_Iio m).image (fun n : ℕ => f^[n] x)).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i % m, Nat.mod_lt _ hpos, hper.iterate_mod_apply i⟩
  have hperiod : ∀ t ∈ P, minimalPeriod f t = m := by
    rintro _ ⟨i, rfl⟩
    exact (minimalPeriod_apply_iterate (mk_mem_periodicPts hpos hper) i).trans hx
  have hmove : ∀ t ∈ P, f t ≠ t := by
    intro t ht hfix
    have h := (minimalPeriod_eq_one_iff_isFixedPt.mpr (show IsFixedPt f t from hfix))
    rw [hperiod t ht] at h
    exact hm.ne' h
  have hnext : ∀ t ∈ P, f t ∈ P := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i + 1, iterate_succ_apply' f i x⟩
  obtain ⟨l, hl, hleast⟩ := hP.isCompact.exists_isLeast ⟨x, 0, rfl⟩
  have hl' := lt_of_le_of_ne (hleast (hnext l hl)) (hmove l hl).symm
  obtain ⟨a, ha, ha'⟩ := (hP.inter_of_left {t | t < f t}).isCompact.exists_isGreatest
    ⟨l, hl, hl'⟩
  obtain ⟨b, hb, hb'⟩ := (hP.inter_of_left (Ioi a)).isCompact.exists_isLeast
    ⟨f a, hnext a ha.1, ha.2⟩
  have hab : a < b := hb.2
  have hfb : f b ≤ a := by
    by_contra! h
    have h' := lt_of_le_of_ne (hb' ⟨hnext b hb.1, h⟩) (hmove b hb.1).symm
    exact hab.not_ge (ha' ⟨hb.1, h'⟩)
  exact ⟨l, a, b, hleast ha.1, hab, hb' ⟨hnext a ha.1, ha.2⟩,
    hfb, hperiod b hb.1, hleast (hnext _ (hnext l hl))⟩

variable [I.OrdConnected]

/-- A continuous interval map with any positive period has a fixed point. -/
public lemma fixed_period (hf : Continuous f) (hp : HasPeriod f m) (hm : 0 < m) :
    HasPeriod f 1 := by
  by_cases h : m = 1
  · rwa [← h]
  obtain ⟨_, a, b, _, hab, hab', hba, _⟩ := orbit_crossing hp (by omega)
  obtain ⟨z, _, hz⟩ := crossing hf continuous_id hab.le (hab.le.trans hab')
    (hba.trans hab.le)
  exact ⟨z, minimalPeriod_eq_one_iff_isFixedPt.mpr hz⟩

/-- A preimage on the left of a fixed point whose image belongs to the given orbit. -/
public lemma orbit_seed (hf : Continuous f) (hp : HasPeriod f m) (hm : 2 < m) :
    ∃ l v z : I, l ≤ v ∧ v < z ∧ f z = z ∧ z < f v ∧ f^[2] v < v ∧
      minimalPeriod f (f v) = m ∧ l ≤ f^[2] l := by
  obtain ⟨l, a, b, hla, hab, hab', hba, hper, hlo⟩ := orbit_crossing hp (by omega)
  obtain ⟨z, hz, hfix⟩ := crossing hf continuous_id hab.le (hab.le.trans hab')
    (hba.trans hab.le)
  change f z = z at hfix
  have hzb : z < b := lt_of_le_of_ne hz.2 (by
    rintro rfl
    exact hab.not_ge (hfix ▸ hba))
  obtain ⟨v, hv, hvb⟩ := crossing hf (continuous_const (y := b)) hz.1 hab'
    (hfix.le.trans hzb.le)
  change f v = b at hvb
  have hvz : v < z := lt_of_le_of_ne hv.2 (by
    rintro rfl
    exact hzb.ne (hfix.symm.trans hvb))
  have hlt : f^[2] v < v := by
    have hle : f^[2] v ≤ v := by
      change f (f v) ≤ v
      rw [hvb]
      exact hba.trans hv.1
    refine lt_of_le_of_ne hle ?_
    intro hv'
    have hb : IsPeriodicPt f 2 b := hvb ▸ (show IsPeriodicPt f 2 v from hv').apply
    have h := hb.minimalPeriod_le zero_lt_two
    rw [hper] at h
    exact hm.not_ge h
  refine ⟨l, v, z, hla.trans hv.1, hvz, hfix, ?_, hlt, ?_, hlo⟩ <;> rwa [hvb]

end MathlibExt.Dynamics.Sharkovsky
