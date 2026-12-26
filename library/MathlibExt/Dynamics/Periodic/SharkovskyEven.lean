/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Periodic.SharkovskyOrbit
public import MathlibExt.Dynamics.Periodic.SharkovskyReturn

/-!
# All even periods from an odd orbit

Starting at a point whose first image is on an odd orbit, the square of the map
moves left but eventually crosses a fixed point to the right. This escape
forces a folded segment. Tracking the intervening odd iterates prevents the
period from dropping when passing back to the original map.

## References

* B.-S. Du, [A Simple Proof of Sharkovsky's Theorem Revisited](https://arxiv.org/abs/math/0606280)
  (2006), Lemma 1 and Theorems 2–4.
-/

open Set Function
namespace MathlibExt.Dynamics.Sharkovsky

variable {I : Set ℝ} [I.OrdConnected] {f g : I → I}
variable {a b c d x y z : I} {m n : ℕ}

/-- Escape to the right forces a return through the chosen right endpoint from the left.
The argument uses no global endpoint of the ambient interval. -/
private lemma left_preimage (hg : Continuous g) (hab : a < b) (ha : g a < a)
    (hdec : ∀ x ∈ Ico a b, g x < x) (hesc : b < g^[n] a) :
    ∃ d < a, g d = b ∧ ∀ x ∈ Ioo d b, g x < b := by
  have hreach : ∃ u ≤ a, b ≤ g u := by
    by_contra! h
    have hmap : MapsTo g (Iio b) (Iio b) := by
      intro x hx
      rcases le_or_gt x a with hxa | hax
      · exact h x hxa
      · exact (hdec x ⟨hax.le, hx⟩).trans hx
    have h' : g^[n] a < b := (hmap.iterate n) hab
    exact hesc.not_gt h'
  obtain ⟨u, hu, hu'⟩ := hreach
  obtain ⟨d, hd, hd', hleft⟩ := last_crossing hg (continuous_const (y := b)) hu hu'
    (ha.trans hab)
  refine ⟨d, hd.2, hd', ?_⟩
  intro x hx
  rcases le_or_gt x a with hxa | hax
  · exact hleft x ⟨hx.1, hxa⟩
  · exact (hdec x ⟨hax.le, hx.2⟩).trans hx.2

omit [I.OrdConnected] in
/-- If the two endpoints map to the right endpoint, an escape through the right must
first leave the segment through the left. -/
private lemma right_escape (hda : d < a) (hab : a < b) (hd : g d = b) (hb : g b = b)
    (hh : ∀ x ∈ Ioo d b, g x < b) (hesc : b < g^[n] a) :
    ∃ t ∈ Ioo d b, g t < d := by
  by_contra! h
  have hmap : MapsTo g (Icc d b) (Icc d b) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hdx
    · rw [hd]
      exact right_mem_Icc.mpr (hda.trans hab).le
    rcases hx.2.eq_or_lt with rfl | hxb
    · rw [hb]
      exact right_mem_Icc.mpr (hda.trans hab).le
    exact ⟨h x ⟨hdx, hxb⟩, (hh x ⟨hdx, hxb⟩).le⟩
  exact hesc.not_ge ((hmap.iterate n) ⟨hda.le, hab.le⟩).2

/-- A fixed point cannot lie in the image of the open segment if the square remains
strictly below it. The known image of the seed selects the upper side. -/
private lemma above_fixed (hf : Continuous f) (hz : f z = z) (hbz : b ≤ z)
    (hda : d < a) (hab : a < b) (hfa : z < f a)
    (hh : ∀ x ∈ Ioo d b, f^[2] x < b) (hx : x ∈ Ioo d b) : b < f x := by
  have hne : ∀ u ∈ Ioo d b, f u ≠ z := by
    intro u hu he
    have h : f (f u) < b := hh u hu
    rw [he, hz] at h
    exact h.not_ge hbz
  refine hbz.trans_lt (lt_of_not_ge ?_)
  intro h
  rcases le_total x a with hxa | hax
  · obtain ⟨u, hu, hu'⟩ := crossing (continuous_const (y := z)) hf hxa h hfa.le
    exact hne u ⟨hx.1.trans_le hu.1, hu.2.trans_lt hab⟩ hu'.symm
  · obtain ⟨u, hu, hu'⟩ := crossing hf (continuous_const (y := z)) hax hfa.le h
    exact hne u ⟨hda.trans_le hu.1, hu.2.trans_lt hx.2⟩ hu'

/-- Every nontrivial odd period forces all positive even periods. -/
public lemma all_even (hf : Continuous f) (hp : HasPeriod f m)
    (hm : 1 < m) (hmo : m % 2 = 1) (hn : 0 < n) : HasPeriod f (2 * n) := by
  obtain ⟨_, v, z, _, hvz, hz, hzv, hv, hpv, _⟩ := orbit_seed hf hp (by omega)
  have hz' : f^[2] z = z := by
    change f (f z) = z
    rw [hz, hz]
  obtain ⟨b, hb, hb', hdec⟩ := first_crossing continuous_id (hf.iterate 2) hvz.le hv hz'.ge
  have hbfix : f^[2] b = b := hb'.symm
  let k := (m + 1) / 2
  have hesc : b < (f^[2])^[k] v := by
    rw [← iterate_mul, show 2 * k = m + 1 by unfold k; omega, iterate_succ_apply,
      ← hpv, iterate_minimalPeriod]
    exact hb.2.trans_lt hzv
  obtain ⟨d, hd, hd', hh⟩ := left_preimage (hf.iterate 2) hb.1 hv hdec hesc
  obtain ⟨t, ht, ht'⟩ := right_escape hd hb.1 hd' hbfix hh hesc
  exact doubled_return hf ht.1 ht.2 hd' hbfix ht'
    (fun x hx => ⟨hh x hx, above_fixed hf hz hb.2 hd hb.1 hzv hh hx⟩) hn

end MathlibExt.Dynamics.Sharkovsky
