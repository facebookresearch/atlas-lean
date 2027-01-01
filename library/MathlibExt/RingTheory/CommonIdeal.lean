/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.Basic

/-!
# Localizing at a set meeting a common ideal

`CommonIdeal.equiv` identifies the two localizations without requiring the denominators to be
non-zero-divisors.
-/

namespace CommonIdeal

/-- **Localization at a common ideal element.** Let $i : R \to T$ be an injective unital map of
commutative rings. Let $I$ be an ideal of $T$ contained in the image of $i$, so that $I$ is also
an ideal of $R$ after identifying $R$ with its image. If a multiplicative submonoid $W$ of $T$
meets $I$ and $V = i^{-1}(W)$, then the map $V^{-1}R \to W^{-1}T$ sending $r/v$ to
$i(r)/i(v)$ is a ring isomorphism.

Source: [Neil Epstein and Jay Shapiro, *Perinormality: a generalization of Krull domains*
(arXiv:1501.03411v4, 2015, ring conventions on p. 2 and Lemma 4.4 with its proof
on p. 9)][epstein2015perinormalityv4] (not read; unverified)

Source: [Neil Epstein and Jay Shapiro, *Perinormality: a generalization of Krull domains*
(*Journal of Algebra* **451** (2016), 65–84)][epstein2016perinormality] (not read; unverified) -/
public theorem equiv {R T : Type*} [CommRing R] [CommRing T] (i : R →+* T)
    (hi : Function.Injective i) (I : Ideal T) (hI : (I : Set T) ⊆ Set.range i)
    (W : Submonoid T) (hW : ∃ u ∈ W, u ∈ I) :
    let V := W.comap i
    ∃ e : Localization V ≃+* Localization W, ∀ r : R, ∀ v : V,
      e (Localization.mk r v) = Localization.mk (i r) (⟨i v, v.property⟩ : W) := by
  intro V
  obtain ⟨u, hu, huI⟩ := hW
  have lift_mul (x : T) : ∃ r, i r = x * u := hI (I.mul_mem_left x huI)
  have lift_denom (w : W) : ∃ v : V, i v = (w : T) * u := by
    obtain ⟨r, hr⟩ := lift_mul w
    exact ⟨⟨r, show i r ∈ W from hr.symm ▸ W.mul_mem w.property hu⟩, hr⟩
  let f : Localization V →+* Localization W :=
    IsLocalization.map (Localization W) i (show V ≤ W.comap i from le_rfl)
  have hinj : Function.Injective f := by
    -- The image of V need not be W, but it contains a multiple of every element of W.
    have : IsLocalization (V.map i) (Localization W) := by
      refine (IsLocalization.iff_of_le_of_exists_dvd (V.map i) W Submonoid.map_comap_le ?_).mpr
        (inferInstance : IsLocalization W (Localization W))
      intro w hw
      obtain ⟨v, hv⟩ := lift_denom ⟨w, hw⟩
      exact ⟨i v, Submonoid.mem_map_of_mem i v.property, u, hv⟩
    exact IsLocalization.map_injective_of_injective V (Localization V) (Localization W) hi
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨x, w, rfl⟩ := IsLocalization.exists_mk'_eq W z
    obtain ⟨a, ha⟩ := lift_mul x
    obtain ⟨v, hv⟩ := lift_denom w
    have hv' : (⟨i v, v.property⟩ : W) = w * ⟨u, hu⟩ := Subtype.ext hv
    refine ⟨IsLocalization.mk' (Localization V) a v, ?_⟩
    unfold f
    rw [IsLocalization.map_mk', ha, hv']
    exact IsLocalization.mk'_cancel x w ⟨u, hu⟩
  refine ⟨RingEquiv.ofBijective f ⟨hinj, hsurj⟩, fun r v => ?_⟩
  change f (Localization.mk r v) = _
  unfold f
  rw [Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply, IsLocalization.map_mk']

end CommonIdeal
