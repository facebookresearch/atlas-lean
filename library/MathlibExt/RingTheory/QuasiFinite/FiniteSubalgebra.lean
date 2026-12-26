/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.ZariskisMainTheorem
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# A finite subalgebra adapted to finitely many quasi-finite primes

Let `S` be a finitely generated `R`-algebra and `q₁, …, qₙ` primes of `S` at which `S` is
quasi-finite over `R`. Zariski's main theorem in Mathlib
(`Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective`) gives, for each `qᵢ`,
a finite subalgebra `Sᵢ` and `rᵢ ∈ Sᵢ ∖ qᵢ` with `(Sᵢ)_{rᵢ} ≅ S_{rᵢ}`. This module takes one
finite subalgebra `S'` for all the `qᵢ` at once, the supremum of the `Sᵢ`.

It supports the decomposition of a quasi-finite algebra over a henselian local ring into a finite
part and a part with empty closed fibre (Stacks Project, Tag 04GG, item (13); M. Raynaud,
*Hauteurs et isogénies*, Astérisque 127 (1985), Exposé VII, §1.2, p. 202), which is stated in a
module built on this one. Its declaration carries a `--` comment and no docstring:

* `Algebra.exists_finite_subalgebra_forall_awayMap_val_bijective`: the finite subalgebra for
  finitely many primes.
-/

@[expose] public section

namespace Subalgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

-- If `T ≤ T'` and `T_r → S_r` is bijective for some `r ∈ T`, then so is `T'_r → S_r`.
private theorem awayMap_val_bijective_of_le {T T' : Subalgebra R S} (h : T ≤ T') {r : T}
    (hr : Function.Bijective (Localization.awayMap T.val.toRingHom r)) :
    Function.Bijective (Localization.awayMap T'.val.toRingHom (inclusion h r)) := by
  refine ⟨Localization.awayMap_injective_iff.2 fun a ha => ⟨0, ?_⟩,
    Localization.awayMap_surjective_iff.2 fun a => ?_⟩
  · have ha' : a = 0 := by simpa using ha
    simp [ha']
  · obtain ⟨b, m, hb⟩ := Localization.awayMap_surjective_iff.1 hr.2 a
    exact ⟨inclusion h b, m, hb⟩

end Subalgebra

namespace Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

-- Zariski's main theorem at finitely many points: if `S` is finitely generated and quasi-finite
-- over `R` at each prime of `s`, there is one finite subalgebra `S'` of `S` such that for each
-- `q ∈ s` some `r ∈ S'` outside `q` has `S'_r → S_r` bijective.
theorem exists_finite_subalgebra_forall_awayMap_val_bijective [Algebra.FiniteType R S]
    (s : Finset (PrimeSpectrum S)) (hs : ∀ q ∈ s, Algebra.QuasiFiniteAt R q.asIdeal) :
    ∃ S' : Subalgebra R S, Module.Finite R S' ∧ ∀ q ∈ s, ∃ r : S', (r : S) ∉ q.asIdeal ∧
      Function.Bijective (Localization.awayMap S'.val.toRingHom r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, Subalgebra.finite_bot, by simp⟩
  | insert q s _ ih =>
    obtain ⟨S₁, _, h₁⟩ := ih fun q' hq' => hs q' (Finset.mem_insert_of_mem hq')
    have := hs q (Finset.mem_insert_self q s)
    obtain ⟨S₂, hS₂, r, hr, hb⟩ :=
      Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := R) q.asIdeal
    have : Module.Finite R S₂ := Module.Finite.iff_fg.mpr hS₂
    refine ⟨S₁ ⊔ S₂, Subalgebra.finite_sup S₁ S₂, fun q' hq' => ?_⟩
    rcases Finset.mem_insert.mp hq' with rfl | hq'
    · exact ⟨Subalgebra.inclusion le_sup_right r, hr,
        Subalgebra.awayMap_val_bijective_of_le le_sup_right hb⟩
    · obtain ⟨r', hr', hb'⟩ := h₁ q' hq'
      exact ⟨Subalgebra.inclusion le_sup_left r', hr',
        Subalgebra.awayMap_val_bijective_of_le le_sup_left hb'⟩

end Algebra
