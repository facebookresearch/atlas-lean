/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Focal

/-!
# Fusion of order-four elements in a quaternion Sylow subgroup

In a simple group with quaternion Sylow subgroup the focal subgroup is the entire Sylow
subgroup. If one of the three quaternion axes does not fuse with the other two, its
centralizer is a proper subgroup containing all focal generators, a contradiction.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

private abbrev Q := QuaternionGroup 2

private def axes : Fin 3 → Q := ![QuaternionGroup.a 1, QuaternionGroup.xa 0, QuaternionGroup.xa 1]

private theorem axis_labels : ∀ x : Q, x * x ≠ 1 → ∃ i : Fin 3, ∃ q : Q,
    q * axes i * q⁻¹ = x := by decide

private theorem commutes_axis : ∀ {i j : Fin 3} (q : Q),
    axes i * (q * axes j * q⁻¹) = (q * axes j * q⁻¹) * axes i ↔ i = j := by decide

private theorem square_one_central : ∀ (x y : Q), x * x = 1 → y * x = x * y := by decide

private theorem same_half_difference : ∀ (a x y : Q),
    (a * x = x * a ↔ a * y = y * a) → a * (x * y⁻¹) = (x * y⁻¹) * a := by decide

private theorem isolated_axis {X : Type*} [Group X] (f : Fin 3 → X)
    (hf : ¬ ∀ i j, IsConj (f i) (f j)) : ∃ i, ∀ j, IsConj (f j) (f i) → j = i := by
  by_cases h01 : IsConj (f 0) (f 1)
  · by_cases h02 : IsConj (f 0) (f 2)
    · exfalso
      apply hf
      have h (j : Fin 3) : IsConj (f 0) (f j) := by
        fin_cases j
        · exact IsConj.refl _
        · exact h01
        · exact h02
      exact fun i j ↦ (h i).symm.trans (h j)
    · refine ⟨2, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (h02 hj).elim
      · exact (h02 (h01.trans hj)).elim
      · rfl
  · by_cases h02 : IsConj (f 0) (f 2)
    · refine ⟨1, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (h01 hj).elim
      · rfl
      · exact (h01 (h02.trans hj)).elim
    · refine ⟨0, fun j hj ↦ ?_⟩
      fin_cases j
      · rfl
      · exact (h01 hj.symm).elim
      · exact (h02 hj.symm).elim

/-- **Fusion of quaternion axes.** Let $G$ be a finite perfect group and $P$ a Sylow $2$-subgroup
isomorphic to $Q_8$. If $x,y\in P$ have nonidentity squares, then they are conjugate in $G$.
In $Q_8$ these are exactly the six elements of order four. The focal subgroup theorem rules out
a quaternion axis separated from the other two by ambient conjugacy.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§14, Lemma 14.12, pp. 315–316)][dade1971simple]. -/
public theorem fused_quaternion_axes {G : Type*} [Group G] [Finite G] (hperfect : commutator G = ⊤)
    (P : Sylow 2 G) (e : (P : Subgroup G) ≃* QuaternionGroup 2) {x y : P}
    (hx : x * x ≠ 1) (hy : y * y ≠ 1) : IsConj (x : G) (y : G) := by
  let f := (P : Subgroup G).subtype.comp e.symm.toMonoidHom
  have hlabel (w : P) (hw : w * w ≠ 1) : ∃ i : Fin 3, IsConj (f (axes i)) (w : G) := by
    have hn : e w * e w ≠ 1 := by
      rw [← map_mul, ← e.map_one]
      exact fun h ↦ hw (e.injective h)
    obtain ⟨i, q, hq⟩ := axis_labels (e w) hn
    refine ⟨i, isConj_iff.mpr ⟨f q, ?_⟩⟩
    simpa [f] using congrArg f hq
  obtain ⟨i, hi⟩ := hlabel x hx
  obtain ⟨j, hj⟩ := hlabel y hy
  suffices h : ∀ i j : Fin 3, IsConj (f (axes i)) (f (axes j)) from hi.symm.trans ((h i j).trans hj)
  by_contra hn
  obtain ⟨a, ha⟩ := isolated_axis (fun i ↦ f (axes i)) hn
  let H := (Subgroup.centralizer ({axes a} : Set Q)).comap e.toMonoidHom
  have hmem (w : P) : w ∈ H ↔ axes a * e w = e w * axes a := by
    change e w ∈ Subgroup.centralizer {axes a} ↔ _
    exact Subgroup.mem_centralizer_singleton_iff.trans
      (show Commute (e w) (axes a) ↔ _ from eq_comm)
  have hchar (w : P) : w ∈ H ↔ w * w = 1 ∨ IsConj (w : G) (f (axes a)) := by
    rw [hmem]
    by_cases hw : w * w = 1
    · have he : e w * e w = 1 := by rw [← map_mul, hw, map_one]
      exact iff_of_true (square_one_central _ _ he) (Or.inl hw)
    have hne : e w * e w ≠ 1 := by
      rw [← map_mul, ← e.map_one]
      exact fun h ↦ hw (e.injective h)
    obtain ⟨b, q, hq⟩ := axis_labels (e w) hne
    have hf : IsConj (f (axes b)) (w : G) := isConj_iff.mpr ⟨f q, by
      simpa [f] using congrArg f hq⟩
    rw [← hq, commutes_axis, or_iff_right hw]
    exact ⟨fun h ↦ h ▸ hf.symm, fun h ↦ (ha b (hf.trans h)).symm⟩
  have hstable (w v : P) (hc : IsConj (w : G) (v : G)) : w ∈ H ↔ v ∈ H := by
    rw [hchar, hchar]
    refine or_congr ?_ ⟨hc.symm.trans, hc.trans⟩
    obtain ⟨d, hd⟩ := isConj_iff.mp hc
    have hcon : (MulAut.conj d) (w : G) = v := hd
    rw [← Subtype.coe_inj (a := w * w), ← Subtype.coe_inj (a := v * v)]
    change (w : G) * w = 1 ↔ (v : G) * v = 1
    rw [← hcon, ← map_mul, ← (MulAut.conj d).map_one, (MulAut.conj d).injective.eq_iff,
      map_one]
  have hfoc : (P : Subgroup G).focalSubgroupOf ≤ H := by
    rw [Subgroup.focalSubgroupOf_eq_closure, Subgroup.closure_le]
    rintro z ⟨w, hw, d, h⟩
    let u : P := ⟨w, hw⟩
    have hzd : (z : G) = w * (d * w * d⁻¹)⁻¹ := by simpa [commutatorElement_def, mul_assoc] using h
    have hv : d * w * d⁻¹ ∈ P := by
      have he : d * w * d⁻¹ = (z : G)⁻¹ * w := by rw [hzd]; group
      exact he ▸ P.mul_mem (P.inv_mem z.property) hw
    let v : P := ⟨_, hv⟩
    have hz : z = u * v⁻¹ := Subtype.ext hzd
    change z ∈ H
    rw [hz, hmem, map_mul, map_inv]
    exact same_half_difference _ _ _ ((hmem u).symm.trans
      ((hstable u v (isConj_iff.mpr ⟨d, rfl⟩)).trans (hmem v)))
  have hall : (P : Subgroup G).focalSubgroupOf = ⊤ := by
    have he := Subgroup.commutator_inf_eq_focalSubgroup P
    simp only [hperfect, top_inf_eq] at he
    rw [Subgroup.focalSubgroupOf_def, ← he]
    exact Subgroup.subgroupOf_self _
  have he := (hmem _).mp (hfoc (hall ▸ (Subgroup.mem_top (e.symm (axes (a + 1))))))
  rw [e.apply_symm_apply] at he
  exact (by decide : ∀ k : Fin 3, axes k * axes (k + 1) ≠ axes (k + 1) * axes k) a he

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
