/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.FiniteRefinement

/-!
# From pointwise formulas to a uniform formula on a cylinder

Fix a nonprincipal ultrafilter on the natural numbers. An injective family meeting every rich
tree can turn pointwise formulas for a partial map into a single formula on a prefix cylinder.
This holds for fewer than continuum many coordinatewise formulas and exceptional visits, when
distinct assigned formulas separate at a coordinate and defined output coordinates are locally
constant on the domain.

## References

* [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
  (Lemma 2.4 and the proof of Theorem 2.5, pp. 392–394)][hollandMeklerShelah1985].
-/

open Set Cardinal Filter
namespace MathlibExt.GroupTheory.FreeGroupOrderCarrier

open PiNat (cylinder)

open IndependentSequences (mk_binary_stream)

private theorem fresh_visit (T : ℕ → ℕ × Finset Carrier) (R : Set Visit) (hR : #R < 𝔠) :
    ∃ r, (T,r) ∉ R := by
  by_contra! h
  let f (r : ℕ → Fin 2) : R := ⟨(T,r),h r⟩
  have hi : Function.Injective f := fun _ _ he ↦ congrArg (fun i : R ↦ i.val.2) he
  exact hR.not_ge (mk_binary_stream ▸ mk_le_of_injective hi)

private theorem collision {P : Type} {R : Set Visit} (hR : #R < 𝔠) (hP : #P < 𝔠)
    (T : ℕ → ℕ × Finset Carrier) (color : {r : ℕ → Fin 2 // (T,r) ∉ R} → P) :
    ∃ r s, r ≠ s ∧ color r = color s := by
  classical
  by_contra! hn
  let c (r : ℕ → Fin 2) : R ⊕ P := if h : (T,r) ∈ R then .inl ⟨(T,r),h⟩ else .inr (color ⟨r,h⟩)
  have hi : Function.Injective c := by
    intro a b he
    by_cases ha : (T,a) ∈ R <;> by_cases hb : (T,b) ∈ R
    · have e : (⟨(T,a),ha⟩ : R) = ⟨(T,b),hb⟩ := by simpa [c,ha,hb] using he
      exact congrArg (fun i : R ↦ i.val.2) e
    · simp [c,ha,hb] at he
    · simp [c,ha,hb] at he
    · have e : color ⟨a,ha⟩ = color ⟨b,hb⟩ := by simpa [c,ha,hb] using he
      by_contra hne
      exact hn _ _ (fun h ↦ hne (congrArg Subtype.val h)) e
  have hh := mk_le_of_injective hi
  rw [mk_binary_stream, mk_sum, lift_id, lift_id] at hh
  exact (add_lt_of_lt aleph0_le_continuum hR hP).not_ge hh

/-- **Uniformity from coordinate separation.** Fix a nonprincipal ultrafilter on the natural
numbers. Suppose a family indexed by rich-tree visits meets every rich tree on all of its visits
and has distinct entries. Outside fewer than
continuum many exceptional visits a partial map is given pointwise by fewer than continuum
many coordinatewise formulas. Suppose distinct assigned formulas at two different good visits
can be separated at a coordinate: no one formula matches both there. If each defined image
coordinate is determined locally among the defined values, then on any set of defined arguments
some prefix cylinder admits a single formula. -/
public theorem exists_uniform_formula {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    (v : Visit → Carrier) (hinj : Function.Injective v)
    (visit : ∀ T, Rich U T → ∀ r, v (T, r) ∈ treeSet T) {P : Type} (hP : #P < 𝔠)
    (R : Set Visit) (hR : #R < 𝔠) (F : Carrier → Option Carrier) (E : P → Carrier → Carrier)
    (coord : ∀ p x y n, x n = y n → E p x n = E p y n)
    (sep : ∀ i ∉ R, ∀ j ∉ R, i ≠ j → ∀ p q : P, p ≠ q →
      ∃ n, ∀ t : P, E t (v i) n = E p (v i) n → E t (v j) n ≠ E q (v j) n)
    (pt : ∀ i ∉ R, ∃ p, F (v i) = some (E p (v i)))
    (cont : ∀ x y, F x = some y → ∀ n, ∃ k, ∀ z w, z ∈ cylinder x k → F z = some w → y n = w n)
    (W : Set Carrier) (domain : ∀ x ∈ W, ∃ y, F x = some y) :
    ∃ n p t, ∀ x ∈ W, x ∈ cylinder p n → F x = some (E t x) := by
  classical
  have hit (n : ℕ) (p : Carrier) : ∃ i ∉ R, v i ∈ cylinder p n := by
    obtain ⟨r,hr⟩ := fresh_visit (cylinderTree n p) R hR
    exact ⟨_,hr,mem_cylinderTree.mp (visit _ (rich_cylinderTree hU n p) r)⟩
  by_contra no
  have miss (n : ℕ) (p : Carrier) (t : P) : ∃ x ∈ W, x ∈ cylinder p n ∧ F x ≠ some (E t x) := by
    by_contra! h
    exact no ⟨n,p,t,h⟩
  let D (x y : Carrier) := ∀ t, F x = some (E t x) → F y ≠ some (E t y)
  have pair (n : ℕ) (a b : Carrier) (hab : b ∉ cylinder a n) :
      ∃ k > n, ∃ c d, c ∈ cylinder a n ∧ d ∈ cylinder b n ∧
        ∀ x y, x ∈ cylinder c k → y ∈ cylinder d k → D x y := by
    obtain ⟨i,hi,hai⟩ := hit n a
    obtain ⟨p,hp⟩ := pt i hi
    obtain ⟨z,hW,hbz,hbad⟩ := miss n b p
    obtain ⟨w,hw⟩ := domain z hW
    have hne : w ≠ E p z := fun he ↦ hbad (hw.trans (congrArg some he))
    obtain ⟨s,hs⟩ := Function.ne_iff.mp hne
    obtain ⟨k,hk⟩ := cont z w hw s
    obtain ⟨j,hj,hzj⟩ := hit (max n (max k (s+1))) z
    obtain ⟨q,hq⟩ := pt j hj
    have hbj : v j ∈ cylinder b n := fun t ht ↦ (hzj t (by omega)).trans (hbz t ht)
    have hpq : p ≠ q := by
      rintro rfl
      exact hs ((hk _ _ (fun u hu ↦ hzj u (by omega)) hq).trans
        (coord p _ _ s (hzj s (by omega))))
    have hij : i ≠ j := fun he ↦ hab (fun t ht ↦ ((hbj t ht).symm.trans (he ▸ hai t ht)))
    obtain ⟨s,hs⟩ := sep i hi j hj hij p q hpq
    obtain ⟨k₁,h₁⟩ := cont _ _ hp s
    obtain ⟨k₂,h₂⟩ := cont _ _ hq s
    refine ⟨max (n+1) (max (s+1) (max k₁ k₂)), by omega,v i,v j,hai,hbj,?_⟩
    intro x y hx hy t htx hty
    have ex := h₁ _ _ (fun u hu ↦ hx u (by omega)) htx
    have ey := h₂ _ _ (fun u hu ↦ hy u (by omega)) hty
    exact hs t ((coord _ _ _ s (hx s (by omega))).symm.trans ex.symm)
      ((coord _ _ _ s (hy s (by omega))).symm.trans ey.symm)
  obtain ⟨T,hT,htree⟩ := exists_rich_tree_of_pairs hU pair
  choose color hcolor using fun r : {r : ℕ → Fin 2 // (T,r) ∉ R} ↦ pt (T,r.val) r.property
  obtain ⟨r,s,hrs,he⟩ := collision hR hP T color
  have hne : v (T,r.val) ≠ v (T,s.val) := fun h ↦ hrs (Subtype.ext (congrArg Prod.snd (hinj h)))
  exact htree _ (visit T hT _) _ (visit T hT _) hne (color r) (hcolor r) (he ▸ hcolor s)

end MathlibExt.GroupTheory.FreeGroupOrderCarrier
